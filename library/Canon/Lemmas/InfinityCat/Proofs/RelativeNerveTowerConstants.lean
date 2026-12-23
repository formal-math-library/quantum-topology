import Canon.Lemmas.InfinityCat.Proofs.TowerSectionsLimit
import Canon.Lemmas.InfinityCat.RelativeNerveConstantsOn

/-!
# Sections over a tower are the limit

Let a functor from the tower index to `I` be given such that a diagram of Kan complexes on `I`
restricts to a tower of Kan fibrations. Then the constants from a limit of the tower are a weak
equivalence to the maps over the nerve of `I` from the tower index to the relative nerve of the
diagram: at each stage both are the value at its initial vertex.

## Main results

* `InfinityCat.TowerSections.isWeakEquivalence_constantsOn_tower`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat.Monadicity InfinityCat.RelativeNerve

noncomputable section

namespace InfinityCat.TowerSections

open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] (h : AsSmall.{u, 0, 0} ℕᵒᵖ ⥤ I) (F : I ⥤ SSet.{u})

/-- The last index of a simplex. -/
abbrev lastIndex {k : SimplexCategory} (x : index.{u}.obj (op k)) : AsSmall.{u, 0, 0} ℕᵒᵖ :=
  (x : ComposableArrows (AsSmall.{u, 0, 0} ℕᵒᵖ) k.len).obj (Fin.last k.len)

/-- The arrow to the last index of a simplex of a stage from the top of the stage. -/
def topToLast (m : ℕ) {k : SimplexCategory} (x : (stage.{u} m : SSet.{u}).obj (op k)) :
    (AsSmall.up.obj (op m) : AsSmall.{u, 0, 0} ℕᵒᵖ) ⟶ lastIndex x.1 :=
  AsSmall.up.map (homOfLE ((number_le
    ((x.1 : ComposableArrows (AsSmall.{u, 0, 0} ℕᵒᵖ) k.len).map
      (homOfLE (Fin.zero_le (Fin.last k.len))))).trans ((mem_stage_iff x.1 m).1 x.2))).op

/-- The values of a diagram at the tower. -/
abbrev valueTower : ℕᵒᵖ ⥤ SSet.{u} := AsSmall.up.{0, 0, u} ⋙ h ⋙ F

/-- Arrows to the last indices are compatible with transitions. -/
theorem lastTransition_tower {K : SSet.{u}} (g : K ⟶ index.{u}) {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : K.obj (op k)) {i : AsSmall.{u, 0, 0} ℕᵒᵖ} (f : i ⟶ lastObj g (K.map ψ.op a))
    (f' : i ⟶ lastObj g a) :
    F.map (h.map f) ≫ F.map (lastTransition (g ≫ nerveMap h) ψ a) = F.map (h.map f') := by
  refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
  rw [lastTransition_comp_nerveMap g h ψ a]
  exact (h.map_comp _ _).symm.trans (congrArg h.map ((subsingleton_hom _ _).elim _ _))

/-- The arrows from the top of a stage are compatible with transitions. -/
theorem topToLast_compat (m : ℕ) {k l : SimplexCategory} (ψ : l ⟶ k)
    (x : (stage.{u} m : SSet.{u}).obj (op k)) :
    F.map (h.map (topToLast m ((stage.{u} m : SSet.{u}).map ψ.op x))) ≫
        F.map (lastTransition ((stage.{u} m).ι ≫ (nerveMap h : index.{u} ⟶ nerve I)) ψ x) =
      F.map (h.map (topToLast m x)) :=
  lastTransition_tower h F (stage.{u} m).ι ψ x (topToLast m _) (topToLast m x)

/-- The constants of the value at the top of a stage. -/
def stageConstants (m : ℕ) :
    (valueTower h F).obj (op m) ⟶
      stageSections.{u} (nerveMap h : index.{u} ⟶ nerve I) (Export.relativeNerve.proj F) m :=
  constantsOn ((stage.{u} m).ι ≫ (nerveMap h : index.{u} ⟶ nerve I))
    (fun _ x => F.map (h.map (topToLast.{u} m x)))
    (topToLast_compat h F m)

variable {h F} (c : Cone (valueTower h F))

/-- The constants of a cone over the tower. -/
def coneConstants : c.pt ⟶ mapOver (nerveMap h : index.{u} ⟶ nerve I) (Export.relativeNerve.proj F) :=
  constantsOn (nerveMap h : index.{u} ⟶ nerve I)
    (fun _ x => c.π.app (AsSmall.down.obj (lastIndex.{u} x))) fun ψ x => by
    refine Eq.trans ?_ (c.w (AsSmall.down.map (lastTransition (𝟙 index.{u}) ψ x)))
    exact congrArg (fun f => c.π.app _ ≫ F.map f) (lastTransition_comp_nerveMap (𝟙 index.{u}) h ψ x)

/-- **Sections over a tower of Kan fibrations are the limit.** -/
theorem isWeakEquivalence_constantsOn_tower (hF : ∀ i, KanComplex (F.obj i))
    (hfib : ∀ m : ℕ, Fibration ((valueTower h F).map (homOfLE (Nat.le_succ m)).op))
    (hc : IsLimit c) : HigherCat.IsWeakEquivalence (coneConstants c) := by
  have hq := leftFibrations_proj F hF
  let g : valueTower h F ⟶ tower (nerveMap h : index.{u} ⟶ nerve I)
      (Export.relativeNerve.proj F) :=
    { app := fun m => stageConstants h F m.unop
      naturality := fun m n f => by
        refine Eq.trans ?_ (constantsOn_precomp_eq ((stage m.unop).ι ≫ nerveMap h)
          (fun _ x => F.map (h.map (topToLast m.unop x)))
          (topToLast_compat h F m.unop)
          (Subcomplex.homOfLE (stage_mono (leOfHom f.unop)))
          (fun _ x => F.map (h.map (topToLast m.unop
            ((Subcomplex.homOfLE (stage_mono (leOfHom f.unop))).app _ x))))
          (fun ψ x => lastTransition_tower h F (stage n.unop).ι ψ x
            (topToLast m.unop ((Subcomplex.homOfLE (stage_mono (leOfHom f.unop))).app _ _))
            (topToLast m.unop ((Subcomplex.homOfLE (stage_mono (leOfHom f.unop))).app _ x)))
          fun _ _ => rfl).symm
        refine (comp_constantsOn _ _ (topToLast_compat h F n.unop) ((valueTower h F).map f)).trans
          (constantsOn_congr _ _ _ _ _ fun _ x => ?_)
        refine (F.map_comp _ _).symm.trans (congrArg F.map ?_)
        exact (h.map_comp _ _).symm.trans (congrArg h.map ((subsingleton_hom _ _).elim _ _)) }
  refine isWeakEquivalence_limit_of_levelwise (fun m => hF _) hfib (kanComplex_tower hq)
    (fibration_tower hq) g (fun m => ?_) hc (isLimitCone _ _) (coneConstants c) fun m => ?_
  · refine @isWeakEquivalence_constantsOn_of_vertex _ _ _ _ _ _ _ (topToLast_compat h F m.unop) (top m.unop) hF
      (leftAnodyne_top m.unop) ?_
    have : topToLast.{u} m.unop (top m.unop) = 𝟙 _ := (subsingleton_hom _ _).elim _ _
    change IsIso (F.map (h.map (topToLast m.unop (top m.unop))))
    have e : F.map (h.map (topToLast m.unop (top m.unop))) = 𝟙 _ :=
      (congrArg (fun f => F.map (h.map f)) this).trans
        ((congrArg F.map (h.map_id _)).trans (F.map_id _))
    rw [e]
    exact inferInstanceAs (IsIso (𝟙 (F.obj (h.obj _))))
  · refine (constantsOn_precomp_eq (nerveMap h : index.{u} ⟶ nerve I)
      (fun _ x => c.π.app (AsSmall.down.obj (lastIndex.{u} x)))
      (fun ψ x => (congrArg (fun f => c.π.app _ ≫ F.map f)
        (lastTransition_comp_nerveMap (𝟙 index.{u}) h ψ x)).trans
          (c.w (AsSmall.down.map (lastTransition (𝟙 index.{u}) ψ x)))) (stage m.unop).ι
      (fun _ x => c.π.app m ≫ F.map (h.map (topToLast m.unop x)))
      (fun ψ x => (Category.assoc _ _ _).trans (congrArg (c.π.app m ≫ ·)
        (lastTransition_tower h F (stage m.unop).ι ψ x (topToLast m.unop _)
          (topToLast m.unop x))))
      fun _ x => c.w (AsSmall.down.map (topToLast m.unop x))).trans ?_
    exact (comp_constantsOn _ _ (topToLast_compat h F m.unop) (c.π.app m)).symm

end InfinityCat.TowerSections

end
