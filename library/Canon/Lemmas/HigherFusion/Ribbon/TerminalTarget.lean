import Canon.HigherCat.UnderlyingSegal
import Canon.Lemmas.HigherCat.ArrowsOverPoint
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.TerminalLevels

/-!
# Dwyer–Kan equivalences to a diagram of points

A map to an uple simplicial space of points is a Dwyer–Kan equivalence once the source has an
object and the same holds for all its spaces of arrows.  Where the levels behind a `0` at the
first place have one simplex in each dimension, the spaces of arrows are the levels behind a `1`.

## Main results

* `HigherFusion.isDwyerKanEquivalence_to_points`: the inductive step.
* `HigherFusion.isDwyerKanEquivalence_to_points_of_iso_discrete`,
  `HigherFusion.isDwyerKanEquivalence_to_points_one`: the steps for discrete levels.
* `HigherFusion.homSpaceFstIso`: the spaces of arrows over levels of points.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat NUpleSimplicialSpace

variable {n : ℕ}

/-- A map to a diagram of points is a Dwyer–Kan equivalence when its source has an object and
every map from a space of arrows of the source to a diagram of points is one. -/
theorem isDwyerKanEquivalence_to_points {X T : NUpleSimplicialSpace.{u} (n + 1)} (f : X ⟶ T)
    (hT : ∀ K, Nonempty (IsTerminal (T.obj K))) [hX : Nonempty X.Obj]
    (hhom : ∀ (x y : X.Obj) (S : NUpleSimplicialSpace.{u} n) (g : X.homSpace x y ⟶ S),
      (∀ K, Nonempty (IsTerminal (S.obj K))) → IsDwyerKanEquivalence g) :
    IsDwyerKanEquivalence f :=
  ⟨fun y => ⟨hX.some, isEquivalentObj_of_isTerminal T hT _ y⟩, fun x y =>
    hhom x y _ _ fun K => nonempty_isTerminal_homSpace_obj T hT _ _ K⟩

/-- Over levels with one simplex in each dimension behind a `0`, the space of arrows is the
diagram behind a `1`. -/
noncomputable def homSpaceFstIso (X : NUpleSimplicialSpace.{u} (n + 1))
    (h₀ : ∀ K j, Subsingleton ((X.obj (op ((consFunctor n).obj (⦋0⦌, K)))).obj j))
    (x y : X.Obj) : X.homSpace x y ≅ X.curry _⦋1⦌ :=
  have (K : (Fin n → SimplexCategory)ᵒᵖ) :
      IsIso ((hoPullbackFunctor.fst (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
        (lift (X.objPoint x) (X.objPoint y))).app K) :=
    isIso_homSpace_fst x y K.unop (h₀ K.unop)
  @asIso _ _ _ _ (hoPullbackFunctor.fst
    (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (lift (X.objPoint x) (X.objPoint y))) (@NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this)

/-- The part behind a `1` at the first place of a diagram of sets. -/
def behindOne (D : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u) :
    (Fin n → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj K := D.obj (op ((consFunctor n).obj (⦋1⦌, K.unop)))
  map {K L} φ := D.map ((consFunctor n).map ((𝟙 ⦋1⦌, φ.unop) :
    ((⦋1⦌, L.unop) : SimplexCategory × (Fin n → SimplexCategory)) ⟶ (⦋1⦌, K.unop))).op
  map_id K := by
    change D.map ((consFunctor n).map (𝟙 _)).op = _
    rw [CategoryTheory.Functor.map_id, op_id, D.map_id]
  map_comp {K L M} φ ψ := by
    rw [← D.map_comp, ← op_comp, ← Functor.map_comp]
    congr 3

/-- The step for discrete levels with one element behind a `0`. -/
theorem isDwyerKanEquivalence_to_points_of_iso_discrete
    {D : (Fin (n + 1) → SimplexCategory)ᵒᵖ ⥤ Type u} [hne : Nonempty (D.obj (op (zeroIndex _)))]
    (h₀ : ∀ K, Subsingleton (D.obj (op ((consFunctor n).obj (⦋0⦌, K)))))
    {X T : NUpleSimplicialSpace.{u} (n + 1)} (e : X ≅ D ⋙ discrete) (f : X ⟶ T)
    (hT : ∀ K, Nonempty (IsTerminal (T.obj K)))
    (h : ∀ (X' S : NUpleSimplicialSpace.{u} n) (_ : X' ≅ behindOne D ⋙ discrete) (g : X' ⟶ S),
      (∀ K, Nonempty (IsTerminal (S.obj K))) → IsDwyerKanEquivalence g) :
    IsDwyerKanEquivalence f := by
  have : Nonempty X.Obj :=
    ⟨NUpleSimplicialSpace.objMap e.inv
      (show NUpleSimplicialSpace.Obj (D ⋙ discrete) from hne.some)⟩
  refine isDwyerKanEquivalence_to_points f hT fun x y S g hS => h _ S ?_ g hS
  have := isIso_homSpaceMap e.hom x y
  exact asIso (homSpaceMap e.hom x y) ≪≫
    homSpaceFstIso (D ⋙ discrete) (fun K _ => h₀ K) _ _ ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun {K L} φ => by
        exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- The last step for discrete levels: any two objects are the ends of exactly one arrow. -/
theorem isDwyerKanEquivalence_to_points_one {D : (Fin (0 + 1) → SimplexCategory)ᵒᵖ ⥤ Type u}
    [hne : Nonempty (D.obj (op (zeroIndex _)))]
    (h₁ : Function.Bijective fun c : D.obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0))) =>
      ((D.map ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, 𝟙 _) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 0))).op c :
          D.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))),
        (D.map ((consFunctor 0).map ((SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, 𝟙 _) :
          ((⦋0⦌, zeroIndex 0) : SimplexCategory × (Fin 0 → SimplexCategory)) ⟶
            (⦋1⦌, zeroIndex 0))).op c :
          D.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))))))
    {X T : NUpleSimplicialSpace.{u} (0 + 1)} (e : X ≅ D ⋙ discrete) (f : X ⟶ T)
    (hT : ∀ K, Nonempty (IsTerminal (T.obj K))) : IsDwyerKanEquivalence f := by
  have : Nonempty X.Obj :=
    ⟨NUpleSimplicialSpace.objMap e.inv
      (show NUpleSimplicialSpace.Obj (D ⋙ discrete) from hne.some)⟩
  refine isDwyerKanEquivalence_to_points f hT fun x y S g hS => ?_
  obtain ⟨hS₀⟩ := hS (op (zeroIndex 0))
  have := isIso_homSpaceMap e.hom x y
  let F : discrete.obj (D.obj (op ((consFunctor 0).obj (⦋1⦌, zeroIndex 0)))) ⟶
      discrete.obj (D.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) ⊗
        discrete.obj (D.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) :=
    (lift ((NUpleSimplicialSpace.curry (D ⋙ discrete)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((NUpleSimplicialSpace.curry (D ⋙ discrete)).map
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex 0))
  let G : Δ[0] ⟶ discrete.obj (D.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) ⊗
      discrete.obj (D.obj (op ((consFunctor 0).obj (⦋0⦌, zeroIndex 0)))) :=
    (lift (NUpleSimplicialSpace.objPoint (D ⋙ discrete) (objMap e.hom x))
      (NUpleSimplicialSpace.objPoint (D ⋙ discrete) (objMap e.hom y))).app
        (op (zeroIndex 0))
  obtain ⟨c, hc, huniq⟩ := h₁.existsUnique (G.app (op ⦋0⦌) pointVertex)
  let d : discreteFibre F G := ⟨c, (Prod.ext rfl rfl).trans hc⟩
  have huniq' : ∀ a : discreteFibre F G, a = d := fun a =>
    Subtype.ext (huniq a.1 ((Prod.ext rfl rfl).trans a.2))
  have hu : IsTerminal (discrete.obj (discreteFibre F G)) :=
    IsTerminal.ofUniqueHom (fun _ => discreteHomEquiv.symm fun _ => d) fun _ _ =>
      discreteHomEquiv.injective (funext fun _ => (huniq' _).trans (huniq' _).symm)
  have hterm := IsTerminal.ofIso hu
    ((discreteFibreIso (discreteSpace.hasConstantPaths₂ _ _) F G).symm
    ≪≫ ((asIso (homSpaceMap e.hom x y)).app (op (zeroIndex 0))).symm)
  have : IsIso (g.app (op (zeroIndex 0))) :=
    ⟨hS₀.from _ ≫ hterm.from _, hterm.hom_ext _ _, hS₀.hom_ext _ _⟩
  exact isWeakEquivalence_of_isIso _

end HigherFusion
