import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.FurtherProofs.RelativeLoops.Basic
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedMonoidal
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.RepointedCells

/-!
# The relative loops as the 1-morphisms of a diagram with new objects

Let `φ` be a map from a functor `Q` to the spaces of objects of `D`. Replace the objects of `D` by
those of `Q`: the 1-morphisms of the new diagram are the relative loops of `φ`.

## Main definitions

* `FurtherProofs.RelativeLoops.splitObjects φ`: the objects given by `φ`.
* `FurtherProofs.RelativeLoops.repointedRow φ`: the 1-morphisms of the new diagram.
* `FurtherProofs.RelativeLoops.rowMap φ`: the isomorphism to the relative loops.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers BraidedDualizability.FramedPart

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)} {Q : SegalGamma ⥤ SSet.{0}}
  (φ : Q ⟶ coreGamma D)

/-- The objects given by `φ`, in the space of objects read after splitting off the first index. -/
def splitObjects : Q ⟶ D ⋙ objectSpace (n + 1) := φ ≫
  { app := fun m => (D.obj m).map (toZero ((consFunctor (n + 1)).obj (⦋0⦌, zeroIndex (n + 1)))).op
    naturality := fun _ _ f => ((D.map f).naturality _).symm }

/-- The 1-morphisms of the diagram with the new objects. -/
noncomputable abbrev repointedRow : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1) :=
  repointedLevels D (splitObjects φ) ⋙ (evaluation _ _).obj (op ⦋1⦌)

/-- The two components of the power by the vertices of `⦋1⦌`. -/
def vertexPair (K : SSet.{0}) : (vertexPower.obj (op ⦋1⦌)).obj K ⟶ K ⊗ K :=
  lift (vertexPower.π (a := op ⦋1⦌) K (0 : Fin 2)) (vertexPower.π (a := op ⦋1⦌) K (1 : Fin 2))

/-- The pairs of components are natural. -/
theorem vertexPair_naturality {K L : SSet.{0}} (f : K ⟶ L) :
    (vertexPower.obj (op ⦋1⦌)).map f ≫ vertexPair L = vertexPair K ≫ (f ⊗ₘ f) := by
  ext : 1
  · simp [vertexPair, vertexPower.map_π]
  · simp [vertexPair, vertexPower.map_π]

/-- The ends of a 1-morphism are the two components of its vertices. -/
theorem vertexLegAt_comp_vertexPair (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    vertexLegAt D m (op ⦋1⦌) k ≫ vertexPair _ =
      𝟙 _ ≫ (lift ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k := by
  rw [Category.id_comp]
  ext : 1
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_snd _ _))

/-- The new objects map to all levels by the degeneracies. -/
theorem markAt_splitObjects (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    markAt D (splitObjects φ) m k = (family (X := D.obj m) (φ.app m)).app k := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
  refine ((D.obj m).map_comp _ _).symm.trans (congrArg (D.obj m).map (Quiver.Hom.unop_inj ?_))
  exact hom_zeroIndex_ext _ _

/-- The ends of the new 1-morphisms are pairs of objects given by `φ`. -/
theorem map_markAt_comp_vertexPair (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    (vertexPower.obj (op ⦋1⦌)).map (markAt D (splitObjects φ) m k) ≫ vertexPair _ =
      vertexPair _ ≫ (lift (family (X := D.obj m) ((fst Q Q ≫ φ).app m))
        (family (X := D.obj m) ((snd Q Q ≫ φ).app m))).app k := by
  rw [vertexPair_naturality, markAt_splitObjects]
  refine congrArg (_ ≫ ·) ?_
  ext : 1
  · exact (tensorHom_fst _ _).trans (Category.assoc _ _ _).symm
  · exact (tensorHom_snd _ _).trans (Category.assoc _ _ _).symm

/-- The 1-morphisms of the diagram with the new objects are the relative loops, level by level. -/
noncomputable def rowMapAt (m : SegalGamma) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    ((repointedRow φ).obj m).obj k ⟶ ((relativeLoops φ).obj m).obj k :=
  hoPullback.map (f := vertexLegAt D m (op ⦋1⦌) k)
    (g := (vertexPower.obj (op ⦋1⦌)).map (markAt D (splitObjects φ) m k))
    (f' := (lift ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app k)
    (g' := (lift (family (X := D.obj m) ((fst Q Q ≫ φ).app m))
      (family (X := D.obj m) ((snd Q Q ≫ φ).app m))).app k)
    (𝟙 _) (vertexPair _) (vertexPair _) (vertexLegAt_comp_vertexPair m k)
    (map_markAt_comp_vertexPair φ m k)

/-- Squares of cospans give squares of homotopy fibre products. -/
theorem hoPullback_map_comm {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ X₃ Y₃ Z₃ : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f₁ : X₁ ⟶ Z₁} {g₁ : Y₁ ⟶ Z₁} {f₂ : X₂ ⟶ Z₂} {g₂ : Y₂ ⟶ Z₂} {f₃ : X₃ ⟶ Z₃} {g₃ : Y₃ ⟶ Z₃}
    {α : X ⟶ X₁} {β : Y ⟶ Y₁} {γ : Z ⟶ Z₁} (hf : f ≫ γ = α ≫ f₁) (hg : g ≫ γ = β ≫ g₁)
    {α' : X₁ ⟶ X₃} {β' : Y₁ ⟶ Y₃} {γ' : Z₁ ⟶ Z₃} (hf' : f₁ ≫ γ' = α' ≫ f₃)
    (hg' : g₁ ≫ γ' = β' ≫ g₃)
    {δ : X ⟶ X₂} {ε : Y ⟶ Y₂} {ζ : Z ⟶ Z₂} (kf : f ≫ ζ = δ ≫ f₂) (kg : g ≫ ζ = ε ≫ g₂)
    {δ' : X₂ ⟶ X₃} {ε' : Y₂ ⟶ Y₃} {ζ' : Z₂ ⟶ Z₃} (kf' : f₂ ≫ ζ' = δ' ≫ f₃)
    (kg' : g₂ ≫ ζ' = ε' ≫ g₃) (hX : α ≫ α' = δ ≫ δ') (hY : β ≫ β' = ε ≫ ε')
    (hZ : γ ≫ γ' = ζ ≫ ζ') :
    hoPullback.map α β γ hf hg ≫ hoPullback.map α' β' γ' hf' hg' =
      hoPullback.map δ ε ζ kf kg ≫ hoPullback.map δ' ε' ζ' kf' kg' := by
  rw [hoPullback.map_comp, hoPullback.map_comp]
  exact hoPullback.map_congr _ _ hX hY hZ

/-- The 1-morphisms of the diagram with the new objects are the relative loops. -/
noncomputable def rowMap : repointedRow φ ⟶ relativeLoops φ where
  app m :=
    { app := rowMapAt φ m
      naturality := fun k k' ψ => by
        let Ψ := Prod.mkHom (𝟙 (m, op ⦋1⦌)) ψ
        refine hoPullback_map_comm ((vertexLegs D).naturality Ψ).symm
          ((markLegs D (splitObjects φ)).naturality Ψ).symm _ _ _ _
          (NatTrans.naturality _ ψ).symm (NatTrans.naturality _ ψ).symm ?_ ?_ ?_
        · rw [uncurry_map_later]
          exact (Category.comp_id _).trans (Category.id_comp _).symm
        · rw [uncurry_map_later]
          exact (vertexPair_naturality (𝟙 (Q.obj m))).trans
            (congrArg (_ ≫ ·) (id_tensorHom_id (Q.obj m) (Q.obj m)))
        · rw [uncurry_map_later]
          exact vertexPair_naturality (((D.obj m).curry _⦋0⦌).map ψ) }
  naturality m m' f := by
    ext k : 2
    let Ψ := Prod.mkHom (Prod.mkHom f (𝟙 (op ⦋1⦌))) (𝟙 k)
    let F := (curryMap (D.map f)).app (op ⦋0⦌)
    have e₁ : lift ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          ((D.obj m).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ (F ⊗ₘ F) =
        (curryMap (D.map f)).app (op ⦋1⦌) ≫
          lift ((D.obj m').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
            ((D.obj m').curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
      ext : 1 <;> simp [F]
    have e₂ : lift (family (X := D.obj m) ((fst Q Q ≫ φ).app m))
          (family (X := D.obj m) ((snd Q Q ≫ φ).app m)) ≫ (F ⊗ₘ F) =
        (Functor.const _).map ((Q ⊗ Q).map f) ≫
          lift (family (X := D.obj m') ((fst Q Q ≫ φ).app m'))
            (family (X := D.obj m') ((snd Q Q ≫ φ).app m')) := by
      rw [lift_map, comp_lift]
      exact congrArg₂ lift (family_comp_curryMap (D.map f) _ ((fst Q Q ≫ φ).naturality f).symm)
        (family_comp_curryMap (D.map f) _ ((snd Q Q ≫ φ).naturality f).symm)
    refine hoPullback_map_comm ((vertexLegs D).naturality Ψ).symm
      ((markLegs D (splitObjects φ)).naturality Ψ).symm (vertexLegAt_comp_vertexPair m' k)
      (map_markAt_comp_vertexPair φ m' k) (vertexLegAt_comp_vertexPair m k)
      (map_markAt_comp_vertexPair φ m k) (congrArg (fun t => t.app k) e₁)
      (congrArg (fun t => t.app k) e₂) ?_ ?_ ?_
    · rw [uncurry_map_index]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [uncurry_map_index]
      exact vertexPair_naturality (Q.map f)
    · rw [uncurry_map_index]
      exact vertexPair_naturality (((curryMap (D.map f)).app (op ⦋0⦌)).app k)

/-- The comparison with the relative loops is an isomorphism. -/
instance isIso_rowMap : IsIso (rowMap φ) := by
  have h (K : SSet.{0}) : IsIso (vertexPair K) := isIso_lift_vertexPower_π K
  have (m : SegalGamma) : IsIso ((rowMap φ).app m) :=
    have (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsIso (((rowMap φ).app m).app k) :=
      @hoPullback.isIso_map _ _ _ _ _ _ _ _ _ _ _ _ _ (IsIso.id _) (h _) (h _)
        (vertexLegAt_comp_vertexPair m k) (map_markAt_comp_vertexPair φ m k)
    NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end FurtherProofs.RelativeLoops
