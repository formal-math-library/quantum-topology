import Canon.Lemmas.InfinityCat.PrLDuality.AdjointFamily
import Canon.Lemmas.InfinityCat.PrLDuality.FamilyGluing

/-!
# The simplicial set of adjoint pairs

The simplices of `adjointSpace X Y` are the adjoint families over the standard simplices.  Maps
from a simplicial set `B` to it are the same as adjoint families over `B`.

## Main definitions and results

* `InfinityCat.adjointSpace`, `InfinityCat.AdjointFamily.toMap`.
* `InfinityCat.AdjointFamily.exists_toMap_eq`, `InfinityCat.AdjointFamily.toMap_injective`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The simplicial set whose simplices are the adjoint families over standard simplices. -/
noncomputable def adjointSpace (X Y : PresentableObj.{w, u}) : SSet.{u} where
  obj d := AdjointFamily X Y (SSet.stdSimplex.obj d.unop)
  map φ := ↾fun a => a.restrict (SSet.stdSimplex.map φ.unop)
  map_id d := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    change a.restrict (SSet.stdSimplex.map (𝟙 d.unop)) = a
    exact (congrArg a.restrict (SSet.stdSimplex.map_id d.unop)).trans a.restrict_id
  map_comp φ χ := by
    refine ConcreteCategory.hom_ext _ _ fun a => ?_
    change a.restrict (SSet.stdSimplex.map (χ.unop ≫ φ.unop)) = _
    exact (congrArg a.restrict (SSet.stdSimplex.map_comp χ.unop φ.unop)).trans
      (a.restrict_comp _ _)

namespace AdjointFamily

variable {X Y : PresentableObj.{w, u}} {B B' : SSet.{u}}

/-- The map to the simplicial set of adjoint pairs of an adjoint family. -/
noncomputable def toMap (a : AdjointFamily X Y B) : B ⟶ adjointSpace X Y where
  app d := ↾fun b => a.restrict (SSet.yonedaEquiv.symm b)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun b => ?_
    change a.restrict (SSet.yonedaEquiv.symm (B.map φ b)) =
      (a.restrict (SSet.yonedaEquiv.symm b)).restrict (SSet.stdSimplex.map φ.unop)
    rw [← map_comp_symm φ b]
    exact a.restrict_comp _ _

/-- The value of the map of an adjoint family at a simplex. -/
theorem toMap_app (a : AdjointFamily X Y B) (d : SimplexCategoryᵒᵖ) (b : B.obj d) :
    a.toMap.app d b = a.restrict (SSet.yonedaEquiv.symm b) := rfl

/-- The map of a restriction is the composite. -/
theorem toMap_restrict (a : AdjointFamily X Y B) (φ : B' ⟶ B) :
    (a.restrict φ).toMap = φ ≫ a.toMap := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_)
  change (a.restrict φ).restrict (SSet.yonedaEquiv.symm b) =
    a.restrict (SSet.yonedaEquiv.symm (φ.app d b))
  rw [← restrict_comp, SSet.yonedaEquiv_symm_comp]

/-- The simplex of an adjoint family over a standard simplex is the family. -/
theorem toMap_app_top (n : SimplexCategory) (a : AdjointFamily X Y (SSet.stdSimplex.obj n)) :
    a.toMap.app (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n)) = a := by
  change a.restrict (SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 n))) = a
  rw [SSet.yonedaEquiv_symm_stdSimplex_id]
  exact a.restrict_id

/-- The mate of a family that is a restriction is the restricted mate. -/
theorem mate_eq_of_restrict {K K' : SSet.{u}} {a : AdjointFamily X Y K}
    {a' : AdjointFamily X Y K'} {φ : K' ⟶ K} (h : a' = a.restrict φ)
    (h' : (Y.carrier ◁ φ) ≫ a.right = a'.right) :
    (arrowsTo.map _ h' ▷ Δ[1]) ≫ a.mate = a'.mate := by
  subst h
  rfl

/-- An adjoint family is determined by its map. -/
theorem toMap_injective : Function.Injective (toMap : AdjointFamily X Y B → _) := by
  intro a b h
  have hr : ∀ d (x : B.obj d),
      a.restrict (SSet.yonedaEquiv.symm x) = b.restrict (SSet.yonedaEquiv.symm x) := fun d x => by
    rw [← toMap_app a d x, ← toMap_app b d x, h]
  have hl : a.left = b.left := family_ext_simplices fun d x =>
    congrArg AdjointFamily.left (hr d x)
  have hg : a.right = b.right := family_ext_simplices fun d x =>
    congrArg AdjointFamily.right (hr d x)
  let j : arrowsTo a.right ⟶ arrowsTo b.right :=
    arrowsTo.map (𝟙 _) ((Category.id_comp _).trans hg.symm)
  have hm : a.mate = (j ▷ Δ[1]) ≫ b.mate := arrowsTo_ext_simplices _ (fun _ _ => rfl) fun d x => by
    have hab := mate_congr (hr d x) (𝟙 _)
      (arrowsTo.map (𝟙 _) (show (𝟙 _) ≫ (b.restrict (SSet.yonedaEquiv.symm x)).right =
        (a.restrict (SSet.yonedaEquiv.symm x)).right by rw [Category.id_comp, hr d x]))
      (by rw [arrowsTo.map_base, Category.comp_id, Category.id_comp])
      (by
        refine Eq.symm ?_
        exact (congrArg arrowsTo.homotopy (Category.id_comp _)).symm.trans
          (arrowsTo.homotopy_comp_map _ _ (𝟙 _)))
    rw [id_whiskerRight, Category.id_comp] at hab
    refine hab.trans ?_
    refine (comp_whiskerRight_assoc _ _ Δ[1] b.mate).symm.trans (Eq.trans ?_
      (comp_whiskerRight_assoc _ _ Δ[1] b.mate))
    refine congrArg (fun q => (q ▷ Δ[1]) ≫ b.mate) ?_
    have e1 : (𝟙 _ ≫ (Y.carrier ◁ SSet.yonedaEquiv.symm x)) ≫ b.right =
        (Y.carrier ◁ SSet.yonedaEquiv.symm x) ≫ a.right := by rw [Category.id_comp, hg]
    have e2 : ((Y.carrier ◁ SSet.yonedaEquiv.symm x) ≫ 𝟙 _) ≫ b.right =
        (Y.carrier ◁ SSet.yonedaEquiv.symm x) ≫ a.right := by rw [Category.comp_id, hg]
    refine (arrowsTo.map_comp_map _ _ _ _ e1).trans (Eq.trans ?_
      (arrowsTo.map_comp_map _ _ _ _ e2).symm)
    congr 1
  refine ext' hl hg fun A s t hb hh => ?_
  rw [hm, ← comp_whiskerRight_assoc]
  refine congrArg (fun q => (q ▷ Δ[1]) ≫ b.mate) (arrowsTo.hom_ext ?_ ?_)
  · exact (comp_map_base s _ _).trans ((Category.comp_id _).trans hb)
  · exact (arrowsTo.homotopy_comp_map _ _ s).trans hh

/-- Every map to the simplicial set of adjoint pairs is the map of an adjoint family. -/
theorem exists_toMap_eq (θ : B ⟶ adjointSpace X Y) : ∃ a : AdjointFamily X Y B, a.toMap = θ := by
  let S : ∀ d, B.obj d → AdjointFamily X Y (SSet.stdSimplex.obj d.unop) := fun d b => θ.app d b
  have hS : ∀ ⦃d d'⦄ (φ : d ⟶ d') b,
      S d' (B.map φ b) = (S d b).restrict (SSet.stdSimplex.map φ.unop) := fun d d' φ b =>
    NatTrans.naturality_apply θ φ b
  obtain ⟨L, hL⟩ := exists_family_of_simplices (fun d b => (S d b).left)
    fun d d' φ b => congrArg AdjointFamily.left (hS φ b)
  obtain ⟨R, hR⟩ := exists_family_of_simplices (fun d b => (S d b).right)
    fun d d' φ b => congrArg AdjointFamily.right (hS φ b)
  obtain ⟨ψ, hψ⟩ := exists_mate_of_simplices (fun d b => (S d b).right) hR
    (fun d b => (S d b).mate) fun d d' φ b h => mate_eq_of_restrict (hS φ b) h
  refine ⟨{ left := L, right := R, mate := ψ, left_invertible := ?_, left_cocontinuous := ?_,
            right_invertible := ?_, right_isRightMap := ?_, isMate := ?_ }, ?_⟩
  · intro c e
    have h := (S (op ⦋1⦌) e).left_invertible c (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rw [← hL] at h
    exact (congrArg (fun y => L.app _ (X.carrier.map _ c, y)) (app_top (op ⦋1⦌) e)) ▸ h
  · intro k
    have h := (S (op ⦋0⦌) k).left_cocontinuous (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rw [← hL, memberAt_restrict, app_top] at h
    exact h
  · intro c e
    have h := (S (op ⦋1⦌) e).right_invertible c (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rw [← hR] at h
    exact (congrArg (fun y => R.app _ (Y.carrier.map _ c, y)) (app_top (op ⦋1⦌) e)) ▸ h
  · intro k
    have h := (S (op ⦋0⦌) k).right_isRightMap (SSet.stdSimplex.objEquiv.symm (𝟙 _))
    rw [← hR, memberAt_restrict, app_top] at h
    exact h
  · refine isMate_of_simplices fun d b => ?_
    have hm := (S d b).isMate
    rw [hL d b]
    have e : ∀ (G₀ : Y.carrier ⊗ SSet.stdSimplex.obj d.unop ⟶ X.carrier)
        (h₀ : (Y.carrier ◁ SSet.yonedaEquiv.symm b) ≫ R = G₀)
        (m₀ : arrowsTo G₀ ⊗ Δ[1] ⟶ Y.carrier),
        (arrowsTo.map _ h₀ ▷ Δ[1]) ≫ ψ = m₀ → IsMate (S d b).left G₀ m₀ →
          IsMate (S d b).left ((Y.carrier ◁ SSet.yonedaEquiv.symm b) ≫ R)
            (restrictMate ψ (SSet.yonedaEquiv.symm b)) := by
      intro G₀ h₀ m₀ hm₀ hM
      subst h₀ hm₀
      exact hM
    exact e _ (hR d b) _ (hψ d b) hm
  · refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun b => ?_)
    rw [toMap_app]
    refine ext' (hL d b) (hR d b) fun A s t hb hh => ?_
    refine Eq.trans ?_ (congrArg ((t ▷ Δ[1]) ≫ ·) (hψ d b))
    refine (comp_whiskerRight_assoc s _ Δ[1] ψ).symm.trans (Eq.trans ?_
      (comp_whiskerRight_assoc t _ Δ[1] ψ))
    refine congrArg (fun q => (q ▷ Δ[1]) ≫ ψ) (arrowsTo.hom_ext ?_ ?_)
    · exact (comp_map_base s _ _).trans ((congrArg (· ≫ _) hb).trans (comp_map_base t _ _).symm)
    · exact (arrowsTo.homotopy_comp_map _ _ s).trans
        (hh.trans (arrowsTo.homotopy_comp_map _ _ t).symm)

end AdjointFamily

end InfinityCat
