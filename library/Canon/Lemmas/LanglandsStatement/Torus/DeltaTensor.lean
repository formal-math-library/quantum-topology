import Canon.Lemmas.LanglandsStatement.Torus.Stalks

/-!
# The tensor product of two delta modules

The stalk of the delta module at `a` there is a line, so the tensor product of the stalks of the
delta modules at `a` and `b` is not zero.

## Main results

* `LanglandsStatement.TorusSatakeCat.exists_tensor_delta_ne_zero`: a vector that is not zero.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory

namespace LanglandsStatement.TorusSatakeCat

open scoped Classical

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M]

/-- The tensor product of the stalks of the delta modules at `a` and `b` is not zero. -/
theorem exists_tensor_delta_ne_zero (a b : TorusGrassmannianPoints k M) :
    ∃ w : ((stalks (k := k) (M := M)).obj (delta a) a ⊗
      (stalks (k := k) (M := M)).obj (delta b) b : ModuleCat.{u} k), w ≠ 0 := by
  let e (a : TorusGrassmannianPoints k M) :
      (stalks (k := k) (M := M)).obj (delta a) a ≅ 𝟙_ (ModuleCat.{u} k) :=
    (GradedObject.eval a).mapIso (stalksDeltaIso a) ≪≫ GradedObject.singleObjApplyIso a _
  let i := (e a ⊗ᵢ e b) ≪≫ λ_ _
  refine ⟨i.inv.hom (1 : k), fun h => one_ne_zero (α := k) ?_⟩
  have h₁ := congrArg i.hom.hom h
  rw [map_zero] at h₁
  exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom i.inv_hom_id) (1 : k)).symm.trans h₁

end LanglandsStatement.TorusSatakeCat

end
