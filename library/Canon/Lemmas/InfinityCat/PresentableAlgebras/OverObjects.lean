import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.InfinityCat.CommaFinal

/-!
# The objects over a fixed object form a quasicategory

For a map `F : C ⟶ D` of quasicategories and an object `d` of `D` an inner horn in `F / d` is an
inner horn in `C` with a cylinder in `D` ending at `d`; both extend.

## Main results

* `InfinityCat.quasicategory_overObjects`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The objects of a quasicategory over an object of another form a quasicategory. -/
theorem quasicategory_overObjects {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    (F : C ⟶ D) (d : D _⦋0⦌) : Quasicategory (overObjects F d) where
  hornFilling' n i σ h0 hn := by
    let S : (Δ[n + 2] : SSet.{u}).Subcomplex := Λ[n + 2, i]
    obtain ⟨w, hw⟩ := Quasicategory.hornFilling h0 hn (σ ≫ overObjects.base F d)
    obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S (overObjects.homotopy σ) (w ≫ F)
      (SSet.const d) (by rw [overObjects.ι₀_homotopy, hw, Category.assoc])
      (by rw [overObjects.ι₁_homotopy, comp_const])
    obtain ⟨R, hR⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι' S
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (innerAnodyneExtensions.horn_ι h0 hn)) f
    have hR' : ∀ e q (hq : q ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj e),
        R.app e q = f.app e ⟨q, hq⟩ := fun e q hq => congrArg (fun φ => φ.app e ⟨q, hq⟩) hR
    have hends : ∀ (e : SimplexCategoryᵒᵖ) (q : (Δ[n + 2] : SSet.{u}).obj e) (j : Fin 2),
        (q, endSimplex e j) ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj e :=
      fun e q j => (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    refine ⟨overObjects.mk w R ?_ ?_, overObjects.hom_ext ?_ ?_⟩
    · ext e q
      exact (hR' e _ (hends e q 0)).trans (hf₀ e _ rfl)
    · ext e q
      exact (hR' e _ (hends e q 1)).trans (hf₁ e _ rfl)
    · rw [hw, Category.assoc, overObjects.mk_base]
    · rw [overObjects.homotopy_comp, overObjects.homotopy_mk]
      ext e ⟨q, t⟩
      have hq := (Subcomplex.mem_unionProd_iff S (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)
        ((q.1, t) : (Δ[n + 2] ⊗ Δ[1] : SSet.{u}).obj e)).2 (Or.inr q.2)
      exact ((hR' e _ hq).trans (hfG e ⟨_, hq⟩ q.2)).symm

end InfinityCat
