import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.SubcomplexGlue

/-!
# The slice of a quasicategory under a diagram is a quasicategory

An inner horn in `C^{p/}` is a cylinder on the horn with its two ends; the apex extends as `C`
is a quasicategory, and then the cylinder does, because the product of an inner anodyne
inclusion with `∂Δ[1] ⊆ Δ[1]` is inner anodyne.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- The slice of a quasicategory under a diagram is a quasicategory. -/
instance altSlice.quasicategory {K C : SSet.{u}} [Quasicategory C] (p : K ⟶ C) :
    Quasicategory (altSlice p) where
  hornFilling' n i σ h0 hn := by
    obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
    obtain ⟨w, hw⟩ := Quasicategory.hornFilling h0 hn v
    let S : (K ⊗ Δ[n + 2]).Subcomplex := (⊥ : K.Subcomplex).unionProd Λ[n + 2, i]
    have hS : ∀ d (q : (K ⊗ Δ[n + 2]).obj d), q ∈ S.obj d → q.2 ∈ (Λ[n + 2, i]).obj d :=
      fun d q hq ↦ ((Subcomplex.mem_unionProd_iff _ _ q).1 hq).resolve_right fun h ↦ h.elim
    let e : (S : SSet.{u}) ⟶ K ⊗ (Λ[n + 2, i] : SSet.{u}) :=
      CartesianMonoidalCategory.lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
        rintro d _ ⟨q, rfl⟩
        exact hS d _ q.2))
    obtain ⟨f, hf₀, hf₁, hfG⟩ := exists_glueEnds S ((e ▷ Δ[1]) ≫ G) (fst _ _ ≫ p) (snd _ _ ≫ w)
      (by rw [ι₀_comp_assoc, hG₀]; rfl) (by rw [ι₁_comp_assoc, hG₁, hw]; rfl)
    obtain ⟨F, hF⟩ := exists_inner_extension (innerAnodyneExtensions_unionProd_ι' S
      (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) (innerAnodyneExtensions_unionProd_ι _ _
        (innerAnodyneExtensions.horn_ι h0 hn))) f
    have hF' : ∀ d q (hq : q ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d),
        F.app d q = f.app d ⟨q, hq⟩ := fun d q hq ↦ congrArg (fun φ ↦ φ.app d ⟨q, hq⟩) hF
    have hends : ∀ (d : SimplexCategoryᵒᵖ) (q : (K ⊗ Δ[n + 2]).obj d) (j : Fin 2),
        (q, endSimplex d j) ∈ (S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex)).obj d :=
      fun d q j ↦ (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
    refine ⟨altSlice.lift F w ?_ ?_, ?_⟩
    · ext d q
      exact (hF' d _ (hends d q 0)).trans (hf₀ d _ rfl)
    · ext d q
      exact (hF' d _ (hends d q 1)).trans (hf₁ d _ rfl)
    · rw [altSlice.comp_lift]
      congr 1
      ext d ⟨⟨k, z⟩, c⟩
      have hk : (k, z.1) ∈ S.obj d := (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl z.2)
      exact ((hF' d ((k, z.1), c) ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hk))).trans
        (hfG d _ hk)).symm

end InfinityCat
