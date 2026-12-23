/-
Combinations of the maps of a neck which take a cycle to a basis of the homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.SkeinTriangle.CommonCoefficients

/-!
# Bases of the homology from the maps of a neck

Two combinations of the maps which count solutions outside a neck take one class to a basis of the
homology.  Then the endomorphisms of the chains take a cycle to a basis, up to boundaries.

## Main result

* `FurtherProofs.SkeinTriangle.exists_cycle`
-/

open GaugeAnalysis.CubePages SingularInstanton

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold SingularCube
open FloerSlice (homologyMap isChainHom_ofMatrix)

/-- **Two maps take one class to a basis of the homology.**  Then they take a cycle to a basis, up
to boundaries. -/
theorem exists_cycle {N J : FloerSlice}
    {b : Entries (Sum.elim (fun _ : Unit => N) fun _ : Unit => J)
      (Sum.elim (fun _ : Unit => N) noSlice)} {x : Bool → J.Generator → ℤ}
    (hb : ∀ θ, N.differential * outsideMatrix b θ = outsideMatrix b θ * N.differential)
    {θ : Bool → N.homology →+ N.homology}
    (hθ : ∀ i, θ i = homologyMap (∑ η, x i η • outsideMatrix b η)) {y : N.homology}
    (h1 : ∀ z, ∃ s₀ s₁ s₂ s₃ : ℤ, z = s₀ • y + s₁ • θ false y + s₂ • θ true y +
      s₃ • θ false (θ true y))
    (h2 : ∀ s₀ s₁ s₂ s₃ : ℤ, s₀ • y + s₁ • θ false y + s₂ • θ true y + s₃ • θ false (θ true y) = 0 →
      s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0)
    (h3 : ∀ i, θ i (θ i y) = 0) (h4 : ∃ s : ℤˣ, θ true (θ false y) = s • θ false (θ true y)) :
    ∃ a : N.Chain, N.boundary a = 0 ∧
      let T (i : Bool) : AddMonoid.End N.Chain := ∑ θ, x i θ • neckMap b θ
      (∀ y, N.boundary y = 0 → ∃ (s₀ s₁ s₂ s₃ : ℤ) (z : N.Chain), y =
        s₀ • a + s₁ • T false a + s₂ • T true a + s₃ • T false (T true a) + N.boundary z) ∧
      (∀ (s₀ s₁ s₂ s₃ : ℤ) (z : N.Chain), s₀ • a + s₁ • T false a + s₂ • T true a +
        s₃ • T false (T true a) = N.boundary z → s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0) ∧
      (∀ i, ∃ z, T i (T i a) = N.boundary z) ∧
      ∃ (s : ℤˣ) (z : N.Chain), T true (T false a) = s • T false (T true a) + N.boundary z := by
  have hA (i : Bool) : N.differential * ∑ η, x i η • outsideMatrix b η =
      (∑ η, x i η • outsideMatrix b η) * N.differential := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun η _ => by rw [mul_smul_comm, smul_mul_assoc, hb]
  obtain ⟨a, rfl⟩ := classOf_surjective _ y
  let T (i : Bool) : AddMonoid.End N.Chain := ∑ η, x i η • neckMap b η
  have hT (i : Bool) : T i = ofMatrix (∑ η, x i η • outsideMatrix b η) := sum_smul_neckMap b (x i)
  have hTc (i : Bool) : IsChainHom N.boundary N.boundary (T i) := hT i ▸ isChainHom_ofMatrix (hA i)
  let S (i : Bool) : N.boundary.ker →+ N.boundary.ker :=
    ((T i : N.Chain →+ N.Chain).comp N.boundary.ker.subtype).codRestrict _ (hTc i).map_cycle_mem
  have hS (i z) : θ i (classOf N.boundary z) = classOf N.boundary (S i z) :=
    (DFunLike.congr_fun (hθ i) _).trans ((congrArg (fun f => inducedHom N.boundary N.boundary f
      (classOf _ z)) (hT i).symm).trans (inducedHom_classOf (hTc i) z))
  have h5 (s₀ s₁ s₂ s₃ : ℤ) : s₀ • classOf N.boundary a + s₁ • classOf N.boundary (S false a) +
      s₂ • classOf N.boundary (S true a) + s₃ • classOf N.boundary (S false (S true a)) =
        classOf N.boundary (s₀ • a + s₁ • S false a + s₂ • S true a + s₃ • S false (S true a)) := by
    simp only [map_add, map_zsmul]
  have h6 {z z' : N.boundary.ker} : classOf N.boundary z = classOf N.boundary z' ↔
      ∃ w, (z : N.Chain) = z' + N.boundary w := by
    rw [← sub_eq_zero, ← map_sub, classOf_eq_zero_iff]
    exact exists_congr fun w => eq_comm.trans sub_eq_iff_eq_add'
  simp only [hS] at h1 h2 h3 h4
  refine ⟨a, a.2, fun z hz => ?_, fun s₀ s₁ s₂ s₃ z hz => h2 s₀ s₁ s₂ s₃ ?_, fun i => ?_, ?_⟩
  · obtain ⟨s₀, s₁, s₂, s₃, h⟩ := h1 (classOf N.boundary ⟨z, hz⟩)
    obtain ⟨w, hw⟩ := h6.1 (h.trans (h5 s₀ s₁ s₂ s₃))
    exact ⟨s₀, s₁, s₂, s₃, w, hw⟩
  · exact (h5 s₀ s₁ s₂ s₃).trans (classOf_eq_zero_iff.2 ⟨z, hz.symm⟩)
  · obtain ⟨w, hw⟩ := classOf_eq_zero_iff.1 (h3 i)
    exact ⟨w, hw.symm⟩
  · obtain ⟨s, h⟩ := h4
    obtain ⟨w, hw⟩ := h6.1 (h.trans (map_zsmul (classOf N.boundary) (s : ℤ) _).symm)
    exact ⟨s, w, hw⟩

end FurtherProofs.SkeinTriangle
