/-
The function whose zeros are the poles of the strips in a fibre.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.AmbientVectors
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Target

/-!
# The coordinate at the poles

In the target of the strips with poles the inverse of the leading coefficient of the lower left
entry is a holomorphic function near the new points, with onto derivative.  Its zeros are the new
points.  On products of the target with other manifolds it is such a function for every structure
that covers multiplication by `i` near the new points.

## Main results

* `SymplecticKhovanov.IsPoleTarget.isPoleFunction`: the function of the target.
* `SeidelSmith.IsPoleFunction.comp_fst`: the function on a product.
-/

open Set Function HeegaardFloer EmbeddedKahler SeidelSmith FurtherProofs.SeidelSmith
open scoped Manifold ContDiff

noncomputable section

namespace SymplecticKhovanov

variable {n : ℕ}

/-- In one direction only the function `f` changes. -/
theorem exists_poleTail_eq_zero (hn : n ≠ 0) :
    ∃ v : Slice n, poleFunction n v = 1 ∧ poleTail n v = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨v, h1, -, -, h2⟩ := exists_poleTail_eq (m := m) 1 0 (zero_mem _) (zero_mem _) (zero_mem _)
    (zero_mem _)
  refine ⟨v, h1, h2.trans ?_⟩
  ext1 a b
  fin_cases a <;> fin_cases b <;> simp

/-- The set of the coordinates with a given determinant is a union of lines along which only the
function `f` changes. -/
theorem add_smul_mem_poleSet {p : Polynomial ℂ} {z v : Slice n} (hz : z ∈ poleSet n p)
    (hv : poleTail n v = 0) (t : ℝ) : z + t • v ∈ poleSet n p := by
  have h : poleMatrix (z + t • v) = poleMatrix z := by
    rw [poleMatrix, map_add, ← Complex.coe_smul, map_smul, hv, smul_zero, add_zero, poleMatrix]
  rwa [poleSet, mem_ofPred_eq, h]

namespace IsPoleTarget

variable {M N X : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace N] [ChartedSpace (Fin (2 * n) → ℂ) N] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : N → Slice n} {j : M → X} {i : N → X}

/-- The new points are the zeros of the function. -/
theorem poleFunction_eq_zero_iff (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ}
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) (z : N) :
    poleFunction n (κ z) = 0 ↔ i z ∉ range j := by
  refine ⟨?_, fun hz => by_contra fun hz' => ?_⟩
  · rintro hz ⟨x, hx⟩
    exact ((h.apply_eq_iff x z).1 hx).1 hz
  · obtain ⟨x, hx⟩ : poleMap (κ z) ∈ range ι := by
      rw [hY, poleMap_mem_fibre_iff hn hz', ← hZ]
      exact mem_range_self z
    exact hz ⟨x, (h.apply_eq_iff x z).2 ⟨hz', hx⟩⟩

/-- The new points are the zeros of the function of the target. -/
theorem mem_and_eq_zero_iff (h : IsPoleTarget ι κ j i) (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ}
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ)) {O : Set X}
    (hOi : O ⊆ range i) (hOj : (range j)ᶜ ⊆ O) (x : X) :
    x ∈ O ∧ extend i (fun z => poleFunction n (κ z)) 0 x = 0 ↔ x ∉ range j := by
  refine ⟨fun ⟨hx, hx'⟩ => ?_, fun hx => ⟨hOj hx, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hOi hx
    rw [h.injective.extend_apply] at hx'
    exact (h.poleFunction_eq_zero_iff hn hY hZ z).1 hx'
  · obtain ⟨z, rfl⟩ := hOi (hOj hx)
    rw [h.injective.extend_apply]
    exact (h.poleFunction_eq_zero_iff hn hY hZ z).2 hx

/-- **The function of the target** whose zeros are the poles. -/
theorem isPoleFunction (h : IsPoleTarget ι κ j i)
    (hn : n ≠ 0) (hκ : IsKahlerEmbedding (d := 2 * n) κ) {μ : Fin (2 * n) → ℂ}
    (hY : range ι = fibre n μ) (hZ : range κ = poleSet n (fibrePolynomial μ))
    {J : EndomorphismPath 𝓘(ℝ, Fin (2 * n) → ℂ) X} {O : Set X} (hO : IsOpen O) (hOi : O ⊆ range i)
    (hOj : (range j)ᶜ ⊆ O)
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ O, J s x = complexStructurePath (d := 2 * n) X s x) :
    IsPoleFunction J O (extend i (fun z => poleFunction n (κ z)) 0) := by
  set F := extend i (fun z => poleFunction n (κ z)) 0 with hF
  have hFi : ∀ z, F (i z) = poleFunction n (κ z) := fun z => h.injective.extend_apply _ _ z
  let ℓ : Slice n →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (poleFunction n)
  have hg : ContMDiff 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℂ) ∞ fun z => poleFunction n (κ z) :=
    (ℓ.restrictScalars ℝ).contDiff.contMDiff.comp hκ.1.contMDiff
  have hFs : ∀ z, ContMDiffAt 𝓘(ℝ, Fin (2 * n) → ℂ) 𝓘(ℝ, ℂ) ∞ F (i z) := fun z =>
    (h.isLocalDiffeomorph z).contMDiffAt_comp_iff.1 (by
      rw [show F ∘ i = _ from funext hFi]
      exact hg z)
  let e : ∀ z, (Fin (2 * n) → ℂ) ≃L[ℝ] (Fin (2 * n) → ℂ) := fun z =>
    (h.isLocalDiffeomorph z).mfderivToContinuousLinearEquiv (by simp)
  have hd : ∀ z v, derivAt F (i z) (e z v) = ℓ (differentialAt (d := 2 * n) κ z v) := fun z v => by
    have h1 := mfderiv_comp z ((hFs z).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph z).mdifferentiableAt (by simp))
    rw [show F ∘ i = ℓ ∘ κ from funext hFi] at h1
    have h2 := ((ℓ.restrictScalars ℝ).hasFDerivAt (x := κ z)).hasMFDerivAt.comp z
      (hκ.1.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (fun L => L v) h1).symm.trans (congrArg (fun L => L v) h2.mfderiv)
  have hI : ∀ z v, e z (Complex.I • v) = Complex.I • e z v := h.intertwinesPaths 0 (by simp)
  refine ⟨⟨hO, fun x hx => ?_, fun s hs x hx v => ?_⟩, ?_, fun x hx c => ?_⟩
  · obtain ⟨z, rfl⟩ := hOi hx
    exact (hFs z).contMDiffWithinAt
  · obtain ⟨z, rfl⟩ := hOi hx
    obtain ⟨v, rfl⟩ := (e z).surjective v
    rw [hJ s hs _ hx, hd]
    refine (congrArg (derivAt F (i z)) (hI z v).symm).trans ((hd z _).trans ?_)
    rw [hκ.2.2, map_smul, smul_eq_mul]
  · have h1 : {x | x ∈ O ∧ F x = 0} = (range j)ᶜ :=
      ext fun x => h.mem_and_eq_zero_iff hn hY hZ hOi hOj x
    rw [h1]
    exact h.isChartExtension.isOpenEmbedding.isOpen_range.isClosed_compl
  · obtain ⟨z, rfl⟩ := hOi hx
    obtain ⟨w, hw, hw'⟩ := exists_poleTail_eq_zero hn
    obtain ⟨v, -, hv⟩ := exists_mem_tangentVectors_of_curve hκ (L := range κ) subset_rfl
      (c := fun t : ℝ => κ z + t • w) (by fun_prop) (fun t => by
        rw [hZ]
        exact add_smul_mem_poleSet (hZ ▸ mem_range_self z) hw' t) (by simp) (x := z)
      (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add _)
    refine ⟨e z (c.re • v + c.im • Complex.I • v), (hd z _).trans ?_⟩
    have hℓ : ℓ w = 1 := hw
    rw [map_add, map_smul, map_smul, hκ.2.2, hv, one_smul, map_add, ← Complex.coe_smul,
      ← Complex.coe_smul, map_smul, map_smul, map_smul, hℓ]
    simp

end IsPoleTarget

end SymplecticKhovanov

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {X B : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (X × B)} {O : Set X} {f : X → ℂ}

/-- **The function on a product**, for structures that are `J` on the first factor. -/
theorem IsPoleFunction.comp_fst (hf : IsPoleFunction J O f)
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : X × B, p.1 ∈ O → ∀ v : Fin (d + n) → ℂ,
      ((joinEquiv d n).symm (A s p v)).1 = J s p.1 ((joinEquiv d n).symm v).1) :
    IsPoleFunction A (Prod.fst ⁻¹' O) (f ∘ Prod.fst) := by
  have hd : ∀ p : X × B, p.1 ∈ O → ∀ v : Fin (d + n) → ℂ,
      derivAt (f ∘ Prod.fst) p v = derivAt f p.1 ((joinEquiv d n).symm v).1 := fun p hp v => by
    obtain ⟨v, rfl⟩ := (joinEquiv d n).surjective v
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact derivAt_comp_fst v.1 v.2 ((hf.contMDiffOn.contMDiffAt
      (hf.isOpen.mem_nhds hp)).mdifferentiableAt (by simp))
  refine ⟨⟨hf.isOpen.preimage continuous_fst, ?_, fun s hs p hp v => ?_⟩,
    hf.isClosed.preimage continuous_fst, fun p hp c => ?_⟩
  · exact (hf.contMDiffOn.comp contMDiff_fst.contMDiffOn fun p hp => hp).comp
      contMDiff_ofJoined.contMDiffOn fun p hp => hp
  · refine (hd p hp _).trans ((congrArg (derivAt f p.1) (hA s hs p hp v)).trans ?_)
    exact (hf.holomorphic s hs p.1 hp _).trans (congrArg _ (hd p hp v).symm)
  · obtain ⟨v, hv⟩ := hf.surjective p.1 hp c
    refine ⟨joinEquiv d n (v, 0), (hd p hp _).trans ?_⟩
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hv

end SeidelSmith
