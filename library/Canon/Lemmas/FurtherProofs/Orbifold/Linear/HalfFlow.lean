/-
Spectral flows on a double cover.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceFlow

/-!
# Spectral flows on a double cover

The sections over a double cover are sums of an even and an odd one.  If an isometry carries even
sections to odd ones and commutes with two operators up to bounded terms, then the flow between
these operators is twice the flow between their restrictions to even sections.

## Main results

* `FurtherProofs.Orbifold.exists_perturbed`: operators which differ by a bounded map on a core.
* `FurtherProofs.Orbifold.boundedFlow_eq_two_mul`: the flow above is twice the flow below.
-/

open scoped RealInnerProductSpace
open FarTopology.InstantonClosed Module FurtherProofs.InstantonKnot
open SpectralFlow (CompactResolvent)
open SpectralFlow.CompactResolvent

noncomputable section

namespace FurtherProofs.Orbifold

variable {X X' 𝓗 𝓗' S S' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup 𝓗]
  [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗] [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗']
  [CompleteSpace 𝓗'] [NormedAddCommGroup S] [InnerProductSpace ℝ S] [NormedAddCommGroup S']
  [InnerProductSpace ℝ S'] {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {c : S → X} {c' : S' → X'}
  {t : S →ₗᵢ[ℝ] 𝓗} {t' : S' →ₗᵢ[ℝ] 𝓗'} {K L : 𝓗 →L[ℝ] 𝓗} {K' L' : 𝓗' →L[ℝ] 𝓗'}
  {A B : End ℝ S} {A' B' : End ℝ S'}

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- An operator with a symmetric bounded part is symmetric on a core. -/
theorem isSymmetric_of_perturbed (hT : CompactResolvent j T) (ht : ∀ s, j (c s) = t s)
    (hK : K ∈ symmOps 𝓗) (hA : ∀ s, perturbed j T K (c s) = t (A s)) : A.IsSymmetric :=
  fun a b ↦ by
    rw [← t.inner_map_map, ← t.inner_map_map, ← hA, ← hA, perturbed_apply, perturbed_apply,
      inner_add_left, inner_add_right, ← ht, ← ht, hT.symm, hK]

omit [CompleteSpace X] in
/-- An operator that differs from another one on a core by a bounded map has a bounded part. -/
theorem exists_perturbed (hT : CompactResolvent j T) (hc : HasCore j T c)
    (ht : ∀ s, j (c s) = t s) (hK : K ∈ symmOps 𝓗) (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hB : B.IsSymmetric) {C : ℝ} (hAB : ∀ s, ‖B s - A s‖ ≤ C * ‖s‖) :
    ∃ L ∈ symmOps 𝓗, ∀ s, perturbed j T L (c s) = t (B s) := by
  have hd := denseRange_of_hasCore hT hc ht
  have hZ := LinearMap.extendOfNorm_eq (f := t.toLinearMap ∘ₗ (B - A)) (e := t.toLinearMap) hd
    ⟨C, fun s ↦ ((t.norm_map _).trans_le (hAB s)).trans_eq (by simp)⟩
  set Z := (t.toLinearMap ∘ₗ (B - A)).extendOfNorm t.toLinearMap
  have hZ' (s : S) : Z (t s) = t (B s) - t (A s) := (hZ s).trans (map_sub t _ _)
  have hs := isSymmetric_of_perturbed hT ht hK hA
  refine ⟨K + Z, add_mem_symmOps hK fun v w ↦ ?_, fun s ↦ ?_⟩
  · refine hd.induction_on₂ (p := fun v w ↦ ⟪Z v, w⟫ = ⟪v, Z w⟫)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun a b ↦ ?_) v w
    rw [hZ', hZ', inner_sub_left, inner_sub_right, t.inner_map_map, t.inner_map_map,
      t.inner_map_map, t.inner_map_map, hs, hB]
  · have h := hA s
    rw [perturbed_apply] at h ⊢
    rw [add_apply, ← add_assoc, h, ht, hZ', add_sub_cancel]

/-- A map that doubles the squares of the norms is injective. -/
private theorem injective_of_norm_sq {p : S →ₗ[ℝ] S'} (hp : ∀ s, ‖p s‖ ^ 2 = 2 * ‖s‖ ^ 2) :
    Function.Injective p :=
  (injective_iff_map_eq_zero p).2 fun s hs ↦ by simpa [hs] using hp s

/-- An operator on the cover maps odd sections to odd ones. -/
private theorem exists_odd (hA' : A'.IsSymmetric) {p : S →ₗ[ℝ] S'}
    (hp : ∀ s, ‖p s‖ ^ 2 = 2 * ‖s‖ ^ 2) (hpA : ∀ s, A' (p s) = p (A s)) {V : S' ≃ₗᵢ[ℝ] S'}
    (hpV : ∀ a b, ⟪p a, V (p b)⟫ = 0) (hV : ∀ s, ∃ a b, s = p a + V (p b)) {C : ℝ}
    (hVA : ∀ s, ‖A' (V s) - V (A' s)‖ ≤ C * ‖s‖) :
    ∃ D : End ℝ S, D.IsSymmetric ∧ (∀ s, A' (V (p s)) = V (p (D s))) ∧
      ∀ s, ‖D s - A s‖ ≤ C * ‖s‖ := by
  have hi (a b : S) : ⟪p a, p b⟫ = 2 * ⟪a, b⟫ := by
    have h := hp (a + b)
    rw [map_add, norm_add_sq_real, norm_add_sq_real, hp, hp] at h
    linarith
  have hn (s : S) : ‖p s‖ = √2 * ‖s‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hp, mul_pow, Real.sq_sqrt zero_le_two]
  have hpi := injective_of_norm_sq hp
  have h (b : S) : ∃ d, A' (V (p b)) = V (p d) := by
    obtain ⟨x, d, h⟩ := hV (A' (V (p b)))
    have h₁ : ⟪A' (V (p b)), p x⟫ = 0 := by rw [hA', hpA, real_inner_comm, hpV]
    rw [h, inner_add_left, real_inner_comm (p x) (V (p d)), hpV, add_zero, inner_self_eq_zero] at h₁
    exact ⟨d, by rw [h, h₁, zero_add]⟩
  choose d hd using h
  refine ⟨⟨⟨d, fun a b ↦ hpi (V.injective ?_)⟩, fun r a ↦ hpi (V.injective ?_)⟩, fun a b ↦ ?_, hd,
    fun s ↦ ?_⟩
  · simp only [map_add, ← hd]
  · simp only [map_smul, ← hd, RingHom.id_apply]
  · have h := hA' (V (p a)) (V (p b))
    rw [hd, hd, V.inner_map_map, V.inner_map_map, hi, hi] at h
    simpa using h
  · have h := hVA (p s)
    rw [hd, hpA, ← map_sub, V.norm_map, ← map_sub, hn, hn, mul_left_comm] at h
    exact le_of_mul_le_mul_left h (by positivity)

/-- **The spectral flow on a double cover is twice that below.**  The sections below are the even
sections `p s` of the cover, the isometry `V` carries even sections to odd ones and commutes with
the operators up to bounded terms, and the isometry `J` carries the first operator to the second. -/
theorem boundedFlow_eq_two_mul (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (ht : ∀ s, j (c s) = t s)
    (ht' : ∀ s, j' (c' s) = t' s) (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗')
    (hL' : L' ∈ symmOps 𝓗') (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hB : ∀ s, perturbed j T L (c s) = t (B s)) (hA' : ∀ s, perturbed j' T' K' (c' s) = t' (A' s))
    (hB' : ∀ s, perturbed j' T' L' (c' s) = t' (B' s)) {p : S →ₗ[ℝ] S'}
    (hp : ∀ s, ‖p s‖ ^ 2 = 2 * ‖s‖ ^ 2) (hpA : ∀ s, A' (p s) = p (A s))
    (hpB : ∀ s, B' (p s) = p (B s)) {V : S' ≃ₗᵢ[ℝ] S'} (hpV : ∀ a b, ⟪p a, V (p b)⟫ = 0)
    (hV : ∀ s, ∃ a b, s = p a + V (p b)) (hVA : ∃ C : ℝ, ∀ s, ‖A' (V s) - V (A' s)‖ ≤ C * ‖s‖)
    (hVB : ∃ C : ℝ, ∀ s, ‖B' (V s) - V (B' s)‖ ≤ C * ‖s‖) {J : S ≃ₗᵢ[ℝ] S} {J' : S' → S'}
    (hJp : ∀ s, J' (p s) = p (J s)) (hJV : ∀ s, J' (V s) = V (J' s))
    (hJA : ∀ s, B (J s) = J (A s)) (hJA' : ∀ s, B' (J' s) = J' (A' s)) :
    boundedFlow j' T' K' L' = 2 * boundedFlow j T K L := by
  have hpi := injective_of_norm_sq hp
  obtain ⟨C, hC⟩ := hVA
  obtain ⟨C', hC'⟩ := hVB
  obtain ⟨D, hD, hDA, hDn⟩ :=
    exists_odd (isSymmetric_of_perturbed hT' ht' hK' hA') hp hpA hpV hV hC
  obtain ⟨E, hE, hEB, hEn⟩ :=
    exists_odd (isSymmetric_of_perturbed hT' ht' hL' hB') hp hpB hpV hV hC'
  obtain ⟨M, hM, hMD⟩ := exists_perturbed hT hc ht hK hA hD hDn
  obtain ⟨N, hN, hNE⟩ := exists_perturbed hT hc ht hL hB hE hEn
  have hd := denseRange_of_hasCore hT hc ht
  have hd' := denseRange_of_hasCore hT' hc' ht'
  -- the isometry `J` carries the flow from `A` to `D` to that from `B` to `E`
  have hJ : boundedFlow j T K M = boundedFlow j T L N := by
    have hn (s : S) : ‖t (J s)‖ = ‖t s‖ := by rw [t.norm_map, t.norm_map, J.norm_map]
    obtain ⟨U, hU⟩ : ∃ U : 𝓗 ≃ₗᵢ[ℝ] 𝓗, ∀ s, U (t s) = t (J s) :=
      ⟨_, J.toLinearEquiv.extendOfIsometry_eq t.toLinearMap t.toLinearMap hd hd hn⟩
    have hJD (s : S) : J (D s) = E (J s) := hpi (V.injective (by
      rw [← hEB, ← hJp, ← hJp, ← hJV, ← hJV, ← hDA, hJA']))
    refine boundedFlow_eq_of_hasCore hT hT hc (hasCore_comp hc J.surjective) U (fun s ↦ ?_) hM hL hN
      (fun s ↦ ?_) fun s ↦ ?_
    · rw [ht, ht, hU]
    · rw [hA, hB, hJA, hU]
    · rw [hMD, hNE, ← hJD, hU]
  -- the cover is the pair of its even and odd parts
  have hU : boundedFlow (pairOp j j) (pairOp T T) (pairBounded K M) (pairBounded L N) =
      boundedFlow j' T' K' L' := by
    let f : S × S →ₗ[ℝ] S' := (√2)⁻¹ • p.coprod (V.toLinearEquiv.toLinearMap ∘ₗ p)
    let e : S × S →ₗ[ℝ] WithLp 2 (𝓗 × 𝓗) :=
      (WithLp.linearEquiv 2 ℝ (𝓗 × 𝓗)).symm.toLinearMap ∘ₗ t.toLinearMap.prodMap t.toLinearMap
    have hf (z : S × S) : f z = (√2)⁻¹ • (p z.1 + V (p z.2)) := rfl
    have hn (z : S × S) : ‖t' (f z)‖ = ‖e z‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), t'.norm_map, hf, norm_smul, mul_pow,
        norm_add_sq_real, hpV, V.norm_map, hp, hp, WithLp.prod_norm_sq_eq_of_L2]
      have h₁ : ‖(√2)⁻¹‖ ^ 2 = 2⁻¹ := by
        rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt zero_le_two]
      have h₂ : (e z).fst = t z.1 := rfl
      have h₃ : (e z).snd = t z.2 := rfl
      rw [h₁, h₂, h₃, t.norm_map, t.norm_map]
      ring
    have he : DenseRange e :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗 𝓗).symm.surjective.denseRange.comp (hd.prodMap hd)
        (WithLp.prodContinuousLinearEquiv 2 ℝ 𝓗 𝓗).symm.continuous
    have hfi : Function.Bijective f := by
      refine ⟨(injective_iff_map_eq_zero f).2 fun z hz ↦ ?_, fun s ↦ ?_⟩
      · have h := hn z
        rw [hz, map_zero, norm_zero, eq_comm, norm_eq_zero] at h
        exact Prod.ext (t.injective ((congrArg WithLp.fst h).trans t.map_zero.symm))
          (t.injective ((congrArg WithLp.snd h).trans t.map_zero.symm))
      · obtain ⟨a, b, h⟩ := hV (√2 • s)
        exact ⟨(a, b), by rw [hf, ← h, inv_smul_smul₀ (by positivity)]⟩
    obtain ⟨U, hU⟩ : ∃ U : WithLp 2 (𝓗 × 𝓗) ≃ₗᵢ[ℝ] 𝓗', ∀ z, U (e z) = t' (f z) :=
      ⟨_, (LinearEquiv.ofBijective f hfi).extendOfIsometry_eq e t'.toLinearMap he hd' hn⟩
    have h0 : c 0 = 0 := hT.injective (by rw [ht, map_zero, map_zero])
    refine boundedFlow_eq_of_hasCore (c := fun z : S × S ↦ (c z.1, c z.2))
      (compactResolvent_pairOp hT hT) hT' (fun h k hw ↦ hasCore_pairOp hc hc h k fun i ↦ ?_)
      (hasCore_comp hc' hfi.2) U (fun z ↦ ?_) (pairBounded_mem_symmOps hL hN) hK' hL' (fun z ↦ ?_)
      fun z ↦ ?_
    · rcases i with s | s
      · simpa [h0] using hw (s, 0)
      · simpa [h0] using hw (0, s)
    · rw [ht', ← hU, pairOp_apply, ht, ht]
      rfl
    · rw [hA', hf, map_smul, map_add, hpA, hDA, ← hf (A z.1, D z.2), ← hU]
      exact congrArg₂ (fun a b ↦ U (WithLp.toLp 2 (a, b))) (hA z.1) (hMD z.2)
    · rw [hB', hf, map_smul, map_add, hpB, hEB, ← hf (B z.1, E z.2), ← hU]
      exact congrArg₂ (fun a b ↦ U (WithLp.toLp 2 (a, b))) (hB z.1) (hNE z.2)
  have h₁ := boundedFlow_add hT hK hM hN
  have h₂ := boundedFlow_add hT hK hL hN
  rw [← hU, boundedFlow_pair hT hT hK hL hM hN]
  linarith

end FurtherProofs.Orbifold
