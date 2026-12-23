/-
Spectral flows on a cover with four sheets.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.HalfFlow

/-!
# Spectral flows on a cover with four sheets

An isometry between cores which commutes with two operators up to bounded terms keeps the flow
between them, if each side has a symmetry which carries the first operator to the second.  So on a
cover with four sheets, whose sections split by their signs into four copies of the sections below,
the flow is four times that below.

## Main results

* `FurtherProofs.Orbifold.boundedFlow_eq_of_norm_sub_le`: isometries which commute with two
  operators up to bounded terms.
* `FurtherProofs.Orbifold.boundedFlow_eq_four_mul`: the flow above is four times the flow below.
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

omit [CompleteSpace X] in
/-- An isometry of cores carries flows along. -/
private theorem boundedFlow_eq_of_comm (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (ht : ∀ s, j (c s) = t s)
    (ht' : ∀ s, j' (c' s) = t' s) (hL : L ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗')
    (hL' : L' ∈ symmOps 𝓗') (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hB : ∀ s, perturbed j T L (c s) = t (B s)) (hA' : ∀ s, perturbed j' T' K' (c' s) = t' (A' s))
    (hB' : ∀ s, perturbed j' T' L' (c' s) = t' (B' s)) (f : S ≃ₗᵢ[ℝ] S')
    (hfA : ∀ s, A' (f s) = f (A s)) (hfB : ∀ s, B' (f s) = f (B s)) :
    boundedFlow j T K L = boundedFlow j' T' K' L' := by
  obtain ⟨U, hU⟩ : ∃ U : 𝓗 ≃ₗᵢ[ℝ] 𝓗', ∀ s, U (t s) = t' (f s) :=
    ⟨_, f.toLinearEquiv.extendOfIsometry_eq t.toLinearMap t'.toLinearMap
      (denseRange_of_hasCore hT hc ht) (denseRange_of_hasCore hT' hc' ht')
      fun s ↦ ((t'.norm_map _).trans (f.norm_map s)).trans (t.norm_map s).symm⟩
  refine boundedFlow_eq_of_hasCore hT hT' hc (hasCore_comp hc' f.surjective) U (fun s ↦ ?_) hL hK'
    hL' (fun s ↦ ?_) fun s ↦ ?_
  · rw [ht, ht', hU]
  · rw [hA, hA', hfA, hU]
  · rw [hB, hB', hfB, hU]

omit [CompleteSpace X] in
/-- **An isometry which commutes with two operators up to bounded terms** keeps the flow between
them, if each side has a symmetry which carries the first operator to the second. -/
theorem boundedFlow_eq_of_norm_sub_le (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (ht : ∀ s, j (c s) = t s)
    (ht' : ∀ s, j' (c' s) = t' s) (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗')
    (hL' : L' ∈ symmOps 𝓗') (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hB : ∀ s, perturbed j T L (c s) = t (B s)) (hA' : ∀ s, perturbed j' T' K' (c' s) = t' (A' s))
    (hB' : ∀ s, perturbed j' T' L' (c' s) = t' (B' s)) (f : S ≃ₗᵢ[ℝ] S')
    (hfA : ∃ C : ℝ, ∀ s, ‖A' (f s) - f (A s)‖ ≤ C * ‖s‖)
    (hfB : ∃ C : ℝ, ∀ s, ‖B' (f s) - f (B s)‖ ≤ C * ‖s‖) {J : S ≃ₗᵢ[ℝ] S} {J' : S' ≃ₗᵢ[ℝ] S'}
    (hJf : ∀ s, J' (f s) = f (J s)) (hJA : ∀ s, B (J s) = J (A s))
    (hJA' : ∀ s, B' (J' s) = J' (A' s)) : boundedFlow j' T' K' L' = boundedFlow j T K L := by
  -- the operators below, carried to the other side
  have key {D : End ℝ S} {D' : End ℝ S'} {N : 𝓗 →L[ℝ] 𝓗} {N' : 𝓗' →L[ℝ] 𝓗'} (hN : N ∈ symmOps 𝓗)
      (hN' : N' ∈ symmOps 𝓗') (hD : ∀ s, perturbed j T N (c s) = t (D s))
      (hD' : ∀ s, perturbed j' T' N' (c' s) = t' (D' s))
      (h : ∃ C : ℝ, ∀ s, ‖D' (f s) - f (D s)‖ ≤ C * ‖s‖) : ∃ M ∈ symmOps 𝓗',
        ∀ s, perturbed j' T' M (c' s) = t' (f.toLinearEquiv.conj D s) := by
    obtain ⟨C, h⟩ := h
    refine exists_perturbed hT' hc' ht' hN' hD' (fun a b ↦ ?_) (C := C) fun s ↦ ?_
    · have h1 := isSymmetric_of_perturbed hT ht hN hD (f.symm a) (f.symm b)
      rw [← f.inner_map_map, ← f.inner_map_map, f.apply_symm_apply, f.apply_symm_apply] at h1
      exact h1
    · have h1 := h (f.symm s)
      rw [f.apply_symm_apply, f.symm.norm_map, norm_sub_rev] at h1
      exact h1
  obtain ⟨M, hM, hMA⟩ := key hK hK' hA hA' hfA
  obtain ⟨N, hN, hNB⟩ := key hL hL' hB hB' hfB
  have h₁ : boundedFlow j T K L = boundedFlow j' T' M N :=
    boundedFlow_eq_of_comm hT hT' hc hc' ht ht' hL hM hN hA hB hMA hNB f
      (fun s ↦ by simp [LinearEquiv.conj_apply]) fun s ↦ by simp [LinearEquiv.conj_apply]
  have h₂ : boundedFlow j' T' K' M = boundedFlow j' T' L' N :=
    boundedFlow_eq_of_comm hT' hT' hc' hc' ht' ht' hM hL' hN hA' hMA hB' hNB J' hJA' fun s ↦ by
      obtain ⟨s, rfl⟩ := f.surjective s
      simp [LinearEquiv.conj_apply, hJf, hJA]
  have h₃ := boundedFlow_add hT' hK' hM hN
  have h₄ := boundedFlow_add hT' hK' hL' hN
  linarith

/-- The pair of two operators. -/
def pairEnd (A : End ℝ S) (A' : End ℝ S') : End ℝ (WithLp 2 (S × S')) :=
  (WithLp.linearEquiv 2 ℝ (S × S')).symm.conj (A.prodMap A')

/-- The pair of two isometries. -/
def pairLinearIsometry (t : S →ₗᵢ[ℝ] 𝓗) (t' : S' →ₗᵢ[ℝ] 𝓗') :
    WithLp 2 (S × S') →ₗᵢ[ℝ] WithLp 2 (𝓗 × 𝓗') where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (𝓗 × 𝓗')).symm.toLinearMap ∘ₗ
    t.toLinearMap.prodMap t'.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℝ (S × S')).toLinearMap
  norm_map' z := by simp [WithLp.prod_norm_eq_of_L2]

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
/-- The pairs of members of two cores are a core of the pair. -/
theorem hasCore_pair (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (ht : ∀ s, j (c s) = t s)
    (ht' : ∀ s, j' (c' s) = t' s) :
    HasCore (pairOp j j') (pairOp T T') fun z : WithLp 2 (S × S') ↦ (c z.fst, c' z.snd) := by
  have h0 : c 0 = 0 := hT.injective (by rw [ht, map_zero, map_zero])
  have h0' : c' 0 = 0 := hT'.injective (by rw [ht', map_zero, map_zero])
  refine fun h k hw ↦ hasCore_pairOp hc hc' h k fun i ↦ ?_
  rcases i with s | s
  · simpa [h0'] using hw (WithLp.toLp 2 (s, 0))
  · simpa [h0] using hw (WithLp.toLp 2 (0, s))

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
/-- The values of a pair. -/
theorem pairOp_eq (ht : ∀ s, j (c s) = t s) (ht' : ∀ s, j' (c' s) = t' s)
    (z : WithLp 2 (S × S')) : pairOp j j' (c z.fst, c' z.snd) = pairLinearIsometry t t' z :=
  congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b)) (ht _) (ht' _)

omit [CompleteSpace X] [CompleteSpace X'] [CompleteSpace 𝓗] [CompleteSpace 𝓗'] in
/-- The operator of a pair. -/
theorem perturbed_pairOp_eq (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hA' : ∀ s, perturbed j' T' K' (c' s) = t' (A' s)) (z : WithLp 2 (S × S')) :
    perturbed (pairOp j j') (pairOp T T') (pairBounded K K') (c z.fst, c' z.snd) =
      pairLinearIsometry t t' (pairEnd A A' z) :=
  congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b)) (hA _) (hA' _)

/-- The symmetry of a pair. -/
theorem pairEnd_pairIsometry {J : S ≃ₗᵢ[ℝ] S} {J' : S' ≃ₗᵢ[ℝ] S'} (hJA : ∀ s, B (J s) = J (A s))
    (hJA' : ∀ s, B' (J' s) = J' (A' s)) (z : WithLp 2 (S × S')) :
    pairEnd B B' (pairIsometry J J' z) = pairIsometry J J' (pairEnd A A' z) :=
  congrArg₂ (fun a b ↦ WithLp.toLp 2 (a, b)) (hJA _) (hJA' _)

/-- Sections on two copies of the sheets: `p a + V (p b)`. -/
private def sheets (p : S →ₗ[ℝ] S') (V : S' ≃ₗᵢ[ℝ] S') : WithLp 2 (S × S) →ₗ[ℝ] S' :=
  p.coprod (V.toLinearEquiv.toLinearMap ∘ₗ p) ∘ₗ (WithLp.linearEquiv 2 ℝ (S × S)).toLinearMap

/-- The value of a section on two copies of the sheets. -/
private theorem sheets_apply (p : S →ₗ[ℝ] S') (V : S' ≃ₗᵢ[ℝ] S') (z : WithLp 2 (S × S)) :
    sheets p V z = p z.fst + V (p z.snd) := rfl

/-- The norm of a section on two copies of the sheets. -/
private theorem norm_sheets {p : S →ₗ[ℝ] S'} {V : S' ≃ₗᵢ[ℝ] S'} (hp : ∀ s, ‖p s‖ ^ 2 = 4 * ‖s‖ ^ 2)
    (hV : ∀ a b, ⟪p a, V (p b)⟫ = 0) (z : WithLp 2 (S × S)) :
    ‖sheets p V z‖ ^ 2 = 4 * ‖z‖ ^ 2 := by
  rw [sheets_apply, norm_add_sq_real, hV, V.norm_map, hp, hp, WithLp.prod_norm_sq_eq_of_L2]
  ring

/-- An operator keeps the copies apart up to a bounded term. -/
private theorem exists_norm_sheets_sub_le {p : S →ₗ[ℝ] S'} {V : S' ≃ₗᵢ[ℝ] S'}
    (hp : ∀ s, ‖p s‖ ^ 2 = 4 * ‖s‖ ^ 2) (hpA : ∃ C : ℝ, ∀ s, ‖A' (p s) - p (A s)‖ ≤ C * ‖s‖)
    (hV : ∃ C : ℝ, ∀ s, ‖A' (V s) - V (A' s)‖ ≤ C * ‖s‖) :
    ∃ C : ℝ, ∀ z, ‖A' (sheets p V z) - sheets p V (pairEnd A A z)‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC⟩ := hpA
  obtain ⟨C', hC'⟩ := hV
  have h1 (z : WithLp 2 (S × S)) : ‖A' (V (p z.snd)) - V (A' (p z.snd))‖ ≤ |C'| * (2 * ‖z‖) := by
    refine (hC' _).trans (mul_le_mul (le_abs_self C') ?_ (norm_nonneg _) (abs_nonneg C'))
    have h : ‖p z.snd‖ = 2 * ‖z.snd‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hp]
      ring
    rw [h]
    gcongr
    exact WithLp.norm_snd_le ..
  have h2 (s : S) : ‖A' (p s) - p (A s)‖ ≤ |C| * ‖s‖ :=
    (hC s).trans (by gcongr; exact le_abs_self C)
  refine ⟨|C| + |C| + |C'| * 2, fun z ↦ ?_⟩
  have h3 : A' (sheets p V z) - sheets p V (pairEnd A A z) = A' (p z.fst) - p (A z.fst) +
      V (A' (p z.snd) - p (A z.snd)) + (A' (V (p z.snd)) - V (A' (p z.snd))) := by
    have h : sheets p V (pairEnd A A z) = p (A z.fst) + V (p (A z.snd)) := rfl
    rw [h, sheets_apply, map_add, map_sub]
    abel
  have h4 := norm_add₃_le (a := A' (p z.fst) - p (A z.fst))
    (b := V (A' (p z.snd) - p (A z.snd))) (c := A' (V (p z.snd)) - V (A' (p z.snd)))
  rw [h3]
  refine h4.trans ?_
  rw [V.norm_map, add_mul, add_mul, mul_assoc]
  gcongr
  · exact (h2 _).trans (by gcongr; exact WithLp.norm_fst_le ..)
  · exact (h2 _).trans (by gcongr; exact WithLp.norm_snd_le ..)
  · exact h1 z

/-- A symmetry keeps the copies apart. -/
private theorem apply_sheets {p : S →ₗ[ℝ] S'} {V : S' ≃ₗᵢ[ℝ] S'} {J : S ≃ₗᵢ[ℝ] S}
    {J' : S' ≃ₗᵢ[ℝ] S'} (hJp : ∀ s, J' (p s) = p (J s)) (hJV : ∀ s, J' (V s) = V (J' s))
    (z : WithLp 2 (S × S)) : J' (sheets p V z) = sheets p V (pairIsometry J J z) := by
  have h : sheets p V (pairIsometry J J z) = p (J z.fst) + V (p (J z.snd)) := rfl
  rw [h, sheets_apply, map_add, hJV, hJp, hJp]

/-- **The spectral flow on a cover with four sheets is four times that below.**  The sections below
are the invariant sections `p s` of the cover, and the isometries `V` and `W` carry them to the
sections with the other signs.  They commute with the operators up to bounded terms, and the
isometry `J` carries the first operator to the second. -/
theorem boundedFlow_eq_four_mul (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hc : HasCore j T c) (hc' : HasCore j' T' c') (ht : ∀ s, j (c s) = t s)
    (ht' : ∀ s, j' (c' s) = t' s) (hK : K ∈ symmOps 𝓗) (hL : L ∈ symmOps 𝓗) (hK' : K' ∈ symmOps 𝓗')
    (hL' : L' ∈ symmOps 𝓗') (hA : ∀ s, perturbed j T K (c s) = t (A s))
    (hB : ∀ s, perturbed j T L (c s) = t (B s)) (hA' : ∀ s, perturbed j' T' K' (c' s) = t' (A' s))
    (hB' : ∀ s, perturbed j' T' L' (c' s) = t' (B' s)) {p : S →ₗ[ℝ] S'}
    (hp : ∀ s, ‖p s‖ ^ 2 = 4 * ‖s‖ ^ 2) (hpA : ∀ s, A' (p s) = p (A s))
    (hpB : ∀ s, B' (p s) = p (B s)) {V W : S' ≃ₗᵢ[ℝ] S'} (hV : ∀ a b, ⟪p a, V (p b)⟫ = 0)
    (hW : ∀ a b c d, ⟪p a + V (p b), W (p c + V (p d))⟫ = 0)
    (hVW : ∀ s, ∃ a b c d, s = p a + V (p b) + W (p c + V (p d)))
    (hVA : ∃ C : ℝ, ∀ s, ‖A' (V s) - V (A' s)‖ ≤ C * ‖s‖)
    (hVB : ∃ C : ℝ, ∀ s, ‖B' (V s) - V (B' s)‖ ≤ C * ‖s‖)
    (hWA : ∃ C : ℝ, ∀ s, ‖A' (W s) - W (A' s)‖ ≤ C * ‖s‖)
    (hWB : ∃ C : ℝ, ∀ s, ‖B' (W s) - W (B' s)‖ ≤ C * ‖s‖) {J : S ≃ₗᵢ[ℝ] S} {J' : S' ≃ₗᵢ[ℝ] S'}
    (hJp : ∀ s, J' (p s) = p (J s)) (hJV : ∀ s, J' (V s) = V (J' s))
    (hJW : ∀ s, J' (W s) = W (J' s)) (hJA : ∀ s, B (J s) = J (A s))
    (hJA' : ∀ s, B' (J' s) = J' (A' s)) : boundedFlow j' T' K' L' = 4 * boundedFlow j T K L := by
  have hq := norm_sheets hp hV
  have hr := norm_sheets hq (V := W) fun z w ↦ hW ..
  -- the isometry from four copies of the sections below
  obtain ⟨f, hf⟩ : ∃ f : WithLp 2 (WithLp 2 (S × S) × WithLp 2 (S × S)) ≃ₗᵢ[ℝ] S',
      ∀ z, f z = (2⁻¹ : ℝ) • sheets (sheets p V) W z := by
    refine ⟨.ofSurjective ⟨(2⁻¹ : ℝ) • sheets (sheets p V) W, fun z ↦ ?_⟩ fun s ↦ ?_, fun _ ↦ rfl⟩
    · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), LinearMap.smul_apply, norm_smul, mul_pow, hr,
        norm_inv, Real.norm_two]
      ring
    · obtain ⟨a, b, c, d, h⟩ := hVW ((2 : ℝ) • s)
      exact ⟨WithLp.toLp 2 (WithLp.toLp 2 (a, b), WithLp.toLp 2 (c, d)),
        (congrArg _ h.symm).trans (inv_smul_smul₀ two_ne_zero s)⟩
  have key {D : End ℝ S} {D' : End ℝ S'} (hD : ∀ s, D' (p s) = p (D s))
      (hV : ∃ C : ℝ, ∀ s, ‖D' (V s) - V (D' s)‖ ≤ C * ‖s‖)
      (hW : ∃ C : ℝ, ∀ s, ‖D' (W s) - W (D' s)‖ ≤ C * ‖s‖) :
      ∃ C : ℝ, ∀ s, ‖D' (f s) - f (pairEnd (pairEnd D D) (pairEnd D D) s)‖ ≤ C * ‖s‖ := by
    obtain ⟨C, hC⟩ := exists_norm_sheets_sub_le hq
      (exists_norm_sheets_sub_le (A := D) hp ⟨0, fun s ↦ by simp [hD]⟩ hV) hW
    refine ⟨2⁻¹ * C, fun s ↦ ?_⟩
    rw [hf, hf, map_smul, ← smul_sub, norm_smul, norm_inv, Real.norm_two, mul_assoc]
    gcongr
    exact hC s
  have hTT := compactResolvent_pairOp hT hT
  have hKK := pairBounded_mem_symmOps hK hK
  have hLL := pairBounded_mem_symmOps hL hL
  have ht₁ := pairOp_eq ht ht
  have ht₂ := pairOp_eq ht₁ ht₁
  have hc₁ := hasCore_pair hT hT hc hc ht ht
  have hc₂ := hasCore_pair hTT hTT hc₁ hc₁ ht₁ ht₁
  have hA₁ := perturbed_pairOp_eq hA hA
  have hA₂ := perturbed_pairOp_eq hA₁ hA₁
  have hB₁ := perturbed_pairOp_eq hB hB
  have hB₂ := perturbed_pairOp_eq hB₁ hB₁
  have hJf (z : WithLp 2 (WithLp 2 (S × S) × WithLp 2 (S × S))) :
      J' (f z) = f (pairIsometry (pairIsometry J J) (pairIsometry J J) z) := by
    rw [hf, hf, map_smul, apply_sheets (apply_sheets hJp hJV) hJW]
  have h := boundedFlow_eq_of_norm_sub_le (compactResolvent_pairOp hTT hTT) hT' hc₂ hc' ht₂ ht'
    (pairBounded_mem_symmOps hKK hKK) (pairBounded_mem_symmOps hLL hLL) hK' hL' hA₂ hB₂ hA' hB' f
    (key hpA hVA hWA) (key hpB hVB hWB) hJf
    (pairEnd_pairIsometry (pairEnd_pairIsometry hJA hJA) (pairEnd_pairIsometry hJA hJA)) hJA'
  rw [h, boundedFlow_pair hTT hTT hKK hLL hKK hLL, boundedFlow_pair hT hT hK hL hK hL]
  ring

end FurtherProofs.Orbifold
