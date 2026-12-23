import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.Links2.Morse.Coordinates
import Canon.Lemmas.Links2.Morse.ElementaryDeath
import Canon.Lemmas.Links2.Morse.Path
import Canon.Lemmas.Links2.Proofs.BirthDeath.Cubic
import Canon.Lemmas.Links2.Proofs.Morse.Path
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthDefs
import Canon.Published2.BirthDeath.Elementary

/-!
# Births as elementary paths

In the proofs a birth is a pair of functions that differ by a cut-off cubic family in a large chart.
The two functions are joined by an elementary path of death: it is linear in the parameter, and in
the part of the chart where the cut-off is not constant no member has a critical point.

Conversely, near the time `0` an elementary path of death is the cubic family in a chart which is as
large as the proofs want it.  So paths of Morse functions lead from the ends of an elementary path
to two functions that differ by a birth, and up to such paths the two notions are the same.

## Main results

* `Published2.Links.BirthDeath.exists_isElementaryDeath_iff`: the notions agree up to paths of Morse
  functions.
* `Published2.Links.BirthDeath.exists_isElementaryDeath_of_isBirth`: a birth of the proofs is an
  elementary path.
* `Published2.Links.BirthDeath.exists_isBirth_of_isElementaryDeath`: an elementary path gives a
  birth of the proofs.
* `exists_isElementaryDeath_iff_three`, `exists_isElementaryDeath_of_isBirth_three`: the same for
  the births that the proofs use in dimension three.
-/

open Filter Set Metric HandleCalculus.BirthModel Published2.BirthDeath
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.BirthDeath

variable {n : ℕ}

/-- A positive multiple of the cubic family is a standard family too. -/
private theorem exists_mul_cubic_eq {s : Fin n → ℝ} (hs : ∀ i, s i ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ b > 0, ∃ L : Space n ≃ₗ[ℝ] Space n, ∀ τ x,
      a * cubic s τ x = unfolding n (Fintype.card {i // s i < 0}) (b * τ) (L x) := by
  obtain ⟨r, hr, hr3⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 3 = a :=
    ⟨a ^ (3⁻¹ : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]; norm_num⟩
  obtain ⟨b, hb, L, h⟩ := exists_cubic_eq_unfolding (s := fun i => a * s i)
    fun i => mul_ne_zero ha.ne' (hs i)
  have hk : Fintype.card {i // a * s i < 0} = Fintype.card {i // s i < 0} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [mul_neg_iff, ha, ha.not_gt])
  let D : Space n ≃ₗ[ℝ] Space n :=
    { toFun := fun p => WithLp.toLp 2 (Fin.cons (r * p 0) fun i => p i.succ : Fin (n + 1) → ℝ)
      invFun := fun p => WithLp.toLp 2 (Fin.cons (r⁻¹ * p 0) fun i => p i.succ : Fin (n + 1) → ℝ)
      map_add' := fun p q => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_add]
      map_smul' := fun a p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [mul_left_comm]
      left_inv := fun p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hr.ne']
      right_inv := fun p => by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [hr.ne'] }
  refine ⟨b * r ^ 2, by positivity, D.trans L, fun τ x => ?_⟩
  rw [LinearEquiv.trans_apply, mul_assoc, ← hk, ← h]
  have h0 : D x 0 = r * x 0 := by simp [D]
  have h1 (i : Fin n) : D x i.succ = x i.succ := by simp [D]
  simp only [cubic, transForm, h0, h1, mul_add, Finset.mul_sum, mul_assoc, ← hr3]
  ring

/-- The differential of the cut-off. -/
private theorem exists_fderiv_cutoff_eq (p : Space n) :
    ∃ D : ℝ, 0 ≤ D ∧ D ≤ 2 ∧ ∀ v, fderiv ℝ cutoff p v = -(D / 512) * inner ℝ p v := by
  have hN : HasFDerivAt (fun q : Space n => 2 - ‖q‖ ^ 2 / 1024)
      (-((2 : ℝ) / 1024) • innerSL ℝ p) p := by
    refine ((((hasStrictFDerivAt_norm_sq p).hasFDerivAt).mul_const
      (1024 : ℝ)⁻¹).const_sub 2).congr_fderiv ?_
    ext q; simp; ring
  have hd := ((Real.smoothTransition.contDiffAt.differentiableAt (n := 1) (by simp)).hasDerivAt
    (x := 2 - ‖p‖ ^ 2 / 1024)).comp_hasFDerivAt p hN
  refine ⟨deriv Real.smoothTransition (2 - ‖p‖ ^ 2 / 1024),
    Real.smoothTransition.monotone.deriv_nonneg, Canon.deriv_smoothTransition_le_two _, fun v => ?_⟩
  rw [show fderiv ℝ cutoff p = _ from hd.fderiv]
  simp
  ring

/-- The function that is half-way from the regular function to the one with two critical points. -/
private def mid (s : Fin n → ℝ) (l : ℝ) (p : Space n) : ℝ :=
  p 0 ^ 3 / 3 + (1 - l * cutoff p) * p 0 + transForm s p

private theorem contDiff_mid (s : Fin n → ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × Space n => mid s q.1 q.2 := by
  have h1 := (contDiff_cutoff (n := n)).comp (contDiff_snd (E := ℝ) (F := Space n))
  have h2 := (contDiff_transForm s).comp (contDiff_snd (E := ℝ) (F := Space n))
  have h3 : ContDiff ℝ ∞ fun q : ℝ × Space n => q.2 0 :=
    (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ).contDiff.comp contDiff_snd
  exact (((h3.pow 3).div_const 3).add ((contDiff_const.sub (contDiff_fst.mul h1)).mul h3)).add h2

/-- It has no critical points where the cut-off is not constant. -/
private theorem fderiv_mid_ne_zero {s : Fin n → ℝ} (hs : ∀ i, s i ^ 2 = 1) {l : ℝ}
    (hl : l ∈ Icc (0 : ℝ) 2) {p : Space n} (h1 : 32 ≤ ‖p‖) (h2 : ‖p‖ ≤ 64) :
    fderiv ℝ (mid s l) p ≠ 0 := by
  obtain ⟨D, hD0, hD2, hD⟩ := exists_fderiv_cutoff_eq p
  have h0 := (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ).hasFDerivAt (x := p)
  have hc := (contDiff_cutoff.differentiable (by simp) p).hasFDerivAt
  have hd : HasFDerivAt (mid s l) ((p 0 ^ 2 + (1 - l * cutoff p)) • (EuclideanSpace.proj 0 :
      Space n →L[ℝ] ℝ) + (-l * p 0) • fderiv ℝ cutoff p + transFormD s p) p := by
    refine (((h0.pow 3).mul_const (3 : ℝ)⁻¹).add (((hc.const_mul l).const_sub 1).mul h0) |>.add
      (hasFDerivAt_transForm s p)).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
    · ext q; simp; ring
    · exact Filter.Eventually.of_forall fun q => by simp [mid, div_eq_mul_inv]
  intro h
  rw [hd.fderiv] at h
  have hn := norm_sq_eq p
  have hq := transSq_nonneg p
  have hp0 : |p 0| ≤ 64 := abs_le_of_sq_le_sq (by nlinarith [norm_nonneg p]) (by norm_num)
  have hb : |l * p 0 * D| ≤ 2 * 64 * 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hl.1, abs_of_nonneg hD0]
    gcongr
    exact hl.2
  have hp : ∀ i : Fin n, p i.succ = 0 := fun i => by
    have h3 := DFunLike.congr_fun h (EuclideanSpace.single i.succ 1)
    simp [hD, transFormD_apply, EuclideanSpace.inner_single_right] at h3
    have h4 : (l * p 0 * D / 512 + 2 * s i) * p i.succ = 0 := by linear_combination h3
    refine (mul_eq_zero.1 h4).resolve_left fun h5 => ?_
    have := abs_le.1 hb
    rcases sq_eq_one_iff.1 (hs i) with h6 | h6 <;> rw [h6] at h5 <;> linarith
  have h3 := DFunLike.congr_fun h (EuclideanSpace.single 0 1)
  simp [hD, transFormD_apply, EuclideanSpace.inner_single_right] at h3
  have h4 : transSq p = 0 := Finset.sum_eq_zero fun i _ => by rw [hp i, zero_pow two_ne_zero]
  have h5 := (cutoff_mem_Icc p)
  have h6 : 0 ≤ l * D * p 0 ^ 2 := mul_nonneg (mul_nonneg hl.1 hD0) (sq_nonneg _)
  nlinarith [mul_le_mul hl.2 h5.2 h5.1 zero_le_two]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

/-- A smooth chart as a diffeomorphism of open sets. -/
private def toPartialDiffeomorph {ψ : OpenPartialHomeomorph M (Space n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) :
    PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M (Space n) ∞ where
  toPartialEquiv := ψ.toPartialEquiv
  open_source := ψ.open_source
  open_target := ψ.open_target
  contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas hψ
  contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas hψ

/-- The path from the function with a birth to the function without it, for any signs. -/
private theorem exists_isElementaryDeath_aux [T2Space M] {G G' : M → ℝ} {s : Fin n → ℝ}
    (hs : ∀ i, s i ^ 2 = 1) {a c : ℝ} (ha : 0 < a) {ψ : OpenPartialHomeomorph M (Space n)}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M) (hball : closedBall 0 128 ⊆ ψ.target)
    (hG : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G) (h1 : ∀ x ∈ ψ.source, G x = a * flat s (ψ x) + c)
    (h2 : ∀ x ∈ ψ.source, G' x = a * height s 0 (ψ x) + c) (h3 : ∀ x ∉ ψ.source, G' x = G x) :
    ∃ b > 0, ∃ F : ℝ → M → ℝ,
      IsElementaryDeath (𝓡 (n + 1)) n (Fintype.card {i // s i < 0}) (-b) b F ∧
        F (-b) = G' ∧ F b = G := by
  obtain ⟨b, hb, L, hL⟩ := exists_mul_cubic_eq (s := s) (fun i h => by simpa [h] using hs i) ha
  set F : ℝ → M → ℝ := fun t x =>
    G x - ψ.source.indicator (fun x => a * (1 - t / b) * cutoff (ψ x) * ψ x 0) x with hF
  have hsrc (t : ℝ) {x : M} (hx : x ∈ ψ.source) :
      F t x = a * mid s (1 - t / b) (ψ x) + c := by
    simp only [hF, indicator_of_mem hx, h1 x hx, flat, mid]
    ring
  have hout (t : ℝ) {x : M} (hx : x ∉ ψ.source) : F t x = G x := by
    simp only [hF, indicator_of_notMem hx, sub_zero]
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2 := by
    refine (hG.comp contMDiff_snd).sub (HandleCalculus.contMDiff_indicator_chart hψ
      (X := fun q => a * (1 - q.1 / b) * cutoff q.2 * q.2 0) ?_ (isCompact_closedBall 0 46)
      ((closedBall_subset_closedBall (by norm_num)).trans hball) fun m p _ hp => ?_)
    · have h4 := (contDiff_cutoff (n := n)).comp (contDiff_snd (E := ℝ) (F := Space n))
      have h5 : ContDiff ℝ ∞ fun q : ℝ × Space n => q.2 0 :=
        (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ).contDiff.comp contDiff_snd
      exact (((contDiff_const.mul (contDiff_const.sub (contDiff_fst.div_const b))).mul h4).mul
        h5).contDiffOn
    · have h4 : 46 < ‖p‖ := by simpa using hp
      simp [cutoff_eq_zero (n := n) (p := p) (by nlinarith)]
  let S : Space n ≃ₜ Space n :=
    { toFun := fun y => (64⁻¹ : ℝ) • y
      invFun := fun y => (64 : ℝ) • y
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hU : IsOpen (ψ.source ∩ ψ ⁻¹' ball 0 32) := ψ.isOpen_inter_preimage isOpen_ball
  let φ := toPartialDiffeomorph (Canon.transHomeomorph_mem_maximalAtlas_of_contDiff
    (restr_mem_maximalAtlas _ hψ hU) L.toContinuousLinearEquiv.toHomeomorph
    L.toContinuousLinearEquiv.contDiff L.toContinuousLinearEquiv.symm.contDiff)
  let χ := toPartialDiffeomorph (Canon.transHomeomorph_mem_maximalAtlas_of_contDiff hψ S
    (contDiff_const_smul (64⁻¹ : ℝ)) (contDiff_const_smul (64 : ℝ)))
  have hφs (x : M) : x ∈ φ.source ↔ x ∈ ψ.source ∧ ‖ψ x‖ < 32 := by
    change x ∈ (ψ.restr (ψ.source ∩ ψ ⁻¹' ball 0 32)).source ↔ _
    rw [ψ.restr_source' _ hU]
    simp
  have hφ (x : M) : φ x = L (ψ x) := rfl
  have hχ : closedBall 0 1 ⊆ χ.target := fun y hy => by
    change (64 : ℝ) • y ∈ ψ.target
    refine hball ?_
    rw [mem_closedBall_zero_iff] at hy ⊢
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hmem (x : M) : x ∈ χ.symm '' closedBall 0 1 ↔ x ∈ ψ.source ∧ ‖ψ x‖ ≤ 64 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h4 : (64 : ℝ) • y ∈ ψ.target := hχ hy
      change ψ.symm ((64 : ℝ) • y) ∈ ψ.source ∧ ‖ψ (ψ.symm ((64 : ℝ) • y))‖ ≤ 64
      rw [ψ.right_inv h4, norm_smul, Real.norm_of_nonneg (by norm_num)]
      rw [mem_closedBall_zero_iff] at hy
      exact ⟨ψ.map_target h4, by linarith⟩
    · rintro ⟨hx, h4⟩
      refine ⟨(64⁻¹ : ℝ) • ψ x, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith
      · change ψ.symm ((64 : ℝ) • (64⁻¹ : ℝ) • ψ x) = x
        rw [smul_inv_smul₀ (by norm_num), ψ.left_inv hx]
  have h0s : (0 : Space n) ∈ ψ.target := hball (mem_closedBall_self (by norm_num))
  have h0 : φ.symm 0 = ψ.symm 0 := by
    change ψ.symm (L.symm 0) = _
    rw [map_zero]
  have hcore (t : ℝ) {x : M} (hx : x ∈ ψ.source) (hx' : ‖ψ x‖ < 32) :
      F t x = c + unfolding n (Fintype.card {i // s i < 0}) t (L (ψ x)) := by
    have h4 := hL (t / b) (ψ x)
    rw [mul_div_cancel₀ _ hb.ne'] at h4
    rw [hsrc t hx, ← h4, mid, cubic, cutoff_eq_one (by nlinarith [norm_nonneg (ψ x)])]
    ring
  refine ⟨b, hb, F, ⟨(Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n),
    neg_lt_zero.2 hb, hb, hsm.contMDiffOn, φ, χ, ?_, hχ, fun x hx => ?_,
    fun t ht => ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hc => ?_⟩⟩, ?_, ?_⟩
  · change (0 : Space n) ∈ φ.target
    have h4 : ψ (ψ.symm 0) = 0 := ψ.right_inv h0s
    have h5 := φ.map_source ((hφs (ψ.symm 0)).2 ⟨ψ.map_target h0s, by rw [h4]; simp⟩)
    change L (ψ (ψ.symm 0)) ∈ φ.target at h5
    rwa [h4, map_zero] at h5
  · rw [hmem]
    exact ⟨((hφs x).1 hx).1, by linarith [((hφs x).1 hx).2]⟩
  · rw [hmem, not_and, not_le] at hx
    by_cases hxs : x ∈ ψ.source
    · have h4 := hx hxs
      simp only [hF, indicator_of_mem hxs, cutoff_eq_zero (n := n) (p := ψ x) (by nlinarith)]
      simp
    · rw [hout t hxs, hout 0 hxs]
  · have h4 := hcore 0 (ψ.map_target h0s) (by rw [ψ.right_inv h0s]; simp)
    rw [ψ.right_inv h0s, map_zero] at h4
    rw [hcore t ((hφs x).1 hx).1 ((hφs x).1 hx).2, hφ, h0, h4]
    simp [unfolding]
  · rw [hmem] at hx
    by_contra hxs
    rw [hφs, not_and, not_lt] at hxs
    have hl : 1 - t / b ∈ Icc (0 : ℝ) 2 := by
      have h4 := (div_le_one hb).2 ht.2
      have h5 : -1 ≤ t / b := by rw [le_div_iff₀ hb]; linarith [ht.1]
      constructor <;> linarith
    have h4 : ContDiff ℝ ∞ (mid s (1 - t / b)) :=
      (contDiff_mid s).comp (contDiff_const.prodMk contDiff_id)
    have h5 := h4.differentiable (by simp) (ψ x)
    rw [Published2.Morse.isCriticalPoint_coord_iff (φ := toPartialDiffeomorph hψ) hx.1
      ((h5.const_mul a).add_const c) (Filter.eventually_of_mem (ψ.open_source.mem_nhds hx.1)
        fun y hy => hsrc t hy), Manifold.isCriticalPoint_iff_fderiv] at hc
    refine fderiv_mid_ne_zero hs hl (hxs hx.1) hx.2 ?_
    have h6 := hc.2
    change fderiv ℝ (fun p => a * mid s (1 - t / b) p + c) (ψ x) = 0 at h6
    rw [fderiv_add_const, fderiv_const_mul h5] at h6
    exact (smul_eq_zero.1 h6).resolve_left ha.ne'
  · funext x
    by_cases hx : x ∈ ψ.source
    · rw [hsrc _ hx, h2 x hx, mid, height, coeff, neg_div, div_self hb.ne']
      ring
    · rw [hout _ hx, h3 x hx]
  · funext x
    by_cases hx : x ∈ ψ.source
    · rw [hsrc _ hx, h1 x hx, mid, flat, div_self hb.ne']
      ring
    · rw [hout _ hx]

/-- The number of negative signs. -/
private theorem card_morseSign_neg {k : ℕ} (hk : k ≤ n) :
    Fintype.card {i : Fin n // Canon.morseSign k i < 0} = k := by
  refine (Fintype.card_congr (Equiv.subtypeEquivRight fun i => ?_)).trans
    (Fintype.card_fin_lt_of_le hk)
  unfold Canon.morseSign
  split_ifs with hi <;> simp [hi]

/-- **Every birth of the proofs is an elementary path of death run backwards.**  Let `G` be a smooth
function on the Hausdorff manifold `M` of dimension `n + 1`, and let `G'` be `G` with a birth of the
indices `j` and `j + 1` inserted in the chart `ψ`.  Then there is an elementary path of death of the
indices `j` and `j + 1` from `G'` to `G`. -/
theorem exists_isElementaryDeath_of_isBirth [T2Space M] {G G' : M → ℝ} {j : ℕ} {a c : ℝ}
    {ψ : OpenPartialHomeomorph M (Space n)} (hG : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ G)
    (h : HandleCalculus.IsBirth G G' j a c ψ) :
    ∃ b > 0, ∃ F : ℝ → M → ℝ,
      IsElementaryDeath (𝓡 (n + 1)) n j (-b) b F ∧ F (-b) = G' ∧ F b = G := by
  have h1 := exists_isElementaryDeath_aux (HandleCalculus.morseSign_sq j) h.scale_pos h.mem_atlas
    h.closedBall_subset hG h.eq_flat h.eq_height h.eq_outside
  rwa [card_morseSign_neg h.le] at h1

/-- **In dimension three every birth of the proofs is an elementary path of death run backwards.**
Let `G` be a smooth function on the Hausdorff manifold `M` of dimension three, and let `G'` be `G`
with a birth of the signs `s` and `s'` inserted in the chart `ψ`.  Then there is an elementary path
of death from `G'` to `G`; its lower index is the number of negative signs. -/
theorem exists_isElementaryDeath_of_isBirth_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {G G' : M → ℝ}
    {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M Canon.BirthModel.Space}
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (h : Canon.IsBirth G G' s s' a c ψ) :
    ∃ b > 0, ∃ F : ℝ → M → ℝ,
      IsElementaryDeath (𝓡 3) 2 (Fintype.card {i // ![s, s'] i < 0}) (-b) b F ∧
        F (-b) = G' ∧ F b = G := by
  have h1 (p : Space 2) : transForm ![s, s'] p = s * p 1 ^ 2 + s' * p 2 ^ 2 :=
    Fin.sum_univ_two _
  refine exists_isElementaryDeath_aux (n := 2) (c := c) (Fin.forall_fin_two.2 ⟨h.sq, h.sq'⟩)
    h.scale_pos h.mem_atlas h.closedBall_subset hG (fun x hx => ?_) (fun x hx => ?_) h.eq_outside
  · rw [h.eq_flat x hx, flat, h1]
    rfl
  · rw [h.eq_height x hx, height, h1]
    rfl

/-- If the first function of an elementary path of death is a Morse function, then the only
degenerate critical point in the path is the one at which the two critical points meet. -/
private theorem isNondegenerateCriticalPoint_of_ne [T2Space M] {k : ℕ} {a b c : ℝ} {F : ℝ → M → ℝ}
    {φ ψ : PartialDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) M (Space n) ∞}
    (hψ : closedBall 0 1 ⊆ ψ.target)
    (h1 : ∀ s ∈ Icc a b, (∀ x ∉ ψ.symm '' closedBall 0 1, F s x = F 0 x) ∧
      (∀ x ∈ φ.source, F s x = c + unfolding n k s (φ x)) ∧
      ∀ x ∈ ψ.symm '' closedBall 0 1,
        Manifold.IsCriticalPoint (𝓡 (n + 1)) (F s) x → x ∈ φ.source)
    (hm : Canon.IsMorseFunction (𝓡 (n + 1)) (F a)) {s : ℝ} (hs : s ∈ Icc a b)
    (hF : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (F s)) {x : M} (hx : s ≠ 0 ∨ x ≠ φ.symm 0)
    (hc : Canon.IsCriticalPoint (𝓡 (n + 1)) (F s) x) :
    Canon.IsNondegenerateCriticalPoint (𝓡 (n + 1)) (F s) x := by
  by_cases hxB : x ∈ ψ.symm '' closedBall 0 1
  · have h2 := (h1 s hs).2.2 x hxB hc
    have h3 := (isCriticalPoint_iff_unfolding h2 (h1 s hs).2.1).1 hc
    have h4 : s ≠ 0 := by
      rintro rfl
      rw [isCriticalPoint_unfolding_zero_iff] at h3
      have h5 : φ.symm (φ x) = x := φ.left_inv h2
      rw [h3] at h5
      exact hx.elim (fun h => h rfl) fun h => h h5.symm
    have hg : ContDiff ℝ ∞ (unfolding n k s) :=
      contDiff_unfolding.comp (contDiff_const.prodMk contDiff_id)
    exact (Morse.isNondegenerateCriticalPoint_iff ((hF x).of_le (by norm_cast))).2
      (Published2.Morse.isNondegenerateCriticalPointB_coord h2
        ((contDiff_const (c := c)).add (hg.of_le (by norm_cast))).contDiffAt
        (eventually_of_mem (φ.open_source.mem_nhds h2) (h1 s hs).2.1)
        ((Published2.Morse.isNondegenerateCriticalPointB_const_add_iff _).2
          (isNondegenerateCriticalPointB_unfolding h4 h3)))
  · have h2 : IsClosed (ψ.symm '' closedBall 0 1) :=
      ((isCompact_closedBall 0 1).image_of_continuousOn
        (ψ.symm.contMDiffOn.continuousOn.mono hψ)).isClosed
    have h3 : F s =ᶠ[𝓝 x] F a := eventually_of_mem (h2.isOpen_compl.mem_nhds hxB) fun y hy =>
      ((h1 s hs).1 y hy).trans ((h1 a ⟨le_rfl, hs.1.trans hs.2⟩).1 y hy).symm
    exact Canon.IsNondegenerateCriticalPoint.congr_of_eventuallyEq
      (hm.2 x ((Canon.isCriticalPoint_iff_of_eventuallyEq h3).1 hc)) h3

/-- The weighted scale multiplies the cubic family. -/
private theorem cubic_scale (s : Fin n → ℝ) (d τ : ℝ) (p : Space n) :
    cubic s (d ^ 4 * τ) (scale d p) = d ^ 6 * cubic s τ p := by
  simp only [cubic, transForm, scale_apply, weight_zero, weight_succ, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- The members of the family with a birth have no degenerate critical points. -/
private theorem injective_fderiv_fderiv_height {s : Fin n → ℝ} (hs : ∀ i, s i ^ 2 = 1) {m : ℝ}
    (hm : m ∈ Icc (0 : ℝ) 1) {p : Space n} (hp : fderiv ℝ (height s m) p = 0) :
    Function.Injective (fderiv ℝ (fderiv ℝ (height s m)) p) := by
  have h1 : blend s 0 (1 - m) (cubic s (1 - 2 * m)) = height s m := funext fun p => by
    simp only [blend, height, coeff, birthBump, cubic]
    ring
  have h2 := (isModel_height s hm).regular hs p
  rw [h1] at h2
  exact (h2.resolve_left fun h => h hp).2

/-- **Every elementary path of death gives a birth of the proofs.**  Let `F s`, `a ≤ s ≤ b`, be an
elementary path of death of the indices `k` and `k + 1` on the Hausdorff manifold `M`, and let `F a`
be a Morse function.  Then there are functions `G` and `G'` such that `G'` is `G` with a birth of
these indices inserted in a chart and such that paths of Morse functions lead from `F a` to `G'` and
from `F b` to `G`. -/
theorem exists_isBirth_of_isElementaryDeath [T2Space M] {k : ℕ} {a b : ℝ} {F : ℝ → M → ℝ}
    (h : IsElementaryDeath (𝓡 (n + 1)) n k a b F)
    (hm : Canon.IsMorseFunction (𝓡 (n + 1)) (F a)) :
    ∃ (G G' : M → ℝ) (α c : ℝ) (χ : OpenPartialHomeomorph M (Space n)),
      HandleCalculus.IsBirth G G' k α c χ ∧
        (∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) (F a) G' P) ∧
        ∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) (F b) G P := by
  obtain ⟨hk, ha, hb, hF, φ, ψ, h0, hψ, hφ, h1⟩ := h
  set c := F 0 (φ.symm 0)
  have hsm (s : ℝ) (hs : s ∈ Icc a b) : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (F s) := by
    rw [← contMDiffOn_univ]
    exact hF.comp (f := fun x : M => (s, x)) (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun x _ => ⟨hs, mem_univ _⟩
  have hmem {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) :
      s + m * (t - s) ∈ Icc a b :=
    (convex_Icc a b).add_smul_sub_mem hs ht hm
  have hline {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : ContMDiffOn
      ((𝓡 (n + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => F (s + p.2 * (t - s)) p.1)
      (univ ×ˢ Icc (0 : ℝ) 1) :=
    hF.comp (f := fun p : M × ℝ => (s + p.2 * (t - s), p.1)) (((ContDiff.contMDiff (by fun_prop :
      ContDiff ℝ ∞ fun m : ℝ => s + m * (t - s))).comp contMDiff_snd).prodMk
        contMDiff_fst).contMDiffOn fun p hp => ⟨hmem hs ht hp.2, mem_univ _⟩
  have hpath {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : 0 < s * t) :
      ∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) (F s) (F t) P := by
    refine ⟨fun m => F (s + m * (t - s)), ⟨hline hs ht, by simp, by simp⟩, fun m hm' => ?_⟩
    have h2 := hsm _ (hmem hs ht hm')
    refine (Morse.isMorseFunction_iff_allCriticalPointsNondegenerate h2).1 ⟨h2, fun x hx =>
      isNondegenerateCriticalPoint_of_ne hψ h1 hm (hmem hs ht hm') h2 (.inl ?_) hx⟩
    intro h3
    have h4 : 0 < s * (s + m * (t - s)) := by
      have h5 : s ≠ 0 := by rintro rfl; simp at hst
      have h6 : s * (s + m * (t - s)) = (1 - m) * s ^ 2 + m * (s * t) := by ring
      rw [h6]
      rcases hm'.1.eq_or_lt with rfl | h7
      · simp; positivity
      · have := mul_pos h7 hst
        have := mul_nonneg (sub_nonneg.2 hm'.2) (sq_nonneg s)
        linarith
    simp [h3] at h4
  -- the scale
  set w : Fin n → ℝ := Canon.morseSign k
  have hw : ∀ i, w i ^ 2 = 1 := HandleCalculus.morseSign_sq k
  obtain ⟨r, hr, L, hL⟩ := exists_cubic_eq_unfolding (s := w) fun i h => by simpa [h] using hw i
  rw [show Fintype.card {i : Fin n // w i < 0} = k from card_morseSign_neg hk] at hL
  obtain ⟨d, ⟨hdT, hdab⟩, hd⟩ : ∃ d : ℝ, ((∀ p ∈ closedBall (0 : Space n) 128,
      L (scale d p) ∈ φ.target) ∧ r * d ^ 4 < min (-a) b) ∧ d ∈ Ioi (0 : ℝ) := by
    refine (((((isCompact_closedBall (0 : Space n) 128).eventually_forall_of_forall_eventually
      fun p _ => ?_).and ?_).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
    · have h2 : Continuous fun q : ℝ × Space n => L (scale q.1 q.2) :=
        L.toContinuousLinearEquiv.continuous.comp continuous_scale_apply
      refine h2.continuousAt.eventually (φ.open_target.mem_nhds ?_)
      simpa [scale_zero] using h0
    · have h2 : Continuous fun d : ℝ => r * d ^ 4 := by fun_prop
      exact (h2.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds (lt_min (neg_pos.2 ha) hb))
  replace hd : 0 < d := hd
  set t := r * d ^ 4 with ht
  have ht0 : 0 < t := by positivity
  have htI : t ∈ Icc a b := ⟨by linarith, (hdab.trans_le (min_le_right _ _)).le⟩
  have htI' : -t ∈ Icc a b := ⟨by linarith [hdab.trans_le (min_le_left _ _)], by linarith⟩
  -- the chart
  set S : Space n ≃ₜ Space n := scaleHomeomorph hd.ne'
  have hφa : φ.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    φ.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn φ.contMDiffOn_toFun
      φ.contMDiffOn_invFun
  set χ := (φ.toOpenPartialHomeomorph.transHomeomorph
    L.toContinuousLinearEquiv.symm.toHomeomorph).transHomeomorph S
  have hχ : χ ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
    Canon.transHomeomorph_mem_maximalAtlas_of_contDiff
      (Canon.transHomeomorph_mem_maximalAtlas_of_contDiff hφa _
        L.toContinuousLinearEquiv.symm.contDiff L.toContinuousLinearEquiv.contDiff) S
      (scale d⁻¹).contDiff (scale d).contDiff
  have hball : closedBall 0 128 ⊆ χ.target := hdT
  have hχφ (x : M) : L (scale d (χ x)) = φ x := by
    change L (S.symm (S (L.symm (φ x)))) = φ x
    simp
  have hχ0 : χ.symm 0 = φ.symm 0 := by
    change φ.symm (L (scale d 0)) = φ.symm 0
    simp
  have hin {τ : ℝ} (hτ : t * τ ∈ Icc a b) {x : M} (hx : x ∈ χ.source) :
      F (t * τ) x = d ^ 6 * cubic w τ (χ x) + c := by
    rw [(h1 _ hτ).2.1 x hx, ← hχφ, ht, mul_assoc, ← hL, cubic_scale, add_comm]
  -- the family
  set Φ : ℝ → M → ℝ := fun m x => F (-t + m * (t - -t)) x -
    χ.source.indicator (fun x => 2 * d ^ 6 * m * cutoff (χ x) * χ x 0) x with hΦ
  have hΦs {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) {x : M} (hx : x ∈ χ.source) :
      Φ m x = d ^ 6 * height w (1 - m) (χ x) + c := by
    have h2 : -t + m * (t - -t) = t * (2 * m - 1) := by ring
    have h3 := hmem htI' htI hm
    rw [h2] at h3
    simp only [hΦ, indicator_of_mem hx, h2, hin h3 hx, cubic, height, coeff]
    ring
  have hΦ0 : Φ 0 = F (-t) := funext fun x => by simp [hΦ]
  have hΦo (m : ℝ) {x : M} (hx : x ∉ χ.source) : Φ m x = F (-t + m * (t - -t)) x := by
    simp only [hΦ, indicator_of_notMem hx, sub_zero]
  have hbump : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 (n + 1))) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M =>
      χ.source.indicator (fun x => 2 * d ^ 6 * q.1 * cutoff (χ x) * χ x 0) q.2 := by
    refine HandleCalculus.contMDiff_indicator_chart hχ
      (X := fun q => 2 * d ^ 6 * q.1 * cutoff q.2 * q.2 0) (ContDiff.contDiffOn ?_)
      (isCompact_closedBall 0 46) ((closedBall_subset_closedBall (by norm_num)).trans hball)
      fun m p _ hp => ?_
    · have h2 := (contDiff_cutoff (n := n)).comp (contDiff_snd (E := ℝ) (F := Space n))
      have h3 : ContDiff ℝ ∞ fun q : ℝ × Space n => q.2 0 :=
        (EuclideanSpace.proj 0 : Space n →L[ℝ] ℝ).contDiff.comp contDiff_snd
      exact ((contDiff_const.mul contDiff_fst).mul h2).mul h3
    · have h2 : 46 < ‖p‖ := by simpa using hp
      simp [cutoff_eq_zero (n := n) (p := p) (by nlinarith)]
  have hΦm : Published2.Morse.IsMorsePath (𝓡 (n + 1)) (F (-t)) (Φ 1) Φ := by
    have h2 : ContMDiffOn ((𝓡 (n + 1)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : M × ℝ => Φ p.2 p.1)
        (univ ×ˢ Icc (0 : ℝ) 1) :=
      (hline htI' htI).sub (hbump.comp (contMDiff_snd.prodMk contMDiff_fst)).contMDiffOn
    refine ⟨⟨h2, hΦ0, rfl⟩, fun m hm' => ?_⟩
    have h3 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (Φ m) := by
      rw [← contMDiffOn_univ]
      exact h2.comp (f := fun x : M => (x, m)) (contMDiff_id.prodMk contMDiff_const).contMDiffOn
        fun x _ => ⟨mem_univ _, hm'⟩
    have hs := hmem htI' htI hm'
    have hcl : IsClosed (χ.symm '' closedBall 0 128) :=
      ((isCompact_closedBall (0 : Space n) 128).image_of_continuousOn
        (χ.continuousOn_symm.mono hball)).isClosed
    refine (Morse.isMorseFunction_iff_allCriticalPointsNondegenerate h3).1
      (HandleCalculus.isMorseFunction_of_eq_blend hχ h3 hball (f₀ := F (-t + m * (t - -t)))
        (H := height w (1 - m)) (a := d ^ 6) (c := c) (fun x hx => ?_) (fun x hx hc => ?_)
        (by positivity) (fun p hp => ?_) fun p _ hp => ?_)
    · filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
      by_cases hys : y ∈ χ.source
      · have h4 : 128 < ‖χ y‖ := by
          by_contra! h4
          exact hy ⟨χ y, by simpa using h4, χ.left_inv hys⟩
        simp [hΦ, cutoff_eq_zero (n := n) (p := χ y) (by nlinarith)]
      · exact hΦo m hys
    · refine isNondegenerateCriticalPoint_of_ne hψ h1 hm hs (hsm _ hs) (.inr ?_) hc
      rintro rfl
      exact hx ⟨0, by simp, hχ0⟩
    · rw [hΦs hm' (χ.map_target hp), χ.right_inv hp]
    · exact injective_fderiv_fderiv_height hw ⟨by linarith [hm'.2], by linarith [hm'.1]⟩ hp
  obtain ⟨P, hP⟩ := hpath ⟨le_rfl, ha.le.trans hb.le⟩ htI' (by nlinarith)
  obtain ⟨P', hP', -⟩ := hP.exists_trans hΦm
  refine ⟨F t, Φ 1, d ^ 6, c, χ, ⟨hk, by positivity, hχ, hball, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩, ⟨P', hP'⟩, hpath ⟨ha.le.trans hb.le, le_rfl⟩ htI (by positivity)⟩
  · have h2 := hin (τ := 1) (by simpa using htI) hx
    rwa [mul_one, ← flat_eq_cubic] at h2
  · rw [hΦs ⟨zero_le_one, le_rfl⟩ hx, sub_self]
  · rw [hΦo 1 hx]
    congr 1
    ring

/-- The last function of a path of Morse functions is a Morse function. -/
private theorem isMorseFunction_of_isMorsePath {f g : M → ℝ} {P : ℝ → M → ℝ}
    (h : Published2.Morse.IsMorsePath (𝓡 (n + 1)) f g P) :
    Canon.IsMorseFunction (𝓡 (n + 1)) g := by
  have h1 : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ (P 1) := by
    rw [← contMDiffOn_univ]
    exact h.isFunctionPath.1.comp (f := fun x : M => (x, (1 : ℝ)))
      (contMDiff_id.prodMk contMDiff_const).contMDiffOn
      fun x _ => ⟨mem_univ _, zero_le_one, le_rfl⟩
  rw [← h.isFunctionPath.2.2]
  exact (Morse.isMorseFunction_iff_allCriticalPointsNondegenerate h1).2
    (h.nondegenerate 1 ⟨zero_le_one, le_rfl⟩)

/-- **The births of the proofs are the elementary paths of death up to paths of Morse functions.**
Let `f` and `g` be functions on the Hausdorff manifold `M` of dimension `n + 1`.  Paths of Morse
functions lead from `f` and `g` to the two ends of an elementary path of death of the indices `k`
and `k + 1` exactly when such paths lead from `f` and `g` to two functions `G'` and `G` such that
`G'` is `G` with a birth of these indices inserted. -/
theorem exists_isElementaryDeath_iff [T2Space M] {k : ℕ} {f g : M → ℝ} :
    (∃ (a b : ℝ) (F : ℝ → M → ℝ), IsElementaryDeath (𝓡 (n + 1)) n k a b F ∧
      (∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) f (F a) P) ∧
      ∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) g (F b) P) ↔
    ∃ (G G' : M → ℝ) (α c : ℝ) (χ : OpenPartialHomeomorph M (Space n)),
      HandleCalculus.IsBirth G G' k α c χ ∧
      (∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) f G' P) ∧
      ∃ P, Published2.Morse.IsMorsePath (𝓡 (n + 1)) g G P := by
  constructor
  · rintro ⟨a, b, F, h, ⟨P, hP⟩, Q, hQ⟩
    obtain ⟨G, G', α, c, χ, h1, ⟨P', hP'⟩, Q', hQ'⟩ :=
      exists_isBirth_of_isElementaryDeath h (isMorseFunction_of_isMorsePath hP)
    obtain ⟨R, hR, -⟩ := hP.exists_trans hP'
    obtain ⟨S, hS, -⟩ := hQ.exists_trans hQ'
    exact ⟨G, G', α, c, χ, h1, ⟨R, hR⟩, S, hS⟩
  · rintro ⟨G, G', α, c, χ, h, hP, Q, hQ⟩
    obtain ⟨b, -, F, hF, h1, h2⟩ :=
      exists_isElementaryDeath_of_isBirth (isMorseFunction_of_isMorsePath hQ).1 h
    exact ⟨-b, b, F, hF, h1 ▸ hP, Q, h2 ▸ hQ⟩

/-- **In dimension three too the births of the proofs are the elementary paths of death up to paths
of Morse functions.**  The lower index is the number of negative signs. -/
theorem exists_isElementaryDeath_iff_three {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] {k : ℕ}
    {f g : M → ℝ} :
    (∃ (a b : ℝ) (F : ℝ → M → ℝ), IsElementaryDeath (𝓡 3) 2 k a b F ∧
      (∃ P, Published2.Morse.IsMorsePath (𝓡 3) f (F a) P) ∧
      ∃ P, Published2.Morse.IsMorsePath (𝓡 3) g (F b) P) ↔
    ∃ (G G' : M → ℝ) (s s' α c : ℝ) (χ : OpenPartialHomeomorph M Canon.BirthModel.Space),
      Canon.IsBirth G G' s s' α c χ ∧ Fintype.card {i // ![s, s'] i < 0} = k ∧
      (∃ P, Published2.Morse.IsMorsePath (𝓡 3) f G' P) ∧
      ∃ P, Published2.Morse.IsMorsePath (𝓡 3) g G P := by
  constructor
  · intro h
    obtain ⟨G, G', α, c, χ, h, hP, hQ⟩ := (exists_isElementaryDeath_iff (n := 2)).1 h
    have h1 (p : Space 2) : transForm (Canon.morseSign k) p =
        Canon.morseSign k (0 : Fin 2) * p 1 ^ 2 + Canon.morseSign k (1 : Fin 2) * p 2 ^ 2 :=
      Fin.sum_univ_two _
    refine ⟨G, G', Canon.morseSign k (0 : Fin 2), Canon.morseSign k (1 : Fin 2), α, c, χ,
      ⟨HandleCalculus.morseSign_sq k _, HandleCalculus.morseSign_sq k _, h.scale_pos, h.mem_atlas,
        h.closedBall_subset, fun x hx => ?_, fun x hx => ?_, h.eq_outside⟩, ?_, hP, hQ⟩
    · rw [h.eq_flat x hx, flat, h1]
      rfl
    · rw [h.eq_height x hx, height, h1]
      rfl
    · have h2 : ![Canon.morseSign k (0 : Fin 2), Canon.morseSign k (1 : Fin 2)] =
          Canon.morseSign k := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
      rw [h2]
      exact card_morseSign_neg h.le
  · rintro ⟨G, G', s, s', α, c, χ, h, rfl, hP, Q, hQ⟩
    obtain ⟨b, -, F, hF, h1, h2⟩ := exists_isElementaryDeath_of_isBirth_three
      (isMorseFunction_of_isMorsePath (n := 2) hQ).1 h
    exact ⟨-b, b, F, hF, h1 ▸ hP, Q, h2 ▸ hQ⟩

end Published2.Links.BirthDeath
