/-
Moves making a tube in the level below a birth of indices two and three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.FieldBoxes
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.TwoThree.Tube

/-!
# The birth of a tube in the level

In the chart of a birth, which is off the tubes of a node whose cut is the level there, every
graph tube with a slope of constant sign is made by a birth of a split planar unknot followed by
isotopies.

## Main definitions

* `HandleCalculus.Cerf.planarScale τ`: the scalings from `squash` to the identity on the disc.
* `HandleCalculus.Cerf.discFamily f σ`: the straight path from `f` to an affine function.

## Main results

* `HandleCalculus.Cerf.exists_birth_discTube`: the tube is made by a birth and isotopies.
-/

noncomputable section

open Set Filter Metric Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

open BirthModel

/-! ### Scalings of the normal coordinate -/

/-- Convex combinations of the scaling of `squash` and one which is `1` on the unit disc. -/
def planarScale (τ : ℝ) (w : ℂ) : ℝ :=
  (1 - τ) * (√(1 + ‖w‖ ^ 2))⁻¹ + τ * (8 * normalScale w)

theorem contDiff_inv_sqrt_one_add : ContDiff ℝ ∞ fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹ :=
  ((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun w => ne_of_gt (by positivity)).inv
    fun w => (Real.sqrt_pos.2 (by positivity)).ne'

theorem contDiff_planarScale (τ : ℝ) : ContDiff ℝ ∞ (planarScale τ) :=
  (contDiff_const.mul contDiff_inv_sqrt_one_add).add
    (contDiff_const.mul (contDiff_const.mul contDiff_normalScale))

theorem planarScale_pos {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (w : ℂ) : 0 < planarScale τ w := by
  have h1 : 0 < (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
  have h2 : 0 < 8 * normalScale w := mul_pos (by norm_num) (normalScale_pos w)
  exact convex_Ioi (0 : ℝ) h1 h2 (sub_nonneg.2 hτ.2) hτ.1 (sub_add_cancel 1 τ)

theorem rayDeriv_inv_sqrt_pos (w : ℂ) :
    0 < rayDeriv (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) w := by
  set n := ‖w‖ ^ 2
  have hn : (0 : ℝ) < 1 + n := by positivity
  have hr2 : √(1 + n) ^ 2 = 1 + n := Real.sq_sqrt hn.le
  have hl : HasDerivAt (fun t : ℝ => t • w) w 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const w
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2 * n) (2 * n) 1 := by
    simpa using (((hasDerivAt_id (1 : ℝ)).pow 2).mul_const n).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => (√(1 + ‖t • w‖ ^ 2))⁻¹) (-n / √(1 + n) ^ 3) 1 := by
    have e : (fun t : ℝ => (√(1 + ‖t • w‖ ^ 2))⁻¹) = fun t => (√(1 + t ^ 2 * n))⁻¹ :=
      funext fun t => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [e]
    refine ((h1.sqrt (by simp [hn.ne'])).inv (by simp [Real.sqrt_ne_zero', hn])).congr_deriv ?_
    simp only [one_pow, one_mul]
    field_simp
  have h3 := (h2.unique (HasFDerivAt.comp_hasDerivAt_of_eq
    (l := fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) (1 : ℝ)
    (contDiff_inv_sqrt_one_add.differentiable (by simp) w).hasFDerivAt hl (one_smul ℝ w).symm))
  rw [rayDeriv, ← h3]
  show 0 < (√(1 + n))⁻¹ + _
  have hs : 0 < √(1 + n) := Real.sqrt_pos.2 hn
  have e : (√(1 + n))⁻¹ + -n / √(1 + n) ^ 3 = 1 / √(1 + n) ^ 3 := by
    field_simp
    linarith [hr2]
  rw [e]
  positivity

theorem rayDeriv_planarScale_pos {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    0 < rayDeriv (planarScale τ) w := by
  have h1 := (contDiff_inv_sqrt_one_add.differentiable (by simp) w).hasFDerivAt
  have h2 := (contDiff_normalScale.differentiable (by simp) w).hasFDerivAt
  have hD : HasFDerivAt (planarScale τ) _ w :=
    (h1.const_mul (1 - τ)).add ((h2.const_mul 8).const_mul τ)
  have e : rayDeriv (planarScale τ) w = (1 - τ) * rayDeriv (fun w : ℂ => (√(1 + ‖w‖ ^ 2))⁻¹) w +
      τ * (8 * rayDeriv normalScale w) := by
    simp only [rayDeriv, hD.fderiv, add_apply, smul_apply, smul_eq_mul, planarScale]
    ring
  rw [e]
  exact convex_Ioi (0 : ℝ) (rayDeriv_inv_sqrt_pos w)
    (mul_pos (by norm_num) (rayDeriv_normalScale_pos w)) (sub_nonneg.2 hτ.2) hτ.1
    (sub_add_cancel 1 τ)

theorem injective_planarScale {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    Injective (fun w => planarScale τ w • w) ∧
      ∀ w, Injective (fderiv ℝ (fun w => planarScale τ w • w) w) :=
  injective_radial (contDiff_planarScale τ) (planarScale_pos hτ) (rayDeriv_planarScale_pos hτ)

theorem norm_planarScale_smul_lt {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (w : ℂ) :
    ‖planarScale τ w • w‖ < 4 := by
  rw [norm_smul, Real.norm_of_nonneg (planarScale_pos hτ w).le, planarScale, add_mul]
  have h1 : (√(1 + ‖w‖ ^ 2))⁻¹ * ‖w‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 (by positivity)), mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h2 : 8 * normalScale w * ‖w‖ ≤ 2 := by
    have := norm_normalScale_smul_le w
    rw [norm_smul, Real.norm_of_nonneg (normalScale_pos w).le] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hτ.2),
    mul_le_mul_of_nonneg_left h2 hτ.1, hτ.1, hτ.2]

theorem planarScale_zero_smul (w : ℂ) : planarScale 0 w • w = squash w := by
  simp [planarScale, squash]

theorem planarScale_one_smul {w : ℂ} (hw : ‖w‖ ≤ 1) : planarScale 1 w • w = w := by
  rw [planarScale, normalScale_eq hw]
  norm_num

/-- The rotated reflection `v ↦ -exp(i π τ) conj v`. -/
def turnedMirror (τ : ℝ) (v : ℂ) : ℂ :=
  -((Circle.exp (π * τ) : ℂ) * starRingEnd ℂ v)

theorem turnedMirror_zero (v : ℂ) : turnedMirror 0 v = -starRingEnd ℂ v := by simp [turnedMirror]

theorem turnedMirror_one (v : ℂ) : turnedMirror 1 v = starRingEnd ℂ v := by
  simp [turnedMirror, Circle.coe_exp, Complex.exp_pi_mul_I]

theorem norm_turnedMirror (τ : ℝ) (v : ℂ) : ‖turnedMirror τ v‖ = ‖v‖ := by
  rw [turnedMirror, norm_neg, norm_mul, Circle.norm_coe, Complex.norm_conj, one_mul]

theorem injective_comp_turnedMirror (τ : ℝ) {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hi : Injective q)
    (hd : ∀ w, Injective (fderiv ℝ q w)) :
    ContDiff ℝ ∞ (fun w => turnedMirror τ (q w)) ∧ Injective (fun w => turnedMirror τ (q w)) ∧
      ∀ w, Injective (fderiv ℝ (fun w => turnedMirror τ (q w)) w) := by
  let L : ℂ →L[ℝ] ℂ := -((ContinuousLinearMap.mul ℝ ℂ (Circle.exp (π * τ) : ℂ)).comp
    Complex.conjCLE.toContinuousLinearMap)
  have hL : ∀ v, L v = turnedMirror τ v := fun v => by simp [L, turnedMirror]
  have hLi : Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    rw [hL] at hv
    simpa [hv] using (norm_turnedMirror τ v).symm
  have e : (fun w => turnedMirror τ (q w)) = L ∘ q := funext fun w => (hL (q w)).symm
  rw [e]
  refine ⟨L.contDiff.comp hq, hLi.comp hi, fun w => ?_⟩
  rw [fderiv_comp w L.differentiableAt (hq.differentiable (by simp) w), L.fderiv]
  exact hLi.comp (hd w)

theorem smoothTransition_mem (u : ℝ) : smoothTransition u ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩

/-- The path from `squash` to a map which is the identity on the disc. -/
def scalePath (z : ℝ × ℂ) : ℂ := planarScale (smoothTransition z.1) z.2 • z.2

/-- The path from the reflected squashing to a map which is conjugation on the disc. -/
def mirrorPath (z : ℝ × ℂ) : ℂ := turnedMirror (smoothTransition z.1) (scalePath z)

theorem contDiff_scalePath : ContDiff ℝ ∞ scalePath := by
  have hT : ContDiff ℝ ∞ fun z : ℝ × ℂ => smoothTransition z.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  exact (((contDiff_const.sub hT).mul (contDiff_inv_sqrt_one_add.comp contDiff_snd)).add
    (hT.mul (contDiff_const.mul (contDiff_normalScale.comp contDiff_snd)))).smul contDiff_snd

theorem scalePath_zero (w : ℂ) : scalePath (0, w) = squash w := by
  rw [scalePath, smoothTransition.zero, planarScale_zero_smul]

theorem scalePath_one {w : ℂ} (hw : ‖w‖ ≤ 1) : scalePath (1, w) = w := by
  rw [scalePath, smoothTransition.one, planarScale_one_smul hw]

theorem contDiff_mirrorPath : ContDiff ℝ ∞ mirrorPath := by
  have e : mirrorPath = fun z : ℝ × ℂ =>
      -(Complex.exp (((π * smoothTransition z.1 : ℝ) : ℂ) * Complex.I) *
        Complex.conjCLE.toContinuousLinearMap (scalePath z)) :=
    funext fun z => by simp [mirrorPath, turnedMirror, Circle.coe_exp]
  rw [e]
  exact ((((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (smoothTransition.contDiff.comp contDiff_fst))).mul contDiff_const).cexp).mul
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp contDiff_scalePath)).neg

theorem norm_mirrorPath_lt (z : ℝ × ℂ) : ‖mirrorPath z‖ < 4 := by
  rw [mirrorPath, norm_turnedMirror]
  exact norm_planarScale_smul_lt (smoothTransition_mem z.1) z.2

theorem mirrorPath_zero (w : ℂ) : mirrorPath (0, w) = -starRingEnd ℂ (squash w) := by
  rw [mirrorPath, scalePath_zero, smoothTransition.zero, turnedMirror_zero]

theorem mirrorPath_one {w : ℂ} (hw : ‖w‖ ≤ 1) : mirrorPath (1, w) = starRingEnd ℂ w := by
  rw [mirrorPath, scalePath_one hw, smoothTransition.one, turnedMirror_one]

/-- The convex combination of a graph function and an affine one of slope `σ / 8`. -/
def discFamily (f : ℝ × ℂ → ℝ) (σ u : ℝ) (z : ℝ × ℂ) : ℝ :=
  (1 - smoothTransition u) * f z + smoothTransition u * (1 + σ * z.2.re / 8)

/-- The convex combination of the factors `1 / (3200 a)` and `1 / 8`. -/
def familyFactor (u a : ℝ) : ℝ :=
  (1 - smoothTransition u) * (1 / (3200 * a)) + smoothTransition u * (1 / 8)

theorem familyFactor_bounds (u : ℝ) {a : ℝ} (ha : 1 / 20 ≤ a) :
    0 < familyFactor u a ∧ familyFactor u a ≤ 1 := by
  have hpos : 0 < 1 / (3200 * a) := by
    have : 0 < a := lt_of_lt_of_le (by norm_num) ha
    positivity
  have hle : 1 / (3200 * a) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  exact convex_Ioc (0 : ℝ) 1 ⟨hpos, hle⟩ ⟨by norm_num, by norm_num⟩
    (sub_nonneg.2 (smoothTransition_mem u).2) (smoothTransition_mem u).1 (sub_add_cancel 1 _)

theorem discFamily_bounds {f : ℝ × ℂ → ℝ} {σ : ℝ} (hσ : |σ| ≤ 1)
    (hr : ∀ z ∈ discDomain, 1 / 20 ≤ f z ∧ f z < 4) (u : ℝ) {z : ℝ × ℂ} (hz : z ∈ discDomain) :
    1 / 20 ≤ discFamily f σ u z ∧ discFamily f σ u z < 4 := by
  have hre : |σ * z.2.re| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ hσ (abs_nonneg _)
      ((Complex.abs_re_le_norm z.2).trans (mem_ball_zero_iff.1 hz.2).le)
  obtain ⟨h1, h2⟩ := abs_le.1 hre
  exact convex_Ico (1 / 20 : ℝ) 4 (hr z hz) ⟨by linarith, by linarith⟩
    (sub_nonneg.2 (smoothTransition_mem u).2) (smoothTransition_mem u).1 (sub_add_cancel 1 _)

theorem discFamily_fderiv_ne_zero {f : ℝ × ℂ → ℝ} {σ : ℝ} (hσ : σ * σ = 1) (u : ℝ) {z : ℝ × ℂ}
    (hd : DifferentiableAt ℝ f z) (hpos : 0 < σ * fderiv ℝ f z (0, 1)) :
    fderiv ℝ (discFamily f σ u) z (0, 1) ≠ 0 := by
  have hL : HasFDerivAt (discFamily f σ u) _ z := (hd.hasFDerivAt.const_mul _).add
    ((((((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt (x := z)).const_mul
      σ).mul_const (8 : ℝ)⁻¹).const_add 1).const_mul _)
  rw [hL.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    ContinuousLinearMap.coe_snd', Complex.reCLM_apply, Complex.one_re, mul_one]
  intro e
  have h := convex_Ioi (0 : ℝ) hpos (by norm_num : (0 : ℝ) < 1 / 8)
    (sub_nonneg.2 (smoothTransition_mem u).2) (smoothTransition_mem u).1 (sub_add_cancel 1 _)
  have h0 : (1 - smoothTransition u) * (σ * fderiv ℝ f z (0, 1)) +
      smoothTransition u * (1 / 8) = 0 := by
    linear_combination σ * e - smoothTransition u / 8 * hσ
  simp only [mem_Ioi, smul_eq_mul] at h
  linarith

theorem contDiff_discFamily_discPoint {f : ℝ × ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f discDomain)
    (σ : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => discFamily f σ q.1 (discPoint q.2) :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
    ((hf.comp_contDiff contDiff_discPoint discPoint_mem).comp contDiff_snd)).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul (contDiff_const.add
      ((contDiff_const.mul (Complex.reCLM.contDiff.comp
        (contDiff_squash.comp contDiff_snd.snd))).div_const 8)))

theorem contDiff_familyFactor_comp {A : ℝ × ℝ × ℂ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hA0 : ∀ q, A q ≠ 0) : ContDiff ℝ ∞ fun q => familyFactor q.1 (A q) :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul
    (contDiff_const.div (contDiff_const.mul hA)
      fun q => mul_ne_zero (by norm_num) (hA0 q))).add
    ((smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const)

theorem contDiffOn_familyFactor (u : ℝ) : ContDiffOn ℝ ∞ (familyFactor u) (Ioo 0 4) :=
  (contDiffOn_const.mul (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id)
    fun a ha => mul_ne_zero (by norm_num) ha.1.ne')).add contDiffOn_const

theorem discPair_family_zero (f : ℝ × ℂ → ℝ) (σ : ℝ) :
    discPair (discFamily f σ 0) (familyFactor 0) = discPair f fun a => 1 / (3200 * a) := by
  simp [discPair, discFamily, familyFactor, smoothTransition.zero]

theorem discPair_family_one (f : ℝ × ℂ → ℝ) (σ : ℝ) :
    discPair (discFamily f σ 1) (familyFactor 1) =
      planarPair fun w => (⟨σ * (squash w).re, (squash w).im⟩ : ℂ) := by
  simp [discPair, planarPair, discFamily, familyFactor, discPoint, smoothTransition.one,
    div_eq_mul_inv]

/-! ### Moves -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {ψ : OpenPartialHomeomorph M (BirthModel.Space 3)}
  {h : M → ℝ} {α : ℝ} {N : Node M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The old tubes of an extended node. -/
theorem extend_tube_castAdd {k : ℕ} (T : Fin k → ℝ × ℂ → M) (i : Fin N.count) :
    (N.extend h T).tube (Fin.castAdd k i) = N.tube i :=
  Fin.append_left N.tube T i

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The new tubes of an extended node. -/
theorem extend_tube_natAdd {k : ℕ} (T : Fin k → ℝ × ℂ → M) (i : Fin k) :
    (N.extend h T).tube (Fin.natAdd N.count i) = T i :=
  Fin.append_right N.tube T i

omit [IsManifold (𝓡 4) ∞ M] in
/-- A node with a further tube in its level is regular. -/
theorem isRegular_extend (hN : N.IsRegular) (hcut : N.cut = h) {U : Set M}
    (hoff : ∀ i p, N.tube i p ∉ U) {T : ℝ × ℂ → M}
    (hT : IsTubeSystem {x | h x = 0} fun _ : Fin 1 => T) (hU : ∀ p, T p ∈ U) :
    (N.extend h fun _ : Fin 1 => T).IsRegular := by
  subst hcut
  exact ⟨hN.contMDiff_cut, hN.mfderiv_ne_zero,
    hN.isTubeSystem.append hT fun i _ p q e => hoff i p (e ▸ hU q)⟩

/-- An isotopy of the further tube is a move. -/
theorem eqvGen_extend_of_isotopy (hN : N.IsRegular) (hcut : N.cut = h) {U : Set M}
    (hoff : ∀ i p, N.tube i p ∉ U) (H : ℝ → ℝ × ℂ → M)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 q.2)
    (hT : ∀ u, IsTubeSystem {x | h x = 0} fun _ : Fin 1 => H u) (hU : ∀ u p, H u p ∈ U) :
    Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B)
      (N.extend h fun _ : Fin 1 => H 0) (N.extend h fun _ : Fin 1 => H 1) := by
  suffices hI : (N.extend h fun _ : Fin 1 => H 0).IsTubeIsotopy
      (N.extend h fun _ : Fin 1 => H 1) from
    .rel _ _ ⟨⟨isRegular_extend hN hcut hoff (hT 0) (hU 0),
      isRegular_extend hN hcut hoff (hT 1) (hU 1), .inr (.inl hI)⟩, hI⟩
  refine ⟨rfl, rfl, Equiv.refl _, fun u => Fin.append N.tube fun _ => H u, ?_, fun u => ?_, rfl,
    fun i => rfl⟩
  · refine Fin.addCases (fun i => ?_) fun i => ?_
    · simp only [Fin.append_left]
      exact (hN.isTubeSystem.contMDiff i).comp contMDiff_snd
    · simp only [Fin.append_right]
      exact hs
  · subst hcut
    exact hN.isTubeSystem.append (hT u) fun i _ p q e => hoff i p (e ▸ hU u q)

variable (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M) (ht : closedBall 0 128 ⊆ ψ.target)
  (hcut : ∀ x ∈ ψ.source, h x = α * (flat (morseSign 2) (ψ x) + 100000))
  (hN : N.IsRegular) (hNh : N.cut = h) (hoff : ∀ i p, N.tube i p ∉ ψ.source)
include hψ ht

omit [IsManifold (𝓡 4) ∞ M] in
/-- A smooth family of pairs gives a smooth family of tubes. -/
theorem contMDiff_levelTube_family {A B : ℝ × ℝ × ℂ → ℝ} (hA : ContDiff ℝ ∞ A)
    (hB : ContDiff ℝ ∞ B) (hab : ∀ q, 0 < A q ∧ A q < 4 ∧ |B q| < 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ =>
        levelTube ψ (fun p => A (q.1, p)) (fun p => B (q.1, p)) q.2 := by
  have hG : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
      levelPoint (polarPair (fun p => A (q.1, p)) (fun p => B (q.1, p)) q.2) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (Circle.exp q.2.1 : ℂ) := by
      simp only [Circle.coe_exp]
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        contDiff_const).cexp
    exact contDiff_levelPoint.comp (((Complex.ofRealCLM.contDiff.comp hA).mul h1).prodMk hB)
  have hG' := hG.contMDiff
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod] at hG'
  exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp_contMDiff hG' fun q =>
    levelPoint_mem_target ht (polarPair_mem_unknotDomain (fun p => hab (q.1, p)) q.2)

include hcut hN hNh hoff

/-- The planar tube of an immersion which is the identity or the conjugation on the disc is
born. -/
theorem isBirthTwoThree_extend {q : ℂ → ℂ} (hq : ContDiff ℝ ∞ q) (hinj : Injective q)
    (hd : ∀ w, Injective (fderiv ℝ q w)) (hb : ∀ w, ‖q w‖ < 4) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1)
    (hid : ∀ w, ‖w‖ ≤ 1 → q w = ⟨w.re, τ * w.im⟩) :
    N.IsMove (N.extend h fun _ : Fin 1 => levelTube ψ (planarPair q).1 (planarPair q).2) ∧
      N.IsBirthTwoThree
        (N.extend h fun _ : Fin 1 => levelTube ψ (planarPair q).1 (planarPair q).2) := by
  have hT := isTubeSystem_planarLevel hψ ht hcut hq hinj hd hb
  have hpos := planarPair_bounds hb
  suffices hB : N.IsBirthTwoThree
      (N.extend h fun _ : Fin 1 => levelTube ψ (planarPair q).1 (planarPair q).2) from
    ⟨⟨hN, isRegular_extend hN hNh hoff hT fun p => levelTube_mem_source ht hpos p,
      .inr (.inr (.inr (.inr (.inr hB))))⟩, hB⟩
  let R : (ℂ × ℝ) →L[ℝ] ℂ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℂ ℝ).prod (τ • ContinuousLinearMap.snd ℝ ℂ ℝ)
  have hRR : ∀ η, R (R η) = η := fun η => by rcases hτ with rfl | rfl <;> simp [R]
  have hmem : ∀ η ∈ unknotDomain, levelPoint (R η) ∈ ψ.target := fun η hη =>
    levelPoint_mem_target ht (by
      refine ⟨hη.1, ?_⟩
      rcases hτ with rfl | rfl <;> simpa [R] using hη.2)
  refine ⟨?_, ?_, (Equiv.sumCongr (Equiv.refl _) finOneEquiv.symm).trans finSumFinEquiv,
    fun η => ψ.symm (levelPoint (R η)), ?_, ?_, fun η hη => ?_, fun η hη => ?_, fun k => ?_,
    fun k => ?_, fun s w hw => ?_⟩
  · subst hNh; rfl
  · subst hNh; rfl
  · exact (contMDiffOn_symm_of_mem_maximalAtlas hψ).comp
      (contDiff_levelPoint.comp R.contDiff).contMDiff.contMDiffOn hmem
  · intro η hη η' hη' e
    have e' := congrArg levelCoord (ψ.symm.injOn (hmem η hη) (hmem η' hη') e)
    rw [levelCoord_levelPoint, levelCoord_levelPoint] at e'
    rw [← hRR η, e', hRR]
  · have hl := isLocalDiffeomorphAt_symm_of_mem_maximalAtlas hψ (hmem η hη)
    rw [show (fun η => ψ.symm (levelPoint (R η))) = ψ.symm ∘ (levelPoint ∘ R) from rfl,
      mfderiv_comp η (hl.mdifferentiableAt (by simp))
        ((contDiff_levelPoint.comp R.contDiff).contMDiff.mdifferentiable (by simp) η),
      mfderiv_eq_fderiv,
      fderiv_comp η (contDiff_levelPoint.differentiable (by simp) _) R.differentiableAt, R.fderiv]
    exact (hl.mfderivToContinuousLinearEquiv (by simp)).injective.comp
      ((fderiv_levelPoint_injective _).comp (LeftInverse.injective hRR))
  · show N.cut _ = 0
    rw [hNh, hcut _ (ψ.map_target (hmem η hη)), ψ.right_inv (hmem η hη), flat_levelPoint]
    ring
  · refine disjoint_left.2 ?_
    rintro _ ⟨η, hη, rfl⟩ ⟨p, -, e⟩
    exact hoff k p (e ▸ ψ.map_target (hmem η hη))
  · exact extend_tube_castAdd _ k
  · exact (congrFun (extend_tube_natAdd _ (0 : Fin 1)) (s, w)).trans
      (by
        rw [levelTube, polarPair_planarPair, hid w hw]
        simp [R, planarTube, mul_div_assoc])

/-- An isotopy between two planar tubes. -/
theorem eqvGen_planar {Q : ℝ × ℂ → ℂ} (hQ : ContDiff ℝ ∞ Q)
    (hQi : ∀ u, Injective fun w => Q (u, w))
    (hQd : ∀ u w, Injective (fderiv ℝ (fun w => Q (u, w)) w)) (hQb : ∀ z, ‖Q z‖ < 4) :
    Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B)
      (N.extend h fun _ : Fin 1 =>
        levelTube ψ (planarPair fun w => Q (0, w)).1 (planarPair fun w => Q (0, w)).2)
      (N.extend h fun _ : Fin 1 =>
        levelTube ψ (planarPair fun w => Q (1, w)).1 (planarPair fun w => Q (1, w)).2) := by
  have hre : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => 1 + (Q (q.1, q.2.2)).re / 8 :=
    contDiff_const.add ((Complex.reCLM.contDiff.comp
      (hQ.comp (contDiff_fst.prodMk contDiff_snd.snd))).div_const 8)
  have him : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ => (Q (q.1, q.2.2)).im / 8 :=
    (Complex.imCLM.contDiff.comp
      (hQ.comp (contDiff_fst.prodMk contDiff_snd.snd))).div_const 8
  have hab : ∀ q : ℝ × ℝ × ℂ, 0 < 1 + (Q (q.1, q.2.2)).re / 8 ∧
      1 + (Q (q.1, q.2.2)).re / 8 < 4 ∧ |(Q (q.1, q.2.2)).im / 8| < 1 := fun q => by
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hQb (q.1, q.2.2)))
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt (hQb (q.1, q.2.2)))
    simp only [abs_lt]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hfam := contMDiff_levelTube_family hψ ht hre him hab
  have hts : ∀ u, IsTubeSystem {x | h x = 0} fun _ : Fin 1 =>
      levelTube ψ (fun p => 1 + (Q (u, p.2)).re / 8) (fun p => (Q (u, p.2)).im / 8) := fun u =>
    isTubeSystem_planarLevel hψ ht hcut (q := fun w => Q (u, w))
      (hQ.comp (contDiff_const.prodMk contDiff_id)) (hQi u) (hQd u) fun w => hQb _
  have hsrc : ∀ u p,
      levelTube ψ (fun p => 1 + (Q (u, p.2)).re / 8) (fun p => (Q (u, p.2)).im / 8) p ∈
        ψ.source := fun u p => levelTube_mem_source ht (fun p => hab (u, p)) p
  exact eqvGen_extend_of_isotopy hN hNh hoff
    (fun u => levelTube ψ (fun p => 1 + (Q (u, p.2)).re / 8) (fun p => (Q (u, p.2)).im / 8))
    hfam hts hsrc

/-- The squashed planar tube is made by moves. -/
theorem exists_birth_squash :
    ∃ A, N.IsMove A ∧ N.IsBirthTwoThree A ∧
      Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) A
        (N.extend h fun _ : Fin 1 => levelTube ψ (planarPair squash).1 (planarPair squash).2) := by
  have h1 := eqvGen_planar hψ ht hcut hN hNh hoff contDiff_scalePath
    (fun u => (injective_planarScale (smoothTransition_mem u)).1)
    (fun u => (injective_planarScale (smoothTransition_mem u)).2)
    fun z => norm_planarScale_smul_lt (smoothTransition_mem z.1) z.2
  have e0 : (fun w => scalePath (0, w)) = squash := funext scalePath_zero
  rw [e0] at h1
  obtain ⟨hmv, hB⟩ := isBirthTwoThree_extend hψ ht hcut hN hNh hoff
    (contDiff_scalePath.comp (contDiff_const.prodMk contDiff_id))
    (injective_planarScale (smoothTransition_mem 1)).1
    (injective_planarScale (smoothTransition_mem 1)).2
    (fun w => norm_planarScale_smul_lt (smoothTransition_mem 1) w) (.inl rfl)
    fun w hw => (scalePath_one hw).trans (Complex.ext rfl (one_mul _).symm)
  exact ⟨_, hmv, hB, h1.symm _ _⟩

/-- The reflected squashed planar tube is made by moves. -/
theorem exists_birth_reflected :
    ∃ A, N.IsMove A ∧ N.IsBirthTwoThree A ∧
      Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) A
        (N.extend h fun _ : Fin 1 => levelTube ψ (planarPair fun w => -starRingEnd ℂ (squash w)).1
          (planarPair fun w => -starRingEnd ℂ (squash w)).2) := by
  have hQ' := fun u => injective_comp_turnedMirror (smoothTransition u)
    ((contDiff_planarScale (smoothTransition u)).smul contDiff_id)
    (injective_planarScale (smoothTransition_mem u)).1
    (injective_planarScale (smoothTransition_mem u)).2
  have h1 := eqvGen_planar hψ ht hcut hN hNh hoff contDiff_mirrorPath
    (fun u => (hQ' u).2.1) (fun u => (hQ' u).2.2) norm_mirrorPath_lt
  rw [show (fun w => mirrorPath (0, w)) = fun w => -starRingEnd ℂ (squash w) from
    funext mirrorPath_zero] at h1
  obtain ⟨hmv, hB⟩ := isBirthTwoThree_extend hψ ht hcut hN hNh hoff
    (contDiff_mirrorPath.comp (contDiff_const.prodMk contDiff_id)) (hQ' 1).2.1 (hQ' 1).2.2
    (fun w => norm_mirrorPath_lt _) (.inr rfl)
    fun w hw => (mirrorPath_one hw).trans (Complex.ext (by simp) (by simp))
  exact ⟨_, hmv, hB, h1.symm _ _⟩

/-- A graph tube with a slope of constant sign is made by moves. -/
theorem exists_birth_discTube {f : ℝ × ℂ → ℝ} (hf : ContDiffOn ℝ ∞ f discDomain)
    (hr : ∀ z ∈ discDomain, 1 / 20 ≤ f z ∧ f z < 4)
    (hper : ∀ s, ∀ v ∈ ball (0 : ℂ) 1, f (s + 2 * π, v) = f (s, v))
    (hmono : ∀ z ∈ discDomain, fderiv ℝ f z (0, 1) ≠ 0) :
    ∃ A, N.IsMove A ∧ N.IsBirthTwoThree A ∧
      Relation.EqvGen (fun A B : Node M => A.IsMove B ∧ A.IsTubeIsotopy B) A
        (N.extend h fun _ : Fin 1 => levelTube ψ
          (discPair f fun a => 1 / (3200 * a)).1 (discPair f fun a => 1 / (3200 * a)).2) := by
  have hfd : ∀ z ∈ discDomain, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (isOpen_discDomain.mem_nhds hz)).differentiableAt (by simp)
  obtain ⟨σ, hσ, hsign⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ z ∈ discDomain, 0 < σ * fderiv ℝ f z (0, 1) := by
    have hc : ContinuousOn (fun z => fderiv ℝ f z (0, 1)) discDomain :=
      (hf.continuousOn_fderiv_of_isOpen isOpen_discDomain (by simp)).clm_apply continuousOn_const
    have hpre : IsPreconnected discDomain :=
      isPreconnected_univ.prod (convex_ball (0 : ℂ) 1).isPreconnected
    have hz₀ : ((0 : ℝ), (0 : ℂ)) ∈ discDomain := ⟨mem_univ _, mem_ball_self one_pos⟩
    rcases (hmono _ hz₀).lt_or_gt with h0 | h0
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      by_contra! hle
      obtain ⟨y, hy, e⟩ := hpre.intermediate_value hz₀ hz hc
        (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.le, by linarith⟩)
      exact hmono y hy e
    · refine ⟨1, .inl rfl, fun z hz => ?_⟩
      by_contra! hle
      obtain ⟨y, hy, e⟩ := hpre.intermediate_value hz hz₀ hc
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, h0.le⟩)
      exact hmono y hy e
  have hσ1 : |σ| ≤ 1 := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hr' : ∀ u, ∀ z ∈ discDomain, 0 < discFamily f σ u z ∧ discFamily f σ u z < 4 ∧
      0 < familyFactor u (discFamily f σ u z) ∧ familyFactor u (discFamily f σ u z) ≤ 1 :=
    fun u z hz => by
      have h1 := discFamily_bounds hσ1 hr u hz
      exact ⟨lt_of_lt_of_le (by norm_num) h1.1, h1.2, familyFactor_bounds u h1.1⟩
  have hA := contDiff_discFamily_discPoint hf σ
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℂ =>
      (squash q.2.2).im * familyFactor q.1 (discFamily f σ q.1 (discPoint q.2)) :=
    (Complex.imCLM.contDiff.comp (contDiff_squash.comp contDiff_snd.snd)).mul
      (contDiff_familyFactor_comp hA fun q => (hr' q.1 _ (discPoint_mem q.2)).1.ne')
  have hfam := contMDiff_levelTube_family hψ ht
    (A := fun q => discFamily f σ q.1 (discPoint q.2))
    (B := fun q => (squash q.2.2).im * familyFactor q.1 (discFamily f σ q.1 (discPoint q.2)))
    hA hB (fun q => discPair_bounds (hr' q.1) q.2)
  have hts : ∀ u, IsTubeSystem {x | h x = 0} fun _ : Fin 1 =>
      levelTube ψ (discPair (discFamily f σ u) (familyFactor u)).1
        (discPair (discFamily f σ u) (familyFactor u)).2 := fun u =>
    isTubeSystem_discTube hψ ht hcut ((contDiffOn_const.mul hf).add (contDiff_const.mul
      (contDiff_const.add ((contDiff_const.mul (Complex.reCLM.contDiff.comp
        contDiff_snd)).div_const 8))).contDiffOn) (contDiffOn_familyFactor u) (hr' u)
      (fun s v hv => by simp only [discFamily, hper s v hv])
      fun z hz => discFamily_fderiv_ne_zero hσ2 u (hfd z hz) (hsign z hz)
  have hiso := eqvGen_extend_of_isotopy hN hNh hoff
    (fun u => levelTube ψ (discPair (discFamily f σ u) (familyFactor u)).1
      (discPair (discFamily f σ u) (familyFactor u)).2) hfam hts
    fun u p => levelTube_mem_source ht (fun p => discPair_bounds (hr' u) p) p
  simp only [discPair_family_zero, discPair_family_one] at hiso
  rcases hσ with rfl | rfl
  · rw [show (fun w => (⟨1 * (squash w).re, (squash w).im⟩ : ℂ)) = squash from
      funext fun w => Complex.ext (one_mul _) rfl] at hiso
    obtain ⟨A, hmv, hB, hA⟩ := exists_birth_squash hψ ht hcut hN hNh hoff
    exact ⟨A, hmv, hB, hA.trans _ _ _ (hiso.symm _ _)⟩
  · rw [show (fun w => (⟨-1 * (squash w).re, (squash w).im⟩ : ℂ)) =
      fun w => -starRingEnd ℂ (squash w) from funext fun w => Complex.ext (by simp) (by simp)]
      at hiso
    obtain ⟨A, hmv, hB, hA⟩ := exists_birth_reflected hψ ht hcut hN hNh hoff
    exact ⟨A, hmv, hB, hA.trans _ _ _ (hiso.symm _ _)⟩

end HandleCalculus.Cerf

end
