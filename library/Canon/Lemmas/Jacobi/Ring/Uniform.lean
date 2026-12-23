/-
Uniform bounds on the configuration integrals of a thin ring.
-/
import Canon.Lemmas.FloerAnalysis.EN.AreaFormula
import Canon.Lemmas.Jacobi.Invariance.Coordinates
import Canon.Lemmas.Jacobi.Ring.BoxIntegral
import Canon.Lemmas.Jacobi.Ring.Cover
import Canon.Lemmas.Jacobi.Ring.Pullback

/-!
# Uniform bounds on the integrals of a thin ring

On a sector the density at the distance `ε` times the Jacobian is bounded by a constant times one
plus the quotients `e / ρ`, where `e` is the ratio of `ε` to the last larger scale and `ρ` one of
the ratios from scale one to `ε`.  So the absolute integrals are bounded uniformly in `ε`.  The
configurations with two points at a distance much smaller than `ε` or between `M ε` and `δ`, or
with a far point, have two small coordinates, so they carry little.

## Main definitions

* `Jacobi.ThinRing.badSet`: configurations away from the two scales.

## Main results

* `Jacobi.ThinRing.exists_uniform_bounds`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config configBasis pairForm pair_involutive mem_iff_pair_notMem)
open Invariance (configVec)

variable (R : RingData) {t s : ℕ}

/-- The configurations at parameters in one period with distinct points. -/
def tupleSet (t s : ℕ) (ε : ℝ) : Set (Config t s) :=
  {c | (∀ l, c.1 l ∈ Ico (0 : ℝ) (2 * Real.pi)) ∧
    Function.Injective (Diagram.knotPosition (ringCurve R ε) c)}

/-- The configurations with a distance much less than `ε` or between `M ε` and `δ`, or with a
point far away. -/
def badSet (t s : ℕ) (ε δ M : ℝ) : Set (Config t s) :=
  {c | (∃ v w, v ≠ w ∧
      (M * ‖Diagram.knotPosition (ringCurve R ε) c v -
          Diagram.knotPosition (ringCurve R ε) c w‖ < ε ∨
        (M * ε < ‖Diagram.knotPosition (ringCurve R ε) c v -
            Diagram.knotPosition (ringCurve R ε) c w‖ ∧
          ‖Diagram.knotPosition (ringCurve R ε) c v -
            Diagram.knotPosition (ringCurve R ε) c w‖ < δ))) ∨
    ∃ v, 1 < δ * ‖Diagram.knotPosition (ringCurve R ε) c v‖}

variable {R}

/-- A product of positive numbers below a power has a small factor. -/
theorem exists_lt_of_prod_lt {ι : Type*} {u : Finset ι} {f : ι → ℝ} {η : ℝ} {N : ℕ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hN : u.card ≤ N) (h : ∏ i ∈ u, f i < η ^ N) :
    ∃ i ∈ u, f i < η := by
  by_contra hne
  simp only [not_exists, not_and, not_lt] at hne
  have h1 : η ^ u.card ≤ ∏ i ∈ u, f i := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => hη.le) hne
  linarith [pow_le_pow_of_le_one hη.le hη1 hN]

namespace Sector

variable (S : Sector t s R.laps)

/-- A coordinate is at most the norm. -/
theorem abs_configVec_le {p : Config t s} {B : ℝ} (hp : ‖p‖ ≤ B)
    (i : HalfEdge (Fin t) (Fin s)) : |configVec p i| ≤ B := by
  rcases i with ⟨i, j⟩ | l
  · rw [Invariance.configVec_inl, ← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le _ _).trans (norm_le_pi_norm p.2 i)).trans ((norm_snd_le p).trans hp)
  · rw [Invariance.configVec_inr, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm p.1 l).trans ((norm_fst_le p).trans hp)

/-- The half-edge that carries the coordinate of a place. -/
def halfEdgeAt (k : Fin (t + s)) : HalfEdge (Fin t) (Fin s) :=
  Sum.elim (fun v => Sum.inl (v, S.face v)) Sum.inr (S.order k)

theorem halfEdgeAt_injective : Function.Injective S.halfEdgeAt := fun i j h => by
  apply S.order.injective
  unfold halfEdgeAt at h
  cases hi : S.order i <;> cases hj : S.order j <;> simp_all

theorem ratioAt_eq (p : Config t s) {k : ℕ} (hk : k < t + s) :
    S.ratioAt p k = configVec p (S.halfEdgeAt ⟨k, hk⟩) := by
  rw [ratioAt, dif_pos hk, halfEdgeAt]
  cases S.order ⟨k, hk⟩ <;> rfl

/-- The coordinates with the distance `ε`. -/
def lift (ε : ℝ) (p : Config t s) : Coord t s := (p, ε / S.midProduct p)

theorem continuous_midProduct : Continuous S.midProduct := by
  refine continuous_finsetProd _ fun l _ => ?_
  exact (S.contDiff_ratioAt l).continuous.comp (continuous_id.prodMk continuous_const (f := id)
    (g := fun _ => (0 : ℝ)))

theorem measurable_lift (ε : ℝ) : Measurable (S.lift ε) :=
  measurable_id.prodMk (measurable_const.div S.continuous_midProduct.measurable)

variable {S}

theorem midProduct_pos (hS : S.Valid) {y : Coord t s} (hy : y ∈ S.positiveSet) :
    0 < S.midProduct y.1 :=
  Finset.prod_pos fun l hl => by
    rw [Finset.mem_Ico] at hl
    exact ratioAt_pos hy (by have := hS.one_le_cut; omega) hl.2

theorem eps_lift (hS : S.Valid) {ε : ℝ} {p : Config t s} (hp : S.lift ε p ∈ S.positiveSet) :
    S.eps (S.lift ε p) = ε :=
  div_mul_cancel₀ _ (midProduct_pos hS hp).ne'

/-- The coordinates of a configuration at the distance `ε`. -/
theorem lift_coordinates (hS : S.Valid) {ε : ℝ} (hε : 0 < ε) {c : Config t s}
    (hc : S.Region ε c) :
    S.lift ε (S.coordinates R ε c).1 = S.coordinates R ε c := by
  have h := S.eps_coordinates hS c hc.size_pos
  have hm := (midProduct_pos hS (coordinates_mem_positiveSet hS hε hc)).ne'
  refine Prod.ext rfl ?_
  rw [eps] at h
  exact (div_eq_iff hm).2 h.symm

/-- From the scale `ε` on the scales are `ε` times products of ratios. -/
theorem small_eq_eps_mul (hS : S.Valid) (y : Coord t s) {k : ℕ}
    (hk : (S.pinFrom : ℕ) ≤ k) :
    S.small y k = S.eps y * ∏ l ∈ Finset.Ico (S.pinTo : ℕ) (k + 1), S.ratioAt y.1 l := by
  have := hS.cut_le
  have := hS.pinFrom_le
  rw [small, ← Finset.prod_Ico_consecutive (m := (S.cut : ℕ)) (n := (S.pinFrom : ℕ))
    (k := k + 1) _ (by omega) (by omega), eps, midProduct, mul_comm y.2, mul_assoc]
  congr 1
  · refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_Ico] at hl
    rw [factor, if_neg (by omega), if_neg (fun h => by have := h.1; omega), one_mul]
  · unfold factor
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)]
    congr 1
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_Ico, Pinned, not_and, not_lt]
    omega

/-- The quotients that bound the density on a sector. -/
def quotients (S : Sector t s R.laps) (ε : ℝ) (p : Config t s) : ℝ :=
  ∑ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ), (S.lift ε p).2 / S.ratioAt p k

/-- **The density on a sector.** -/
theorem exists_pullback_bound (hS : S.Valid) (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) {B b : ℝ} (hb : 0 < b)
    (σ : HalfEdge (Fin t) (Fin s) → Fin (t + s)) (hσ : ∀ h, (σ h : ℕ) ≠ 0)
    (G : HalfEdge (Fin t) (Fin s) → Coord t s → Space) (hGc : ∀ h, ContDiff ℝ 1 (G h))
    (hG : ∀ h, ∀ y ∈ S.positiveSet,
      S.chartPoint R y (S.order.symm (Diagram.vertexOf (D.pair h))) -
        S.chartPoint R y (S.order.symm (Diagram.vertexOf h)) = S.scale y (σ h) • G h y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∀ p, S.lift ε p ∈ S.positiveSet → ‖S.lift ε p‖ ≤ B →
      (∀ h, b ≤ ‖G h (S.lift ε p)‖) →
        DifferentiableAt ℝ (fun q => S.chart R (S.lift ε q)) p ∧
        |(fderiv ℝ (fun q => S.chart R (S.lift ε q)) p).det| *
          |D.knotConfigurationDensity T (ringCurve R ε) (S.chart R (S.lift ε p))| ≤
            C * (1 + S.quotients ε p) := by
  classical
  -- the form on the two kinds of vectors
  set F : (HalfEdge (Fin t) (Fin s) → Coord t s) → Coord t s → ℝ := fun w y =>
    ((2 : ℝ) ^ T.card)⁻¹ * pairForm (pair_involutive D) (mem_iff_pair_notMem hT) (fun h => G h y)
      (fun h => (fderiv ℝ (G h) y : Coord t s →ₗ[ℝ] Space)) w with hF
  set K : Set (Coord t s) := Metric.closedBall 0 B ∩ {y | ∀ h, b ≤ ‖G h y‖} with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun h => isClosed_le continuous_const (hGc h).continuous.norm)
  have hFc : ∀ w, ContinuousOn (F w) K := fun w => by
    have hterm : ∀ (h : HalfEdge (Fin t) (Fin s)) (u v : Coord t s), ContinuousOn
        (fun y => Manifold.solidAngleForm (G h y)
          ![fderiv ℝ (G h) y u, fderiv ℝ (G h) y v]) K := by
      intro h u v
      simp only [Convergence.solidAngleForm_apply]
      have hd : ∀ u, Continuous fun y => fderiv ℝ (G h) y u := fun u =>
        ((hGc h).continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact ((continuousOn_const.mul ((hGc h).continuous.norm.pow 3).continuousOn).inv₀
        fun y hy => (mul_pos (by positivity : (0 : ℝ) < 4 * Real.pi)
          (pow_pos (hb.trans_le (hy.2 h)) 3)).ne').mul
        (Convergence.continuous_spaceVolume (hGc h).continuous (hd u) (hd v)).continuousOn
    simp only [hF, Convergence.pairForm_apply]
    exact continuousOn_const.mul (continuousOn_finsetSum _ fun π _ =>
      continuousOn_const.mul (continuousOn_finsetProd _ fun h _ => hterm h _ _))
  set u : HalfEdge (Fin t) (Fin s) → Coord t s := fun a => (configBasis a, 0)
  obtain ⟨C₀, hC₀⟩ := hKc.exists_bound_of_continuousOn (hFc u)
  choose C₁ hC₁ using fun a =>
    hKc.exists_bound_of_continuousOn (hFc (Function.update u a (0, 1)))
  refine ⟨|C₀| + ∑ a, |C₁ a|, add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun a _ =>
    abs_nonneg _), fun ε hε p hp hpB hpb => ?_⟩
  set y := S.lift ε p with hy
  have hyK : y ∈ K := ⟨mem_closedBall_zero_iff.2 hpB, hpb⟩
  have hm : 0 < S.midProduct p := midProduct_pos hS hp
  -- the derivative of the distance coordinate
  have hlt : ∀ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ), k < t + s := fun k hk => by
    have := S.pinFrom.is_le
    rw [Finset.mem_Ico] at hk
    omega
  set dρ : ℕ → (Config t s →L[ℝ] ℝ) := fun k => if h : k < t + s then
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ)
      (S.halfEdgeAt ⟨k, h⟩)).comp (configVec (t := t) (s := s) : Config t s →L[ℝ] _) else 0
  have hdρ : ∀ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ),
      HasFDerivAt (fun q => S.ratioAt q k) (dρ k) p := fun k hk => by
    have e : (fun q => S.ratioAt q k) = dρ k := funext fun q => by
      simp [dρ, S.ratioAt_eq q (hlt k hk), hlt k hk]
    rw [e]
    exact (dρ k).hasFDerivAt
  have hmid := HasFDerivAt.finsetProd (fun k hk => hdρ k hk)
  set dm : Config t s →L[ℝ] ℝ := ∑ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ),
    (∏ l ∈ (Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)).erase k, S.ratioAt p l) • dρ k
  set dl : Config t s →L[ℝ] ℝ := (-(ε / S.midProduct p ^ 2)) • dm
  have hlift : HasFDerivAt (S.lift ε) ((ContinuousLinearMap.id ℝ _).prod dl) p := by
    refine (hasFDerivAt_id p).prodMk ?_
    have h : HasFDerivAt S.midProduct dm p := hmid
    have h' := ((hasDerivAt_inv hm.ne').comp_hasFDerivAt p h).const_mul ε
    refine (h'.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    · rw [smul_smul]
      congr 1
      ring
    · simp [div_eq_mul_inv]
  have hchart := (differentiableAt_chart hS hp).hasFDerivAt.comp p hlift
  refine ⟨hchart.differentiableAt, ?_⟩
  have hkey := det_mul_density (contDiff_ringCurve R ε) D hT hchart.differentiableAt.hasFDerivAt
    (σ := fun h q => S.scale (S.lift ε q) (σ h))
    (fun h => DifferentiableAt.comp (g := fun q => S.scale q (σ h)) p
      (differentiableAt_scale hS hp (Nat.one_le_iff_ne_zero.2 (hσ h))) hlift.differentiableAt)
    (fun h => scale_pos hS hp (Nat.one_le_iff_ne_zero.2 (hσ h)) (σ h).isLt)
    (G := fun h q => G h (S.lift ε q))
    (fun h => ((hGc h).differentiable one_ne_zero y).hasFDerivAt.comp p hlift)
    (fun h => by
      filter_upwards [hlift.continuousAt.preimage_mem_nhds (S.isOpen_positiveSet.mem_nhds hp)]
        with q hq
      rw [← hG h (S.lift ε q) hq, ← S.knotPosition_chart, ← S.knotPosition_chart,
        eps_lift hS hq, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl)
  rw [← abs_mul]
  refine (le_of_eq (congrArg abs hkey)).trans ?_
  -- the form on the moved basis
  set f : Coord t s [⋀^HalfEdge (Fin t) (Fin s)]→ₗ[ℝ] ℝ :=
    pairForm (pair_involutive D) (mem_iff_pair_notMem hT) (fun h => G h y)
      (fun h => (fderiv ℝ (G h) y : Coord t s →ₗ[ℝ] Space))
  have hmoved : pairForm (pair_involutive D) (mem_iff_pair_notMem hT)
      (fun h => G h (S.lift ε p))
      (fun h => (((fderiv ℝ (G h) y).comp ((ContinuousLinearMap.id ℝ _).prod dl) :
        Config t s →L[ℝ] Space) : Config t s →ₗ[ℝ] Space)) configBasis =
      f (fun a => u a + dl (configBasis a) • ((0 : Config t s), (1 : ℝ))) := by
    simp only [f, Convergence.pairForm_apply, u]
    simp [hy]
  rw [hmoved, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ T.card)⁻¹)]
  refine (mul_le_mul_of_nonneg_left
    (abs_apply_add_smul_le f u (fun a => dl (configBasis a)) _) (by positivity)).trans ?_
  have h0 : ((2 : ℝ) ^ T.card)⁻¹ * |f u| ≤ |C₀| := by
    have := hC₀ y hyK
    rw [Real.norm_eq_abs, hF, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < _⁻¹)] at this
    exact this.trans (le_abs_self _)
  have h1 : ∀ a, ((2 : ℝ) ^ T.card)⁻¹ * |f (Function.update u a (0, 1))| ≤ |C₁ a| := fun a => by
    have := hC₁ a y hyK
    rw [Real.norm_eq_abs, hF, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < _⁻¹)] at this
    exact this.trans (le_abs_self _)
  have hρ : ∀ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ), 0 < S.ratioAt p k := fun k hk => by
    rw [Finset.mem_Ico] at hk
    exact ratioAt_pos hp (by have := hS.one_le_cut; omega) hk.2
  have hdl : ∀ a, |dl (configBasis a)| ≤ S.quotients ε p := fun a => by
    simp only [dl, dm, smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have he : |dρ k (configBasis a)| ≤ 1 := by
      simp only [dρ, dif_pos (hlt k hk)]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearEquiv.coe_coe, Invariance.configVec_configBasis, Pi.single_apply]
      split_ifs <;> simp
    rw [abs_mul, abs_mul, abs_neg]
    calc _ ≤ |ε / S.midProduct p ^ 2| *
          (|∏ l ∈ (Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)).erase k, S.ratioAt p l| * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (abs_nonneg _)
      _ = (S.lift ε p).2 / S.ratioAt p k := by
          have hk0 := hρ k hk
          have hprod := Finset.mul_prod_erase _ (fun l => S.ratioAt p l) hk
          have hpos : 0 < ∏ l ∈ (Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)).erase k,
              S.ratioAt p l := Finset.prod_pos fun l hl => hρ l (Finset.mem_of_mem_erase hl)
          simp only [lift, midProduct] at hprod ⊢
          rw [← hprod, mul_one, abs_of_pos hpos, abs_of_pos (by positivity)]
          field_simp
  have hq : 0 ≤ S.quotients ε p :=
    Finset.sum_nonneg fun k hk => div_nonneg hp.1.le (hρ k hk).le
  rw [mul_add, Finset.mul_sum, mul_add, mul_one, add_mul, Finset.sum_mul]
  have hsum : ∑ a, ((2 : ℝ) ^ T.card)⁻¹ *
      (|dl (configBasis a)| * |f (Function.update u a ((0 : Config t s), (1 : ℝ)))|) ≤
        ∑ a, |C₁ a| * S.quotients ε p := Finset.sum_le_sum fun a _ => by
    rw [mul_left_comm, mul_comm]
    exact mul_le_mul (h1 a) (hdl a) (abs_nonneg _) (abs_nonneg _)
  have := Finset.sum_nonneg (s := Finset.univ) fun a (_ : a ∈ _) => abs_nonneg (C₁ a)
  nlinarith [mul_nonneg (abs_nonneg C₀) hq]

/-- The sum of the bound over a set of parameters where one of the free coordinates is small. -/
theorem lintegral_quotient_le_of_small (hS : S.Valid) {k : ℕ}
    (hk : k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)) {B ε η : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hη : 0 < η) {A : Set (Config t s)}
    (hA : ∀ p ∈ A, S.lift ε p ∈ S.positiveSet ∧ ‖S.lift ε p‖ ≤ B ∧
      ((S.lift ε p).2 < η ∨ ∃ m, ∃ hm : m < t + s, m ≠ k ∧
        configVec p (S.halfEdgeAt ⟨m, hm⟩) ∈ Ioc 0 η)) :
    ∫⁻ p in A, ENNReal.ofReal ((S.lift ε p).2 / S.ratioAt p k) ≤
      ENNReal.ofReal ((1 + B * Fintype.card (Fin (t + s))) * η *
        (2 * B + 1) ^ Fintype.card (HalfEdge (Fin t) (Fin s))) := by
  classical
  have hkN : k < t + s := by
    have := S.pinFrom.is_le
    rw [Finset.mem_Ico] at hk
    omega
  set a := S.halfEdgeAt ⟨k, hkN⟩ with ha
  set u := (Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)).erase k with hu
  set Q : ({i // i ≠ a} → ℝ) → ℝ := fun y => ∏ l ∈ u,
    if h : ∃ hl : l < t + s, S.halfEdgeAt ⟨l, hl⟩ ≠ a then y ⟨_, h.choose_spec⟩ else 1 with hQ
  have hQm : Measurable Q := Finset.measurable_prod _ fun l _ => by
    split_ifs
    exacts [measurable_pi_apply _, measurable_const]
  have hQe : ∀ p, S.ratioAt p k = configVec p a ∧
      S.midProduct p = Q (fun i => configVec p i.1) * configVec p a := fun p => by
    have h1 : S.ratioAt p k = configVec p a := S.ratioAt_eq p hkN
    refine ⟨h1, ?_⟩
    rw [midProduct, ← Finset.mul_prod_erase _ _ hk, h1, mul_comm, hQ]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have hlN : l < t + s := by
      have := S.pinFrom.is_le
      have := Finset.mem_Ico.1 (Finset.mem_of_mem_erase hl)
      omega
    have hne : ∃ hl : l < t + s, S.halfEdgeAt ⟨l, hl⟩ ≠ a := ⟨hlN, fun h =>
      Finset.ne_of_mem_erase hl (Fin.mk.inj_iff.1 (S.halfEdgeAt_injective h))⟩
    rw [dif_pos hne, S.ratioAt_eq p hlN]
  -- the two kinds of small sets
  set T₀ : Set ({i // i ≠ a} → ℝ) := univ.pi fun _ => Icc (-B) B with hT₀
  set T : Fin (t + s) → Set ({i // i ≠ a} → ℝ) := fun m =>
    if h : S.halfEdgeAt m ≠ a then {y | (∀ i, |y i| ≤ B) ∧ y ⟨_, h⟩ ∈ Ioc 0 η} else ∅ with hT
  have hTm : ∀ m, MeasurableSet (T m) := fun m => by
    simp only [hT]
    split_ifs
    · have hb : MeasurableSet {y : {i // i ≠ a} → ℝ | ∀ i, |y i| ≤ B} := by
        simp only [ofPred_forall]
        exact MeasurableSet.iInter fun i =>
          measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply i)) measurable_const
      exact hb.inter (measurable_pi_apply _ measurableSet_Ioc)
    · exact MeasurableSet.empty
  set U : ℝ → Set ({i // i ≠ a} → ℝ) → Set (HalfEdge (Fin t) (Fin s) → ℝ) := fun b T =>
    {x | 0 < x a ∧ 0 < Q (fun i => x i.1) ∧ ε / (Q (fun i => x i.1) * x a) ≤ b ∧
      (fun i : {i // i ≠ a} => x i.1) ∈ T} with hU
  have hsub : A ⊆ configVec ⁻¹' (U η T₀ ∪ ⋃ m, U B (T m)) := by
    intro p hp
    obtain ⟨hpos, hB', hcase⟩ := hA p hp
    obtain ⟨he1, he2⟩ := hQe p
    have hmid : 0 < S.midProduct p := midProduct_pos hS hpos
    have hka : 0 < configVec p a := by
      rw [← he1]
      exact ratioAt_pos hpos (by have := hS.one_le_cut; have := Finset.mem_Ico.1 hk; omega)
        (Finset.mem_Ico.1 hk).2
    have hQ0 : 0 < Q (fun i => configVec p i.1) := by
      rw [he2] at hmid
      exact pos_of_mul_pos_left hmid hka.le
    have he : ε / (Q (fun i => configVec p i.1) * configVec p a) = (S.lift ε p).2 := by
      rw [← he2]
      rfl
    have hp1 : ‖p‖ ≤ B := (norm_fst_le _).trans hB'
    have hbox : ∀ i, |configVec p i| ≤ B := abs_configVec_le hp1
    rcases hcase with h | ⟨m, hm, hmk, hmη⟩
    · exact Or.inl ⟨hka, hQ0, he.le.trans h.le, fun i _ => abs_le.1 (hbox i.1)⟩
    · refine Or.inr (mem_iUnion.2 ⟨⟨m, hm⟩, hka, hQ0, he.le.trans ?_, ?_⟩)
      · exact (le_abs_self _).trans ((norm_snd_le (S.lift ε p)).trans hB')
      · have hne : S.halfEdgeAt ⟨m, hm⟩ ≠ a := fun h =>
          hmk (Fin.mk.inj_iff.1 (S.halfEdgeAt_injective h))
        simp only [hT, dif_pos hne]
        exact ⟨fun i => hbox i.1, hmη⟩
  have hUm : ∀ b T, MeasurableSet T → MeasurableSet (U b T) := fun b T hT => by
    have hy : Measurable fun x : HalfEdge (Fin t) (Fin s) → ℝ =>
        fun i : {i // i ≠ a} => x i.1 := measurable_pi_lambda _ fun i => measurable_pi_apply _
    exact (measurableSet_lt measurable_const (measurable_pi_apply a)).inter
      ((measurableSet_lt measurable_const (hQm.comp hy)).inter
        ((measurableSet_le (measurable_const.div ((hQm.comp hy).mul (measurable_pi_apply a)))
          measurable_const).inter (hy hT)))
  have hT₀m : MeasurableSet T₀ := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  set g : (HalfEdge (Fin t) (Fin s) → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (ε / (Q (fun i => x i.1) * x a) / x a) with hg
  calc ∫⁻ p in A, ENNReal.ofReal ((S.lift ε p).2 / S.ratioAt p k)
      ≤ ∫⁻ p in configVec ⁻¹' (U η T₀ ∪ ⋃ m, U B (T m)), g (configVec p) := by
        refine (lintegral_mono_set hsub).trans (le_of_eq (lintegral_congr fun p => ?_))
        simp only [hg]
        rw [(hQe p).1, ← (hQe p).2]
        rfl
    _ = ∫⁻ x in U η T₀ ∪ ⋃ m, U B (T m), g x :=
        Invariance.measurePreserving_configVec.setLIntegral_comp_preimage_emb
          Invariance.measurableEmbedding_configVec _ _
    _ ≤ (∫⁻ x in U η T₀, g x) + ∑ m, ∫⁻ x in U B (T m), g x := by
        refine (lintegral_union_le _ _ _).trans (add_le_add le_rfl ?_)
        exact (lintegral_iUnion_le _ _).trans (tsum_fintype _).le
    _ ≤ ENNReal.ofReal η * volume T₀ + ∑ m, ENNReal.ofReal B * volume (T m) :=
        add_le_add (lintegral_quotient_le a hQm hT₀m hε hη)
          (Finset.sum_le_sum fun m _ => lintegral_quotient_le a hQm (hTm m) hε hB)
    _ ≤ _ := by
        set P := (2 * B + 1) ^ Fintype.card (HalfEdge (Fin t) (Fin s)) with hP
        have hcard : Fintype.card {i : HalfEdge (Fin t) (Fin s) // i ≠ a} ≤
            Fintype.card (HalfEdge (Fin t) (Fin s)) := Fintype.card_subtype_le _
        have hle : (2 * B + 1) ^ Fintype.card {i : HalfEdge (Fin t) (Fin s) // i ≠ a} ≤ P :=
          pow_le_pow_right₀ (by linarith) hcard
        have hv₀ : volume T₀ ≤ ENNReal.ofReal P := by
          rw [hT₀, volume_pi_pi, Finset.prod_const, Finset.card_univ, Real.volume_Icc,
            ← ENNReal.ofReal_pow (by linarith)]
          exact ENNReal.ofReal_le_ofReal
            ((pow_le_pow_left₀ (by linarith) (by linarith) _).trans hle)
        have hv : ∀ m, volume (T m) ≤ ENNReal.ofReal (η * P) := fun m => by
          simp only [hT]
          split_ifs with h
          · exact (volume_slab_le hB.le hη.le _).trans
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hη.le))
          · simp
        refine (add_le_add (mul_le_mul' le_rfl hv₀)
          (Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (hv m))).trans ?_
        have hP0 : 0 ≤ P := pow_nonneg (by linarith) _
        rw [← ENNReal.ofReal_mul hη.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_natCast (Fintype.card (Fin (t + s))),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- A bounded set of parameters has bounded volume, small if a coordinate is small. -/
theorem volume_le_of_small {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) {A : Set (Config t s)}
    (hA : ∀ p ∈ A, ‖p‖ ≤ B ∧ ∃ i, configVec p i ∈ Ioc 0 η) :
    volume A ≤ ENNReal.ofReal (Fintype.card (HalfEdge (Fin t) (Fin s)) * η *
      (2 * B + 1) ^ Fintype.card (HalfEdge (Fin t) (Fin s))) := by
  refine (measure_mono (t := configVec ⁻¹' ⋃ i, {x | (∀ j, |x j| ≤ B) ∧ x i ∈ Ioc 0 η})
    fun p hp => ?_).trans ?_
  · obtain ⟨hpB, i, hi⟩ := hA p hp
    exact mem_iUnion.2 ⟨i, fun j => abs_configVec_le hpB j, hi⟩
  have hm : ∀ i : HalfEdge (Fin t) (Fin s), MeasurableSet
      {x : HalfEdge (Fin t) (Fin s) → ℝ | (∀ j, |x j| ≤ B) ∧ x i ∈ Ioc 0 η} := fun i => by
    have hb : MeasurableSet {x : HalfEdge (Fin t) (Fin s) → ℝ | ∀ j, |x j| ≤ B} := by
      simp only [ofPred_forall]
      exact MeasurableSet.iInter fun j => measurableSet_le
        (continuous_abs.measurable.comp (measurable_pi_apply j)) measurable_const
    exact hb.inter (measurable_pi_apply _ measurableSet_Ioc)
  rw [Invariance.measurePreserving_configVec.measure_preimage
    (MeasurableSet.iUnion hm).nullMeasurableSet]
  refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ =>
    volume_slab_le hB hη i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

/-- Off a small coordinate the quotients have small integrals. -/
theorem lintegral_bound_le (hS : S.Valid) {C B ε η : ℝ} (hC : 0 ≤ C) (hB : 0 < B) (hε : 0 < ε)
    (hη : 0 < η) {A : Set (Config t s)} (hAm : MeasurableSet A)
    (hA : ∀ p ∈ A, S.lift ε p ∈ S.positiveSet ∧ ‖S.lift ε p‖ ≤ B)
    (hsmall : ∀ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ), ∀ p ∈ A, (S.lift ε p).2 < η ∨
      ∃ m, ∃ hm : m < t + s, m ≠ k ∧ configVec p (S.halfEdgeAt ⟨m, hm⟩) ∈ Ioc 0 η) :
    ∫⁻ p in A, ENNReal.ofReal (C * (1 + S.quotients ε p)) ≤
      ENNReal.ofReal C * (volume A + ENNReal.ofReal ((t + s : ℕ) *
        ((1 + B * Fintype.card (Fin (t + s))) * η *
          (2 * B + 1) ^ Fintype.card (HalfEdge (Fin t) (Fin s))))) := by
  set U := Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)
  set q : ℕ → Config t s → ℝ := fun k p => (S.lift ε p).2 / S.ratioAt p k
  have hq : ∀ k, Measurable fun p => ENNReal.ofReal (q k p) := fun k =>
    ENNReal.measurable_ofReal.comp ((measurable_snd.comp (S.measurable_lift ε)).div
      ((S.contDiff_ratioAt k).continuous.comp
        (continuous_id.prodMk continuous_const (f := id) (g := fun _ => (0 : ℝ)))).measurable)
  calc ∫⁻ p in A, ENNReal.ofReal (C * (1 + S.quotients ε p))
      = ∫⁻ p in A, ENNReal.ofReal C * (1 + ∑ k ∈ U, ENNReal.ofReal (q k p)) := by
        refine setLIntegral_congr_fun hAm fun p hp => ?_
        have h0 : ∀ k ∈ U, 0 ≤ q k p := fun k hk => div_nonneg (hA p hp).1.1.le
          (ratioAt_pos (hA p hp).1 (by
            have := hS.one_le_cut
            have := Finset.mem_Ico.1 hk
            omega) (Finset.mem_Ico.1 hk).2).le
        rw [ENNReal.ofReal_mul hC, quotients, ENNReal.ofReal_add zero_le_one
          (Finset.sum_nonneg h0), ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg h0]
    _ = ENNReal.ofReal C * (volume A + ∑ k ∈ U, ∫⁻ p in A, ENNReal.ofReal (q k p)) := by
        have hsum : Measurable fun p => 1 + ∑ k ∈ U, ENNReal.ofReal (q k p) :=
          measurable_const.add (Finset.measurable_sum _ fun k _ => hq k)
        rw [lintegral_const_mul _ hsum, lintegral_add_left measurable_const, setLIntegral_one,
          lintegral_finsetSum _ fun k _ => hq k]
    _ ≤ _ := by
        refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
        refine (Finset.sum_le_sum fun k hk => lintegral_quotient_le_of_small hS hk hB hε hη
          fun p hp => ⟨(hA p hp).1, (hA p hp).2, hsmall k hk p hp⟩).trans ?_
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
        exact_mod_cast Nat.le_trans (Nat.sub_le _ _) S.pinFrom.is_le

/-- A product of factors bounded by `B ≥ 1`, at most `N` of them. -/
theorem prod_le_pow {ι : Type*} {u : Finset ι} {f : ι → ℝ} {B : ℝ} {N : ℕ} (hB : 1 ≤ B)
    (h0 : ∀ i ∈ u, 0 ≤ f i) (hf : ∀ i ∈ u, f i ≤ B) (hN : u.card ≤ N) :
    ∏ i ∈ u, f i ≤ B ^ N :=
  (Finset.prod_le_prod h0 hf).trans (by rw [Finset.prod_const]; exact pow_le_pow_right₀ hB hN)

/-- A free coordinate is small, and it is not one between one and `ε`, or that quotient or
another coordinate is small too. -/
def IsSmall (ε η : ℝ) (p : Config t s) : Prop :=
  ∃ l : Fin (t + s), configVec p (S.halfEdgeAt l) ∈ Ioc 0 η ∧
    ((l : ℕ) ∉ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ) ∨ (S.lift ε p).2 < η ∨
      ∃ m : Fin (t + s), m ≠ l ∧ configVec p (S.halfEdgeAt m) ∈ Ioc 0 η)

theorem IsSmall.other {ε η : ℝ} {p : Config t s} (h : IsSmall ε η p (S := S)) {k : ℕ}
    (hk : k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ)) :
    (S.lift ε p).2 < η ∨
      ∃ m, ∃ hm : m < t + s, m ≠ k ∧ configVec p (S.halfEdgeAt ⟨m, hm⟩) ∈ Ioc 0 η := by
  obtain ⟨l, hl, hcase⟩ := h
  rcases eq_or_ne (l : ℕ) k with hlk | hlk
  · rcases hcase with h' | h' | ⟨m, hm, hmη⟩
    · exact absurd (hlk ▸ hk) h'
    · exact Or.inl h'
    · exact Or.inr ⟨m, m.isLt, fun e => hm (Fin.ext (e.trans hlk.symm)), hmη⟩
  · exact Or.inr ⟨l, l.isLt, hlk, hl⟩

/-- The bad configurations of a sector have a small coordinate and one more. -/
theorem isSmall_of_mem_badSet (hS : S.Valid) {G : Fin (t + s) → Fin (t + s) → Coord t s → Space}
    {σ : Fin (t + s) → Fin (t + s) → Fin (t + s)} {b C₀ C₁ B : ℝ}
    (hσ : ∀ i j, i ≠ j → (σ i j : ℕ) ≠ 0)
    (hG : ∀ i j, i ≠ j → ∀ y ∈ S.positiveSet,
      S.chartPoint R y i - S.chartPoint R y j = S.scale y (σ i j) • G i j y)
    (hb : 0 < b) (hB : 1 ≤ B) (hC₁ : 0 ≤ C₁) {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η)
    (hη1 : η ≤ 1) (hC₀ : ∀ θ, ‖ringCurve R ε θ‖ ≤ C₀) {c : Config t s} (hc : S.Region ε c)
    (hyB : ‖S.coordinates R ε c‖ ≤ B)
    (hGb : ∀ i j, i ≠ j → b ≤ ‖G i j (S.coordinates R ε c)‖)
    (hGC : ∀ i j, i ≠ j → ‖G i j (S.coordinates R ε c)‖ ≤ C₁) {δ M : ℝ}
    (hM : (C₁ + 1) * ((B * B) ^ (t + s) + 1) * (1 + b⁻¹) ≤ η ^ (t + s) * M) (hδ : 0 < δ)
    (hδb : δ * (((B * B) ^ (t + s) + 1) * (1 + b⁻¹) * (1 + C₀ + C₁)) ≤ η ^ (t + s))
    (hbad : c ∈ badSet R t s ε δ M) :
    IsSmall ε η (S.coordinates R ε c).1 (S := S) := by
  have hcut := hS.one_le_cut
  have h12 := hS.cut_le
  have h23 := hS.pinFrom_le
  have h3 := S.pinTo.is_le
  set y := S.coordinates R ε c with hy
  have hpos : y ∈ S.positiveSet := coordinates_mem_positiveSet hS hε hc
  have hlift : S.lift ε y.1 = y := lift_coordinates hS hε hc
  have heps : S.eps y = ε := S.eps_coordinates hS c hc.size_pos
  set N := t + s with hN
  set W := (B * B) ^ N + 1 with hW
  have hη0 : 0 < η ^ N := pow_pos hη N
  have hη1' : η ^ N ≤ 1 := pow_le_one₀ hη.le hη1
  have hW1 : 1 ≤ W := by
    have : 0 ≤ (B * B) ^ N := by positivity
    linarith
  -- the bounds on the coordinates
  have hρB : ∀ l, l < N → |S.ratioAt y.1 l| ≤ B := fun l hl => by
    rw [S.ratioAt_eq _ hl]
    exact abs_configVec_le ((norm_fst_le _).trans hyB) _
  have heB : y.2 ≤ B := (le_abs_self _).trans ((norm_snd_le y).trans hyB)
  have hBB : B ≤ B * B := le_mul_of_one_le_left (by linarith) hB
  have hρ0 : ∀ l, 1 ≤ l → l < N → ¬ S.Pinned l → 0 ≤ S.ratioAt y.1 l := fun l h1 h2 h3 =>
    (hpos.2 l (Finset.mem_Ico.2 ⟨h1, h2⟩) h3).le
  have hprodW : ∀ u : Finset ℕ, (∀ l ∈ u, 1 ≤ l ∧ l < N ∧ ¬ S.Pinned l) → u.card ≤ N →
      ∏ l ∈ u, S.ratioAt y.1 l ≤ (B * B) ^ N := fun u hu hcard =>
    prod_le_pow (by nlinarith) (fun l hl => hρ0 l (hu l hl).1 (hu l hl).2.1 (hu l hl).2.2)
      (fun l hl => ((le_abs_self _).trans (hρB l (hu l hl).2.1)).trans hBB) hcard
  -- a small product gives a small coordinate
  have hsmall : ∀ u : Finset ℕ, (∀ l ∈ u, 1 ≤ l ∧ l < N ∧ ¬ S.Pinned l) → u.card ≤ N →
      ∏ l ∈ u, S.ratioAt y.1 l < η ^ N →
        ∃ l : Fin (t + s), (l : ℕ) ∈ u ∧ configVec y.1 (S.halfEdgeAt l) ∈ Ioc 0 η := by
    intro u hu hcard h
    obtain ⟨l, hl, hlη⟩ := exists_lt_of_prod_lt hη hη1 hcard h
    obtain ⟨h1, h2, h3⟩ := hu l hl
    refine ⟨⟨l, h2⟩, hl, ?_⟩
    rw [← S.ratioAt_eq _ h2]
    exact ⟨hpos.2 l (Finset.mem_Ico.2 ⟨h1, h2⟩) h3, hlη.le⟩
  -- the three kinds of places
  have hlargeK : ∀ k, 1 ≤ k → k < (S.cut : ℕ) → ∀ l ∈ Finset.Ico k (S.cut : ℕ),
      1 ≤ l ∧ l < N ∧ ¬ S.Pinned l := fun k hk _ l hl => by
    rw [Finset.mem_Ico] at hl
    exact ⟨by omega, by omega, fun h => by have := h.1; omega⟩
  have hmidK : ∀ k, k ≤ (S.pinFrom : ℕ) → ∀ i, 1 ≤ i → ∀ l ∈ Finset.Ico i k,
      1 ≤ l ∧ l < N ∧ ¬ S.Pinned l := fun k hk i hi l hl => by
    rw [Finset.mem_Ico] at hl
    exact ⟨by omega, by omega, fun h => by have := h.1; omega⟩
  have hbelowK : ∀ k, k < N → ∀ l ∈ Finset.Ico (S.pinTo : ℕ) (k + 1),
      1 ≤ l ∧ l < N ∧ ¬ S.Pinned l := fun k hk l hl => by
    rw [Finset.mem_Ico] at hl
    exact ⟨by omega, by omega, fun h => by have := h.2; omega⟩
  have hlarge : ∀ k, 1 ≤ k → k < (S.cut : ℕ) → W⁻¹ ≤ S.scale y k := fun k hk hkc => by
    rw [scale, if_pos hkc]
    exact inv_anti₀ (large_pos hS hpos hk) ((hprodW _ (hlargeK k hk hkc)
      (by simp only [Nat.card_Ico]; omega)).trans (le_add_of_nonneg_right zero_le_one))
  have hmid : ∀ k, (S.cut : ℕ) ≤ k → k < (S.pinFrom : ℕ) →
      S.scale y k = ∏ l ∈ Finset.Ico (S.cut : ℕ) (k + 1), S.ratioAt y.1 l ∧
      S.scale y k ≤ W ∧ ε = S.scale y k * S.ratioEps y k ∧ S.ratioEps y k ≤ W := by
    intro k hk hkf
    have e : S.scale y k = ∏ l ∈ Finset.Ico (S.cut : ℕ) (k + 1), S.ratioAt y.1 l := by
      rw [scale, if_neg (by omega), small_of_lt_pinFrom hkf]
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [e]
      exact (hprodW _ (hmidK (k + 1) (by omega) _ hcut)
        (by simp only [Nat.card_Ico]; omega)).trans (le_add_of_nonneg_right zero_le_one)
    · rw [scale, if_neg (by omega), small_mul_ratioEps hk hkf, heps]
    · refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
      obtain ⟨j, hj⟩ : ∃ j, N = j + 1 := ⟨N - 1, by omega⟩
      rw [ratioEps, hj, pow_succ']
      refine mul_le_mul (heB.trans hBB) (prod_le_pow (by nlinarith) (fun l hl => ?_)
        (fun l hl => ?_) (by simp only [Nat.card_Ico]; omega))
        (Finset.prod_nonneg fun l hl => ?_) (by nlinarith)
      · exact hρ0 l (hmidK _ le_rfl (k + 1) (by omega) l hl).1
          (hmidK _ le_rfl (k + 1) (by omega) l hl).2.1 (hmidK _ le_rfl (k + 1) (by omega) l hl).2.2
      · exact ((le_abs_self _).trans (hρB l (hmidK _ le_rfl (k + 1) (by omega) l hl).2.1)).trans hBB
      · exact hρ0 l (hmidK _ le_rfl (k + 1) (by omega) l hl).1
          (hmidK _ le_rfl (k + 1) (by omega) l hl).2.1 (hmidK _ le_rfl (k + 1) (by omega) l hl).2.2
  have hbelow : ∀ k, k < N → (S.pinFrom : ℕ) ≤ k →
      S.scale y k = ε * ∏ l ∈ Finset.Ico (S.pinTo : ℕ) (k + 1), S.ratioAt y.1 l ∧
      S.scale y k ≤ ε * W := by
    intro k hk hkf
    have e : S.scale y k = ε * ∏ l ∈ Finset.Ico (S.pinTo : ℕ) (k + 1), S.ratioAt y.1 l := by
      rw [scale, if_neg (by omega), small_eq_eps_mul hS y hkf, heps]
    refine ⟨e, ?_⟩
    rw [e]
    exact mul_le_mul_of_nonneg_left ((hprodW _ (hbelowK k hk)
      (by simp only [Nat.card_Ico]; omega)).trans (le_add_of_nonneg_right zero_le_one)) hε.le
  -- the distances
  have hdist : ∀ v w, v ≠ w → ∃ k : ℕ, 1 ≤ k ∧ k < N ∧
      S.scale y k * b ≤ ‖Diagram.knotPosition (ringCurve R ε) c v -
        Diagram.knotPosition (ringCurve R ε) c w‖ ∧
      ‖Diagram.knotPosition (ringCurve R ε) c v -
        Diagram.knotPosition (ringCurve R ε) c w‖ ≤ S.scale y k * C₁ := by
    intro v w hvw
    have hne : S.order.symm v ≠ S.order.symm w := fun h => hvw (S.order.symm.injective h)
    have h := hG _ _ hne y hpos
    rw [← S.knotPosition_chart, ← S.knotPosition_chart, heps, hy,
      S.chart_coordinates hS c hε.ne' hc.size_pos (hc.size_eq_width hS),
      Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hy] at h
    have hk := Nat.one_le_iff_ne_zero.2 (hσ _ _ hne)
    have hs := (scale_pos hS hpos hk (Fin.is_lt _)).le
    refine ⟨_, hk, Fin.is_lt _, ?_, ?_⟩ <;> rw [h, norm_smul, Real.norm_of_nonneg hs]
    exacts [mul_le_mul_of_nonneg_left (hGb _ _ hne) hs, mul_le_mul_of_nonneg_left (hGC _ _ hne) hs]
  -- the consequences of the choices of `M` and `δ`
  have hbinv : 0 < b⁻¹ := inv_pos.2 hb
  have hC00 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  have hM0 : (C₁ + 1) * W * (1 + b⁻¹) / η ^ N ≤ M := by
    rw [div_le_iff₀ hη0, mul_comm M]
    exact hM
  have hMp : 0 < M := lt_of_lt_of_le (by positivity) hM0
  have hMW : W * (C₁ + 1) ≤ M := by
    refine le_trans ?_ hM0
    rw [le_div_iff₀ hη0]
    calc W * (C₁ + 1) * η ^ N ≤ W * (C₁ + 1) * 1 :=
          mul_le_mul_of_nonneg_left hη1' (by positivity)
      _ ≤ W * (C₁ + 1) * (1 + b⁻¹) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have hMb : W < M * b * η ^ N := by
    have h : W * (1 + b⁻¹) ≤ M * η ^ N := by
      rw [mul_comm M]
      refine le_trans ?_ hM
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by linarith) (by linarith))
        (by positivity)
    have h' := mul_le_mul_of_nonneg_left h hb.le
    rw [show b * (W * (1 + b⁻¹)) = b * W + W by field_simp] at h'
    nlinarith [mul_pos hb (by linarith : (0 : ℝ) < W)]
  have hMb' : W < M * b := hMb.trans_le (mul_le_of_le_one_right (by positivity) hη1')
  have hδW : δ * W ≤ b * η ^ N := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hδb hb.le)
    calc δ * W ≤ δ * (W * ((b + 1) * (1 + C₀ + C₁))) := by
          refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) ?_) hδ.le
          exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
      _ = _ := by field_simp
  rcases hbad with ⟨v, w, hvw, hd⟩ | ⟨v, hv⟩
  · obtain ⟨k, hk1, hkN, hlo, hhi⟩ := hdist v w hvw
    set d := ‖Diagram.knotPosition (ringCurve R ε) c v - Diagram.knotPosition (ringCurve R ε) c w‖
    rcases hd with hd | ⟨hd1, hd2⟩
    · by_cases hkf : k < (S.pinFrom : ℕ)
      · exfalso
        have hsc : ε ≤ W * S.scale y k := by
          by_cases hkc : k < (S.cut : ℕ)
          · have h := hlarge k hk1 hkc
            rw [inv_le_iff_one_le_mul₀' (by linarith)] at h
            linarith
          · obtain ⟨-, -, he, hr⟩ := hmid k (not_lt.1 hkc) hkf
            rw [he, mul_comm W]
            exact mul_le_mul_of_nonneg_left hr (scale_pos hS hpos hk1 hkN).le
        have h1 : M * (S.scale y k * b) < ε := (mul_le_mul_of_nonneg_left hlo hMp.le).trans_lt hd
        have h2 : W * S.scale y k < M * b * S.scale y k :=
          mul_lt_mul_of_pos_right hMb' (scale_pos hS hpos hk1 hkN)
        linarith
      · obtain ⟨he, -⟩ := hbelow k hkN (not_lt.1 hkf)
        have h1 : M * b * ∏ l ∈ Finset.Ico (S.pinTo : ℕ) (k + 1), S.ratioAt y.1 l < 1 := by
          refine lt_of_mul_lt_mul_left (a := ε) ?_ hε.le
          rw [mul_one]
          calc ε * (M * b * _) = M * (S.scale y k * b) := by rw [he]; ring
            _ ≤ M * d := mul_le_mul_of_nonneg_left hlo hMp.le
            _ < ε := hd
        have h2 : ∏ l ∈ Finset.Ico (S.pinTo : ℕ) (k + 1), S.ratioAt y.1 l < η ^ N := by
          refine lt_of_mul_lt_mul_left (h1.trans_le (hW1.trans hMb.le)) (by positivity)
        obtain ⟨l, hl, hlη⟩ := hsmall _ (hbelowK k hkN) (by simp only [Nat.card_Ico]; omega) h2
        exact ⟨l, hlη, Or.inl fun h => by
          rw [Finset.mem_Ico] at h hl
          omega⟩
    · by_cases hkc : k < (S.cut : ℕ)
      · exfalso
        have h1 : W⁻¹ * b ≤ d := (mul_le_mul_of_nonneg_right (hlarge k hk1 hkc) hb.le).trans hlo
        have h2 : δ ≤ W⁻¹ * b := by
          rw [le_inv_mul_iff₀ (by linarith), mul_comm]
          exact hδW.trans (mul_le_of_le_one_right hb.le hη1')
        linarith
      by_cases hkf : k < (S.pinFrom : ℕ)
      · obtain ⟨he, -, hεe, -⟩ := hmid k (not_lt.1 hkc) hkf
        have hsp := scale_pos hS hpos hk1 hkN
        have h1 : ∏ l ∈ Finset.Ico (S.cut : ℕ) (k + 1), S.ratioAt y.1 l < η ^ N := by
          rw [← he]
          refine lt_of_mul_lt_mul_right ?_ hb.le
          calc S.scale y k * b ≤ d := hlo
            _ < δ := hd2
            _ ≤ δ * W := le_mul_of_one_le_right hδ.le hW1
            _ ≤ b * η ^ N := hδW
            _ = η ^ N * b := mul_comm _ _
        obtain ⟨l, hl, hlη⟩ :=
          hsmall _ (hmidK (k + 1) (by omega) _ hcut) (by simp only [Nat.card_Ico]; omega) h1
        have h2 : S.ratioEps y k < η ^ N := by
          have h : M * S.ratioEps y k < C₁ := by
            refine lt_of_mul_lt_mul_left ?_ hsp.le
            calc S.scale y k * (M * S.ratioEps y k) = M * ε := by rw [hεe]; ring
              _ < d := hd1
              _ ≤ S.scale y k * C₁ := hhi
          refine lt_of_mul_lt_mul_left (h.trans_le ?_) hMp.le
          rw [mul_comm M]
          refine le_trans ?_ hM
          calc C₁ ≤ (C₁ + 1) * 1 * 1 := by linarith
            _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hW1 (by linarith)) (by linarith)
              zero_le_one (by positivity)
        refine ⟨l, hlη, Or.inr ?_⟩
        rw [hlift]
        by_cases he' : y.2 < η
        · exact Or.inl he'
        refine Or.inr ?_
        have h3 : y.2 * ∏ m ∈ Finset.Ico (k + 1) (S.pinFrom : ℕ), S.ratioAt y.1 m <
            η ^ ((Finset.Ico (k + 1) (S.pinFrom : ℕ)).card + 1) :=
          h2.trans_le (pow_le_pow_of_le_one hη.le hη1 (by simp only [Nat.card_Ico]; omega))
        have h4 : ∏ m ∈ Finset.Ico (k + 1) (S.pinFrom : ℕ), S.ratioAt y.1 m <
            η ^ (Finset.Ico (k + 1) (S.pinFrom : ℕ)).card := by
          rw [pow_succ'] at h3
          by_contra h
          exact h3.not_ge (mul_le_mul (not_lt.1 he') (not_lt.1 h) (pow_nonneg hη.le _)
            (hpos.1.le))
        obtain ⟨m, hm, hmη⟩ := exists_lt_of_prod_lt hη hη1 le_rfl h4
        obtain ⟨h1', h2', h3'⟩ := hmidK _ le_rfl (k + 1) (by omega) m hm
        refine ⟨⟨m, h2'⟩, fun e => ?_, ?_⟩
        · have := congrArg Fin.val e
          dsimp only at this
          rw [Finset.mem_Ico] at hl hm
          omega
        · rw [← S.ratioAt_eq _ h2']
          exact ⟨hpos.2 m (Finset.mem_Ico.2 ⟨h1', h2'⟩) h3', hmη.le⟩
      · exfalso
        obtain ⟨-, he⟩ := hbelow k hkN (not_lt.1 hkf)
        have h1 : d ≤ ε * W * C₁ := hhi.trans (mul_le_mul_of_nonneg_right he hC₁)
        have h2 : ε * W * C₁ ≤ ε * M := by
          rw [mul_assoc]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hMW) hε.le
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        linarith
  · -- a far point
    obtain ⟨l₀, hl₀⟩ := Sum.isRight_iff.1 (hS.root ⟨0, by omega⟩ rfl)
    set r := S.order ⟨0, by omega⟩
    have hr : ‖Diagram.knotPosition (ringCurve R ε) c r‖ ≤ C₀ := by
      rw [hl₀]
      exact hC₀ _
    have hδW' : δ * (C₀ + C₁ * W / η ^ N) ≤ 1 := by
      have h : (C₀ + C₁ * W / η ^ N) * η ^ N ≤ W * (1 + b⁻¹) * (1 + C₀ + C₁) := by
        rw [add_mul, div_mul_cancel₀ _ hη0.ne']
        calc C₀ * η ^ N + C₁ * W ≤ C₀ * W + C₁ * W :=
              add_le_add (mul_le_mul_of_nonneg_left (hη1'.trans hW1) hC00) le_rfl
          _ ≤ W * 1 * (1 + C₀ + C₁) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
              (by linarith)) (by linarith)
      have h' := (mul_le_mul_of_nonneg_left h hδ.le).trans hδb
      rw [← mul_assoc] at h'
      exact le_of_mul_le_mul_right (by linarith) hη0
    rcases eq_or_ne v r with rfl | hvr
    · exfalso
      have h1 : δ * ‖Diagram.knotPosition (ringCurve R ε) c r‖ ≤ δ * C₀ :=
        mul_le_mul_of_nonneg_left hr hδ.le
      have h2 : δ * C₀ ≤ δ * (C₀ + C₁ * W / η ^ N) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hδ.le
      linarith
    obtain ⟨k, hk1, hkN, -, hhi⟩ := hdist v r hvr
    have hfar : C₀ + C₁ * W / η ^ N < C₀ + S.scale y k * C₁ := by
      refine lt_of_mul_lt_mul_left ?_ hδ.le
      calc δ * (C₀ + C₁ * W / η ^ N) ≤ 1 := hδW'
        _ < δ * ‖Diagram.knotPosition (ringCurve R ε) c v‖ := hv
        _ ≤ _ := mul_le_mul_of_nonneg_left ((norm_le_norm_add_norm_sub' _ _).trans
          (add_le_add hr hhi)) hδ.le
    have hC₁0 : 0 < C₁ := by
      rcases eq_or_lt_of_le hC₁ with h | h
      · rw [← h] at hfar
        simp at hfar
      · exact h
    have hsc : W / η ^ N < S.scale y k := by
      rw [add_lt_add_iff_left, mul_div_assoc, mul_comm (S.scale y k)] at hfar
      exact lt_of_mul_lt_mul_left hfar hC₁
    have hkc : k < (S.cut : ℕ) := by
      by_contra h
      have hle : S.scale y k ≤ W := by
        by_cases hkf : k < (S.pinFrom : ℕ)
        · exact (hmid k (not_lt.1 h) hkf).2.1
        · exact ((hbelow k hkN (not_lt.1 hkf)).2).trans (mul_le_of_le_one_left (by linarith) hε1)
      have : W ≤ W / η ^ N := le_div_self (by linarith) hη0 hη1'
      linarith
    have h1 : ∏ l ∈ Finset.Ico k (S.cut : ℕ), S.ratioAt y.1 l < η ^ N := by
      rw [scale, if_pos hkc] at hsc
      have hL := large_pos hS hpos hk1
      have h := inv_strictAnti₀ (div_pos (by linarith) hη0) hsc
      rw [inv_inv, inv_div] at h
      exact h.trans_le (div_le_self hη0.le hW1)
    obtain ⟨l, hl, hlη⟩ := hsmall _ (hlargeK k hk1 hkc) (by simp only [Nat.card_Ico]; omega) h1
    exact ⟨l, hlη, Or.inl fun h => by
      rw [Finset.mem_Ico] at h hl
      omega⟩

/-- The integral over a set in the image of a parametrisation. -/
theorem setLIntegral_le_of_subset_image {Φ : Config t s → Config t s} {A U : Set (Config t s)}
    (hAm : MeasurableSet A) (hΦ : ∀ p ∈ A, DifferentiableAt ℝ Φ p) (hU : U ⊆ Φ '' A)
    {g : Config t s → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ c in U, g c ≤ ∫⁻ p in A, ENNReal.ofReal |(fderiv ℝ Φ p).det| * g (Φ p) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Config t s)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hf' : ∀ p ∈ A, HasFDerivWithinAt Φ (fderiv ℝ Φ p) A p := fun p hp =>
    (hΦ p hp).hasFDerivAt.hasFDerivWithinAt
  rw [FloerAnalysis.lintegral_abs_det_mul_eq_lintegral_encard_mul volume hAm hf' hg]
  have hV := (FloerAnalysis.aemeasurable_encard_preimage volume hAm hf').nullMeasurable
    (measurableSet_Ici (a := (1 : ℝ≥0∞)))
  set V : Set (Config t s) := (fun y => ((A ∩ Φ ⁻¹' {y}).encard : ℝ≥0∞)) ⁻¹' Ici 1
  refine (lintegral_mono_set (t := V) fun c hc => ?_).trans ?_
  · obtain ⟨p, hp, rfl⟩ := hU hc
    have h : 1 ≤ (A ∩ Φ ⁻¹' {Φ p}).encard := one_le_encard_iff_nonempty.2 ⟨p, hp, rfl⟩
    change (1 : ℝ≥0∞) ≤ ((A ∩ Φ ⁻¹' {Φ p}).encard : ℝ≥0∞)
    exact_mod_cast h
  · rw [← lintegral_indicator₀ hV]
    refine lintegral_mono fun c => ?_
    by_cases hc : c ∈ V
    · rw [indicator_of_mem hc]
      exact le_mul_of_one_le_left' hc
    · rw [indicator_of_notMem hc]
      exact zero_le

/-- The bounds on one sector. -/
theorem exists_region_bounds (hS : S.Valid) (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) {a ε₀ : ℝ} (ha : 0 < a)
    (ha2 : a ≤ 1 / 2) (hε₀1 : ε₀ ≤ 1)
    (hstep : ∀ (j : ℤ) (θ δ ε : ℝ), |j| ≤ R.laps → |δ| ≤ Real.pi / R.laps → 0 < ε → ε ≤ ε₀ →
      a * (if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε) ≤ ‖stepDifference R j θ δ δ ε‖ ∧
      a * ‖stepDifference R j θ δ δ ε‖ ≤ if (R.laps : ℤ) ∣ j then |δ| else max |δ| ε)
    {C₀ : ℝ} (hC₀ : ∀ ε θ, 0 < ε → ε ≤ ε₀ → ‖ringCurve R ε θ‖ ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ →
        ∫⁻ c in {c | S.Region ε c}, ‖D.knotConfigurationDensity T (ringCurve R ε) c‖ₑ ≤
          ENNReal.ofReal C) ∧
      ∀ η, 0 < η → η ≤ 1 → ∃ δ₀ M₀ : ℝ, 0 < δ₀ ∧ ∀ δ M, 0 < δ → δ ≤ δ₀ → M₀ ≤ M →
        ∀ ε, 0 < ε → ε ≤ ε₀ →
          ∫⁻ c in {c | S.Region ε c} ∩ badSet R t s ε δ M,
            ‖D.knotConfigurationDensity T (ringCurve R ε) c‖ₑ ≤ ENNReal.ofReal (C * η) := by
  classical
  -- the factors of all differences
  have hfac : ∀ i j : Fin (t + s), ∃ (G : Coord t s → Space) (σ : Fin (t + s)) (b : ℝ), i ≠ j →
      ((σ : ℕ) ≠ 0 ∧ ContDiff ℝ 1 G ∧
        (∀ y ∈ S.positiveSet, S.chartPoint R y i - S.chartPoint R y j = S.scale y σ • G y) ∧
        0 < b ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ c, S.Region ε c → b ≤ ‖G (S.coordinates R ε c)‖) := by
    intro i j
    by_cases h : i = j
    · exact ⟨fun _ => 0, i, 1, fun h' => absurd h h'⟩
    · obtain ⟨G, σ, b, h1, -, h3, h4, h5, h6⟩ := exists_factor R ha ha2 hstep hS i j h
      exact ⟨G, σ, b, fun _ => ⟨h1, h3, h5, h4, h6⟩⟩
  choose G σ b hfac using hfac
  set P := (Finset.univ : Finset (Fin (t + s) × Fin (t + s))).filter fun q => q.1 ≠ q.2
  set b₀ : ℝ := (1 + ∑ q ∈ P, (b q.1 q.2)⁻¹)⁻¹ with hb₀
  have hsum0 : ∀ q ∈ P, (0 : ℝ) ≤ (b q.1 q.2)⁻¹ := fun q hq =>
    (inv_pos.2 (hfac q.1 q.2 (Finset.mem_filter.1 hq).2).2.2.2.1).le
  have hb₀pos : 0 < b₀ := inv_pos.2 (by linarith [Finset.sum_nonneg hsum0])
  have hb₀le : ∀ i j, i ≠ j → b₀ ≤ b i j := fun i j h => by
    have hbp := (hfac i j h).2.2.2.1
    rw [hb₀, inv_le_comm₀ (by linarith [Finset.sum_nonneg hsum0]) hbp]
    exact (Finset.single_le_sum hsum0
      (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), h⟩)).trans (by linarith)
  set B := max (4 * coordinateBound a + 4) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hGb : ∀ i j, i ≠ j → ∃ C, ∀ y, ‖y‖ ≤ B → ‖G i j y‖ ≤ C := fun i j h => by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Coord t s) B).exists_bound_of_continuousOn
      (hfac i j h).2.1.continuous.continuousOn
    exact ⟨C, fun y hy => hC y (mem_closedBall_zero_iff.2 hy)⟩
  choose Cg hCg using hGb
  set C₁ : ℝ := ∑ q ∈ P.attach, |Cg q.1.1 q.1.2 (Finset.mem_filter.1 q.2).2|
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun q _ => abs_nonneg _
  have hC₁le : ∀ i j, i ≠ j → ∀ y, ‖y‖ ≤ B → ‖G i j y‖ ≤ C₁ := fun i j h y hy =>
    ((hCg i j h y hy).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun q : P => |Cg q.1.1 q.1.2 (Finset.mem_filter.1 q.2).2|)
        (fun q _ => abs_nonneg _)
        (Finset.mem_attach P ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩))
  have hvert : ∀ h, S.order.symm (Diagram.vertexOf (D.pair h)) ≠
      S.order.symm (Diagram.vertexOf h) := fun h e => hD h (S.order.symm.injective e)
  obtain ⟨C, hC, hbound⟩ := exists_pullback_bound hS D hT (B := B) hb₀pos
    (fun h => σ (S.order.symm (Diagram.vertexOf (D.pair h))) (S.order.symm (Diagram.vertexOf h)))
    (fun h => (hfac _ _ (hvert h)).1)
    (fun h => G (S.order.symm (Diagram.vertexOf (D.pair h))) (S.order.symm (Diagram.vertexOf h)))
    (fun h => (hfac _ _ (hvert h)).2.1) (fun h => (hfac _ _ (hvert h)).2.2.1)
  set n := Fintype.card (HalfEdge (Fin t) (Fin s))
  set P₀ := (2 * B + 1) ^ n with hP₀
  have hP₀0 : 0 ≤ P₀ := pow_nonneg (by linarith) _
  set K := ((t + s : ℕ) : ℝ) * ((1 + B * Fintype.card (Fin (t + s))) * P₀)
  have hK0 : 0 ≤ K := by positivity
  -- the parameters
  set A : ℝ → Set (Config t s) := fun ε => {p | S.lift ε p ∈ S.positiveSet ∧ ‖S.lift ε p‖ ≤ B ∧
    ∀ i j, i ≠ j → b₀ ≤ ‖G i j (S.lift ε p)‖} with hA
  have hAm : ∀ ε, MeasurableSet (A ε) := fun ε => by
    have hl := S.measurable_lift ε
    have h3 : MeasurableSet {p | ∀ i j, i ≠ j → b₀ ≤ ‖G i j (S.lift ε p)‖} := by
      simp only [ofPred_forall]
      refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
      by_cases h : i = j
      · simp [h]
      · simpa [h] using measurableSet_le measurable_const
          ((hfac i j h).2.1.continuous.norm.measurable.comp hl)
    exact (hl S.isOpen_positiveSet.measurableSet).inter
      ((measurableSet_le hl.norm measurable_const).inter h3)
  have hΦ : ∀ ε, 0 < ε → ∀ p ∈ A ε,
      DifferentiableAt ℝ (fun q => S.chart R (S.lift ε q)) p ∧
      ENNReal.ofReal |(fderiv ℝ (fun q => S.chart R (S.lift ε q)) p).det| *
        ‖D.knotConfigurationDensity T (ringCurve R ε) (S.chart R (S.lift ε p))‖ₑ ≤
          ENNReal.ofReal (C * (1 + S.quotients ε p)) := fun ε hε p hp => by
    obtain ⟨h1, h2⟩ := hbound ε hε p hp.1 hp.2.1 fun h => hp.2.2 _ _ (hvert h)
    refine ⟨h1, ?_⟩
    rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal h2
  have hcoord : ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ c, S.Region ε c →
      (S.coordinates R ε c).1 ∈ A ε ∧
        S.chart R (S.lift ε (S.coordinates R ε c).1) = c := fun ε hε hle c hc => by
    have hl := lift_coordinates hS hε hc
    refine ⟨⟨?_, ?_, fun i j h => ?_⟩, ?_⟩ <;> rw [hl]
    · exact coordinates_mem_positiveSet hS hε hc
    · exact (exists_coordinates_bound (fun j θ δ h h' => hstep j θ δ ε h h' hε hle) ha ha2 hS hε
        (hle.trans hε₀1) hc).trans (le_max_left _ _)
    · exact (hb₀le i j h).trans ((hfac i j h).2.2.2.2 ε hε hle c hc)
    · exact S.chart_coordinates hS c hε.ne' hc.size_pos (hc.size_eq_width hS)
  have hgm : ∀ ε, Measurable fun c => ‖D.knotConfigurationDensity T (ringCurve R ε) c‖ₑ :=
    fun ε => (Convergence.measurable_density (contDiff_ringCurve R ε) D T).enorm
  have hint : ∀ ε η : ℝ, 0 < ε → 0 < η → ∀ {U A' : Set (Config t s)}, MeasurableSet A' →
      A' ⊆ A ε → U ⊆ (fun q => S.chart R (S.lift ε q)) '' A' →
      (∀ p ∈ A', ∀ k ∈ Finset.Ico (S.cut : ℕ) (S.pinFrom : ℕ), (S.lift ε p).2 < η ∨
        ∃ m, ∃ hm : m < t + s, m ≠ k ∧ configVec p (S.halfEdgeAt ⟨m, hm⟩) ∈ Ioc 0 η) →
      ∫⁻ c in U, ‖D.knotConfigurationDensity T (ringCurve R ε) c‖ₑ ≤
        ENNReal.ofReal C * (volume A' + ENNReal.ofReal (K * η)) := by
    intro ε η hε hη U A' hm hsub hU hk
    refine (setLIntegral_le_of_subset_image hm (fun p hp => (hΦ ε hε p (hsub hp)).1) hU
      (hgm ε)).trans ((setLIntegral_mono' hm fun p hp => (hΦ ε hε p (hsub hp)).2).trans ?_)
    refine (lintegral_bound_le hS hC (by linarith) hε hη hm
      (fun p hp => ⟨(hsub hp).1, (hsub hp).2.1⟩) fun k hk' p hp => hk p hp k hk').trans
      (le_of_eq ?_)
    congr 3
    ring
  refine ⟨C * (K * (B + 1) + n * P₀ + P₀), by positivity, fun ε hε hle => ?_,
    fun η hη hη1 => ?_⟩
  · refine (hint ε (B + 1) hε (by linarith) (hAm ε) subset_rfl
      (fun c hc => ⟨_, (hcoord ε hε hle c hc).1, (hcoord ε hε hle c hc).2⟩)
      fun p hp k _ => Or.inl ?_).trans ?_
    · exact ((le_abs_self _).trans ((norm_snd_le (S.lift ε p)).trans hp.2.1)).trans_lt
        (lt_add_one B)
    · have hv : volume (A ε) ≤ ENNReal.ofReal P₀ := by
        refine (measure_mono (t := configVec ⁻¹' univ.pi fun _ => Icc (-B) B) fun p hp i _ =>
          abs_le.1 (abs_configVec_le ((norm_fst_le _).trans hp.2.1) i)).trans ?_
        rw [Invariance.measurePreserving_configVec.measure_preimage
            (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi,
          Finset.prod_const, Finset.card_univ, Real.volume_Icc,
          ← ENNReal.ofReal_pow (by linarith)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) _)
      refine (mul_le_mul' le_rfl (add_le_add hv le_rfl)).trans ?_
      rw [← ENNReal.ofReal_add hP₀0 (by positivity), ← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC)
      have : 0 ≤ (n : ℝ) * P₀ := by positivity
      linarith
  · set W := (B * B) ^ (t + s) + 1
    have hW0 : 0 < W := by positivity
    set C₀' := max C₀ 0
    refine ⟨η ^ (t + s) / (W * (1 + b₀⁻¹) * (1 + C₀' + C₁)),
      (C₁ + 1) * W * (1 + b₀⁻¹) / η ^ (t + s), by positivity,
      fun δ M hδ hδle hMle ε hε hle => ?_⟩
    set A' : Set (Config t s) := A ε ∩ {p | IsSmall ε η p (S := S)} with hA'
    have hA'm : MeasurableSet A' := by
      refine (hAm ε).inter ?_
      simp only [IsSmall, ofPred_exists, ofPred_and, ofPred_or]
      have hv : ∀ i, MeasurableSet {p : Config t s | configVec p i ∈ Ioc 0 η} := fun i =>
        ((measurable_pi_apply i).comp configVec.continuous.measurable) measurableSet_Ioc
      refine MeasurableSet.iUnion fun l => (hv _).inter ((MeasurableSet.const _).union
        ((measurableSet_lt (measurable_snd.comp (S.measurable_lift ε)) measurable_const).union
          (MeasurableSet.iUnion fun m => (MeasurableSet.const _).inter (hv _))))
    refine (hint ε η hε hη hA'm inter_subset_left (fun c hc => ?_)
      fun p hp k hk => hp.2.other hk).trans ?_
    · refine ⟨_, ⟨(hcoord ε hε hle c hc.1).1, ?_⟩, (hcoord ε hε hle c hc.1).2⟩
      have hAc := (hcoord ε hε hle c hc.1).1
      have hl := lift_coordinates hS hε hc.1
      refine isSmall_of_mem_badSet hS (G := G) (σ := σ) (C₀ := C₀') (C₁ := C₁) (B := B)
        (fun i j h => (hfac i j h).1) (fun i j h => (hfac i j h).2.2.1) hb₀pos hB1 hC₁0 hε
        (hle.trans hε₀1) hη hη1 (fun θ => (hC₀ ε θ hε hle).trans (le_max_left _ _)) hc.1
        (hl ▸ hAc.2.1) (fun i j h => hl ▸ hAc.2.2 i j h)
        (fun i j h => hC₁le i j h _ (hl ▸ hAc.2.1)) ?_ hδ ?_ hc.2
      · rw [div_le_iff₀ (by positivity)] at hMle
        exact hMle.trans (le_of_eq (mul_comm _ _))
      · exact (le_div_iff₀ (by positivity)).1 hδle
    · have hv := volume_le_of_small (A := A') (t := t) (s := s) (B := B) (by linarith) hη.le
        fun p hp => ⟨(norm_fst_le _).trans hp.1.2.1,
          hp.2.elim fun l hl => ⟨S.halfEdgeAt l, hl.1⟩⟩
      refine (mul_le_mul' le_rfl (add_le_add hv le_rfl)).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hC]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_assoc C _ η]
      refine mul_le_mul_of_nonneg_left ?_ hC
      have h1 : 0 ≤ η * (K * B) := by positivity
      have h2 : 0 ≤ η * P₀ := by positivity
      rw [← hP₀]
      linarith

end Sector

variable (R)

/-- **Uniform bounds.**  The absolute integrals on thin rings are bounded independently of the
distance, and those over the configurations away from the two scales are small. -/
theorem exists_uniform_bounds (D : Diagram (Fin t) (Fin s)) (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε ≤ ε₀ →
        ∫⁻ c in tupleSet R t s ε, ‖D.knotConfigurationDensity T (ringCurve R ε) c‖ₑ ≤
          ENNReal.ofReal C) ∧
      ∀ r, 0 < r → ∃ δ₀ M₀ : ℝ, 0 < δ₀ ∧ ∀ δ M, 0 < δ → δ ≤ δ₀ → M₀ ≤ M →
        ∀ ε, 0 < ε → ε ≤ ε₀ →
          ∫⁻ c in tupleSet R t s ε ∩ badSet R t s ε δ M,
            ‖D.knotConfigurationDensity T (ringCurve R ε) c‖ₑ ≤ ENNReal.ofReal r := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · -- without legs the density is zero or there is no vertex
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨|D.knotConfigurationDensity T (ringCurve R 1) default| *
        (volume (univ : Set (Config 0 0))).toReal, 1, one_pos, fun ε _ _ => ?_,
        fun r _ => ⟨1, 0, one_pos, fun δ M _ _ _ ε _ _ => ?_⟩⟩
      · have hfin : volume (univ : Set (Config 0 0)) < ⊤ := isCompact_univ.measure_lt_top
        refine (lintegral_mono_set (subset_univ _)).trans ?_
        rw [Measure.restrict_univ, ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_toReal hfin.ne, ← lintegral_const, ← Real.norm_eq_abs, ofReal_norm]
        refine lintegral_mono fun c => le_of_eq ?_
        rw [Subsingleton.elim c default]
        congr 1
        simp only [Diagram.knotConfigurationDensity]
        congr 1 <;> funext x
        · rcases x with x | x <;> exact x.elim0
        · rcases x with ⟨x, -⟩ | x <;> exact x.elim0
      · have he : badSet R 0 0 ε δ M = ∅ := by
          refine eq_empty_iff_forall_notMem.2 fun c hc => ?_
          rcases hc with ⟨v, -⟩ | ⟨v, -⟩ <;> rcases v with v | v <;> exact v.elim0
        simp [he]
    · refine ⟨0, 1, one_pos, fun ε _ _ => ?_, fun r _ => ⟨1, 0, one_pos,
        fun δ M _ _ _ ε _ _ => ?_⟩⟩ <;>
      · simp [Convergence.density_eq_zero_of_no_legs D hT ht]
  obtain ⟨a, ε₀, ha, ha2, hε₀, hε₀1, hstep⟩ := exists_step_bounds R
  obtain ⟨Cc, hCc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)
    ).exists_bound_of_continuousOn R.base_smooth.continuous.continuousOn
  obtain ⟨Ca, hCa⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)
    ).exists_bound_of_continuousOn R.shift_smooth.continuous.continuousOn
  have hC₀ : ∀ ε θ, 0 < ε → ε ≤ ε₀ → ‖ringCurve R ε θ‖ ≤ |Cc| + |Ca| := fun ε θ hε hle => by
    have hπ := Real.pi_pos
    obtain ⟨θ₁, hθ₁, he₁⟩ := R.base_periodic.exists_mem_Ico₀ (by positivity) (R.laps * θ)
    obtain ⟨θ₂, hθ₂, he₂⟩ := R.shift_periodic.exists_mem_Ico₀ (by positivity) θ
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [he₁]
      exact (hCc _ (Ico_subset_Icc_self hθ₁)).trans (le_abs_self _)
    · rw [norm_smul, Real.norm_of_nonneg hε.le, he₂]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hle.trans hε₀1)).trans
        ((hCa _ (Ico_subset_Icc_self hθ₂)).trans (le_abs_self _))
  have h : ∀ S : {S : Sector t s R.laps // S.Valid}, _ := fun S =>
    Sector.exists_region_bounds S.2 D hD hT ha ha2 hε₀1 hstep hC₀
  choose C hC hC1 hC2 using h
  have : Fintype {S : Sector t s R.laps // S.Valid} := Fintype.ofFinite _
  have hcover : ∀ ε, 0 < ε → ε ≤ ε₀ → tupleSet R t s ε ⊆
      ⋃ S : {S : Sector t s R.laps // S.Valid}, {c | S.1.Region ε c} := fun ε hε hle c hc => by
    obtain ⟨S, hS, hR⟩ := exists_sector hs hε (hle.trans hε₀1) hc.1 hc.2
    exact mem_iUnion.2 ⟨⟨S, hS⟩, hR⟩
  refine ⟨∑ S, C S, ε₀, hε₀, fun ε hε hle => ?_, fun r hr => ?_⟩
  · refine (lintegral_mono_set (hcover ε hε hle)).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun S _ => hC S]
    exact Finset.sum_le_sum fun S _ => hC1 S ε hε hle
  · set η := min 1 (r / (∑ S, C S + 1))
    have hsum : 0 ≤ ∑ S, C S := Finset.sum_nonneg fun S _ => hC S
    have hη : 0 < η := lt_min one_pos (by positivity)
    choose δS MS hδS hS using fun S => hC2 S η hη (min_le_left _ _)
    obtain ⟨δ₀, hδ₀, hδle⟩ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ S, δ₀ ≤ δS S := by
      rcases (Finset.univ : Finset {S : Sector t s R.laps // S.Valid}).eq_empty_or_nonempty
        with he | hne
      · exact ⟨1, one_pos, fun S => absurd (Finset.mem_univ S) (by simp [he])⟩
      · exact ⟨_, (Finset.lt_inf'_iff hne).2 fun S _ => hδS S, fun S =>
          Finset.inf'_le _ (Finset.mem_univ S)⟩
    refine ⟨δ₀, ∑ S, |MS S|, hδ₀, fun δ M hδ hδ' hM ε hε hle => ?_⟩
    refine (lintegral_mono_set (inter_subset_inter_left _ (hcover ε hε hle))).trans ?_
    rw [iUnion_inter]
    refine (lintegral_iUnion_le _ _).trans ?_
    rw [tsum_fintype]
    refine (Finset.sum_le_sum fun S _ => hS S δ M hδ (hδ'.trans (hδle S))
      ((le_abs_self _).trans ((Finset.single_le_sum (f := fun S => |MS S|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ S)).trans hM)) ε hε hle).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun S _ => mul_nonneg (hC S) hη.le, ← Finset.sum_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∑ S, C S) * η ≤ (∑ S, C S + 1) * (r / (∑ S, C S + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hη.le (by linarith)
      _ = r := by field_simp

end Jacobi.ThinRing

end
