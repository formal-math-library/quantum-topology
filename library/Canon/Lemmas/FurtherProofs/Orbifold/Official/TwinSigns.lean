/-
Signs of closed curves for a lift of a bifold bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TwinValues
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.FrameSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Readings

/-!
# Signs of closed curves for a lift

Let a bifold bundle have a lift over a part of a three-dimensional bifold, and let its bundle of
quaternion algebras be trivialised over a part of the orbifold.  The transports of a connection
round a closed curve, in the lift and in the trivialisation, differ by a sign.  With these signs the
cylinder functions of twin traces are those on the bifold.

## Main result

* `FurtherProofs.Orbifold.Official.exists_isSign`: the signs.
-/

open scoped Manifold ContDiff Quaternion
open Set InstantonWeb TopologicalSpace FarTopology.InstantonClosed
open InstantonFloer.Closed (CylinderData OrientedFrame Form IsConnection alongCurve)
open FurtherProofs.InstantonKnot (formMap)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.Official

open RegularPart

attribute [local instance] GaugeAnalysis.starModule_quaternion_real

section Trivial

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} (e : OrientedFrame o)

/-- The unit frame of the trivial bundle. -/
private def trivialFrames (T : InstantonKnot.MetricFrame (𝓡 3) N 3) :
    (InstantonKnot.QuaternionBundle.trivial T).UnitFrames Unit where
  dom _ := univ
  isOpen_dom _ := isOpen_univ
  turn _ _ := .refl ℝ ℍ[ℝ]
  turn_mul _ _ _ _ := rfl
  isSmoothAt_turn_symm u _ := InstantonKnot.MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const
  lift _ _ _ := 1
  continuousOn_lift _ _ := continuousOn_const
  norm_lift _ _ := norm_one
  lift_mul_lift _ _ _ := one_mul 1
  turn_eq u _ _ := by simp

variable {c : ℝ → N} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) {A : Form N} (hA : IsConnection A)
  {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- Transports give parallel frames of the trivial bundle. -/
private theorem isFormAt_conjugation (ha : ∀ x i, a x i = A i x) (t : ℝ) :
    (InstantonKnot.QuaternionBundle.trivial (.ofFrame e.isFrame)).IsFormAt a c
      (fun t => InstantonKnot.Official.conjugation (curveTransport e A c t)
        (norm_curveTransport e hc hA t)) t 0 := by
  refine InstantonKnot.QuaternionBundle.isFormAt_zero_iff.2 fun f hf => ?_
  set T := InstantonKnot.MetricFrame.ofFrame e.isFrame
  have h1 := hasDerivAt_curveTransport e hc hA t
  have h2 : HasDerivAt (fun s => f (c s)) (∑ i, T.coeff i (c t)
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) • Manifold.frameDeriv T.frame i f (c t)) t := by
    obtain ⟨L, hL, hL1⟩ : ∃ L : ℝ →L[ℝ] ℍ[ℝ], HasFDerivAt (f ∘ c) L t ∧ L 1 = ∑ i, T.coeff i (c t)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) • Manifold.frameDeriv T.frame i f (c t) := by
      refine ⟨_, ((InstantonKnot.MetricBundle.isDiffAt_trivial.1 hf).hasMFDerivAt.comp t
        ((hc t).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt, ?_⟩
      refine (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f (c t)) (T.sum_coeff_smul (c t) _).symm).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _))
    exact hL1 ▸ hL.hasDerivAt
  have h3 (v : TangentSpace (𝓡 3) (c t)) (i : Fin 3) : e.isFrame.coeff i (c t) v =
      T.coeff i (c t) v := by
    have h3 : e.isFrame.coeff i (c t) v = ∑ j, T.coeff j (c t) v *
        e.isFrame.coeff i (c t) (e.toFun j (c t)) := by
      conv_lhs => rw [← T.sum_coeff_smul (c t) v]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
    simp [h3, e.isFrame.coeff_self (mem_univ _)]
  have h4 : star (alongCurve e A c t) = -alongCurve e A c t :=
    Quaternion.star_eq_neg.2 (re_alongCurve e hA c t)
  have h5 : (InstantonKnot.QuaternionBundle.trivial T).covAlong a f c t 1 =
      ∑ i, T.coeff i (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) •
        Manifold.frameDeriv T.frame i f (c t) +
          (alongCurve e A c t * f (c t) - f (c t) * alongCurve e A c t) := by
    have h6 : alongCurve e A c t =
        ∑ i, T.coeff i (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) c t (1 : ℝ)) • a (c t) i :=
      Finset.sum_congr rfl fun i _ => by rw [h3, ha]
    rw [InstantonKnot.QuaternionBundle.covAlong, InstantonKnot.MetricFrame.value_apply, h6]
    simp only [InstantonKnot.QuaternionBundle.covForm_apply, InstantonKnot.QuaternionBundle.trivial,
      InstantonKnot.MetricBundle.deriv_trivial, Ring.lie_def, smul_add, smul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm]
  refine ((h1.star.mul h2).mul h1).congr_deriv ?_
  rw [h5]
  refine Eq.trans ?_ (show star (curveTransport e A c t) * _ * curveTransport e A c t = _ from rfl)
  simp only [Pi.mul_apply, star_mul, star_neg, h4, neg_neg]
  noncomm_ring

/-- Transports round closed curves are holonomies of the trivial bundle. -/
private theorem isHolonomy_curveTransport (ha : ∀ x i, a x i = A i x) {l : ℕ} {c : Fin l → ℝ → N}
    (hc : ∀ k, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (c k)) (h : ∀ k, c k (2 * Real.pi) = c k 0)
    (h0 : ∀ j k, c j 0 = c k 0) (s : Set (Fin l)) :
    (trivialFrames (.ofFrame e.isFrame)).IsHolonomy a c s
      (fun k t => InstantonKnot.Official.conjugation (curveTransport e A (c k) t)
        (norm_curveTransport e (hc k) hA t)) fun k => curveTransport e A (c k) (2 * Real.pi) where
  contMDiff := hc
  apply_two_pi := h
  apply_zero := h0
  isFormAt k t _ := isFormAt_conjugation e (hc k) hA ha t
  map_mul k t u v := by
    have h1 := (star_mul_curveTransport e (hc k) hA t).1
    show _ * (u * v) * star _ = _ * u * star _ * (_ * v * star _)
    simp only [mul_assoc, ← mul_assoc (star (curveTransport e A (c k) t))
      (curveTransport e A (c k) t), h1, one_mul]
  frame_zero j k := LinearIsometryEquiv.ext fun u => by
    show _ * u * star _ = _ * u * star _
    rw [curveTransport_zero e (hc j) hA, curveTransport_zero e (hc k) hA]
  norm_eq_one k := norm_curveTransport e (hc k) hA _
  frame_two_pi k u := by
    show _ = curveTransport e A (c k) 0 * _ * star (curveTransport e A (c k) 0)
    rw [curveTransport_zero e (hc k) hA, star_one, one_mul, mul_one]
    rfl
  isMonodromy {k} _ := ⟨fun _ t => curveTransport e A (c k) t,
    ⟨fun _ => (continuous_curveTransport e (hc k) hA).continuousOn,
      fun _ _ => norm_curveTransport e (hc k) hA _, fun _ _ _ => one_mul _, fun _ _ _ => rfl⟩,
        fun _ _ => by
          beta_reduce
          rw [curveTransport_zero e (hc k) hA, one_mul]⟩

end Trivial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [LindelofSpace M] [T2Space M] {K U w : Set M}
  {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A}
  (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))

/-- **A lift and a trivialisation** differ by signs of the closed curves. -/
theorem exists_isSign {O : Opens (RegularPart (𝓡 3) (Bifold A))} {o : Manifold.Orientation (𝓡 3) O}
    {e : OrientedFrame o} (V : (quaternionBundle g ho hA hB).Trivialization e) {R : Set O}
    (hR : ∀ z ∈ R, ((toRegular A).symm z.1 : M) ∈ U \ w) : ∃ χ : (ℝ → O) → ℝ, IsSign R χ ∧
      ∀ (D : TwinData R) a, (quaternionBundle g ho hA hB).IsConnection a →
        (D.datum g ho hA hR).eval L (B + ofForm g hA P a) = D.eval e χ (V.connection a) := by
  obtain ⟨κ, G, hG, h⟩ := exists_unitFrames_twin g ho hA hB L
  obtain ⟨χ, hχ, h1⟩ := exists_isSign_of_isBundleMap (trivialFrames (.ofFrame e.isFrame))
    V.isBundleMap rfl G (R := R) fun z hz => ⟨⟨(), mem_univ _⟩, hG z.1 (hR z hz)⟩
  refine ⟨χ, hχ, fun D a ha => ?_⟩
  have hA' := V.isConnection_connection ha
  rw [TwinData.eval, CylinderData.eval_eq_loopHolonomy e _ 0 hA', CylinderDatum.eval]
  refine MeasureTheory.integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [(loopHolonomy_eq e _ hA' hA' y).1]
  rcases lt_or_ge ‖y‖ 1 with hy | hy
  · refine congrArg (· * D.tori.μ y) ?_
    rcases Nat.eq_zero_or_pos D.tori.l with hl | hl
    · have : IsEmpty (Fin D.tori.l) := hl ▸ Fin.isEmpty'
      have : IsEmpty (Fin (D.datum g ho hA hR).l) := this
      have : IsEmpty (Fin D.l) := ⟨fun k => isEmptyElim (D.pair (k, 0))⟩
      obtain ⟨z⟩ := V.nonempty
      rw [value_of_isEmpty (D.datum g ho hA hR) L _ y 1, if_pos]
      · exact congrArg D.f (Subsingleton.elim _ _)
      · obtain ⟨i, x, hx, h2⟩ := A.exists_chart ((toRegular A).symm z.1)
        refine ⟨i, x, hx, ?_⟩
        by_contra h3
        exact ((toRegular A).symm z.1).2 (h2 ▸ (A.chart_mem_iff i x hx).2 h3)
    · obtain ⟨V', m', hm', h2⟩ := h hR D hl ha hy
      obtain ⟨η, hη, hbase⟩ := D.tori.base_q
      have h3 := isHolonomy_curveTransport e hA' (a := fun x => formMap (V.matrix x)
        (V.toFibre x).symm (a x.1.1) + V.potential x) (fun _ _ => rfl)
          (c := fun j t => D.tori.q j t y) (fun j => (D.tori.contMDiff_q j).comp
            (contDiff_id.prodMk contDiff_const).contMDiff) (fun j => (D.tori.periodic_q j y).eq)
              (fun i j => hbase i j 0 y (by simp [hη.le]) hy.le) {j | (D.pair.symm j).2 = 1}
      obtain ⟨q, hq, h4⟩ := h1 (A := fun z => a z.1) (fun j hj => range_subset_iff.2 fun t => by
        obtain ⟨⟨k, i⟩, rfl⟩ := D.pair.surjective j
        obtain rfl : i = 1 := by simpa using hj
        exact D.mem_q k t y hy.le) h3 hm'
      refine h2.trans (congrArg D.f (funext fun k => ?_))
      have h5 := hχ.apply_eq_core (q := D.tori.q (D.pair (k, 1))) (D.tori.contMDiff_q _)
        (fun y => (D.tori.periodic_q _ y).eq) (D.mem_q k) hy.le
      have h6 : D.pair (k, 1) ∈ {j | (D.pair.symm j).2 = 1} := by simp
      have h7 := twin_eq_mul hq (m := fun i => curveTransport e (V.connection a)
        (fun t => D.tori.q (D.pair (k, i)) t y) (2 * Real.pi)) (m' := fun i => m' (D.pair (k, i)))
          (h3.norm_eq_one _) (hm'.norm_eq_one _) (h4 (D.pair (k, 0))).1 ((h4 (D.pair (k, 1))).2 h6)
      rw [h5] at h7
      exact h7
  · obtain ⟨r, hr, h2⟩ := D.tori.support_μ
    have h3 : D.tori.μ y = 0 := h2 y (hr.le.trans hy)
    show _ * D.tori.μ y = _ * D.tori.μ y
    rw [h3, mul_zero, mul_zero]

end FurtherProofs.Orbifold.Official
