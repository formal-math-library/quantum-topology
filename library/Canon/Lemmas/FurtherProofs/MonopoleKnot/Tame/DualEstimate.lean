/-
Derivatives of a gradient in Sobolev spaces of negative order.
-/
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.PathNorm

/-!
# Sobolev spaces of negative order

Derivatives of all orders of the gradient of a function of pairs are symmetric in the last direction
and the pair they are paired with.  So they extend to the dual Sobolev spaces of paths as soon as
they extend to the Sobolev spaces.

## Main results

* `FurtherProofs.MonopoleKnot.IsGradientOf.fieldInner_fieldDerivative_cons`: the symmetry.
* `FurtherProofs.MonopoleKnot.IsGradientOf.extendsContinuously_dual`: negative orders.
-/

open scoped Manifold ContDiff Topology Quaternion
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Derivatives in two variables commute. -/
theorem deriv_deriv_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V}
    (hF : ContDiff ℝ ∞ F) (s t : ℝ) :
    deriv (fun s => deriv (fun t => F (s, t)) t) s =
      deriv (fun t => deriv (fun s => F (s, t)) s) t := by
  have h1 : ∀ s t, deriv (fun t => F (s, t)) t = fderiv ℝ F (s, t) (0, 1) := fun s t =>
    ((hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  have h2 : ∀ s t, deriv (fun s => F (s, t)) s = fderiv ℝ F (s, t) (1, 0) := fun s t =>
    ((hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun s => (s, t)) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv
  have hD : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
    (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  simp only [h1, h2]
  have h3 : deriv (fun s => fderiv ℝ F (s, t) (0, 1)) s =
      fderiv ℝ (fderiv ℝ F) (s, t) (1, 0) (0, 1) :=
    ((ContinuousLinearMap.apply ℝ V ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt s
      (hD.hasFDerivAt.comp_hasDerivAt (f := fun s => (s, t)) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))).deriv
  have h4 : deriv (fun t => fderiv ℝ F (s, t) (1, 0)) t =
      fderiv ℝ (fderiv ℝ F) (s, t) (0, 1) (1, 0) :=
    ((ContinuousLinearMap.apply ℝ V ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt t
      (hD.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))).deriv
  rw [h3, h4]
  exact ((hF.contDiffAt.of_le (m := 2) (by norm_cast)).isSymmSndFDerivAt (by simp)) _ _

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- A derivative of a smooth map along a fixed direction is a smooth map. -/
theorem IsSmoothMap.fieldDerivative (hq : IsSmoothMap q) {n : ℕ} {h : Fin n → MonopoleFloer.Field Y}
    (hh : ∀ i, IsSmoothField (h i)) : IsSmoothMap fun x => fieldDerivative q h x :=
  fun _ _ hz => isSmoothFamily_fieldDerivative hq (fun i => isSmoothFamily_const (hh i)) hz

omit [IsManifold (𝓡 3) ∞ Y] in
/-- **Two derivatives of a smooth map commute.** -/
theorem IsSmoothMap.fieldDerivative_comm (hq : IsSmoothMap q) {x v w : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hv : IsSmoothField v) (hw : IsSmoothField w) :
    MonopoleFloer.fieldDerivative (fun x => MonopoleFloer.fieldDerivative q ![v] x) ![w] x =
      MonopoleFloer.fieldDerivative (fun x => MonopoleFloer.fieldDerivative q ![w] x) ![v] x := by
  have hz : IsSmoothFamily fun p : ℝ × ℝ => x + p.1 • w + p.2 • v :=
    isSmoothFamily_add (isSmoothFamily_add (isSmoothFamily_const hx)
      (isSmoothFamily_smul (isSmoothFamily_const hw) contDiff_fst))
        (isSmoothFamily_smul (isSmoothFamily_const hv) contDiff_snd)
  have h := fun y => contDiff_of_isSmoothFamily (hq.isSmoothFamily hz) y
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
  · have h1 := deriv_deriv_comm (h y).1 0 0
    simpa [fieldDerivative_succ, fieldDerivative_zero, add_right_comm x] using h1
  · have h1 := deriv_deriv_comm (h y).2 0 0
    simpa [fieldDerivative_succ, fieldDerivative_zero, add_right_comm x] using h1

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The derivative of the first direction is the last one to be taken. -/
theorem fieldDerivative_cons {n : ℕ} (v : MonopoleFloer.Field Y) (h : Fin n → MonopoleFloer.Field Y)
    (x : MonopoleFloer.Field Y) : fieldDerivative q (Fin.cons v h : Fin (n + 1) → _) x =
      fieldDerivative (fun x => fieldDerivative q h x) ![v] x :=
  rfl

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {f : MonopoleFloer.Field Y → ℝ}
include he

/-- **The derivatives of a gradient are symmetric** in the last direction and the pair they are
paired with. -/
theorem IsGradientOf.fieldInner_fieldDerivative_cons (hf : IsGradientOf e f q) (hq : IsSmoothMap q)
    {n : ℕ} {h : Fin n → MonopoleFloer.Field Y} (hh : ∀ i, IsSmoothField (h i))
    {x v w : MonopoleFloer.Field Y} (hx : IsSmoothField x) (hv : IsSmoothField v)
    (hw : IsSmoothField w) :
    fieldInner e (fieldDerivative q (Fin.cons v h : Fin (n + 1) → _) x) w =
      fieldInner e (fieldDerivative q (Fin.cons w h : Fin (n + 1) → _) x) v := by
  induction n generalizing x v w with
  | zero => exact hf.fieldInner_fieldDerivative he hq hx hv hw
  | succ n ih =>
    have ht : ∀ i, IsSmoothField (Fin.tail h i) := fun i => hh i.succ
    have hr : IsSmoothMap fun x => fieldDerivative q (Fin.tail h) x := hq.fieldDerivative ht
    have key : ∀ {v w : MonopoleFloer.Field Y}, IsSmoothField v → IsSmoothField w →
        HasDerivAt (fun s : ℝ => fieldInner e (fieldDerivative q
          (Fin.cons v (Fin.tail h) : Fin (n + 1) → _) (x + s • h 0)) w)
        (fieldInner e (fieldDerivative q (Fin.cons v h : Fin (n + 2) → _) x) w) 0 := by
      intro v w hv hw
      have h1 := hasDerivAt_fieldInner he (hq.fieldDerivative (h := (Fin.cons v (Fin.tail h) :
        Fin (n + 1) → _)) (Fin.cases hv ht)) hx (hh 0) hw
      refine h1.congr_deriv ?_
      rw [fieldDerivative_cons, ← Fin.cons_self_tail h]
      simp only [fieldDerivative_cons, Fin.tail_cons, Fin.cons_zero]
      rw [hr.fieldDerivative_comm hx hv (hh 0)]
    refine (key hv hw).unique ((key hw hv).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun s => ih ht (isSmoothField_add_smul hx (hh 0) s) hv hw))

/-- Norms of negative order bound the pairing. -/
theorem pathPairing_le_mul {v g : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v)
    (hg : IsSmoothFamily g) (hsupp : tsupport g ⊆ Ioo 0 1) (j : ℕ) :
    pathPairing e v g ≤ dualPathNorm e j v * pathNormNat e j g := by
  have hb := bddAbove_pathPairing he hv j
  have hN : 0 ≤ pathNormNat e j g := Real.sqrt_nonneg _
  have h0 : 0 ≤ dualPathNorm e j v := Real.sSup_nonneg' ⟨_, ⟨0, ⟨contMDiff_const, contMDiff_const⟩,
    by simp [tsupport], by simp [pathNormNat, timeDeriv, fieldNorm, derivNormSq_const_zero], rfl⟩,
    by simp [pathPairing, fieldInner]⟩
  have key : ∀ c, pathNormNat e j g < c → pathPairing e v g ≤ dualPathNorm e j v * c := by
    intro c hc
    have hc0 : 0 < c := hN.trans_lt hc
    have h1 : pathPairing e v (c⁻¹ • g) = c⁻¹ * pathPairing e v g := by
      simp only [pathPairing, fieldInner, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun y => ?_))
      simp [inner_smul_right, Fin.sum_univ_three]
      ring
    have h2 : pathPairing e v (c⁻¹ • g) ≤ dualPathNorm e j v := le_csSup hb ⟨c⁻¹ • g,
      isSmoothFamily_smul hg contDiff_const, (tsupport_comp_subset
        (g := fun x : MonopoleFloer.Field Y => c⁻¹ • x) (smul_zero _) g).trans hsupp, by
          rw [pathNormNat_smul he j hg, abs_of_pos (inv_pos.2 hc0), inv_mul_le_one₀ hc0]
          exact hc.le, rfl⟩
    rwa [h1, inv_mul_le_iff₀ hc0, mul_comm c] at h2
  refine le_of_forall_pos_le_add fun ε hε => (key (pathNormNat e j g +
    ε / (dualPathNorm e j v + 1)) (lt_add_of_pos_right _ (by positivity))).trans ?_
  rw [mul_add]
  refine add_le_add le_rfl ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

omit [CompactSpace Y] he in
theorem fieldInner_comm (x y : MonopoleFloer.Field Y) : fieldInner e x y = fieldInner e y x := by
  simp only [fieldInner, real_inner_comm, mul_comm]

/-- The pairing with a derivative along a path. -/
theorem IsGradientOf.pathPairing_slicewiseDerivative (hf : IsGradientOf e f q) (hq : IsSmoothMap q)
    {n : ℕ} {h : Fin (n + 1) → ℝ → MonopoleFloer.Field Y} (hh : ∀ i, IsSmoothFamily (h i))
    {z g : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (hg : IsSmoothFamily g) (t : ℝ) :
    fieldInner e (slicewiseDerivative q h z t) (g t) = fieldInner e (h 0 t)
      (slicewiseDerivative q (Fin.cons g (Fin.tail h) : Fin (n + 1) → _) z t) := by
  have hs : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → IsSmoothField (z t) :=
    fun hz => isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp hz contDiff_const)
  have h1 := hf.fieldInner_fieldDerivative_cons he hq (fun i => hs (hh (Fin.succ i))) (hs hz)
    (hs (hh 0)) (hs hg)
  have h2 : (fun i => h i t) = (Fin.cons (h 0 t) fun i => h (Fin.succ i) t : Fin (n + 1) → _) :=
    funext fun i => by cases i using Fin.cases <;> rfl
  have h3 : (fun i => (Fin.cons g (Fin.tail h) : Fin (n + 1) → ℝ → MonopoleFloer.Field Y) i t) =
      (Fin.cons (g t) fun i => h (Fin.succ i) t : Fin (n + 1) → _) :=
    funext fun i => by cases i using Fin.cases <;> rfl
  rw [slicewiseDerivative, slicewiseDerivative, h2, h3, h1, fieldInner_comm]

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] he in
/-- The derivative along a path vanishes where the last direction vanishes. -/
theorem slicewiseDerivative_eq_zero {n : ℕ} (h : Fin n → ℝ → MonopoleFloer.Field Y)
    (z : ℝ → MonopoleFloer.Field Y) {g : ℝ → MonopoleFloer.Field Y} {t : ℝ} (hg : g t = 0) :
    slicewiseDerivative q (Fin.cons g h : Fin (n + 1) → _) z t = 0 := by
  refine Prod.ext (funext fun y => ?_) (funext fun y => ?_) <;>
    simp [slicewiseDerivative, fieldDerivative_succ, hg]

/-- **Derivatives of a gradient extend to negative orders.** -/
theorem IsGradientOf.extendsContinuously_dual (hf : IsGradientOf e f q) (hq : IsSmoothMap q)
    {j k n : ℕ} (h : ExtendsContinuously e q k
      (Fin.cons (pathNormNat e j) fun _ : Fin n => pathNormNat e k) (pathNormNat e j)) :
    ExtendsContinuously e q k (Fin.cons (dualPathNorm e j) fun _ : Fin n => pathNormNat e k)
      (dualPathNorm e j) := by
  have hd : ∀ v : ℝ → MonopoleFloer.Field Y, 0 ≤ dualPathNorm e j v := fun v =>
    Real.sSup_nonneg' ⟨_, ⟨0, ⟨contMDiff_const, contMDiff_const⟩, by simp [tsupport],
      by simp [pathNormNat, timeDeriv, fieldNorm, derivNormSq_const_zero], rfl⟩,
      by simp [pathPairing, fieldInner]⟩
  -- the bound of the dual norm by the norms of the derivatives along test paths
  have key : ∀ (hs : Fin (n + 1) → ℝ → MonopoleFloer.Field Y) (U : ℝ → MonopoleFloer.Field Y)
      (V : (ℝ → MonopoleFloer.Field Y) → ℝ → MonopoleFloer.Field Y) (C : ℝ), 0 ≤ C →
      IsSmoothFamily (hs 0) → (∀ g, IsSmoothFamily g → IsSmoothFamily (V g) ∧
        (∀ t, g t = 0 → V g t = 0) ∧ (∀ t, fieldInner e (U t) (g t) =
          fieldInner e (hs 0 t) (V g t)) ∧ pathNormNat e j (V g) ≤ C * (pathNormNat e j g *
            ∏ i : Fin n, pathNormNat e k (hs i.succ))) →
      dualPathNorm e j U ≤ C * (dualPathNorm e j (hs 0) *
        ∏ i : Fin n, pathNormNat e k (hs i.succ)) := fun hs U V C hC h0 hV => by
    have hP : 0 ≤ ∏ i : Fin n, pathNormNat e k (hs i.succ) :=
      Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _
    refine Real.sSup_le ?_ (mul_nonneg hC (mul_nonneg (hd _) hP))
    rintro r ⟨g, hg, hsupp, hn, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := hV g hg
    have h5 := pathPairing_le_mul he h0 h1
      ((closure_mono fun t => mt (h2 t)).trans hsupp) j
    simp only [pathPairing, ← h3] at h5
    refine h5.trans ((mul_le_mul_of_nonneg_left h4 (hd _)).trans ?_)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hd _)) hC
    exact mul_le_of_le_one_left hP hn
  have hcons : ∀ {hs : Fin (n + 1) → ℝ → MonopoleFloer.Field Y} {g : ℝ → MonopoleFloer.Field Y},
      (∀ i, IsSmoothFamily (hs i)) → IsSmoothFamily g →
      ∀ i, IsSmoothFamily ((Fin.cons g (Fin.tail hs) : Fin (n + 1) → _) i) := fun hs hg i => by
    cases i using Fin.cases
    exacts [hg, hs _]
  have hD : ∀ {hs : Fin (n + 1) → ℝ → MonopoleFloer.Field Y}, (∀ i, IsSmoothFamily (hs i)) →
      ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z →
        IsSmoothFamily (slicewiseDerivative q hs z) := fun hh _ hz =>
    isSmoothFamily_fieldDerivative hq hh hz
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨C, hC⟩ := h.1 z hz
    refine ⟨|C|, fun hs hh => ?_⟩
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hC ⊢
    refine key hs _ (fun g => slicewiseDerivative q (Fin.cons g (Fin.tail hs) : Fin (n + 1) → _) z)
      |C| (abs_nonneg C) (hh 0) fun g hg => ⟨hD (hcons hh hg) hz,
        fun t => slicewiseDerivative_eq_zero _ _,
        hf.pathPairing_slicewiseDerivative he hq hh hz hg, (hC _ (hcons hh hg)).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_abs_self C) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun i _ => Real.sqrt_nonneg _))
  · filter_upwards [h.2 z hz hc ε hε] with p hp hs hh
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at hp ⊢
    refine key hs _ (fun g =>
      slicewiseDerivative q (Fin.cons g (Fin.tail hs) : Fin (n + 1) → _) (z p.1) -
        slicewiseDerivative q (Fin.cons g (Fin.tail hs) : Fin (n + 1) → _) (z p.2))
      ε hε.le (hh 0) fun g hg => ?_
    have h1 := fun i => hD (hcons hh hg) (hz i)
    have hs : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → ∀ t, IsSmoothField (z t) :=
      fun hz t => isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp hz contDiff_const)
    refine ⟨⟨(h1 p.1).1.sub (h1 p.2).1, (h1 p.1).2.sub (h1 p.2).2⟩, fun t ht => ?_, fun t => ?_,
      hp _ (hcons hh hg)⟩
    · rw [Pi.sub_apply, slicewiseDerivative_eq_zero _ _ ht, slicewiseDerivative_eq_zero _ _ ht,
        sub_zero]
    · rw [Pi.sub_apply, Pi.sub_apply, fieldInner_sub_left he (hs (hD hh (hz p.1)) t)
        (hs (hD hh (hz p.2)) t) (hs hg t), fieldInner_comm (_ : MonopoleFloer.Field Y) (_ - _),
        fieldInner_sub_left he (hs (h1 p.1) t) (hs (h1 p.2) t) (hs (hh 0) t),
        hf.pathPairing_slicewiseDerivative he hq hh (hz p.1) hg,
        hf.pathPairing_slicewiseDerivative he hq hh (hz p.2) hg, fieldInner_comm,
        fieldInner_comm (_ : MonopoleFloer.Field Y) (slicewiseDerivative _ _ (z p.2) t)]

end FurtherProofs.MonopoleKnot
