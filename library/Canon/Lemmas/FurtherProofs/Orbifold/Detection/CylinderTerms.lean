/-
Cylinder functions over a trivial part of an orbifold as functions of slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.TrivialLoops
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.SliceTerm

/-!
# Cylinder functions as functions of slice terms

The frame of an orbifold of dimension three and a bundle are trivial over an open part of the
orbifold.  The solid tori of a cylinder function over this part are a system of loops.  So the
cylinder function is the function of a smooth slice term over the orbifold, and the slice terms
detect one-forms.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_sliceTerm`: the slice terms.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_integral_inner_ne_zero`: **they detect
  the one-forms** which are orthogonal to a gauge orbit.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold TopologicalSpace MeasureTheory
open InstantonFloer.Closed (CylinderData OrientedFrame Form alongCurve holonomy
  holonomy_eq_of_isTransport)
open FarTopology.InstantonClosed (contDiff_alongCurve re_alongCurve)
open FurtherProofs.InstantonKnot (Plane velocity)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U}

open scoped Classical in
/-- The connection form over the regular part. -/
private def formOnRegular (A₀ : Form U) (x : RegularPart (𝓡 3) X) : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => if hx : x ∈ U then A₀ i ⟨x, hx⟩ else 0

private theorem formOnRegular_apply (x : U) (i : Fin 3) : formOnRegular A₀ x.1 i = A₀ i x :=
  dif_pos x.2

/-- The bundle is trivial over the part. -/
private theorem isTrivialOver (h : F.IsPart e A₀) :
    F.onRegular.IsTrivialOver U (formOnRegular A₀) := by
  intro x hx
  obtain ⟨k, hk, h1⟩ := h.exists_gauge ⟨x, hx⟩
  refine ⟨k, hk, fun z hz => ?_⟩
  obtain ⟨-, h2, hzU, h3⟩ := h1 z hz
  exact ⟨h2, fun i => (h3 i).trans (formOnRegular_apply ⟨z, hzU⟩ i).symm⟩

/-- The differential of a map to the part. -/
private theorem mfderiv_val {q : ℝ × Plane → U} (hq : ContMDiff 𝓘(ℝ, ℝ × Plane) (𝓡 3) ∞ q)
    (p v : ℝ × Plane) : mfderiv 𝓘(ℝ, ℝ × Plane) (𝓡 3) (fun p => (q p).1) p v =
      mfderiv 𝓘(ℝ, ℝ × Plane) (𝓡 3) q p v := by
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × Plane)) (I' := 𝓡 3) (I'' := 𝓡 3) p
    ((contMDiff_subtype_val (n := 1)).mdifferentiableAt (x := q p) one_ne_zero)
    ((hq p).mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val] at h1
  exact DFunLike.congr_fun h1 v

/-- One-forms along curves in the part. -/
private theorem value_velocity (h : F.IsPart e A₀) {q : ℝ × Plane → U}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Plane) (𝓡 3) ∞ q)
    {b : RegularPart (𝓡 3) X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : Form U}
    (hb : ∀ x : U, ∀ i, b x.1 i = A i x) (p : ℝ × Plane) :
    T.onRegular.value (b (q p).1) (q p).1 (velocity (𝓡 3) (fun p => (q p).1) p) =
      alongCurve e A (fun t => q (t, p.2)) p.1 := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × Plane) (fun t : ℝ => (t, p.2)) p.1
      (ContinuousLinearMap.inl ℝ ℝ Plane) :=
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)).hasMFDerivAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun t => q (t, p.2)) p.1 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × Plane) (𝓡 3) q p (1, 0) :=
    DFunLike.congr_fun (((hq p).mdifferentiableAt (by simp)).hasMFDerivAt.comp p.1 h1).mfderiv
      (1 : ℝ)
  rw [T.onRegular.value_apply, alongCurve, h2, velocity, mfderiv_val hq]
  set v : TangentSpace (𝓡 3) (q p) := mfderiv 𝓘(ℝ, ℝ × Plane) (𝓡 3) q p (1, 0)
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· • ·) ?_ (hb _ i)
  have h3 : v = ∑ j, T.onRegular.coeff j (q p).1 v • e.toFun j (q p) := by
    simp only [h.toFun_eq]
    exact (T.onRegular.sum_coeff_smul (q p).1 v).symm
  have h4 : e.isFrame.coeff i (q p) v = ∑ j, T.onRegular.coeff j (q p).1 v *
      e.isFrame.coeff i (q p) (e.toFun j (q p)) := by
    conv_lhs => rw [h3]
    exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  simp [h4, e.isFrame.coeff_self (mem_univ _)]

variable [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- **Cylinder functions over the part** are the functions of smooth slice terms over the orbifold,
whose majorants depend only on the values in the solid tori. -/
theorem exists_sliceTerm (h : F.IsPart e A₀) (D : CylinderData U) :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧ DependsOn P.majorant.toFun
      {x | ∃ j t y, ‖y‖ ≤ 1 ∧ (D.q j t y).1.1 = x}) ∧
        ∀ a, F.IsConnection a → P.function a = D.eval e (A₀ + onPart U a) := by
  obtain ⟨η, hη, he⟩ := D.base_q
  obtain ⟨r, hr, hμ⟩ := D.support_μ
  obtain ⟨L, hL, hLc, hLh⟩ := h.isTrivialOver.exists_loopSystem
    (c := fun j p => (D.q j p.1 p.2).1) (fun j => contMDiff_subtype_val.comp (D.contMDiff_q j))
    (fun j p => (D.q j p.1 p.2).2) (fun j p hp v w hvw => D.immersion_q j p.1 p.2 hp
      ((mfderiv_val (D.contMDiff_q j) p v).symm.trans
        (hvw.trans (mfderiv_val (D.contMDiff_q j) p w))))
    (fun j t y => congrArg Subtype.val (D.periodic_q j y t)) hη
    fun j k t y ht hy => congrArg Subtype.val (he j k t y ht hy)
  have hμr : tsupport D.μ ⊆ Metric.closedBall 0 r :=
    closure_minimal (fun y hy => mem_closedBall_zero_iff.2 (not_lt.1 fun h =>
      hy (hμ y h.le))) Metric.isClosed_closedBall
  obtain ⟨P, ⟨hP1, hP2⟩, hP⟩ := F.toMetricBundle.isWindow_onRegular.exists_sliceTerm L D.contDiff_h
    (fun u hu x => D.invariant_h u x hu) D.contDiff_μ (.of_isClosed_subset
      (isCompact_closedBall 0 r) (isClosed_tsupport _) hμr)
    (hL ▸ hμr.trans (Metric.closedBall_subset_ball hr))
  refine ⟨P, ⟨hP1, hP2.mono ?_⟩, fun a ha => ?_⟩
  · rintro _ ⟨x, ⟨j, p, hp, rfl⟩, rfl⟩
    exact ⟨j, p.1, p.2, hp, by rw [hLc]⟩
  rw [hP, CylinderData.eval]
  refine integral_congr_ae (.of_forall fun y => ?_)
  rcases le_or_gt r ‖y‖ with hy | hy
  · simp only [hμ y hy, zero_mul, mul_zero]
  refine (mul_comm _ _).trans (congrArg (D.h · * D.μ y) (funext fun j => ?_))
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t => D.q j t y :=
    (D.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have ha' := h.isConnection_onPart ha
  have hA := h.isConnection.add ha'
  have h1 := funext fun t => h.value_velocity (D.contMDiff_q j) (b := a ∘ val) (A := onPart U a)
    (fun _ _ => rfl) (t, y)
  have h2 := funext fun t => h.value_velocity (D.contMDiff_q j) (b := formOnRegular A₀ + a ∘ val)
    (A := A₀ + onPart U a) (fun x i => congrArg (· + a x.1.1 i) (formOnRegular_apply x i)) (t, y)
  refine (hLh (a ∘ val) j y (hy.trans hr) (h1 ▸ ⟨(contDiff_alongCurve e hc ha').continuous,
    re_alongCurve e ha' _⟩)).trans ((congrArg (PropertyP.transport · (2 * Real.pi)) h2).trans ?_)
  have h3 := (contDiff_alongCurve e hc hA).continuous
  exact (holonomy_eq_of_isTransport e (fun i => (hA i).1.continuous) (hc.of_le (by simp))
    ⟨PropertyP.transport_zero h3, fun t _ => by
      rw [neg_mul]
      exact (PropertyP.hasDerivAt_transport h3 t).hasDerivWithinAt⟩).symm

/-- **Cylinder functions detect one-forms** which are orthogonal to the gauge orbit of a connection
without parallel sections. -/
theorem exists_integral_inner_ne_zero [CompactSpace X] [ConnectedSpace X]
    {a b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsPart e A₀) (ha : F.IsConnection a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
    (hb : F.IsConnection b) (hd : F.covDivergence a b = 0) (hb0 : b ≠ 0) :
    ∃ P : SliceTerm F, (P.IsSmoothTerm ∧ ∃ D : CylinderData U, ∀ a, F.IsConnection a →
      P.function a = D.eval e (A₀ + onPart U a)) ∧ ∫ y, ⟪P.toFun a y, b y⟫ ∂T.volume ≠ 0 := by
  obtain ⟨D, hD⟩ := h.exists_deriv_eval_ne_zero ha h0 hb hd hb0
  obtain ⟨P, ⟨hP, -⟩, hPD⟩ := h.exists_sliceTerm D
  refine ⟨P, ⟨hP, D, hPD⟩, fun h2 => hD ?_⟩
  have h3 := P.hasDerivAt_function 0 (ha.line hb)
  have h4 (s : ℝ) : P.function (a + s • b) = D.eval e (A₀ + onPart U a + s • onPart U b) := by
    rw [hPD _ ((ha.line hb).isConnection s)]
    exact congrArg (D.eval e) (add_assoc _ _ _).symm
  have h5 (x : X) : _root_.deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simp only [h4, h5, zero_smul, add_zero, h2] at h3
  exact h3.deriv

end FurtherProofs.Orbifold.QuaternionBundle.IsPart
