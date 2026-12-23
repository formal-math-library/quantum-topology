/-
Closed two-forms on Riemannian manifolds are exact near each point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FramePrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece

/-!
# Closed two-forms

A two-form on a Riemannian manifold is given by its components in a frame which need not be
continuous.  It is closed if the cyclic sums of the components of its covariant derivative are zero,
since the Levi-Civita connection has no torsion.  Near each point it is then an exterior derivative.

## Main results

* `FurtherProofs.InstantonKnot.frameDeriv_read_forms_forms`: the derivatives of the components in
  a gauge.
* `FurtherProofs.InstantonKnot.exists_extDeriv_eventuallyEq_of_gauge`: primitives in a gauge.
* `FurtherProofs.InstantonKnot.exists_extDeriv_eventuallyEq_of_closed`: closed two-forms are exact
  near each point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

/-- The covariant derivative of a form with two indices along the frame of a gauge. -/
theorem frameDeriv_read_forms_forms {η : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hη : (trivial T ℝ).forms.forms.IsSmooth η) {k : T.Index} {x : M} (hk : x ∈ T.source k)
    (i j l : Fin n) :
    frameDeriv (T.gauge k) i (fun y => (trivial T ℝ).forms.forms.read k η y j l) x =
      ∑ p, ∑ q, ∑ r, T.turn k x i p * T.turn k x j q * T.turn k x l r *
        (trivial T ℝ).forms.forms.deriv p η x q r +
      ∑ m, T.leviCivita k i l m x * (trivial T ℝ).forms.forms.read k η x j m +
      ∑ m, T.leviCivita k i j m x * (trivial T ℝ).forms.forms.read k η x m l := by
  have h1 := congrArg (fun v : PiLp 2 fun _ : Fin n => ℝ => v l)
    (sum_turn_forms_deriv (F := (trivial T ℝ).forms) hk (hη.isDiffAt x) i j)
  have h2 : MDifferentiableAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ)
      ((trivial T ℝ).forms.forms.read k η) x := (hη.contMDiffAt hk).mdifferentiableAt (by simp)
  have h2 := (PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) j).differentiableAt
    |>.comp_mdifferentiableAt h2
  have h3 : frameDeriv (T.gauge k) i
      (fun y => (trivial T ℝ).forms.forms.read k η y j l) x =
      frameDeriv (T.gauge k) i (fun y => (trivial T ℝ).forms.forms.read k η y j) x l :=
    frameDeriv_clm_apply (T.gauge k) i (PiLp.proj 2 (fun _ : Fin n => ℝ) l)
      (f := fun y => (trivial T ℝ).forms.forms.read k η y j) h2
  have h4 (p : Fin n) (v : PiLp 2 fun _ : Fin n => ℝ) : (trivial T ℝ).forms.form k p x v l =
      -∑ m, T.connection k p x l m * v m := by
    simp [forms_form_apply]
  have h5 (v : PiLp 2 fun _ : Fin n => ℝ) : ∑ p, T.turn k x i p *
      (trivial T ℝ).forms.form k p x v l = -∑ m, T.leviCivita k i l m x * v m := by
    simp only [h4, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, ← T.sum_turn_mul_connection,
      Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  simp only [PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    smul_eq_mul, h5, forms_turn_apply, trivial_turn, LinearIsometryEquiv.coe_refl, id_eq,
    Finset.mul_sum, ← mul_assoc] at h1
  rw [h3, h1]
  abel

variable [T2Space M]

/-- **Primitives in a gauge.**  A two-form which in a gauge is the exterior derivative of a one-form
is exact near each point of the gauge. -/
theorem exists_extDeriv_eventuallyEq_of_gauge {k : T.Index} {x : T.piece k}
    {a : Fin n → T.piece k → ℝ} (ha : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (a i)) {η : M → Fin n → Fin n → ℝ}
    (had : ∀ᶠ y in 𝓝 x, ∀ i j, frameDeriv (T.gaugeFrame k) i (a j) y -
      frameDeriv (T.gaugeFrame k) j (a i) y -
        ∑ m, structureFunction (T.isLocalFrameOn_gaugeFrame k) i j m y * a m y =
          ∑ p, ∑ q, (T.turn k y i p * T.turn k y j q) • η y p q) :
    ∃ b, (trivial T ℝ).forms.IsSmooth b ∧ ∀ᶠ y in 𝓝 (x : M), ∀ i j,
      (trivial T ℝ).extDeriv b i j y = η y i j := by
  obtain ⟨B⟩ : Nonempty (SmoothBumpFunction I x) := inferInstance
  let u : T.piece k → PiLp 2 fun _ : Fin n => ℝ := fun y => WithLp.toLp 2 fun i => B y * a i y
  have hu : ContMDiff I 𝓘(ℝ, PiLp 2 fun _ : Fin n => ℝ) ∞ u :=
    (PiLp.contDiff_toLp (n := ∞)).contMDiff.comp
      (contMDiff_pi_space.2 fun i => B.contMDiff.mul (ha i))
  have huc : HasCompactSupport u := B.hasCompactSupport.mono fun y hy hB => hy (by
    ext i
    simp [u, hB])
  have hus := (trivial T ℝ).forms.isSmooth_ofPiece hu huc
  refine ⟨(trivial T ℝ).forms.ofPiece k u, hus, ?_⟩
  suffices h : ∀ᶠ y : T.piece k in 𝓝 x, ∀ p q,
      (trivial T ℝ).extDeriv ((trivial T ℝ).forms.ofPiece k u) p q y = η y p q by
    rw [← map_nhds_subtype_coe_eq_nhds x.2 ((T.isOpen_source k).mem_nhds x.2)]
    exact h
  filter_upwards [had, B.eventuallyEq_one.eventually_nhds] with y hy hyB p q
  have h1 (i j : Fin n) : frameDeriv (T.gauge k) i
      (fun z => (trivial T ℝ).forms.read k ((trivial T ℝ).forms.ofPiece k u) z j) y =
      frameDeriv (T.gaugeFrame k) i (a j) y := by
    have h2 := (PiLp.proj 2 (fun _ : Fin n => ℝ) j).differentiableAt.comp_mdifferentiableAt
      ((hus.contMDiffAt y.2).mdifferentiableAt (by simp))
    rw [← MetricFrame.frameDeriv_gaugeFrame_eq (f := fun z => (trivial T ℝ).forms.read k
      ((trivial T ℝ).forms.ofPiece k u) z j) h2]
    refine congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (T.gaugeFrame k i y))
      (Filter.EventuallyEq.mfderiv_eq ?_)
    filter_upwards [hyB] with z hz
    rw [read_ofPiece]
    simp [u, hz]
  have h2 (i j : Fin n) : ∑ p, ∑ q, (T.turn k y i p * T.turn k y j q) •
      (trivial T ℝ).extDeriv ((trivial T ℝ).forms.ofPiece k u) p q y =
      ∑ p, ∑ q, (T.turn k y i p * T.turn k y j q) • η y p q := by
    have h3 := sum_turn_extDeriv y.2 (hus.isDiffAt y) i j
    simp only [h1, trivial_turn, LinearIsometryEquiv.coe_refl, id_eq, trivial_form, read_ofPiece,
      LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero, add_zero] at h3
    have h4 (m : Fin n) : u y m = a m y := by simp [u, hyB.self_of_nhds]
    rw [h3, ← hy i j]
    simp only [h4, smul_eq_mul, T.structureFunction_gaugeFrame]
  rw [← T.sum_turn_sum_turn k y (fun p q =>
    (trivial T ℝ).extDeriv ((trivial T ℝ).forms.ofPiece k u) p q y), ← T.sum_turn_sum_turn k y
    (fun p q => η y p q)]
  simp only [h2]

/-- **Closed two-forms are exact near each point.** -/
theorem exists_extDeriv_eventuallyEq_of_closed [BoundarylessManifold I M]
    {η : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
    (hη : (trivial T ℝ).forms.forms.IsSmooth η) (hs : ∀ x i j, η x i j = -η x j i)
    (hd : ∀ x i j l, (trivial T ℝ).forms.forms.deriv i η x j l +
      (trivial T ℝ).forms.forms.deriv j η x l i + (trivial T ℝ).forms.forms.deriv l η x i j = 0)
    (x : M) : ∃ a, (trivial T ℝ).forms.IsSmooth a ∧ ∀ᶠ y in 𝓝 x, ∀ i j,
      (trivial T ℝ).extDeriv a i j y = η y i j := by
  set k := T.index x
  have hx : x ∈ T.source k := T.mem_source_index x
  let w : Fin n → Fin n → T.piece k → ℝ := fun i j y => (trivial T ℝ).forms.forms.read k η y i j
  have hr (i j : Fin n) {y : M} (hy : y ∈ T.source k) :
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (trivial T ℝ).forms.forms.read k η y i j) y :=
    ((PiLp.proj 2 (fun _ : Fin n => ℝ) j).comp
      (PiLp.proj 2 (fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) i)).contMDiff.contMDiffAt.comp y
        (hη.contMDiffAt hy)
  have hw (i j : Fin n) : ContMDiff I 𝓘(ℝ) ∞ (w i j) := fun y =>
    (hr i j y.2).comp y (contMDiff_subtype_val y)
  have hws (i j : Fin n) (y : T.piece k) : w i j y = -w j i y := by
    have h1 := (trivial T ℝ).isParallel_swapForm.turn y.2 (η y)
    have h2 : swapForm (η y) = -η y := by
      ext i j
      exact hs y j i
    rw [h2, map_neg] at h1
    have h3 := congrArg (fun v : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ => v j i) h1
    exact h3.symm
  have hwd (i j l : Fin n) (y : T.piece k) : frameDeriv (T.gaugeFrame k) i (w j l) y =
      frameDeriv (T.gauge k) i (fun y => (trivial T ℝ).forms.forms.read k η y j l) y :=
    MetricFrame.frameDeriv_gaugeFrame_eq ((hr j l y.2).mdifferentiableAt (by simp)) i
  obtain ⟨a, ha, had⟩ := exists_frameDeriv_sub_eventuallyEq (T.isLocalFrameOn_gaugeFrame k) hw hws
    (fun i j l y => by
      set c : Fin n → Fin n → Fin n → ℝ := fun p q r => (trivial T ℝ).forms.forms.deriv p η y q r
      have h1 : ∑ p, ∑ q, ∑ r, T.turn k y j p * T.turn k y l q * T.turn k y i r * c p q r =
          ∑ p, ∑ q, ∑ r, T.turn k y i p * T.turn k y j q * T.turn k y l r * c q r p := by
        refine ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      have h2 : ∑ p, ∑ q, ∑ r, T.turn k y l p * T.turn k y i q * T.turn k y j r * c p q r =
          ∑ p, ∑ q, ∑ r, T.turn k y i p * T.turn k y j q * T.turn k y l r * c r p q := by
        refine (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans ?_
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      have h3 : ∑ p, ∑ q, ∑ r, T.turn k y i p * T.turn k y j q * T.turn k y l r * c p q r +
          ∑ p, ∑ q, ∑ r, T.turn k y i p * T.turn k y j q * T.turn k y l r * c q r p +
          ∑ p, ∑ q, ∑ r, T.turn k y i p * T.turn k y j q * T.turn k y l r * c r p q = 0 := by
        simp only [← Finset.sum_add_distrib, ← mul_add, c, hd, mul_zero, Finset.sum_const_zero]
      simp only [hwd, frameDeriv_read_forms_forms hη y.2, T.structureFunction_gaugeFrame,
        ← T.leviCivita_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h4 (i j l : Fin n) : ∑ m, T.leviCivita k i j m y *
          (trivial T ℝ).forms.forms.read k η y l m = -∑ m, T.leviCivita k i j m y * w m l y := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun m _ => by rw [← mul_neg, ← hws l m y]
      rw [h4, h4, h4]
      linear_combination h1 + h2 + h3) ⟨x, hx⟩
  refine exists_extDeriv_eventuallyEq_of_gauge (x := ⟨x, hx⟩) ha (η := fun y i j => η y i j)
    (had.mono fun y hy i j => (hy i j).trans ?_)
  have h6 : w i j y = (∑ p, T.turn k y i p • (trivial T ℝ).forms.turn k y (η y p)) j := rfl
  rw [h6, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [PiLp.smul_apply, forms_turn_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ => smul_smul _ _ _

end FurtherProofs.InstantonKnot
