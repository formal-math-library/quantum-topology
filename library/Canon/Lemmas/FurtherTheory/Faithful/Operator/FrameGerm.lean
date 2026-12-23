/-
Hamiltonian frames in holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.FrameRing
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Local

/-!
# Hamiltonian frames in holomorphic coordinates

In holomorphic coordinates the germs of a Hamiltonian frame are a Hamiltonian frame in the ring of
germs of smooth functions.  This gives the curvature of the connection form `∑ a i dH i` of the
canonical bundle, and the part of type `(0, 1)` of its variation with the complex structure.

## Main results

* `FurtherTheory.Faithful.exists_isHamiltonianRing`: the germs.
* `FurtherTheory.Faithful.IsHitchinDatum.curvature`: the curvature of the connection form.
* `FurtherTheory.Faithful.IsHitchinDatum.variation`: the variation of the connection form.
-/

open Filter Matrix
open scoped Topology ContDiff ComplexConjugate

noncomputable section

namespace FurtherTheory.Faithful

open smoothGerm

variable {κ ι W : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivative along a vector of the germ of a function of the second variable. -/
theorem smoothGerm.IsGermOf.deriv_snd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {y : W × V} {γ : smoothGerm y} {f : V → ℂ} (h : IsGermOf γ fun z => f z.2) (v : V) :
    IsGermOf (smoothGerm.deriv (0, v) γ) fun z => fderiv ℝ f z.2 v := by
  refine (h.deriv (0, v)).congr ?_
  filter_upwards [continuousAt_snd.eventually (eventually_differentiableAt h.contDiffAt_snd)]
    with z hz
  have h2 := hz.hasFDerivAt.comp z (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  exact congrArg (fun L : W × V →L[ℝ] ℂ => L (0, v)) h2.fderiv

/-- The complex form of a real function, near a point where it is smooth. -/
theorem smooth_ofReal_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}
    {x : V} (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (fun x => (f x : ℂ)) x ∧
      ∀ᶠ x in 𝓝 x, ⇑(fderiv ℝ (fun x => (f x : ℂ)) x) = fun v => (fderiv ℝ f x v : ℂ) := by
  refine ⟨Complex.ofRealCLM.contDiff.contDiffAt.comp _ hf, ?_⟩
  filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with x hx
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp x (hx.differentiableAt (by simp)).hasFDerivAt
  exact funext fun v => congrArg (fun L : V →L[ℝ] ℂ => L v) h1.fderiv

/-- The derivative of the germ of a real function of the second variable. -/
theorem isGermOf_wderiv_ofReal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {y : W × V}
    {f : V → ℝ} (hf : ContDiffAt ℝ ∞ f y.2) {γ : smoothGerm y}
    (h : IsGermOf γ fun z => (f z.2 : ℂ)) (c : ℂ) (v : V) :
    IsGermOf (wderiv c v γ) fun z => typePart c (fun v => (fderiv ℝ f z.2 v : ℂ)) v :=
  (IsGermOf.wderiv_snd (f := fun x => (f x : ℂ)) h c v).congr
    ((continuousAt_snd.eventually (smooth_ofReal_comp hf).2).mono fun z hz => by simp only [hz])

omit [Fintype κ] in
/-- The parts of real linear forms on the dual vectors. -/
theorem sum_mul_typePart {L : ι → (κ → ℂ) → ℝ} {Y : ι → κ → ℂ} (h : ∀ v, ∑ i, L i v • Y i = v)
    (a b : κ) :
    ∑ i, Y i a * typePart (-Complex.I) (fun v => (L i v : ℂ)) (Pi.single b 1) =
        (if a = b then 1 else 0) ∧
      ∑ i, Y i a * typePart Complex.I (fun v => (L i v : ℂ)) (Pi.single b 1) = 0 := by
  obtain ⟨e1, e2⟩ := sum_typePart_mul_conj h a b
  have hc : ∀ (c : ℂ) (L : (κ → ℂ) → ℝ) v, conj (typePart c (fun v => (L v : ℂ)) v) =
      typePart (conj c) (fun v => (L v : ℂ)) v := fun c L v => by
    simp [typePart, Complex.conj_ofNat]
  constructor
  · have e3 := congrArg (starRingEnd ℂ) e1
    rw [map_sum] at e3
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e3.trans (by split_ifs <;> simp))
    rw [map_mul, Complex.conj_conj, hc, Complex.conj_I, mul_comm]
  · have e3 := congrArg (starRingEnd ℂ) e2
    rw [map_sum] at e3
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (e3.trans (map_zero _))
    rw [map_mul, Complex.conj_conj, hc, map_neg, Complex.conj_I, neg_neg, mul_comm]

variable {l : ℕ} {U : Set (κ → ℂ)} {B : (κ → ℂ) → (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℝ}
  {φ : (κ → ℂ) → ℝ} {ψ : (κ → ℂ) → ℂ} {G : Matrix κ κ ((κ → ℂ) → ℂ)}
  (hd : IsHitchinDatum B G φ l U ψ) {y : W × (κ → ℂ)} (hy : y.2 ∈ U)
  {ϑ : W × (κ → ℂ) → W × (κ → ℂ) →L[ℝ] ℝ} (hϑ : ContDiffAt ℝ ∞ ϑ y)
  (hB : ∀ᶠ z in 𝓝 y, ∀ v w,
    fderiv ℝ ϑ z (0, v) (0, w) - fderiv ℝ ϑ z (0, w) (0, v) = -B z.2 v w)
  {H : ι → (κ → ℂ) → ℝ} {X Y : ι → (κ → ℂ) → κ → ℂ}
  (hH : ∀ i, ContDiffAt ℝ ∞ (H i) y.2) (hX : ∀ i a, ContDiffAt ℝ ∞ (fun x => X i x a) y.2)
  (hY : ∀ i a, ContDiffAt ℝ ∞ (fun x => Y i x a) y.2)
  (hXH : ∀ᶠ x in 𝓝 y.2, ∀ i v, B x (X i x) v = fderiv ℝ (H i) x v)
  (hYH : ∀ᶠ x in 𝓝 y.2, ∀ v, ∑ i, fderiv ℝ (H i) x v • Y i x = v)

include hd hy hB hH hX hY hXH hYH in
/-- The germs of the functions and the fields of a Hamiltonian frame. -/
theorem exists_isHamiltonianRing : ∃ (r : ι → smoothGerm y) (u ν ξ ξ' : Matrix ι κ (smoothGerm y)),
    (∀ i, IsGermOf (r i) fun z => (H i z.2 : ℂ)) ∧ (∀ i a, IsGermOf (u i a) fun z => Y i z.2 a) ∧
      (∀ i a, IsGermOf (ν i a) fun z => conj (Y i z.2 a)) ∧
      (∀ i a, IsGermOf (ξ i a) fun z => X i z.2 a) ∧
      (∀ i a, IsGermOf (ξ' i a) fun z => conj (X i z.2 a)) ∧
    IsHamiltonianRing (fun a => wderiv (-Complex.I) (Pi.single a 1))
      (fun a => wderiv Complex.I (Pi.single a 1)) (hermitianGerm hϑ) (hermitianGerm hϑ)⁻¹
      r u ν ξ ξ' := by
  have hU : ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, z.2 ∈ U :=
    continuousAt_snd.eventually (hd.isOpen.mem_nhds hy)
  have hev : ∀ {p : (κ → ℂ) → Prop}, (∀ᶠ x in 𝓝 y.2, p x) → ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, p z.2 :=
    fun h => continuousAt_snd.eventually h
  have h1 : ∀ f : (κ → ℂ) → ℂ, ContDiffAt ℝ ∞ f y.2 → ∃ γ : smoothGerm y,
    IsGermOf γ fun z => f z.2 := fun f hf => ⟨_, isGermOf_ofSnd hf⟩
  have h2 : ∀ f : (κ → ℂ) → ℂ, ContDiffAt ℝ ∞ f y.2 →
    ContDiffAt ℝ ∞ (fun x => conj (f x)) y.2 := fun f hf =>
      Complex.conjCLE.contDiff.contDiffAt.comp _ hf
  choose r hr using fun i => h1 _ (smooth_ofReal_comp (hH i)).1
  choose u hu using fun i a => h1 _ (hY i a)
  choose ν hν using fun i a => h1 _ (h2 _ (hY i a))
  choose ξ hξ using fun i a => h1 _ (hX i a)
  choose ξ' hξ' using fun i a => h1 _ (h2 _ (hX i a))
  have hw := fun (c : ℂ) i b => isGermOf_wderiv_ofReal (hH i) (hr i) c (Pi.single b 1)
  have hone : ∀ a b, IsGermOf ((1 : Matrix κ κ (smoothGerm y)) a b)
      fun _ => if a = b then 1 else 0 := fun a b => by
    rw [one_apply]
    split_ifs <;> rfl
  have hzero : IsGermOf (0 : smoothGerm y) fun _ => 0 := rfl
  -- the dual vectors
  have hdual : ∀ᶠ z in 𝓝 y, ∀ a b, ∑ i, Y i z.2 a * typePart (-Complex.I)
      (fun v => (fderiv ℝ (H i) z.2 v : ℂ)) (Pi.single b 1) = (if a = b then 1 else 0) ∧
      ∑ i, Y i z.2 a * typePart Complex.I
        (fun v => (fderiv ℝ (H i) z.2 v : ℂ)) (Pi.single b 1) = 0 :=
    (hev hYH).mono fun z hz => sum_mul_typePart hz
  -- the curvature
  have hJ : ∀ v w, curvatureGerm hϑ (Complex.I • v) (Complex.I • w) = curvatureGerm hϑ v w :=
    fun v w => (isGermOf_curvatureGerm hϑ hB _ _).ext (isGermOf_curvatureGerm hϑ hB _ _)
      (hU.mono fun z hz => congrArg Complex.ofReal (hd.invariant _ hz v w))
  have hneg : ∀ v w, curvatureGerm hϑ (Complex.I • v) w = -curvatureGerm hϑ v (Complex.I • w) :=
    fun v w => (isGermOf_curvatureGerm hϑ hB _ _).ext (isGermOf_curvatureGerm hϑ hB _ _).neg
      (hU.mono fun z hz => (congrArg Complex.ofReal (apply_I_smul (hd.invariant _ hz) v w)).trans
        (Complex.ofReal_neg _))
  refine ⟨r, u, ν, ξ, ξ', hr, hu, hν, hξ, hξ', ?_⟩
  exact {
    comm := fun _ _ _ => wderiv_comm _ _ _ _ _
    comm_conj := fun _ _ _ => wderiv_comm _ _ _ _ _
    comm_mixed := fun _ _ _ => wderiv_comm _ _ _ _ _
    isUnit_two := isUnit_of_value_ne_zero (by rw [map_ofNat]; exact two_ne_zero)
    dual := Matrix.ext fun a b =>
      (IsGermOf.sum fun i _ => (hu i a).mul (hw _ i b)).ext (hone a b)
        (hdual.mono fun z hz => (hz a b).1)
    dual_conj := Matrix.ext fun a b => (IsGermOf.sum fun i _ => (hu i a).mul (hw _ i b)).ext hzero
      (hdual.mono fun z hz => (hz a b).2)
    conj_dual := Matrix.ext fun a b => (IsGermOf.sum fun i _ => (hν i a).mul (hw _ i b)).ext hzero
      ((hev hYH).mono fun z hz => (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans
        (sum_typePart_mul_conj hz a b).2)
    conj_conj := Matrix.ext fun a b =>
      (IsGermOf.sum fun i _ => (hν i a).mul (hw _ i b)).ext (hone a b)
        ((hev hYH).mono fun z hz => (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans
          (sum_typePart_mul_conj hz a b).1)
    field := Matrix.ext fun i b => by
      refine (IsGermOf.sum fun a _ => (hξ i a).mul (isGermOf_hermitianGerm hϑ hB a b)).ext
        (hw _ i b) ?_
      filter_upwards [hU, hev hXH] with z hz hz'
      simp only [metricMatrix, sum_mul_hermitianMatrix (hd.invariant _ hz), hz']
    field_conj := Matrix.ext fun i b => by
      refine (IsGermOf.sum fun a _ => (hξ' i a).mul (isGermOf_hermitianGerm hϑ hB b a)).ext
        (hw _ i b).neg ?_
      filter_upwards [hU, hev hXH, hB] with z hz hz' hz3
      have hs : ∀ v w, B z.2 v w = -B z.2 w v := fun v w => by linarith [hz3 v w, hz3 w v]
      simp only [metricMatrix, sum_conj_mul_hermitianMatrix (hd.invariant _ hz) hs, hz']
    mul_inv := Matrix.mul_nonsing_inv _ (isUnit_det_hermitianGerm hd hy hϑ hB)
    closed := fun a b c => wderiv_curvature hϑ (fun v w => (neg_neg _).symm) hJ hneg _ _ _ }

omit [Fintype ι] in
/-- The germ of the derivative of a function along a field. -/
theorem isGermOf_fieldRing {ξ ξ' : Matrix ι κ (smoothGerm y)}
    (hξ : ∀ i a, IsGermOf (ξ i a) fun z => X i z.2 a)
    (hξ' : ∀ i a, IsGermOf (ξ' i a) fun z => conj (X i z.2 a)) {γ : smoothGerm y} {f : (κ → ℂ) → ℂ}
    (hγ : IsGermOf γ fun z => f z.2) (j : ι) :
    IsGermOf (fieldRing (fun a => wderiv (-Complex.I) (Pi.single a 1))
      (fun a => wderiv Complex.I (Pi.single a 1)) ξ ξ' j γ) fun z => fderiv ℝ f z.2 (X j z.2) :=
  (IsGermOf.sum fun c _ => ((hξ j c).mul (hγ.wderiv_snd _ _)).add
    ((hξ' j c).mul (hγ.wderiv_snd _ _))).congr (.of_forall fun z =>
      (eq_sum_typePart (fderiv ℝ f z.2).toLinearMap (X j z.2)).symm)

/-- The germ of a divergence. -/
theorem isGermOf_divRing {ξ ξ' : Matrix ι κ (smoothGerm y)}
    (hξ : ∀ i a, IsGermOf (ξ i a) fun z => X i z.2 a)
    (hξ' : ∀ i a, IsGermOf (ξ' i a) fun z => conj (X i z.2 a)) (hφ : ContDiffAt ℝ ∞ φ y.2)
    {w : smoothGerm y} (hw : IsGermOf w fun z => (φ z.2 : ℂ)) {γ : ι → smoothGerm y}
    {f : ι → (κ → ℂ) → ℂ} (hγ : ∀ j, IsGermOf (γ j) fun z => f j z.2) :
    IsGermOf (divRing (fun a => wderiv (-Complex.I) (Pi.single a 1))
      (fun a => wderiv Complex.I (Pi.single a 1)) ξ ξ' w γ) fun z =>
        ∑ j, (fderiv ℝ (f j) z.2 (X j z.2) + (fderiv ℝ φ z.2 (X j z.2) : ℂ) * f j z.2) :=
  IsGermOf.sum fun j _ => (isGermOf_fieldRing hξ hξ' (hγ j) j).add
    (((isGermOf_fieldRing hξ hξ' (f := fun x => (φ x : ℂ)) hw j).congr
      ((continuousAt_snd.eventually (smooth_ofReal_comp hφ).2).mono fun z hz => by
        simp only [hz])).mul (hγ j))

include hd hy hB in
/-- The germ of the connection form of the density. -/
theorem isGermOf_ricciForm {w : smoothGerm y} (hw : IsGermOf w fun z => (φ z.2 : ℂ)) (a : κ) :
    IsGermOf (ricciForm (fun a => wderiv (-Complex.I) (Pi.single a 1)) (hermitianGerm hϑ)
      (hermitianGerm hϑ)⁻¹ (fun a => -wderiv (-Complex.I) (Pi.single a 1) w) a) fun z =>
        densityForm B φ a z.2 := by
  refine ((IsGermOf.sum fun b _ => IsGermOf.sum fun c _ =>
    (isGermOf_inv_hermitianGerm hd hy hϑ hB b c).mul
      (IsGermOf.wderiv_snd (f := fun x => metricMatrix B x c b)
        (isGermOf_hermitianGerm hϑ hB c b) _ _)).sub
          (IsGermOf.wderiv_snd (f := fun x => (φ x : ℂ)) hw _ _).neg).congr ?_
  filter_upwards [continuousAt_snd.eventually (smooth_ofReal_comp
    (hd.contDiffOn_density.contDiffAt (hd.isOpen.mem_nhds hy))).2] with z hz
  simp only [sub_neg_eq_add, hz, densityForm]

/-- A skew form of type `(1, 1)` through its matrix. -/
theorem eq_sum_metricMatrix {x : κ → ℂ} (hJ : ∀ v w, B x (Complex.I • v) (Complex.I • w) = B x v w)
    (hs : ∀ v w, B x v w = -B x w v) (v w : κ → ℂ) :
    (B x v w : ℂ) = ∑ e, ∑ c, v e * conj (w c) * metricMatrix B x e c -
      ∑ e, ∑ c, w e * conj (v c) * metricMatrix B x e c := by
  have h1 : (B x v w : ℂ) = ∑ c, (conj (w c) * ∑ e, v e * metricMatrix B x e c -
      w c * ∑ e, conj (v e) * metricMatrix B x c e) := by
    refine (eq_sum_typePart (Complex.ofRealCLM.comp (B x v)).toLinearMap w).trans
      (Finset.sum_congr rfl fun c _ => ?_)
    rw [metricMatrix, sum_conj_mul_hermitianMatrix hJ hs, mul_neg, sub_neg_eq_add,
      sum_mul_hermitianMatrix hJ, add_comm]
    rfl
  rw [h1, Finset.sum_comm (f := fun e c => v e * conj (w c) * metricMatrix B x e c),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact congrArg₂ (· - ·) (Finset.sum_congr rfl fun e _ => by ring)
    (Finset.sum_congr rfl fun e _ => by ring)

include hd hy hϑ hB hH hX hY hXH hYH in
/-- The derivative of the connection form of the density. -/
theorem IsHitchinDatum.sum_fderiv_densityForm (v w : κ → ℂ) :
    ∑ e, (w e * fderiv ℝ (densityForm B φ e) y.2 v - v e * fderiv ℝ (densityForm B φ e) y.2 w) =
      -(2 * Complex.I * l * B y.2 v w) := by
  have hsk : ∀ v w, B y.2 v w = -B y.2 w v := fun v w => by
    linarith [hB.self_of_nhds v w, hB.self_of_nhds w v]
  obtain ⟨s, hs⟩ : ∃ s : smoothGerm y, IsGermOf s fun z => (φ z.2 : ℂ) :=
    ⟨_, isGermOf_ofSnd (f := fun x => (φ x : ℂ)) (smooth_ofReal_comp
      (hd.contDiffOn_density.contDiffAt (hd.isOpen.mem_nhds hy))).1⟩
  obtain ⟨r, u, ν, ξ, ξ', -, -, -, -, -, hF⟩ :=
    exists_isHamiltonianRing hd hy hϑ hB hH hX hY hXH hYH
  have hA := isGermOf_ricciForm hd hy hϑ hB hs
  have hsymm : ∀ a c, typePart (-Complex.I) (fderiv ℝ (densityForm B φ a) y.2) (Pi.single c 1) =
      typePart (-Complex.I) (fderiv ℝ (densityForm B φ c) y.2) (Pi.single a 1) := fun a c =>
    ((hA a).wderiv_snd _ _).value_eq.symm.trans
      ((congrArg (value y) (hF.deriv_ricciForm s a c)).trans ((hA c).wderiv_snd _ _).value_eq)
  have hder : ∀ e v, fderiv ℝ (densityForm B φ e) y.2 v = ∑ c, (v c *
      typePart (-Complex.I) (fderiv ℝ (densityForm B φ e) y.2) (Pi.single c 1) +
        conj (v c) * (2 * Complex.I * l * metricMatrix B y.2 e c)) := fun e v => by
    simp only [← hd.ricci _ hy]
    exact eq_sum_typePart (fderiv ℝ (densityForm B φ e) y.2).toLinearMap v
  have h1 : ∀ v w : κ → ℂ, ∑ e, w e * fderiv ℝ (densityForm B φ e) y.2 v =
      ∑ e, ∑ c, w e * v c *
        typePart (-Complex.I) (fderiv ℝ (densityForm B φ e) y.2) (Pi.single c 1) +
          2 * Complex.I * l * ∑ e, ∑ c, w e * conj (v c) * metricMatrix B y.2 e c := fun v w => by
    simp only [hder, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∑ e, ∑ c, w e * v c *
      typePart (-Complex.I) (fderiv ℝ (densityForm B φ e) y.2) (Pi.single c 1) =
        ∑ e, ∑ c, v e * w c *
          typePart (-Complex.I) (fderiv ℝ (densityForm B φ e) y.2) (Pi.single c 1) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by
      rw [hsymm, mul_comm (w c)]
  rw [Finset.sum_sub_distrib, h1, h1, h2, eq_sum_metricMatrix (hd.invariant _ hy) hsk]
  ring

omit [Fintype ι] in
include hH in
/-- The germs of the matrix of the projections of the dual vectors. -/
theorem isGermOf_projection {P : ι → ι → (κ → ℂ) → ℂ}
    (hP : ∀ᶠ x in 𝓝 y.2, ∀ i j, P i j x =
      typePart (-Complex.I) (fun v => (fderiv ℝ (H i) x v : ℂ)) (Y j x)) {r : ι → smoothGerm y}
    {u : Matrix ι κ (smoothGerm y)} (hr : ∀ i, IsGermOf (r i) fun z => (H i z.2 : ℂ))
    (hu : ∀ i a, IsGermOf (u i a) fun z => Y i z.2 a) (i j : ι) :
    IsGermOf ((gradient (fun a => wderiv (-Complex.I) (Pi.single a 1)) r * uᵀ) i j)
      fun x => P i j x.2 := by
  have h1 : ∀ e, IsGermOf (gradient (fun a => wderiv (-Complex.I) (Pi.single a 1)) r i e * uᵀ e j)
      fun x => typePart (-Complex.I) (fun v => (fderiv ℝ (H i) x.2 v : ℂ)) (Pi.single e 1) *
        Y j x.2 e := fun e => (isGermOf_wderiv_ofReal (hH i) (hr i) _ _).mul (hu j e)
  refine (IsGermOf.sum (I := Finset.univ) fun e _ => h1 e).congr ?_
  filter_upwards [continuousAt_snd.eventually hP] with x hx
  rw [hx]
  exact (Finset.sum_congr rfl fun e _ => mul_comm _ _).trans
    (typePart_eq_sum (Complex.ofRealCLM.comp (fderiv ℝ (H i) x.2)).toLinearMap _).1.symm

include hd hy hϑ hB hH hX hY hXH hYH in
/-- **The curvature of the connection form** `∑ a i dH i`. -/
theorem IsHitchinDatum.curvature {P z : ι → ι → (κ → ℂ) → ℂ} {a : ι → (κ → ℂ) → ℂ}
    (hP : ∀ᶠ x in 𝓝 y.2, ∀ i j, P i j x =
      typePart (-Complex.I) (fun v => (fderiv ℝ (H i) x v : ℂ)) (Y j x))
    (hz : ∀ᶠ x in 𝓝 y.2, ∀ i j, z i j x =
      typePart (-Complex.I) (fun v => (B x v (Y j x) : ℂ)) (Y i x))
    (ha : ∀ᶠ x in 𝓝 y.2, ∀ i, a i x =
      ∑ j, (fderiv ℝ (z i j) x (X j x) + (fderiv ℝ φ x (X j x) : ℂ) * z i j x)) (v w : κ → ℂ) :
    ∑ i, (fderiv ℝ (a i) y.2 v * (fderiv ℝ (H i) y.2 w : ℂ) -
      fderiv ℝ (a i) y.2 w * (fderiv ℝ (H i) y.2 v : ℂ)) =
      -(2 * Complex.I * l * B y.2 v w) - (of (fun i j => P i j y.2) *
        (of (fun i j => fderiv ℝ (P i j) y.2 v) * of (fun i j => fderiv ℝ (P i j) y.2 w) -
          of (fun i j => fderiv ℝ (P i j) y.2 w) *
            of fun i j => fderiv ℝ (P i j) y.2 v)).trace := by
  have hU : ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, z.2 ∈ U :=
    continuousAt_snd.eventually (hd.isOpen.mem_nhds hy)
  have hev : ∀ {p : (κ → ℂ) → Prop}, (∀ᶠ x in 𝓝 y.2, p x) → ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, p z.2 :=
    fun h => continuousAt_snd.eventually h
  have hφ := hd.contDiffOn_density.contDiffAt (hd.isOpen.mem_nhds hy)
  obtain ⟨r, u, ν, ξ, ξ', hr, hu, hν, hξ, hξ', hF⟩ :=
    exists_isHamiltonianRing hd hy hϑ hB hH hX hY hXH hYH
  obtain ⟨s, hs⟩ : ∃ s : smoothGerm y, IsGermOf s fun z => (φ z.2 : ℂ) :=
    ⟨_, isGermOf_ofSnd (f := fun x => (φ x : ℂ)) (smooth_ofReal_comp hφ).1⟩
  have hdH : ∀ᶠ x in 𝓝 y.2, ∀ i, ⇑(fderiv ℝ (fun x => (H i x : ℂ)) x) =
      fun v => (fderiv ℝ (H i) x v : ℂ) :=
    eventually_all.2 fun i => (smooth_ofReal_comp (hH i)).2
  have hdr : ∀ v i, IsGermOf (deriv (0, v) (r i)) fun z => (fderiv ℝ (H i) z.2 v : ℂ) := fun v i =>
    (IsGermOf.deriv_snd (f := fun x => (H i x : ℂ)) (hr i) v).congr
      ((hev hdH).mono fun z hz => by simp only [hz])
  have hζ : ∀ i j, IsGermOf (∑ a, ν j a * ∑ e, hermitianGerm hϑ e a * u i e)
      fun x => z i j x.2 := fun i j => by
    refine (IsGermOf.sum fun a _ => (hν j a).mul (IsGermOf.sum fun e _ =>
      (isGermOf_hermitianGerm hϑ hB e a).mul (hu i e))).congr ?_
    filter_upwards [hev hz, hB, hU] with x hx hx2 hx3
    have hsk : ∀ v w, B x.2 v w = -B x.2 w v := fun v w => by linarith [hx2 v w, hx2 w v]
    let L : (κ → ℂ) →ₗ[ℝ] ℂ :=
      (Complex.ofRealCLM.comp ((B x.2).flip (Y j x.2))).toLinearMap
    have h1 : ∀ e, typePart (-Complex.I) L (Pi.single e 1) =
        ∑ a, conj (Y j x.2 a) * metricMatrix B x.2 e a := fun e => by
      refine Eq.trans ?_ (sum_conj_mul_hermitianMatrix (hd.invariant _ hx3) hsk _ _).symm
      change typePart (-Complex.I) (fun v => (B x.2 v (Y j x.2) : ℂ)) _ = _
      simp only [hsk _ (Y j x.2), typePart, Complex.ofReal_neg]
      ring
    refine Eq.trans ?_ ((typePart_eq_sum L (Y i x.2)).1.symm.trans (hx i j).symm)
    simp only [h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => by ring
  have hα := fun i => (isGermOf_divRing hξ hξ' hφ hs (hζ i)).congr
    ((hev ha).mono fun x hx => (hx i).symm)
  have hPP := isGermOf_projection hH hP hr hu
  have hv : ∀ v e, ∑ i, u i e * deriv (0, v) (r i) = algebraMap ℂ (smoothGerm y) (v e) :=
    fun v e => (IsGermOf.sum fun i _ => (hu i e).mul (hdr v i)).ext
      (isGermOf_mk contDiffAt_const) ((hev hYH).mono fun x hx => by
        have h1 := congrFun (hx v) e
        rw [Finset.sum_apply] at h1
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
        rw [Pi.smul_apply, Complex.real_smul, mul_comm])
  have hcomm : ∀ (v : κ → ℂ) a (f : smoothGerm y), deriv (0, v)
      (wderiv (-Complex.I) (Pi.single a 1) f) =
      wderiv (-Complex.I) (Pi.single a 1) (deriv (0, v) f) := fun v a f => by
    simp only [wderiv_apply, Derivation.map_smul, Derivation.map_add, deriv_comm (0, v) _ f]
  have key := hF.sum_deriv_sub (deriv_comm (0, v) (0, w)) (hcomm v) (hcomm w) (hv v) (hv w) _
    fun i => hF.divRing_eq s (u i)
  have hA := isGermOf_ricciForm hd hy hϑ hB hs
  have hM := fun (v w : κ → ℂ) i j => IsGermOf.sum (I := Finset.univ) fun k _ =>
    ((hPP i k).deriv_snd v).mul ((hPP k j).deriv_snd w)
  have hR := (IsGermOf.sum (I := Finset.univ) fun e _ => (((hA e).deriv_snd v).smul (w e)).sub
    (((hA e).deriv_snd w).smul (v e))).sub (IsGermOf.sum (I := Finset.univ) fun i _ =>
      IsGermOf.sum (I := Finset.univ) fun k _ => (hPP i k).mul ((hM v w k i).sub (hM w v k i)))
  have hL := IsGermOf.sum (I := Finset.univ) fun i _ =>
    (((hα i).deriv_snd v).mul (hdr w i)).sub (((hα i).deriv_snd w).mul (hdr v i))
  refine (hL.value_eq.symm.trans ((congrArg (value y) key).trans hR.value_eq)).trans ?_
  rw [hd.sum_fderiv_densityForm hy hϑ hB hH hX hY hXH hYH v w]
  rfl

include hd hy hϑ hB hH hX hY hXH hYH in
/-- **The part of type `(0, 1)` of the variation of the connection form** `∑ a i dH i`, for the
variation `T` of the complex structure. -/
theorem IsHitchinDatum.variation {T : (κ → ℂ) → (κ → ℂ) → κ → ℂ} {μ : κ → κ → (κ → ℂ) → ℂ}
    (hμ : ∀ a d, ContDiffAt ℝ ∞ (μ a d) y.2)
    (hT : ∀ᶠ x in 𝓝 y.2, ∀ v d, T x v d = ∑ a, conj (v a) * μ a d x)
    {P P' z : ι → ι → (κ → ℂ) → ℂ}
    (hP : ∀ᶠ x in 𝓝 y.2, ∀ i j, P i j x =
      typePart (-Complex.I) (fun v => (fderiv ℝ (H i) x v : ℂ)) (Y j x))
    (hP' : ∀ i j, P' i j y.2 = (fderiv ℝ (H i) y.2 (T y.2 (Y j y.2)) : ℂ))
    (hz : ∀ᶠ x in 𝓝 y.2, ∀ i j, z i j x = (B x (T x (Y i x)) (Y j x) : ℂ)) (b : κ) :
    ∑ i, (∑ j, (fderiv ℝ (z i j) y.2 (X j y.2) + (fderiv ℝ φ y.2 (X j y.2) : ℂ) * z i j y.2)) *
        typePart Complex.I (fun v => (fderiv ℝ (H i) y.2 v : ℂ)) (Pi.single b 1) +
      ((of (fun i j => P i j y.2) * of (fun i j => P' i j y.2) -
        of (fun i j => P' i j y.2) * of (fun i j => P i j y.2)) *
          of fun i j => typePart Complex.I (fderiv ℝ (P i j) y.2) (Pi.single b 1)).trace =
      ∑ e, (typePart (-Complex.I) (fderiv ℝ (μ b e) y.2) (Pi.single e 1) +
        densityForm B φ e y.2 * μ b e y.2) := by
  have hU : ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, z.2 ∈ U :=
    continuousAt_snd.eventually (hd.isOpen.mem_nhds hy)
  have hev : ∀ {p : (κ → ℂ) → Prop}, (∀ᶠ x in 𝓝 y.2, p x) → ∀ᶠ z : W × (κ → ℂ) in 𝓝 y, p z.2 :=
    fun h => continuousAt_snd.eventually h
  have hφ := hd.contDiffOn_density.contDiffAt (hd.isOpen.mem_nhds hy)
  obtain ⟨r, u, ν, ξ, ξ', hr, hu, hν, hξ, hξ', hF⟩ :=
    exists_isHamiltonianRing hd hy hϑ hB hH hX hY hXH hYH
  obtain ⟨s, hs⟩ : ∃ s : smoothGerm y, IsGermOf s fun z => (φ z.2 : ℂ) :=
    ⟨_, isGermOf_ofSnd (f := fun x => (φ x : ℂ)) (smooth_ofReal_comp hφ).1⟩
  have hm0 : ∀ a d, ∃ γ : smoothGerm y, IsGermOf γ fun x => μ a d x.2 := fun a d =>
    ⟨_, isGermOf_ofSnd (hμ a d)⟩
  choose m hm using hm0
  have hm1 : ∀ a d, ∃ γ : smoothGerm y, IsGermOf γ fun x => conj (μ a d x.2) := fun a d =>
    ⟨_, isGermOf_ofSnd (f := fun x => conj (μ a d x))
      (Complex.conjCLE.contDiff.contDiffAt.comp _ (hμ a d))⟩
  choose m' hm' using hm1
  have hPP := isGermOf_projection hH hP hr hu
  have hN : ∀ i e, IsGermOf ((ν * of m) i e) fun x => T x.2 (Y i x.2) e := fun i e =>
    (IsGermOf.sum fun a _ => (hν i a).mul (hm a e)).congr
      ((hev hT).mono fun x hx => (hx _ _).symm)
  have hN' : ∀ i e, IsGermOf ((u * of m') i e) fun x => conj (T x.2 (Y i x.2) e) := fun i e =>
    (IsGermOf.sum fun a _ => (hu i a).mul (hm' a e)).congr ((hev hT).mono fun x hx => by
      change _ = conj (T x.2 (Y i x.2) e)
      rw [hx, map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_mul, Complex.conj_conj])
  have hzz : ∀ i j, IsGermOf ((ν * of m * hermitianGerm hϑ * νᵀ -
      u * of m' * (hermitianGerm hϑ)ᵀ * uᵀ) i j) fun x => z i j x.2 := fun i j => by
    have h1 := fun e c => isGermOf_hermitianGerm hϑ hB e c
    refine ((IsGermOf.sum (I := Finset.univ) fun c _ =>
      (IsGermOf.sum (I := Finset.univ) fun e _ => (hN i e).mul (h1 e c)).mul (hν j c)).sub
        (IsGermOf.sum (I := Finset.univ) fun e _ => (IsGermOf.sum (I := Finset.univ) fun c _ =>
          (hN' i c).mul (h1 e c)).mul (hu j e))).congr ?_
    filter_upwards [hev hz, hB, hU] with x hx hx2 hx3
    have hsk : ∀ v w, B x.2 v w = -B x.2 w v := fun v w => by linarith [hx2 v w, hx2 w v]
    rw [hx, eq_sum_metricMatrix (hd.invariant _ hx3) hsk, Finset.sum_comm]
    simp only [Finset.sum_mul]
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring)
      (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun c _ => by ring)
  have hPP' : ∀ i j, IsGermOf ((gradient (fun a => wderiv (-Complex.I) (Pi.single a 1)) r *
      (ν * of m)ᵀ + gradient (fun a => wderiv Complex.I (Pi.single a 1)) r * (u * of m')ᵀ) i j)
      fun x => (fderiv ℝ (H i) x.2 (T x.2 (Y j x.2)) : ℂ) := fun i j => by
    have h1 := fun (c : ℂ) e => isGermOf_wderiv_ofReal (hH i) (hr i) c (Pi.single e 1)
    refine ((IsGermOf.sum (I := Finset.univ) fun e _ => (h1 (-Complex.I) e).mul (hN j e)).add
      (IsGermOf.sum (I := Finset.univ) fun e _ => (h1 Complex.I e).mul (hN' j e))).congr
        (.of_forall fun x => ?_)
    refine Eq.trans ?_ (eq_sum_typePart (Complex.ofRealCLM.comp (fderiv ℝ (H i) x.2)).toLinearMap
      _).symm
    change _ + _ = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  have key := hF.sum_variation s (μ := of m) (μ' := of m') rfl rfl b
  have hA := isGermOf_ricciForm hd hy hϑ hB hs
  have hL := (IsGermOf.sum (I := Finset.univ) fun i _ =>
    (isGermOf_divRing hξ hξ' hφ hs (hzz i)).mul
      (isGermOf_wderiv_ofReal (hH i) (hr i) Complex.I (Pi.single b 1))).add
      (IsGermOf.sum (I := Finset.univ) fun i _ => IsGermOf.sum (I := Finset.univ) fun k _ =>
        ((IsGermOf.sum (I := Finset.univ) fun j _ => (hPP i j).mul (hPP' j k)).sub
          (IsGermOf.sum (I := Finset.univ) fun j _ => (hPP' i j).mul (hPP j k))).mul
            ((hPP k i).wderiv_snd Complex.I (Pi.single b 1)))
  have hR := IsGermOf.sum (I := Finset.univ) fun e _ =>
    ((hm b e).wderiv_snd (-Complex.I) (Pi.single e 1)).add ((hA e).mul (hm b e))
  have h := hL.value_eq.symm.trans ((congrArg (value y) key).trans hR.value_eq)
  simp only [hP']
  exact h

end FurtherTheory.Faithful
