/-
The indicial roots at a knot are the roots of the system of the model.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.KnotWeights.ComplexDegree
import Canon.Lemmas.FurtherNotions.NahmPole.RealKnotRoot
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Instance

/-!
# Indicial roots at a knot and roots of the system

The gauge-fixed linearisation at a model solution, on fields that do not depend on the coordinate
along the knot, is the system of the model on three coordinates.  A solution that is bounded near
the edge off the knot is square integrable there, so it vanishes at the edge.  Both parts of a
solution with values in the complexified Lie algebra solve the system, so its degree is real.

## Main results

* `FurtherNotions.NahmPole.jetLinearization_tail`: the linearisation on such fields.
* `FurtherNotions.NahmPole.isKnotIndicialRoot_iff_hasRoot`: the roots agree.
* `FurtherNotions.NahmPole.not_isKnotIndicialRoot`: there are none with real part in `[-3/2, -1/2]`.
-/

open KapustinWitten KapustinWitten.KnotEstimate MeasureTheory NahmPole Set
open scoped Matrix Matrix.Norms.Frobenius RealInnerProductSpace ContDiff Topology

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace FurtherNotions.NahmPole

section Blocks

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {inc : V →ₗ[ℝ] 𝔸} {proj : 𝔸 →ₗ[ℝ] V}

omit [FiniteDimensional ℝ V] in
/-- In the standard coframe the fields of blocks are their components. -/
theorem fieldMap_one (x : Blocks V) : fieldMap 1 LinearMap.id inc x = unblock inc x := by
  refine Prod.ext ?_ ?_
  · exact pullOne_one (unblock inc x).1
  · exact pullOne_one (unblock inc x).2

omit [FiniteDimensional ℝ V] in
/-- In the standard coframe the blocks of fields are those of the components. -/
theorem fieldInv_one (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    fieldInv 1 LinearMap.id proj p = reblock proj p :=
  congrArg (reblock proj) (Prod.ext (pullOne_one p.1) (pullOne_one p.2))

/-- The linearised equations on the blocks, in the standard coframe. -/
theorem jetLinearization_unblock (hproj : ∀ X, proj (inc X) = X)
    (hbr : ∀ X ∈ LinearMap.range inc, ∀ Y ∈ LinearMap.range inc,
      X * Y - Y * X ∈ LinearMap.range inc) {A Φ : Fin 4 → 𝔸} (hA : ∀ μ, A μ ∈ LinearMap.range inc)
    (hΦ : ∀ μ, Φ μ ∈ LinearMap.range inc) (w : Blocks V) (dw : Fin 4 → Blocks V) :
    jetLinearization 1 0 A Φ (((unblock inc w).1, fun μ => (unblock inc (dw μ)).1),
        (unblock inc w).2, fun μ => (unblock inc (dw μ)).2) =
      valueMap 1 LinearMap.id inc ((∑ μ, symbolMap (Pi.single μ 1) (dw μ)) +
        remainderMap inc proj (0, A, Φ) w) := by
  have hf : ∀ p : Fin 4 → 𝔸, formChange 1 LinearMap.id p = p := pullOne_one
  have h := linearization_fieldMap (g := 1) (J := 1) (K := 1) (σ := LinearMap.id)
    (σ' := LinearMap.id) (by simp) (by simp) (by simp) (fun _ _ => rfl) rfl hproj
    (fun _ h => h) (fun _ h => h) hbr 0 hA hΦ (dM := 0)
    (fun μ x ν => ⟨zero_mem _, zero_mem _⟩) w dw
  rw [zeroOrder_eq (g := 1) (J := 1) (K := 1) (σ := LinearMap.id) (σ' := LinearMap.id) (by simp)
    (by simp) (by simp) (fun _ _ => rfl) rfl rfl hproj (cl := fun _ => (0 : V →ₗ[ℝ] V))
    (t := fun _ => (0 : 𝔸)) (fun a X => by simp) 0] at h
  simp only [fieldMap_one, hf, Pi.zero_apply, LinearMap.zero_apply, zero_smul, sub_zero, zero_mul,
    Finset.sum_const_zero, zero_add, add_zero] at h
  have h0 : jetLinearization (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 (0 : Fin 4 → 𝔸)
      (derivJet fun _ => 0) = 0 :=
    (linearizationMap (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 (0 : Fin 4 → 𝔸) ∘ₗ derivJet).map_zero
  have h1 : ∀ μ, (1 : Matrix (Fin 4) (Fin 4) ℝ).transpose μ = Pi.single μ 1 := fun μ => by
    rw [Matrix.transpose_one]
    exact funext fun ν => by simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h0, map_zero, add_zero] at h
  simp only [h1] at h
  refine Eq.trans (congrArg _ ?_) h
  simp [valueJet, derivJet]

end Blocks

variable {n : Type u} [Fintype n] [DecidableEq n] {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {inc : V →ₗ[ℝ] Matrix n n ℂ}
  {proj : Matrix n n ℂ →ₗ[ℝ] V}

/-- The linearised equations at fields that do not depend on the coordinate along the knot. -/
theorem jetLinearization_tail (hproj : ∀ X, proj (inc X) = X)
    (hbr : ∀ X ∈ LinearMap.range inc, ∀ Y ∈ LinearMap.range inc,
      X * Y - Y * X ∈ LinearMap.range inc) {A Φ : Fin 4 → Matrix n n ℂ}
    (hA : ∀ μ, A μ ∈ LinearMap.range inc) (hΦ : ∀ μ, Φ μ ∈ LinearMap.range inc)
    {S : System (Blocks V)} (hsymb : ∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1))
    {z : Coord} (hzero : ∀ w, S.zero (Fin.tail z) w = remainderMap inc proj (0, A, Φ) w)
    {u : (Fin 3 → ℝ) → Blocks V} (hu : DifferentiableAt ℝ u (Fin.tail z))
    {a ϕ : Coord → Fin 4 → Matrix n n ℂ}
    (h : ∀ᶠ w in 𝓝 z, (a w, ϕ w) = unblock inc (u (Fin.tail w))) :
    jetLinearization 1 0 A Φ (jet a z, jet ϕ z) =
      valueMap 1 LinearMap.id inc (S.opThree u (Fin.tail z)) := by
  let T : Coord →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j.succ
  have hd : ∀ (L : Blocks V →ₗ[ℝ] Matrix n n ℂ) (μ : Fin 4),
      fderiv ℝ (fun w => L (u (Fin.tail w))) z (Pi.single μ 1) =
        L (fderiv ℝ u (Fin.tail z) (T (Pi.single μ 1))) := fun L μ => by
    have h1 : HasFDerivAt (fun w => L (u (T w))) ((LinearMap.toContinuousLinearMap L).comp
        ((fderiv ℝ u (T z)).comp T)) z :=
      (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp z (hu.hasFDerivAt.comp z T.hasFDerivAt)
    exact DFunLike.congr_fun h1.fderiv _
  have h1 := h.self_of_nhds
  have key := jetLinearization_unblock hproj hbr hA hΦ (u (Fin.tail z))
    fun μ => fderiv ℝ u (Fin.tail z) (T (Pi.single μ 1))
  have hj : ∀ (η : Coord → Fin 4 → Matrix n n ℂ) (L : Blocks V →ₗ[ℝ] Fin 4 → Matrix n n ℂ),
      (∀ᶠ w in 𝓝 z, η w = L (u (Fin.tail w))) → jet η z = (L (u (Fin.tail z)),
        fun μ => L (fderiv ℝ u (Fin.tail z) (T (Pi.single μ 1)))) := fun η L hη => by
    refine Prod.ext hη.self_of_nhds (funext₂ fun μ ν => ?_)
    have h2 : (fun w => η w ν) =ᶠ[𝓝 z] fun w => (LinearMap.proj ν ∘ₗ L) (u (Fin.tail w)) :=
      hη.mono fun w hw => congrFun hw ν
    exact (DFunLike.congr_fun h2.fderiv_eq _).trans (hd (LinearMap.proj ν ∘ₗ L) μ)
  rw [hj a (LinearMap.fst ℝ _ _ ∘ₗ unblock inc) (h.mono fun w hw => congrArg Prod.fst hw),
    hj ϕ (LinearMap.snd ℝ _ _ ∘ₗ unblock inc) (h.mono fun w hw => congrArg Prod.snd hw)]
  refine key.trans (congrArg _ ?_)
  have hT0 : T (Pi.single 0 1) = 0 := funext fun j => by simp [T]
  have hT : ∀ j : Fin 3, T (Pi.single j.succ 1) = Pi.single j 1 := fun j => funext fun i => by
    simp [T, Pi.single_apply, Fin.succ_inj]
  rw [Fin.sum_univ_succ, hT0, map_zero, map_zero, zero_add, System.opThree, ← hzero]
  simp only [hT, Fin.sum_univ_three, System.spatial, hsymb,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, symbolMap_normal]
  rfl

/-- A homogeneous field of order `√y` on the unit circle is bounded near the edge off the knot. -/
theorem eventually_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 3 → ℝ) → F} {d : ℝ}
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x)
    (hb : ∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2)) {z : Coord} (hz : z 3 = 0) (hz' : ![z 1, z 2] ≠ 0) :
    ∀ᶠ w in 𝓝[{w | 0 < w 3}] z, ‖u (Fin.tail w)‖ ≤ 1 := by
  obtain ⟨δ, hδ, C, hC⟩ := hb
  let ρ : Coord → ℝ := fun w => √(w 1 ^ 2 + w 2 ^ 2)
  have hρ : Continuous ρ := by fun_prop
  have hρz : 0 < ρ z := Real.sqrt_pos.2 <| lt_of_le_of_ne (by positivity) fun h => hz' <| by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    simp [pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2]
  have h1 : ContinuousAt (fun w => w 3 / ρ w) z :=
    (continuous_apply 3).continuousAt.div hρ.continuousAt hρz.ne'
  have h2 : ContinuousAt (fun w => ρ w ^ d * (C * √(w 3 / ρ w))) z :=
    (hρ.continuousAt.rpow_const (.inl hρz.ne')).mul (h1.sqrt.const_mul C)
  have e1 : ∀ᶠ w in 𝓝 z, w 3 / ρ w < δ := h1.eventually (gt_mem_nhds (by simpa [hz] using hδ))
  have e2 : ∀ᶠ w in 𝓝 z, ρ w ^ d * (C * √(w 3 / ρ w)) < 1 :=
    h2.eventually (gt_mem_nhds (by simp [hz]))
  filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2,
    nhdsWithin_le_nhds (hρ.continuousAt.eventually (lt_mem_nhds hρz)), self_mem_nhdsWithin]
    with w h3 h4 h5 h6
  have h7 : (ρ w)⁻¹ • Fin.tail w ∈ upperThree := mul_pos (inv_pos.2 h5) h6
  have h8 := hC _ h7 (by
    have h9 : ρ w ^ 2 = w 1 ^ 2 + w 2 ^ 2 := Real.sq_sqrt (by positivity)
    show ((ρ w)⁻¹ * w 1) ^ 2 + ((ρ w)⁻¹ * w 2) ^ 2 = 1
    rw [mul_pow, mul_pow, ← mul_add, ← h9, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 h5.ne')])
    (by
      show (ρ w)⁻¹ * w 3 < δ
      rwa [inv_mul_eq_div])
  have h9 : u (Fin.tail w) = ρ w ^ d • u ((ρ w)⁻¹ • Fin.tail w) := by
    rw [← hhom _ h5 _ h7, smul_inv_smul₀ h5.ne']
  rw [h9, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h5.le d)]
  refine (mul_le_mul_of_nonneg_left h8 (Real.rpow_nonneg h5.le d)).trans ?_
  rw [show ((ρ w)⁻¹ • Fin.tail w) 2 = w 3 / ρ w from inv_mul_eq_div _ _]
  exact h4.le

/-- A field that is smooth on the half space and bounded near the edge off the knot is square
integrable there. -/
theorem integrableOn_sq_of_bounded {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 3 → ℝ) → F} (hu : ContinuousOn u upperThree)
    (hb : ∀ x : Fin 3 → ℝ, x 2 = 0 → ![x 0, x 1] ≠ 0 →
      ∃ C : ℝ, ∀ᶠ w in 𝓝[upperThree] x, ‖u w‖ ≤ C) {K : Set (Fin 3 → ℝ)} (hK : IsCompact K)
    (h0 : (0 : Fin 3 → ℝ) ∉ K) : IntegrableOn (fun x => ‖u x‖ ^ 2) (K ∩ upperThree) := by
  have hU := isOpen_upperThree
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ K, x ∈ upperThree → ‖u x‖ ≤ C := by
    refine hK.induction_on (p := fun I => ∃ C : ℝ, ∀ x ∈ I, x ∈ upperThree → ‖u x‖ ≤ C)
      ⟨0, fun _ h => h.elim⟩ (fun I J hIJ ⟨C, h⟩ => ⟨C, fun x hx => h x (hIJ hx)⟩) ?_ ?_
    · rintro I J ⟨C, h⟩ ⟨C', h'⟩
      exact ⟨max C C', fun x hx hxU => hx.elim (fun hx => (h x hx hxU).trans (le_max_left _ _))
        fun hx => (h' x hx hxU).trans (le_max_right _ _)⟩
    · intro x hx
      have key : (∃ C : ℝ, ∀ᶠ w in 𝓝[upperThree] x, ‖u w‖ ≤ C) → ∃ V ∈ 𝓝[K] x, ∃ C : ℝ,
          ∀ w ∈ V, w ∈ upperThree → ‖u w‖ ≤ C := fun ⟨C, h⟩ =>
        ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.1 h), C, fun w hw => hw⟩
      rcases lt_trichotomy (x 2) 0 with h2 | h2 | h2
      · refine key ⟨0, eventually_nhdsWithin_iff.2 ?_⟩
        filter_upwards [(continuous_apply 2).continuousAt.eventually (gt_mem_nhds h2)] with w hw hwU
        exact (lt_asymm hw hwU).elim
      · refine key (hb x h2 fun h3 => h0 ?_)
        have h4 : x = 0 := funext fun i => by
          fin_cases i
          exacts [congrFun h3 0, congrFun h3 1, h2]
        exact h4 ▸ hx
      · refine key ⟨‖u x‖ + 1, nhdsWithin_le_nhds ?_⟩
        exact ((hu.continuousAt (hU.mem_nhds h2)).norm.eventually
          (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  refine (integrableOn_const (C := C ^ 2)
    ((measure_mono inter_subset_left).trans_lt hK.measure_lt_top).ne).mono' ?_ ?_
  · exact ((hu.norm.pow 2).aestronglyMeasurable hU.measurableSet).mono_measure
      (Measure.restrict_mono inter_subset_right le_rfl)
  · refine (ae_restrict_mem (hK.measurableSet.inter hU.measurableSet)).mono fun x hx => ?_
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC x hx.1 hx.2) 2

variable {G : Submonoid (Matrix n n ℂ)} {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ}

/-- The two parts of the power of a positive number with a complex exponent. -/
theorem cpow_smul_eq {E : Type*} [AddCommGroup E] [Module ℂ E] {c : ℝ} (hc : 0 < c) (γ : ℂ)
    (W : E) :
    (c : ℂ) ^ γ • W = ((c ^ γ.re * Real.cos (γ.im * Real.log c) : ℝ) : ℂ) • W +
      ((c ^ γ.re * Real.sin (γ.im * Real.log c) : ℝ) : ℂ) • Complex.I • W := by
  have h : (c : ℂ) ^ γ = ((c ^ γ.re : ℝ) : ℂ) *
      (Complex.cos (γ.im * Real.log c : ℝ) + Complex.sin (γ.im * Real.log c : ℝ) * Complex.I) := by
    rw [← Complex.exp_mul_I, Real.rpow_def_of_pos hc, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.cpow_def_of_ne_zero (by exact_mod_cast hc.ne'), ← Complex.ofReal_log hc.le]
    congr 1
    push_cast
    conv_lhs => rw [← Complex.re_add_im γ]
    ring
  rw [h, smul_smul, ← add_smul]
  push_cast
  congr 1
  ring

/-- A linear map that passes through the commutators with the fields passes through the linearised
equations. -/
theorem jetLinearization_map {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] {L : 𝔸 →ₗ[ℝ] 𝔸} {A Φ : Fin 4 → 𝔸}
    (hA : ∀ μ X, L (A μ * X - X * A μ) = A μ * L X - L X * A μ)
    (hΦ : ∀ μ X, L (Φ μ * X - X * Φ μ) = Φ μ * L X - L X * Φ μ)
    (g : Matrix (Fin 4) (Fin 4) ℝ) (c : Fin 4 → ℝ) (j : OneJet 𝔸 × OneJet 𝔸) :
    jetLinearization g c A Φ ((fun μ => L (j.1.1 μ), fun μ ν => L (j.1.2 μ ν)),
        fun μ => L (j.2.1 μ), fun μ ν => L (j.2.2 μ ν)) =
      (fun μ ν => L ((jetLinearization g c A Φ j).1 μ ν), L (jetLinearization g c A Φ j).2.1,
        L (jetLinearization g c A Φ j).2.2) := by
  have hΦ' : ∀ μ X, L X * Φ μ - Φ μ * L X = L (X * Φ μ - Φ μ * X) := fun μ X => by
    rw [← neg_sub, ← hΦ, ← map_neg, neg_sub]
  simp only [jetLinearization, starTwo, divergence, ← hA, ← hΦ, hΦ', ← map_sub, ← map_add,
    ← map_smul, ← map_sum, ← map_neg]

omit [FiniteDimensional ℝ V] in
/-- The image of a carrier is the Lie algebra, which is closed under commutators. -/
theorem mem_range_carrier (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (hV : IsLieCarrier G inc proj) :
    (∀ X, X ∈ LinearMap.range inc ↔ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      ∀ X ∈ LinearMap.range inc, ∀ Y ∈ LinearMap.range inc,
        X * Y - Y * X ∈ LinearMap.range inc := by
  have hr : ∀ X, X ∈ LinearMap.range inc ↔ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X =>
    ⟨fun ⟨Y, hY⟩ => hY ▸ hV.mem Y, fun h => ⟨proj X, hV.inc_proj X h⟩⟩
  refine ⟨hr, fun X hX Y hY => ?_⟩
  have hm := fun {X} => Gauge.mem_span_lieAlgebra_iff hG.isClosed (X := X)
  rw [hr, hm] at *
  exact Gauge.commutator_mem_lieAlgebra hG.isClosed hX hY

/-- The components, on the three coordinates across the knot, of a part of a pair of fields. -/
def acrossPart (proj : Matrix n n ℂ →ₗ[ℝ] V) (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ)
    (a ϕ : Coord → Fin 4 → Matrix n n ℂ) (x : Fin 3 → ℝ) : Blocks V :=
  reblock proj (fun μ => L (a (Fin.cons 0 x) μ), fun μ => L (ϕ (Fin.cons 0 x) μ))

omit [FiniteDimensional ℝ V] in
/-- The components of a part are bounded by the fields. -/
theorem exists_norm_acrossPart_le (proj : Matrix n n ℂ →ₗ[ℝ] V)
    (L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (a ϕ : Coord → Fin 4 → Matrix n n ℂ) (x : Fin 3 → ℝ),
      ‖acrossPart proj L a ϕ x‖ ≤ B * ‖(a (Fin.cons 0 x), ϕ (Fin.cons 0 x))‖ := by
  let R := LinearMap.toContinuousLinearMap (reblock (V := V) proj)
  let M := ContinuousLinearMap.piMap fun _ : Fin 4 => L
  obtain ⟨B, hB, h⟩ := (R ∘L M.prodMap M).bound
  exact ⟨B, hB, fun a ϕ x => h (a (Fin.cons 0 x), ϕ (Fin.cons 0 x))⟩

/-- The two parts of a solution with values in the complexified Lie algebra that does not depend on
the coordinate along the knot are solutions of the system of the model. -/
theorem opThree_part (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ)
    (hV : IsLieCarrier G inc proj) {S : System (Blocks V)}
    (hsymb : ∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1))
    (hzero : ∀ z : Coord, 0 < z 3 → ∀ w, S.zero (Fin.tail z) w =
      remainderMap inc proj (0, A z, Φ z) w) {L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ}
    (hLp : L = skewPart n ∨ L = crossPart n) {a ϕ : Coord → Fin 4 → Matrix n n ℂ}
    (h : ∀ z : Coord, 0 < z 3 → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ ϕ z ∧
      (∀ μ, a z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧
        ϕ z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
      jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 ∧
      ∀ r : ℝ, a (Function.update z 0 r) = a z ∧ ϕ (Function.update z 0 r) = ϕ z) :
    ContDiffOn ℝ ∞ (acrossPart proj L a ϕ) upperThree ∧
      (∀ x ∈ upperThree, S.opThree (acrossPart proj L a ϕ) x = 0) ∧
      ∀ w : Coord, 0 < w 3 → (fun μ => L (a w μ), fun μ => L (ϕ w μ)) =
        unblock inc (acrossPart proj L a ϕ (Fin.tail w)) := by
  have hL : ∀ X ∈ Submodule.span ℂ (Gauge.lieAlgebra G),
      L X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun X hX => by
    rcases hLp with rfl | rfl
    exacts [(parts_mem hG hX).1, (parts_mem hG hX).2]
  have hLc : ∀ X : Matrix n n ℂ, Xᴴ = -X → ∀ Y, L (X * Y - Y * X) = X * L Y - L Y * X :=
    fun X hX Y => by
      rcases hLp with rfl | rfl
      exacts [(parts_commutator hX Y).1, (parts_commutator hX Y).2]
  obtain ⟨hr, hbr⟩ := mem_range_carrier hG hV
  have hmem := fun z (hz : (0 : ℝ) < z 3) => (hM.2.2.2.1 z hz).1
  have hskew := fun {X : Matrix n n ℂ} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) =>
    conjTranspose_eq_neg_of_mem_span hG hX
  let R := LinearMap.toContinuousLinearMap (reblock (V := V) proj)
  let M := ContinuousLinearMap.piMap fun _ : Fin 4 => L
  have hlift : ContDiff ℝ ∞ fun x : Fin 3 → ℝ => (Fin.cons 0 x : Coord) :=
    contDiff_pi.2 fun μ => by
      refine Fin.cases ?_ (fun c => ?_) μ
      · simpa using contDiff_const
      · simpa using contDiff_apply ℝ ℝ c
  have hus : ContDiffOn ℝ ∞ (acrossPart proj L a ϕ) upperThree := fun x hx =>
    (R.contDiff.contDiffAt.comp x ((M.contDiff.contDiffAt.comp x
      ((h (Fin.cons 0 x) hx).1.comp x hlift.contDiffAt)).prodMk (M.contDiff.contDiffAt.comp x
        ((h (Fin.cons 0 x) hx).2.1.comp x hlift.contDiffAt)))).contDiffWithinAt
  have hau : ∀ w : Coord, 0 < w 3 → (fun μ => L (a w μ), fun μ => L (ϕ w μ)) =
      unblock inc (acrossPart proj L a ϕ (Fin.tail w)) := fun w hw => by
    obtain ⟨-, -, hm, -, hi⟩ := h w hw
    have h1 : (Fin.cons 0 (Fin.tail w) : Coord) = Function.update w 0 0 := by
      conv_rhs => rw [← Fin.cons_self_tail w, Fin.update_cons_zero]
    rw [acrossPart, h1, (hi 0).1, (hi 0).2, ← fieldMap_one, ← fieldInv_one]
    exact (fieldMap_fieldInv (Matrix.one_mul 1) rfl hV.proj_inc (fun _ h => h)
      fun μ => ⟨(hr _).2 (hL _ (hm μ).1), (hr _).2 (hL _ (hm μ).2)⟩).symm
  refine ⟨hus, fun x hx => ?_, hau⟩
  set z : Coord := Fin.cons 0 x
  have hz : 0 < z 3 := hx
  have hj : ∀ {η : Coord → Fin 4 → Matrix n n ℂ}, ContDiffAt ℝ ∞ η z →
      jet (fun w μ => L (η w μ)) z =
        (fun μ => L ((jet η z).1 μ), fun μ ν => L ((jet η z).2 μ ν)) := fun {η} hη =>
    Prod.ext rfl (funext₂ fun μ ν => DFunLike.congr_fun (L.hasFDerivAt.comp z
      ((contDiffAt_pi.1 hη ν).differentiableAt (by simp)).hasFDerivAt).fderiv _)
  obtain ⟨ha, hϕ, -, heq, -⟩ := h z hz
  have h1 := jetLinearization_map (L := L.toLinearMap)
    (fun μ X => hLc _ (hskew (hmem z hz μ).1) X) (fun μ X => hLc _ (hskew (hmem z hz μ).2) X)
    1 0 (jet a z, jet ϕ z)
  rw [heq] at h1
  have h2 := jetLinearization_tail hV.proj_inc hbr (fun μ => (hr _).2 (hmem z hz μ).1)
    (fun μ => (hr _).2 (hmem z hz μ).2) hsymb (hzero z hz)
    ((hus.contDiffAt (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz))).differentiableAt
      (by simp)) (a := fun w μ => L (a w μ)) (ϕ := fun w μ => L (ϕ w μ))
    (Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz)
      hau)
  rw [hj ha, hj hϕ] at h2
  have h3 := valueInv_valueMap (K := 1) (J := (1 : Matrix (Fin 4) (Fin 4) ℝ))
    (σ := LinearMap.id) (σ' := LinearMap.id) (Matrix.one_mul 1) rfl hV.proj_inc
    (S.opThree (acrossPart proj L a ϕ) (Fin.tail z))
  have h4 : (fun μ ν => L.toLinearMap ((0 : Target (Matrix n n ℂ)).1 μ ν),
      L.toLinearMap (0 : Target (Matrix n n ℂ)).2.1,
      L.toLinearMap (0 : Target (Matrix n n ℂ)).2.2) = 0 := by simp [Prod.ext_iff, funext_iff]
  rw [h2.symm.trans (h1.trans h4), map_zero] at h3
  exact h3.symm

/-- The two parts of the product with the power of a positive number. -/
theorem parts_cpow_smul {c : ℝ} (hc : 0 < c) (γ : ℂ) (W : Matrix n n ℂ) :
    skewPart n ((c : ℂ) ^ γ • W) = c ^ γ.re • (Real.cos (γ.im * Real.log c) • skewPart n W +
        Real.sin (γ.im * Real.log c) • crossPart n W) ∧
      crossPart n ((c : ℂ) ^ γ • W) = c ^ γ.re • (Real.cos (-γ.im * Real.log c) • crossPart n W +
        Real.sin (-γ.im * Real.log c) • skewPart n W) := by
  rw [cpow_smul_eq hc, Complex.coe_smul, Complex.coe_smul]
  simp only [map_add, map_smul, (parts_I_smul W).1, (parts_I_smul W).2, neg_mul, Real.cos_neg,
    Real.sin_neg]
  constructor <;> module

/-- The degree of a homogeneous solution whose two parts are square integrable near the edge off the
knot is real, and a root of the system of the model. -/
theorem hasRoot_of_integrableOn (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ)
    (hV : IsLieCarrier G inc proj) {S : System (Blocks V)}
    (hsymb : ∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1))
    (hzero : ∀ z : Coord, 0 < z 3 → ∀ w, S.zero (Fin.tail z) w =
      remainderMap inc proj (0, A z, Φ z) w) {γ : ℂ} {a ϕ : Coord → Fin 4 → Matrix n n ℂ}
    {z₁ : Coord} (hz₁ : 0 < z₁ 3) (hne : (a z₁, ϕ z₁) ≠ 0)
    (h : ∀ z : Coord, 0 < z 3 → ContDiffAt ℝ ∞ a z ∧ ContDiffAt ℝ ∞ ϕ z ∧
      (∀ μ, a z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G) ∧
        ϕ z μ ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) ∧
      jetLinearization 1 0 (A z) (Φ z) (jet a z, jet ϕ z) = 0 ∧
      (∀ r : ℝ, a (Function.update z 0 r) = a z ∧ ϕ (Function.update z 0 r) = ϕ z) ∧
      ∀ c : ℝ, 0 < c → a (c • z) = (c : ℂ) ^ γ • a z ∧ ϕ (c • z) = (c : ℂ) ^ γ • ϕ z)
    (hint : ∀ L, L = skewPart n ∨ L = crossPart n → ∀ K, IsCompact K → (0 : Fin 3 → ℝ) ∉ K →
      IntegrableOn (fun x => ‖acrossPart proj L a ϕ x‖ ^ 2) (K ∩ upperThree)) :
    γ.im = 0 ∧ S.HasRoot γ.re := by
  have h' := fun z (hz : (0 : ℝ) < z 3) => let ⟨h1, h2, h3, h4, h5, _⟩ := h z hz
    And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h5)))
  obtain ⟨hp, hpS, hpa⟩ := opThree_part hG hM hV hsymb hzero (.inl rfl) h'
  obtain ⟨hq, hqS, hqa⟩ := opThree_part hG hM hV hsymb hzero (.inr rfl) h'
  have hpi := hint (skewPart n) (.inl rfl)
  have hqi := hint (crossPart n) (.inr rfl)
  have hcons : ∀ (c : ℝ) (x : Fin 3 → ℝ), (Fin.cons 0 (c • x) : Coord) = c • Fin.cons 0 x :=
    fun c x => funext fun μ => by refine Fin.cases ?_ (fun j => ?_) μ <;> simp
  have hpc : ∀ x ∈ upperThree, ∀ c : ℝ, 0 < c → acrossPart proj (skewPart n) a ϕ (c • x) =
      c ^ γ.re • (Real.cos (γ.im * Real.log c) • acrossPart proj (skewPart n) a ϕ x +
        Real.sin (γ.im * Real.log c) • acrossPart proj (crossPart n) a ϕ x) := fun x hx c hc => by
    obtain ⟨h1, h2⟩ := (h (Fin.cons 0 x) hx).2.2.2.2.2 c hc
    simp only [acrossPart, hcons, h1, h2, Pi.smul_apply, (parts_cpow_smul hc γ _).1,
      ← (reblock proj).map_smul, ← (reblock proj).map_add]
    rfl
  have hqc : ∀ x ∈ upperThree, ∀ c : ℝ, 0 < c → acrossPart proj (crossPart n) a ϕ (c • x) =
      c ^ γ.re • (Real.cos (-γ.im * Real.log c) • acrossPart proj (crossPart n) a ϕ x +
        Real.sin (-γ.im * Real.log c) • acrossPart proj (skewPart n) a ϕ x) := fun x hx c hc => by
    obtain ⟨h1, h2⟩ := (h (Fin.cons 0 x) hx).2.2.2.2.2 c hc
    simp only [acrossPart, hcons, h1, h2, Pi.smul_apply, (parts_cpow_smul hc γ _).2,
      ← (reblock proj).map_smul, ← (reblock proj).map_add]
    rfl
  have hne' : acrossPart proj (skewPart n) a ϕ (Fin.tail z₁) = 0 →
      acrossPart proj (crossPart n) a ϕ (Fin.tail z₁) ≠ 0 := by
    intro h1 h2
    have h3 := hpa z₁ hz₁
    have h4 := hqa z₁ hz₁
    rw [h1, map_zero] at h3
    rw [h2, map_zero] at h4
    have h5 : ∀ W : Matrix n n ℂ, skewPart n W = 0 → crossPart n W = 0 → W = 0 :=
      fun W e e' => by rw [← skewPart_sub_crossPart W, e, e', smul_zero, sub_zero]
    exact hne (Prod.ext
      (funext fun μ =>
        h5 _ (congrFun (congrArg Prod.fst h3) μ) (congrFun (congrArg Prod.fst h4) μ))
      (funext fun μ =>
        h5 _ (congrFun (congrArg Prod.snd h3) μ) (congrFun (congrArg Prod.snd h4) μ)))
  by_cases hγ : γ.im = 0
  · have hp1 : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, acrossPart proj (skewPart n) a ϕ (c • x) =
        c ^ γ.re • acrossPart proj (skewPart n) a ϕ x := fun c hc x hx => by
      simp [hpc x hx c hc, hγ]
    have hq1 : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, acrossPart proj (crossPart n) a ϕ (c • x) =
        c ^ γ.re • acrossPart proj (crossPart n) a ϕ x := fun c hc x hx => by
      simp [hqc x hx c hc, hγ]
    refine ⟨hγ, ?_⟩
    by_cases h0 : acrossPart proj (skewPart n) a ϕ (Fin.tail z₁) = 0
    · exact ⟨_, hq, hq1, hqS, S.exists_edge_bound hq hq1 hqS hqi, _, hz₁, hne' h0⟩
    · exact ⟨_, hp, hp1, hpS, S.exists_edge_bound hp hp1 hpS hpi, _, hz₁, h0⟩
  · have hd := fun {u : (Fin 3 → ℝ) → Blocks V} (hu : ContDiffOn ℝ ∞ u upperThree) x hx =>
      (hu.contDiffAt (isOpen_upperThree.mem_nhds hx)).differentiableAt (x := x) (by simp)
    obtain ⟨h1, h2⟩ := S.eq_zero_of_complex_degree hγ hp hq hpS hqS
      (fun x hx => fderiv_self_of_complex_degree (hd hp x hx) (hpc x hx))
      (fun x hx => fderiv_self_of_complex_degree (hd hq x hx) (hqc x hx)) hpi hqi
      (tail_mem_upperThree hz₁)
    exact (hne' h1 h2).elim

/-- The indicial roots at a knot are the roots of the system of the model, on a space that carries
the Lie algebra. -/
theorem isKnotIndicialRoot_iff_of_carrier (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ)
    (hV : IsLieCarrier G inc proj) {S : System (Blocks V)}
    (hsymb : ∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1))
    (hzero : ∀ z : Coord, 0 < z 3 → ∀ w, S.zero (Fin.tail z) w =
      remainderMap inc proj (0, A z, Φ z) w) (γ : ℂ) :
    IsKnotIndicialRoot G t H A Φ γ ↔ γ.im = 0 ∧ S.HasRoot γ.re := by
  constructor
  · rintro ⟨-, a, ϕ, ⟨z₁, hz₁, hne⟩, h, hb⟩
    refine hasRoot_of_integrableOn hG hM hV hsymb hzero hz₁ hne h fun L hL K hK h0 => ?_
    have hcont := (opThree_part hG hM hV hsymb hzero hL fun z hz =>
      let ⟨h1, h2, h3, h4, h5, _⟩ := h z hz
      ⟨h1, h2, h3, h4, h5⟩).1.continuousOn
    refine integrableOn_sq_of_bounded hcont (fun x h2 hx => ?_) hK h0
    obtain ⟨B, hB, hle⟩ := exists_norm_acrossPart_le proj L
    obtain ⟨C, hC⟩ := hb (Fin.cons 0 x) h2 hx
    have hlift : Continuous fun x : Fin 3 → ℝ => (Fin.cons 0 x : Coord) :=
      continuous_pi fun μ => by
        refine Fin.cases ?_ (fun c => ?_) μ
        · simpa using continuous_const
        · simpa using continuous_apply c
    have ht : Filter.Tendsto (fun x : Fin 3 → ℝ => (Fin.cons 0 x : Coord)) (𝓝[upperThree] x)
        (𝓝[{w | 0 < w 3}] Fin.cons 0 x) :=
      hlift.continuousWithinAt.tendsto_nhdsWithin fun w hw => hw
    exact ⟨B * C, (ht.eventually hC).mono fun w hw =>
      (hle a ϕ w).trans (mul_le_mul_of_nonneg_left (norm_prod_le_iff.2 hw) hB.le)⟩
  · rintro ⟨h0, u, hu, hhom, hop, hb, x₁, hx₁, hne⟩
    obtain ⟨hr, hbr⟩ := mem_range_carrier hG hV
    have hmem := fun z (hz : (0 : ℝ) < z 3) => (hM.2.2.2.1 z hz).1
    let L := LinearMap.toContinuousLinearMap (unblock inc)
    let T : Coord →L[ℝ] Fin 3 → ℝ :=
      ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j.succ
    obtain ⟨K, hK, hKb⟩ := L.bound
    have hs : ContDiffOn ℝ ∞ (fun z : Coord => L (u (T z))) {z | 0 < z 3} :=
      L.contDiff.comp_contDiffOn (hu.comp T.contDiff.contDiffOn fun z hz => hz)
    have hT : ∀ (z : Coord) (r : ℝ), T (Function.update z 0 r) = T z := fun z r =>
      funext fun j => by simp [T, Fin.succ_ne_zero]
    have hc' : ∀ c : ℝ, 0 < c → ∀ z : Coord, 0 < z 3 →
        L (u (T (c • z))) = c ^ γ.re • L (u (T z)) := fun c hc z hz => by
      rw [map_smul T, hhom c hc _ hz, map_smul]
    have hs' := fun (z : Coord) (hz : 0 < z 3) =>
      hs.contDiffAt ((isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hz)
    rw [show γ = (γ.re : ℂ) from Complex.ext rfl h0]
    refine isKnotIndicialRoot_ofReal (a := fun z => (L (u (T z))).1) (ϕ := fun z => (L (u (T z))).2)
      hM ⟨Fin.cons 0 x₁, hx₁, fun h0 => hne ?_⟩ (fun z hz => ⟨(hs' z hz).fst, (hs' z hz).snd,
        fun μ => ⟨hV.mem _, hV.mem _⟩, ?_, fun r => ⟨congrArg (fun x => (L (u x)).1) (hT z r),
          congrArg (fun x => (L (u x)).2) (hT z r)⟩, fun c hc => ⟨congrArg Prod.fst (hc' c hc z hz),
            congrArg Prod.snd (hc' c hc z hz)⟩⟩) fun z hz hz' => ⟨K, ?_⟩
    · have h1 : reblock proj (unblock inc (u x₁)) = u x₁ := by
        rw [← fieldMap_one, ← fieldInv_one]
        exact fieldInv_fieldMap (Matrix.one_mul 1) rfl hV.proj_inc _
      rw [← h1]
      exact (congrArg (reblock proj) h0).trans (map_zero _)
    · refine (jetLinearization_tail hV.proj_inc hbr (fun μ => (hr _).2 (hmem z hz μ).1)
        (fun μ => (hr _).2 (hmem z hz μ).2) hsymb (hzero z hz)
        ((hu.contDiffAt (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz))).differentiableAt
          (by simp)) (a := fun z => (L (u (T z))).1) (ϕ := fun z => (L (u (T z))).2)
        (Filter.Eventually.of_forall fun w => rfl)).trans ?_
      rw [hop _ (tail_mem_upperThree hz), map_zero]
    · filter_upwards [eventually_norm_le hhom hb hz hz'] with w hw
      have h1 := (hKb (u (T w))).trans (mul_le_of_le_one_right hK.le hw)
      exact norm_prod_le_iff.1 h1

attribute [local instance] Gauge.frobeniusInner in
/-- **The indicial roots at a knot** are real, and are the roots of the system of the model. -/
theorem isKnotIndicialRoot_iff_hasRoot (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hM : IsModelKnotSolution G t H A Φ)
    {proj : Matrix n n ℂ →ₗ[ℝ] Submodule.span ℝ (Gauge.lieAlgebra G)}
    (hproj : ∀ X : Submodule.span ℝ (Gauge.lieAlgebra G), proj X = X)
    {S : System (Blocks (Submodule.span ℝ (Gauge.lieAlgebra G)))}
    (hsymb : ∀ j : Fin 3, S.symbol j = symbolMap (Pi.single j.castSucc 1))
    (hzero : ∀ z : Coord, 0 < z 3 → ∀ w, S.zero (Fin.tail z) w =
      remainderMap (Submodule.subtype _) proj (0, A z, Φ z) w) (γ : ℂ) :
    IsKnotIndicialRoot G t H A Φ γ ↔ γ.im = 0 ∧ S.HasRoot γ.re :=
  isKnotIndicialRoot_iff_of_carrier hG hM
    { mem := fun X => X.2
      proj_inc := hproj
      inc_proj := fun M hM' => congrArg Subtype.val (hproj ⟨M, hM'⟩)
      inner := fun _ _ => rfl } hsymb hzero γ

attribute [local instance] Gauge.frobeniusInner in
/-- **No indicial roots at a knot next to `-1`.** -/
theorem not_isKnotIndicialRoot (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} {γ : ℂ} (hγ : γ.re ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) :
    ¬IsKnotIndicialRoot G t H A Φ γ := fun h => by
  obtain ⟨proj, hproj⟩ := LinearMap.exists_leftInverse_of_injective
    (Submodule.span ℝ (Gauge.lieAlgebra G)).subtype (Submodule.ker_subtype _)
  have hproj' : ∀ X : Submodule.span ℝ (Gauge.lieAlgebra G), proj X = X := LinearMap.congr_fun hproj
  obtain ⟨S, hsymb, hzero⟩ := exists_system G hG t ht H hH A Φ h.1 proj hproj'
  exact S.not_hasRoot hγ ((isKnotIndicialRoot_iff_hasRoot hG h.1 hproj' hsymb hzero γ).1 h).2

end FurtherNotions.NahmPole

end
