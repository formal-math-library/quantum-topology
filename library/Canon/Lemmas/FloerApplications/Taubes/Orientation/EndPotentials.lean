/-
Operators on the cylinder whose potentials have limits at both ends, between Banach spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.CylinderFredholm
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.EndDecay
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CylinderFields
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.IndexCount

/-!
# Potentials with limits at the ends

The product with an exponential of rate `r` carries the operator `∂ₛ + i ∂ₜ + S` to the one with the
potential `S - r`.  If the limits of `S` are nondegenerate after all small shifts, then solutions
decay as fast as their right-hand sides, and the operator acts between Banach spaces.

## Main definitions

* `FarFloer.Taubes.IsEndPotential S A B`: a potential with limits `A` and `B`.
* `FarFloer.Taubes.weightedFields`: decaying functions in the Banach spaces.

## Main results

* `FarFloer.Taubes.IsEndPotential.mem_decayingFields`: solutions decay as fast as their right-hand
  sides.
* `FarFloer.Taubes.IsEndPotential.realises`: the operator between Banach spaces.
* `FarFloer.Taubes.IsEndPotential.isFredholm`: it is Fredholm.
-/

open EmbeddedContact.Ends (IsSymmetricLoop)
open Filter Set Topology
open FurtherProofs.InstantonKnot (WeakSpaces)
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

/-- The potential `S` on the cylinder has the symmetric limits `A` as `s → ∞` and `B` as
`s → -∞`. -/
structure IsEndPotential (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (A B : ℝ → ℂ →L[ℝ] ℂ) : Prop
    extends IsCylinderPotential S where
  right : IsSymmetricLoop A
  left : IsSymmetricLoop B
  exists_right {ε : ℝ} : 0 < ε → ∃ R, ∀ s ≥ R, ∀ t, ‖S s t - A t‖ ≤ ε
  exists_left {ε : ℝ} : 0 < ε → ∃ R, ∀ s ≤ R, ∀ t, ‖S s t - B t‖ ≤ ε

variable {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ} {f g : CylinderField} {a b r δ : ℝ}

/-- A shifted potential. -/
theorem IsCylinderPotential.sub_smul (h : IsCylinderPotential S) (r : ℝ) :
    IsCylinderPotential fun s t => S s t - r • .id ℝ ℂ :=
  ⟨h.smooth.sub contDiff_const, fun s t => congrArg (· - _) (h.periodic s t),
    h.bounded.imp' (· + ‖r • ContinuousLinearMap.id ℝ ℂ‖) fun _ hC q =>
      (norm_sub_le _ _).trans (add_le_add_left (hC q) _)⟩

theorem isSymmetricLoop_sub_smul (h : IsSymmetricLoop A) (r : ℝ) :
    IsSymmetricLoop fun t => A t - r • .id ℝ ℂ :=
  ⟨h.contDiff.sub contDiff_const, fun t => congrArg (· - _) (h.periodic t), fun t v w => by
    change inner ℝ (A t v - r • v) w = inner ℝ v (A t w - r • w)
    rw [inner_sub_left, inner_sub_right, h.inner_apply, real_inner_smul_left,
      real_inner_smul_right]⟩

/-- An exponential factor shifts the potential. -/
theorem cylinderOperator_sub_smul (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (hf : IsPeriodicField f) (r s t : ℝ) :
    cylinderOperator (fun s t => S s t - r • .id ℝ ℂ) (fun s t => (Real.exp (r * s) : ℂ) * f s t)
      s t = (Real.exp (r * s) : ℂ) * cylinderOperator S f s t := by
  have h1 : HasDerivAt (fun s => Real.exp (r * s)) (Real.exp (r * s) * r) s := by
    simpa using ((hasDerivAt_id s).const_mul r).exp
  have h2 := GaugeAnalysis.dbarField_axis_mul (φ := fun s => Real.exp (r * s)) (by fun_prop) hf s t
  have h3 : S s t ((Real.exp (r * s) : ℂ) * f s t) = (Real.exp (r * s) : ℂ) * S s t (f s t) := by
    rw [← Complex.real_smul, map_smul, Complex.real_smul]
  rw [cylinderOperator_eq_dbarField, cylinderOperator_eq_dbarField, h2, h1.deriv]
  change _ + (S s t ((Real.exp (r * s) : ℂ) * f s t) - r • ((Real.exp (r * s) : ℂ) * f s t)) = _
  rw [h3, Complex.real_smul]
  push_cast
  ring

/-- Decay at the right end. -/
private theorem exists_norm_le_right (hA : IsSymmetricLoop A)
    (hSA : ∀ ε > 0, ∃ R, ∀ s ≥ R, ∀ t, ‖S s t - A t‖ ≤ ε) (hf : IsPeriodicField f)
    (hn : ∀ c ∈ Icc a b, IsNondegeneratePotential fun t => A t - c • .id ℝ ℂ)
    (ha : ∃ C, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s))
    (hb : ∃ C, ∀ s t, ‖cylinderOperator S f s t‖ ≤ C * Real.exp (-b * s)) :
    ∃ C, ∀ s > -1, ∀ t, ‖f s t‖ ≤ C * Real.exp (-b * s) := by
  rcases le_total a b with h | h
  · exact exists_decay hA.contDiff hA.periodic hA.inner_apply h hn hSA hf.smooth.contDiffOn
      (fun s _ => hf.periodic s) (ha.imp fun C hC s _ => hC s) (hb.imp fun C hC s _ => hC s)
  · obtain ⟨C, hC⟩ := ha
    refine ⟨|C| * Real.exp (a - b), fun s hs t => (hC s t).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 (by nlinarith)) (Real.exp_pos _).le
      (abs_nonneg C)

/-- The operator on the reflected cylinder. -/
private theorem cylinderOperator_comp_neg (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (f : CylinderField) (s t : ℝ) :
    cylinderOperator (fun s t => -S (-s) (-t)) (fun s t => f (-s) (-t)) s t =
      -cylinderOperator S f (-s) (-t) := by
  have h1 : deriv (fun s' => f (-s') (-t)) s = -deriv (fun s' => f s' (-t)) (-s) :=
    deriv_comp_neg (fun s' => f s' (-t)) s
  have h2 : deriv (fun t' => f (-s) (-t')) t = -deriv (f (-s)) (-t) := deriv_comp_neg (f (-s)) t
  rw [cylinderOperator, cylinderOperator, h1, h2, neg_apply]
  ring

namespace IsEndPotential

variable (h : IsEndPotential S A B)
include h

/-- **Decay.**  A solution is as small at both ends as its right-hand side if all rates between are
nondegenerate. -/
theorem exists_norm_le (hf : IsPeriodicField f)
    (hA : ∀ c ∈ Icc a b, IsNondegeneratePotential fun t => A t - c • .id ℝ ℂ)
    (hB : ∀ c ∈ Icc b a, IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ)
    (ha : ∃ C, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s))
    (hb : ∃ C, ∀ s t, ‖cylinderOperator S f s t‖ ≤ C * Real.exp (-b * s)) :
    ∃ C, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-b * s) := by
  obtain ⟨C, hC⟩ := exists_norm_le_right h.right (fun ε => h.exists_right) hf hA ha hb
  have e (t : ℝ) : (((-1 : ℤˣ) : ℤ) : ℝ) • B (((-1 : ℤˣ) : ℤ) * t) = -B (-t) :=
    ContinuousLinearMap.ext fun z => by simp
  have h1 := exists_norm_le_right (S := fun s t => -S (-s) (-t))
    (funext e ▸ isSymmetricLoop_units h.left (-1)) (fun ε hε => ?_) (f := fun s t => f (-s) (-t)) ?_
    (a := -a) (b := -b) (fun c hc => ?_) ?_ ?_
  · obtain ⟨D, hD⟩ := h1
    refine ⟨max C D, fun s t => ?_⟩
    rcases lt_or_ge (-1) s with hs | hs
    · exact (hC s hs t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · have h2 := hD (-s) (by linarith) (-t)
      simp only [neg_neg, mul_neg] at h2
      rw [neg_mul]
      exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · obtain ⟨R, hR⟩ := h.exists_left hε
    refine ⟨-R, fun s hs t => ?_⟩
    rw [← neg_sub', norm_neg]
    exact hR _ (by linarith) _
  · refine ⟨hf.smooth.comp contDiff_neg, fun s t => ?_⟩
    rw [neg_add, ← sub_eq_add_neg, (hf.periodic (-s)).sub_eq]
  · have h2 := isNondegeneratePotential_units (A := B) (c := c) (-1)
      (by simpa using hB (-c) ⟨by linarith [hc.2], by linarith [hc.1]⟩)
    simpa only [e] using h2
  · exact ha.imp fun C hC s t => by simpa using hC (-s) (-t)
  · refine hb.imp fun C hC s t => ?_
    rw [cylinderOperator_comp_neg, norm_neg]
    simpa using hC (-s) (-t)

/-- **Solutions decay** as fast as their right-hand sides. -/
theorem mem_decayingFields
    (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hf : IsPeriodicField f) (ha : 0 < a)
    (haδ : a ≤ δ) (hfa : ∃ C, ∀ s t, ‖f s t‖ ≤ C * Real.exp (-a * s))
    (hg : cylinderOperator S f ∈ decayingFields δ) : f ∈ decayingFields δ :=
  ⟨hf, fun b hb => h.exists_norm_le hf (fun c hc => (hn c ⟨ha.trans_le hc.1, hc.2.trans hb.2⟩).1)
    (fun c hc => (hn c ⟨hb.1.trans_le hc.1, hc.2.trans haδ⟩).2) hfa (hg.2 b hb)⟩

end IsEndPotential

section Weight

/-- Decaying functions decay at both ends after the product with an exponential of small rate. -/
theorem exists_norm_exp_mul_le_exp (hr : 0 < r) (hδ : r < δ) (hf : f ∈ decayingFields δ) :
    ∃ C : ℝ, ∃ κ > 0, ∀ q : ℝ × ℝ,
      ‖(Real.exp (r * q.1) : ℂ) * f q.1 q.2‖ ≤ C * Real.exp (-κ * |q.1|) := by
  obtain ⟨C, hC⟩ := hf.2 δ ⟨hr.trans hδ, le_rfl⟩
  obtain ⟨D, hD⟩ := hf.2 (r / 2) ⟨half_pos hr, by linarith⟩
  refine ⟨max |C| |D|, min (δ - r) (r / 2), lt_min (sub_pos.2 hδ) (half_pos hr), fun q => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have key {E c : ℝ} (hE : |E| ≤ max |C| |D|) (h : ‖f q.1 q.2‖ ≤ E * Real.exp (-c * q.1))
      (hc : r * q.1 + -c * q.1 ≤ -min (δ - r) (r / 2) * |q.1|) :
      Real.exp (r * q.1) * ‖f q.1 q.2‖ ≤
        max |C| |D| * Real.exp (-min (δ - r) (r / 2) * |q.1|) := by
    refine (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    exact mul_le_mul ((le_abs_self E).trans hE) (Real.exp_le_exp.2 hc) (Real.exp_pos _).le
      (by positivity)
  rcases le_total 0 q.1 with hq | hq
  · refine key (le_max_left _ _) (hC q.1 q.2) ?_
    rw [abs_of_nonneg hq]
    nlinarith [min_le_left (δ - r) (r / 2)]
  · refine key (le_max_right _ _) (hD q.1 q.2) ?_
    rw [abs_of_nonpos hq]
    nlinarith [min_le_right (δ - r) (r / 2)]

/-- Decaying functions tend to zero after the product with an exponential of small rate. -/
theorem tendsto_exp_mul (hr : 0 < r) (hδ : r < δ) (hf : f ∈ decayingFields δ) :
    Tendsto (fun q : ℝ × ℝ => (Real.exp (r * q.1) : ℂ) * f q.1 q.2) cylinderEnds (𝓝 0) := by
  obtain ⟨C, κ, hκ, h⟩ := exists_norm_exp_mul_le_exp hr hδ hf
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_comap (f := fun q : ℝ × ℝ => |q.1|)).const_mul_atTop hκ)).const_mul C
  rw [mul_zero] at h2
  exact squeeze_zero_norm h (h2.congr fun q => by rw [neg_mul]; rfl)

/-- Decaying functions are bounded after the product with an exponential of small rate. -/
theorem exists_norm_exp_mul_le (hr : r ∈ Ioc 0 δ) (hf : f ∈ decayingFields δ) :
    ∃ C, ∀ q : ℝ × ℝ, ‖(Real.exp (r * q.1) : ℂ) * f q.1 q.2‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.2 r hr
  refine ⟨C, fun q => ?_⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  have h1 := mul_le_mul_of_nonneg_right (hC q.1 q.2) (Real.exp_pos (r * q.1)).le
  rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at h1

/-- Decaying functions, after the product with an exponential, as values. -/
def expValue (hr : 0 < r) (hδ : r < δ) : decayingFields δ →ₗ[ℝ] cylinderSpace.values where
  toFun f := ⟨.mk (fun q => (Real.exp (r * q.1) : ℂ) * f.1 q.1 q.2)
    (exists_norm_exp_mul_le ⟨hr, hδ.le⟩ f.2), mem_cylinderSpace_values
      (GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (r * s)) (by fun_prop) f.2.1)
      (tendsto_exp_mul hr hδ f.2)⟩
  map_add' f g := Subtype.ext (BoundedMap.ext fun q => mul_add _ _ _)
  map_smul' c f := Subtype.ext (BoundedMap.ext fun q =>
    mul_smul_comm c (Real.exp (r * q.1) : ℂ) (f.1 q.1 q.2))

/-- Test functions after the product with an exponential. -/
theorem exists_exp_mul_eq (r : ℝ) {g : ℝ × ℝ → ℂ} (hg : g ∈ cylinderTests) :
    ∃ f : CylinderField, IsPeriodicField f ∧ (∃ R, ∀ s t, R < |s| → f s t = 0) ∧
      ∀ q : ℝ × ℝ, (Real.exp (r * q.1) : ℂ) * f q.1 q.2 = g q := by
  refine ⟨_, GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (-(r * s))) (by fun_prop)
    hg.1, hg.2.imp fun R hR s t hs => by rw [hR s t hs, mul_zero], fun q => ?_⟩
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    Complex.ofReal_one, one_mul]

/-- Functions that decay at higher rates are dense. -/
theorem denseRange_expValue (hr : 0 < r) (hδ : r < δ) {δ' : ℝ} (h : δ ≤ δ') :
    DenseRange fun f : decayingFields δ' =>
      expValue hr hδ ⟨f, monotone_decayingFields h f.2⟩ := by
  refine (TestSpace.denseRange_value (𝒳 := cylinderSpace)).mono ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨f, hf, ⟨R, hR⟩, h1⟩ := exists_exp_mul_eq r g.2
  exact ⟨⟨f, mem_decayingFields_of_forall_eq_zero hf hR⟩, Subtype.ext (BoundedMap.ext h1)⟩

/-- Decaying functions, after the product with an exponential, in the Banach spaces. -/
def weightedFields (hr : 0 < r) (hδ : r < δ) :
    WeakSpaces (decayingFields δ) cylinderSpace.fields cylinderSpace.values where
  value := expValue hr hδ
  incl := cylinderSpace.incl
  value_injective _ _ h := Subtype.ext <| funext₂ fun s t =>
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero (r * s)))
      (congrArg (fun w : cylinderSpace.values => w.1 (s, t)) h)
  incl_injective := injective_cylinderSpace_incl
  denseRange_value := denseRange_expValue hr hδ le_rfl

end Weight

/-- The operator is linear. -/
theorem isLinearMap_cylinderOperator (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) :
    IsLinearMap ℝ fun f : decayingFields δ => cylinderOperator S f where
  map_add f g := funext₂ fun s t => by
    rw [Submodule.coe_add]
    change dbarField (fun s t => f.1 s t + g.1 s t) s t + S s t (f.1 s t + g.1 s t) = _
    rw [GaugeAnalysis.dbarField_add f.2.1 g.2.1, map_add, add_add_add_comm]
    rfl
  map_smul c f := funext₂ fun s t => by
    change dbarField (fun s t => c * f.1 s t) s t + S s t (c • f.1 s t) = _
    rw [dbarField_const_mul, map_smul]
    exact (smul_add c _ _).symm

namespace IsEndPotential

variable (h : IsEndPotential S A B)
include h

/-- **Bounded solutions** after the product with an exponential give solutions that decay. -/
theorem exists_solution_of_bounded
    (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hr : r ∈ Ioc 0 δ)
    (hg : g ∈ decayingFields δ) (hf : IsPeriodicField f) (hb : ∃ C, ∀ s t, ‖f s t‖ ≤ C)
    (hfg : ∀ s t, cylinderOperator (fun s t => S s t - r • .id ℝ ℂ) f s t =
      (Real.exp (r * s) : ℂ) * g s t) :
    ∃ u ∈ decayingFields δ, cylinderOperator S u = g ∧
      ∀ s t, (Real.exp (r * s) : ℂ) * u s t = f s t := by
  set u : CylinderField := fun s t => (Real.exp (-(r * s)) : ℂ) * f s t
  have hu : IsPeriodicField u :=
    GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (-(r * s))) (by fun_prop) hf
  have h3 (s t : ℝ) : (Real.exp (r * s) : ℂ) * u s t = f s t := by
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have h4 : cylinderOperator S u = g := funext₂ fun s t => by
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero (r * s))) ?_
    rw [← cylinderOperator_sub_smul S hu, funext₂ h3, hfg]
  refine ⟨u, h.mem_decayingFields hn hu hr.1 hr.2 (hb.imp fun C hC s t => ?_) (h4 ▸ hg), h4, h3⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm, neg_mul]
  exact mul_le_mul_of_nonneg_right (hC s t) (Real.exp_pos _).le

/-- **Solutions in the Banach space** give solutions on the cylinder. -/
theorem exists_solution
    (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hr : r ∈ Ioc 0 δ)
    {x : cylinderSpace.fields} (hg : g ∈ decayingFields δ)
    (hx : ∀ q, (cylinderSpace.operator (h.sub_smul r).toPotential x).1 q =
      (Real.exp (r * q.1) : ℂ) * g q.1 q.2) :
    ∃ u ∈ decayingFields δ, cylinderOperator S u = g ∧
      ∀ q : ℝ × ℝ, (Real.exp (r * q.1) : ℂ) * u q.1 q.2 = x.1.1 q := by
  have h0 := GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (r * s)) (by fun_prop) hg.1
  obtain ⟨h1, h2⟩ := isPeriodicField_of_mem_fields (h.sub_smul r)
    (g := fun s t => (Real.exp (r * s) : ℂ) * g s t) h0.smooth hx
  obtain ⟨u, hu, h3, h4⟩ := h.exists_solution_of_bounded hn hr hg h1
    ⟨‖x.1.1‖, fun s t => x.1.1.norm_apply_le _⟩ fun s t => congrFun₂ h2 s t
  exact ⟨u, hu, h3, fun q => h4 q.1 q.2⟩

/-- **The operator between Banach spaces.** -/
theorem realises
    (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hr : 0 < r) (hδ : r < δ) :
    (weightedFields hr hδ).Realises (cylinderOperator S)
      (cylinderSpace.operator (h.sub_smul r).toPotential) where
  isLinearMap := isLinearMap_cylinderOperator S
  exists_weak u f huf := by
    set V := (h.sub_smul r).toPotential
    set w := (expValue hr hδ u).1
    have hw := tendsto_exp_mul hr hδ u.2
    have h0 := hw.norm.const_mul ‖V.1‖
    rw [norm_zero, mul_zero] at h0
    have h1 := (tendsto_exp_mul hr hδ f.2).sub
      (squeeze_zero_norm (fun q => Coefficient.norm_apply_apply_le V.1 q (w q)) h0)
    rw [sub_zero] at h1
    refine ⟨⟨(w, (expValue hr hδ f).1 - act id V.1 w), mem_cylinderSpace_fields
      (GaugeAnalysis.isPeriodicField_axis_mul (φ := fun s => Real.exp (r * s)) (by fun_prop) u.2.1) hw
      h1 fun s t => ?_⟩, rfl, Subtype.ext (BoundedMap.ext fun q => sub_add_cancel _ _)⟩
    have h2 := cylinderOperator_sub_smul S u.2.1 r s t
    rw [huf] at h2
    exact sub_eq_of_eq_add h2.symm
  exists_good x f hx := by
    obtain ⟨u, h1, h2, h3⟩ := h.exists_solution hn ⟨hr, hδ.le⟩ f.2 fun q =>
      congrArg (fun w : cylinderSpace.values => w.1 q) hx
    exact ⟨⟨u, h1⟩, Subtype.ext (BoundedMap.ext fun q => (h3 q).symm), h2⟩

/-- **The operator is Fredholm.** -/
theorem isFredholm (hA : IsNondegeneratePotential fun t => A t - r • .id ℝ ℂ)
    (hB : IsNondegeneratePotential fun t => B t - r • .id ℝ ℂ) :
    (cylinderSpace.operator (h.sub_smul r).toPotential).IsFredholm := by
  have hA' := isSymmetricLoop_sub_smul h.right r
  have hB' := isSymmetricLoop_sub_smul h.left r
  refine isFredholm_cylinderSpace_operator (h.sub_smul r) hB'.contDiff hB'.periodic hB'.inner_apply
    hB hA'.contDiff hA'.periodic hA'.inner_apply hA (fun ε hε => ?_) fun ε hε => ?_
  · simpa only [sub_sub_sub_cancel_right] using h.exists_left hε
  · simpa only [sub_sub_sub_cancel_right] using h.exists_right hε

/-- **Right-hand sides have compact support**, up to an image. -/
theorem exists_sub_eq_zero
    (hn : ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
      IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hδ : 0 < δ)
    (hg : g ∈ decayingFields δ) : ∃ u ∈ decayingFields δ,
      IsPeriodicField (g - cylinderOperator S u) ∧
        ∃ R, ∀ s t, R < |s| → (g - cylinderOperator S u) s t = 0 := by
  have hr := half_pos hδ
  have hr' := half_lt_self hδ
  let P : WeakSpaces cylinderTests cylinderSpace.fields cylinderSpace.values :=
    { value := cylinderSpace.value.codRestrict _ TestSpace.value_mem
      incl := cylinderSpace.incl
      value_injective := fun f g h => Subtype.ext <| funext fun q =>
        congrArg (fun w : cylinderSpace.values => w.1 q) h
      incl_injective := injective_cylinderSpace_incl
      denseRange_value := TestSpace.denseRange_value }
  obtain ⟨h1, h2⟩ := hn _ ⟨hr, hr'.le⟩
  obtain ⟨y, hy⟩ := P.surjective_mkQ_value (h.isFredholm h1 h2)
    (Submodule.Quotient.mk (expValue hr hr' ⟨g, hg⟩))
  obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hy.symm
  obtain ⟨f, hf, ⟨R, hR⟩, h3⟩ := exists_exp_mul_eq (δ / 2) y.2
  obtain ⟨u, hu, h4, -⟩ := h.exists_solution hn ⟨hr, hr'.le⟩ (x := x) (g := g - f)
    (sub_mem hg (mem_decayingFields_of_forall_eq_zero hf hR)) fun q => by
      refine (congrArg (fun w : cylinderSpace.values => w.1 q) hx).trans ?_
      rw [Pi.sub_apply, Pi.sub_apply, mul_sub, h3]
      rfl
  exact ⟨u, hu, by rwa [h4, sub_sub_cancel], R, by rwa [h4, sub_sub_cancel]⟩

end IsEndPotential

end FarFloer.Taubes
