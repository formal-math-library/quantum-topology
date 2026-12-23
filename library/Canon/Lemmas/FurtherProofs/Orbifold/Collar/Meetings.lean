/-
Times at which a path of connections comes again whose perturbation changes with the time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Meetings

/-!
# Times which come again in a collar

A path of connections over a closed orbifold of dimension three runs against the gradient of the
Chern-Simons function with a perturbation that changes with the time.  The functions of slice terms
tell independent velocities apart.  So the path comes again with another direction at countably many
times only.  Likewise it comes again with the same velocity at countably many times only, if the
times come in the opposite order.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.countable_independent`: **other directions**.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.countable_reversed`: **the opposite order**.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)
open FurtherProofs.InstantonKnot (pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

section Plane

/-- A set of isolated points is countable. -/
private theorem countable_of_isolated {V : Type*} [TopologicalSpace V] [SecondCountableTopology V]
    {Z : Set V} (h : ∀ x ∈ Z, ∀ᶠ y in 𝓝[≠] x, y ∉ Z) : Z.Countable :=
  (HereditarilyLindelofSpace.isLindelof Z).countable (discreteTopology_subtype_iff.2 fun x hx => by
    rw [← disjoint_iff, disjoint_principal_right]
    exact h x hx)

/-- Pairs of real functions with independent derivatives have isolated common values. -/
private theorem eventually_ne_of_hasDerivAt {f₁ f₂ g₁ g₂ : ℝ → ℝ} {t s a₁ a₂ b₁ b₂ : ℝ}
    (hf₁ : HasDerivAt f₁ a₁ t) (hf₂ : HasDerivAt f₂ a₂ t) (hg₁ : HasDerivAt g₁ b₁ s)
    (hg₂ : HasDerivAt g₂ b₂ s) (h : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    ∀ᶠ p in 𝓝[≠] (t, s), f₁ p.1 = g₁ p.2 → f₂ p.1 ≠ g₂ p.2 := by
  have h1 {f g : ℝ → ℝ} {a b : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b s) :
      HasFDerivAt (fun p : ℝ × ℝ => f p.1 - g p.2)
        (a • ContinuousLinearMap.fst ℝ ℝ ℝ - b • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, s) :=
    (HasDerivAt.comp_hasFDerivAt (t, s) hf hasFDerivAt_fst).sub
      (HasDerivAt.comp_hasFDerivAt (t, s) hg hasFDerivAt_snd)
  refine (((h1 hf₁ hg₁).prodMk (h1 hf₂ hg₂)).eventually_ne (c := 0) ?_).mono fun p hp h2 h3 =>
    hp (Prod.ext (sub_eq_zero.2 h2) (sub_eq_zero.2 h3))
  refine (LinearMap.exists_antilipschitzWith _ (LinearMap.ker_eq_bot'.2 fun p hp => ?_)).imp
    fun C => And.right
  have h2 : a₁ * p.1 - b₁ * p.2 = 0 := congrArg Prod.fst hp
  have h3 : a₂ * p.1 - b₂ * p.2 = 0 := congrArg Prod.snd hp
  exact Prod.ext ((mul_eq_zero.1 (by linear_combination b₂ * h2 - b₁ * h3)).resolve_left h)
    ((mul_eq_zero.1 (by linear_combination a₂ * h2 - a₁ * h3)).resolve_left h)

/-- A function with the same derivative at two times takes common values near them in the same
order. -/
private theorem eventually_ne_of_mul_nonpos {f : ℝ → ℝ} {t s d : ℝ} (ht : HasDerivAt f d t)
    (hs : HasDerivAt f d s) (hd : d ≠ 0) (h : f t = f s) :
    ∀ᶠ p in 𝓝[≠] (t, s), (p.1 - t) * (p.2 - s) ≤ 0 → f p.1 ≠ f p.2 := by
  have hd0 : 0 < |d| := abs_pos.2 hd
  have h1 {r : ℝ} (hr : HasDerivAt f d r) :
      ∀ᶠ x in 𝓝 r, |f x - f r - (x - r) * d| ≤ |d| / 2 * |x - r| := by
    simpa using (hasDerivAt_iff_isLittleO.1 hr).def (half_pos hd0)
  filter_upwards [((h1 ht).prod_nhds (h1 hs)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with p ⟨hp, hp'⟩ hne h3 h4
  have h5 : |p.1 - t| + |p.2 - s| = |(p.1 - t) - (p.2 - s)| := by
    rcases mul_nonpos_iff.1 h3 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [abs_of_nonneg h, abs_of_nonpos h', abs_of_nonneg (by linarith)]
      ring
    · rw [abs_of_nonpos h, abs_of_nonneg h', abs_of_nonpos (by linarith)]
      ring
  have h6 : |d| * (|p.1 - t| + |p.2 - s|) ≤ |d| / 2 * (|p.1 - t| + |p.2 - s|) := by
    rw [h5, ← abs_mul, ← h5, mul_add]
    refine le_trans (le_of_eq ?_) ((abs_sub _ _).trans (add_le_add hp hp'))
    rw [h4, h, ← abs_neg]
    ring_nf
  have h7 : |p.1 - t| + |p.2 - s| ≤ 0 := by nlinarith
  have h8 := abs_nonneg (p.1 - t)
  have h9 := abs_nonneg (p.2 - s)
  exact hne (Prod.ext (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))
    (sub_eq_zero.1 (abs_eq_zero.1 (by linarith))))

end Plane

namespace QuaternionBundle.IsPart

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] {T : MetricFrame (𝓡 3) X 3}
  {F : QuaternionBundle T} {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {A₀ : Form U} (h : F.IsPart e A₀)
include h

/-- The functions of two slice terms tell independent one-forms apart. -/
private theorem exists_det_ne_zero {A v w : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hA : F.IsConnection A)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm A f = 0 → f = 0)
    (hv : F.IsConnection v) (hw : F.IsConnection w) (hdv : F.covDivergence A v = 0)
    (hdw : F.covDivergence A w = 0) (hi : LinearIndependent ℝ ![v, w]) :
    ∃ P Q : SliceTerm F, (∫ x, ⟪P.toFun A x, v x⟫ ∂T.volume) *
      (∫ x, ⟪Q.toFun A x, w x⟫ ∂T.volume) - (∫ x, ⟪P.toFun A x, w x⟫ ∂T.volume) *
        (∫ x, ⟪Q.toFun A x, v x⟫ ∂T.volume) ≠ 0 := by
  obtain ⟨P, -, hP⟩ := h.exists_integral_inner_ne_zero hA h0 hv hdv (hi.ne_zero 0)
  set p := ∫ x, ⟪P.toFun A x, v x⟫ ∂T.volume
  set p' := ∫ x, ⟪P.toFun A x, w x⟫ ∂T.volume
  have h1 (c : ℝ) {u : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : F.IsConnection u)
      (hd : F.covDivergence A u = 0) : F.covDivergence A (c • u) = 0 := funext fun x => by
    rw [QuaternionBundle.covDivergence_smul (hu.1.isDiffAt x), hd, Pi.zero_apply, smul_zero]
  obtain ⟨Q, -, hQ⟩ := h.exists_integral_inner_ne_zero hA h0 (b := p • w - p' • v)
    ((hw.const_smul p).sub (hv.const_smul p')) (funext fun x => by
      rw [QuaternionBundle.covDivergence_sub ((hw.const_smul p).1.isDiffAt x)
        ((hv.const_smul p').1.isDiffAt x), h1 p hw hdw, h1 p' hv hdv, Pi.zero_apply, sub_zero])
    fun h2 => hP (LinearIndependent.pair_iff.1 hi (-p') p (by
      rw [neg_smul, neg_add_eq_sub, h2])).2
  refine ⟨P, Q, ?_⟩
  convert hQ using 1
  simp only [Pi.sub_apply, Pi.smul_apply, inner_sub_right, inner_smul_right]
  rw [integral_sub ((Q.integrable_inner hA hw).const_mul _)
    ((Q.integrable_inner hA hv).const_mul _), integral_const_mul, integral_const_mul]

variable {R : ℝ → SliceTerm F} {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : Set ℝ}
  (ha : F.IsConnectionPath a)
include ha

omit h [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The functions of slice terms have the same values in a gauge class. -/
private theorem function_eq {t r : ℝ} (h : F.IsGaugeEquivalent (a t) (a r)) (P : SliceTerm F) :
    P.function (a t) = P.function (a r) := by
  obtain ⟨u, hu, h1⟩ := h
  rw [← h1, P.function_gaugeTransform (ha.isConnection t) hu]

variable (hv : ∀ t ∈ s, ∀ x, pathVelocity a t x = -(R t).gradient (a t) x)
include hv

omit h [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The derivative of the function of a slice term along the path at a time at which it comes
again. -/
private theorem hasDerivAt_function {t r : ℝ} (hr : r ∈ s) (ht : F.IsGaugeEquivalent (a t) (a r))
    (P : SliceTerm F) : HasDerivAt (fun s => P.function (a s))
      (-∫ x, ⟪P.toFun (a t) x, (R r).gradient (a t) x⟫ ∂T.volume) r := by
  refine (P.hasDerivAt_function r ha).congr_deriv ?_
  obtain ⟨u, hu, h1⟩ := ht
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have h2 := hv r hr x
  rw [pathVelocity] at h2
  simp only [h2, inner_neg_right]
  rw [← h1, SliceTerm.inner_gradient_gaugeTransform (ha.isConnection t) hu]

variable (h0 : ∀ t ∈ s, ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm (a t) f = 0 → f = 0)
include h0

/-- **A path comes again with another direction** at countably many times only. -/
theorem countable_independent : {p : ℝ × ℝ | p.1 ∈ s ∧ p.2 ∈ s ∧
    LinearIndependent ℝ ![(R p.1).gradient (a p.1), (R p.2).gradient (a p.1)] ∧
      F.IsGaugeEquivalent (a p.1) (a p.2)}.Countable := by
  refine countable_of_isolated fun ⟨t, r⟩ ⟨ht, hr, hi, hg⟩ => ?_
  have hat := ha.isConnection t
  obtain ⟨P, Q, hPQ⟩ := h.exists_det_ne_zero hat (h0 t ht) ((R t).isConnection_gradient hat)
    ((R r).isConnection_gradient hat) (funext ((R t).divergence_gradient hat))
    (funext ((R r).divergence_gradient hat)) hi
  refine (eventually_ne_of_hasDerivAt (hasDerivAt_function ha hv ht (.refl _) P)
    (hasDerivAt_function ha hv ht (.refl _) Q) (hasDerivAt_function ha hv hr hg P)
    (hasDerivAt_function ha hv hr hg Q) ?_).mono fun p hp hp' =>
      hp (function_eq ha hp'.2.2.2 P) (function_eq ha hp'.2.2.2 Q)
  rw [neg_mul_neg, neg_mul_neg]
  exact hPQ

/-- **A path comes again with the same velocity in the opposite order** at countably many times
only. -/
theorem countable_reversed {Z : Set (ℝ × ℝ)}
    (hZ : ∀ p ∈ Z, ∀ q ∈ Z, (p.1 - q.1) * (p.2 - q.2) ≤ 0) : {p ∈ Z | p.1 ∈ s ∧ p.2 ∈ s ∧
      (R p.1).gradient (a p.1) ≠ 0 ∧ (R p.1).gradient (a p.1) = (R p.2).gradient (a p.1) ∧
        F.IsGaugeEquivalent (a p.1) (a p.2)}.Countable := by
  refine countable_of_isolated fun ⟨t, r⟩ ⟨htr, ht, hr, hne, heq, hg⟩ => ?_
  have hat := ha.isConnection t
  obtain ⟨P, -, hP⟩ := h.exists_integral_inner_ne_zero hat (h0 t ht)
    ((R t).isConnection_gradient hat) (funext ((R t).divergence_gradient hat)) hne
  have h1 := hasDerivAt_function ha hv hr hg P
  rw [← heq] at h1
  exact (eventually_ne_of_mul_nonpos (hasDerivAt_function ha hv ht (.refl _) P) h1
    (neg_ne_zero.2 hP) (function_eq ha hg P)).mono fun p hp hp' =>
      hp (hZ p hp'.1 _ htr) (function_eq ha hp'.2.2.2.2.2 P)

end QuaternionBundle.IsPart

end FurtherProofs.Orbifold
