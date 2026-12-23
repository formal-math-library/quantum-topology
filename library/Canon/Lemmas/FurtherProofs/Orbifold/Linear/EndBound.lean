/-
Operators which are bounded below on the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.End
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PathBound
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.EndBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.DiracOperator

/-!
# Lower bounds on cylinders and ends

Let `D` be an operator on the sections over a closed manifold for which `d/dt + D` is bounded below
on paths, for example a symmetric operator which is bounded below.  Then the operator `d/dt + D` is
bounded below on the sections with compact support over the cylinder.  So an operator on a manifold
with cylindrical ends which has this form on the ends is bounded below on the sections with support
far out.

## Main definitions

* `FurtherProofs.Orbifold.IsSliceOperator D D' c`: operators on the sections over a closed
  manifold for which `d/dt + D` is bounded below.
* `FurtherProofs.Orbifold.IsEndOperator`: operators of the form `d/dt + D` on the ends.

## Main results

* `FurtherProofs.Orbifold.IsSliceOperator.mul_integral_le`: the bound on a cylinder.
* `FurtherProofs.Orbifold.IsSliceOperator.integral_inner`: the formal adjoint there.
* `FurtherProofs.Orbifold.IsEndOperator.mul_norm_jetValue_le`: the bound far out.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Manifold MeasureTheory Module

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsPathBounded)

open OrbifoldSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  {n : ℕ} {T : MetricFrame I N n} {F : MetricBundle T V} {u w : ℝ × N → V}
  {D D' : End ℝ (SmoothSection F)} {c : ℝ}

namespace MetricBundle.IsSmooth

open FurtherProofs.InstantonKnot (IsPathBounded)

omit [T2Space N] in
theorem continuous_path (hu : F.cylinder.IsSmooth u) : Continuous hu.path :=
  continuous_iff_continuousAt.2 fun t => (hu.hasDerivAt_path t).continuousAt

omit [T2Space N] in
theorem hasCompactSupport_path (hu : F.cylinder.IsSmooth u) (hs : HasCompactSupport u) :
    HasCompactSupport hu.path :=
  .intro (hs.isCompact.image continuous_fst) fun t ht => DFunLike.ext _ _ fun y =>
    image_eq_zero_of_notMem_tsupport (f := u) (x := (t, y)) fun h => ht ⟨(t, y), h, rfl⟩

theorem tsupport_deriv_add_subset (hu : F.cylinder.IsSmooth u) (hs : HasCompactSupport u)
    (D : End ℝ (SmoothSection F)) :
    tsupport (fun p => F.cylinder.deriv 0 u p + D (hu.path p.1) p.2) ⊆
      (Prod.fst '' tsupport u) ×ˢ univ := by
  refine closure_minimal (fun p hp => ?_)
    ((hs.isCompact.image continuous_fst).prod isCompact_univ).isClosed
  by_contra h
  have hp' : p.1 ∉ Prod.fst '' tsupport u := fun h' => h ⟨h', mem_univ _⟩
  have h0 : hu.path p.1 = 0 := DFunLike.ext _ _ fun y =>
    image_eq_zero_of_notMem_tsupport (f := u) (x := (p.1, y)) fun h' => hp' ⟨_, h', rfl⟩
  refine hp ?_
  beta_reduce
  rw [h0, map_zero, MetricBundle.deriv_eq_zero_of_notMem_tsupport 0 fun h' => hp' ⟨p, h', rfl⟩]
  exact add_zero 0

theorem hasCompactSupport_deriv_add (hu : F.cylinder.IsSmooth u) (hs : HasCompactSupport u)
    (D : End ℝ (SmoothSection F)) :
    HasCompactSupport fun p => F.cylinder.deriv 0 u p + D (hu.path p.1) p.2 :=
  ((hs.isCompact.image continuous_fst).prod isCompact_univ).of_isClosed_subset
    (isClosed_tsupport _) (hu.tsupport_deriv_add_subset hs D)

/-- **The inner product of sections over a cylinder** as an integral over the line. -/
theorem integral_inner [MeasurableSpace N] [BorelSpace N] (hu : F.cylinder.IsSmooth u)
    (hw : F.cylinder.IsSmooth w) (hs : HasCompactSupport u) :
    ∫ p, ⟪u p, w p⟫ ∂T.cylinder.volume = ∫ t, ⟪hu.path t, hw.path t⟫ := by
  have := secondCountableTopology_quotient I N
  have h1 : Integrable (fun p => ⟪u p, w p⟫) T.cylinder.volume :=
    (hu.contMDiff_inner hw).continuous.integrable_of_hasCompactSupport
      (hs.mono' fun p hp => subset_tsupport u fun h0 => hp (by simp [h0]))
  rw [T.volume_cylinder] at h1 ⊢
  exact (integral_prod _ h1).trans (integral_congr_ae (ae_of_all _ fun t =>
    (SmoothSection.inner_def (hu.path t) (hw.path t)).symm))

end MetricBundle.IsSmooth

/-- The operators `D` and `D'` on the sections over a closed manifold are formally adjoint,
`d/dt + D` and its formal adjoint are bounded below by `c`, and both operators take smooth paths to
smooth paths. -/
structure IsSliceOperator (D D' : End ℝ (SmoothSection F)) (c : ℝ) : Prop
    extends IsPathBounded D D' c where
  isSmooth {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) :
    F.cylinder.IsSmooth fun p => D (hu.path p.1) p.2
  isSmooth_adjoint {u : ℝ × N → V} (hu : F.cylinder.IsSmooth u) :
    F.cylinder.IsSmooth fun p => D' (hu.path p.1) p.2

namespace IsSliceOperator

open FurtherProofs.InstantonKnot (IsPathBounded)

variable (h : IsSliceOperator D D' c)
include h

omit [T2Space N] in
/-- The operators may be exchanged, up to the sign. -/
theorem neg_symm : IsSliceOperator (-D') (-D) c :=
  ⟨h.toIsPathBounded.neg_symm, fun hu => (h.isSmooth_adjoint hu).neg,
    fun hu => (h.isSmooth hu).neg⟩

omit [T2Space N] in
/-- The lower bound may be made smaller. -/
theorem mono {b : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) : IsSliceOperator D D' b :=
  ⟨h.toIsPathBounded.mono hb hbc, h.isSmooth, h.isSmooth_adjoint⟩

variable [MeasurableSpace N] [BorelSpace N]

/-- **The lower bound on a cylinder.** -/
theorem mul_integral_le (hu : F.cylinder.IsSmooth u) (hs : HasCompactSupport u) :
    c ^ 2 * ∫ p, ‖u p‖ ^ 2 ∂T.cylinder.volume ≤
      ∫ p, ‖F.cylinder.deriv 0 u p + D (hu.path p.1) p.2‖ ^ 2 ∂T.cylinder.volume := by
  have hw := hu.cylinder_deriv_zero.add (h.isSmooth hu)
  have hp (t : ℝ) : hw.path t = hu.cylinder_deriv_zero.path t + D (hu.path t) := rfl
  have h1 := hu.integral_inner hu hs
  have h2 := hw.integral_inner hw (hu.hasCompactSupport_deriv_add hs D)
  simp only [real_inner_self_eq_norm_sq, hp] at h1 h2
  rw [h1, h2]
  exact h.mul_integral_norm_sq_le hu.hasDerivAt_path
    hu.cylinder_deriv_zero.continuous_path (h.isSmooth hu).continuous_path
    (h.isSmooth_adjoint hu).continuous_path (hu.hasCompactSupport_path hs)

/-- **The formal adjoint** of `d/dt + D` is `-d/dt + D'`. -/
theorem integral_inner (hu : F.cylinder.IsSmooth u) (hw : F.cylinder.IsSmooth w)
    (hs : HasCompactSupport u) :
    ∫ p, ⟪F.cylinder.deriv 0 u p + D (hu.path p.1) p.2, w p⟫ ∂T.cylinder.volume =
      -∫ p, ⟪u p, F.cylinder.deriv 0 w p - D' (hw.path p.1) p.2⟫ ∂T.cylinder.volume := by
  have hDu := hu.cylinder_deriv_zero.add (h.isSmooth hu)
  have hDw := hw.cylinder_deriv_zero.sub (h.isSmooth_adjoint hw)
  have hi {v z : ℝ × N → V} (hv : F.cylinder.IsSmooth v) (hz : F.cylinder.IsSmooth z)
      (hs : HasCompactSupport v) : Integrable fun t => ⟪hv.path t, hz.path t⟫ :=
    (hv.continuous_path.inner hz.continuous_path).integrable_of_hasCompactSupport
      ((hv.hasCompactSupport_path hs).mono <| Function.support_subset_iff'.2 fun t ht => by
        rw [Function.notMem_support.1 ht, inner_zero_left])
  have h1 := hi hDu hw (hu.hasCompactSupport_deriv_add hs D)
  have h2 := hi hu hDw hs
  have h3 (t : ℝ) : ⟪hDu.path t, hw.path t⟫ + ⟪hu.path t, hDw.path t⟫ =
      ⟪hu.path t, hw.cylinder_deriv_zero.path t⟫ + ⟪hu.cylinder_deriv_zero.path t, hw.path t⟫ := by
    have h4 : hDu.path t = hu.cylinder_deriv_zero.path t + D (hu.path t) := rfl
    have h5 : hDw.path t = hw.cylinder_deriv_zero.path t - D' (hw.path t) := rfl
    rw [h4, h5, inner_add_left, inner_sub_right, h.inner_eq]
    ring
  rw [hDu.integral_inner hw (hu.hasCompactSupport_deriv_add hs D), hu.integral_inner hDw hs,
    eq_neg_iff_add_eq_zero, ← integral_add h1 h2]
  refine integral_eq_zero_of_hasDerivAt_of_integrable (fun t => ?_) (h1.add h2) (hi hu hw hs)
  exact ((hu.hasDerivAt_path t).inner ℝ (hw.hasDerivAt_path t)).congr_deriv (h3 t).symm

end IsSliceOperator

end Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M (n + 1)} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {S : Type*}
  [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]

/-- On the ends the operator `L` is `d/dt + D k` on the sections with support in the times after
`R`, where `ρ` and `σ` identify the fibres with those over the slices. -/
def IsEndOperator (τ : M → ℝ) (Φ : κ → T.End J) {F : MetricBundle T V}
    {F₁ : ∀ k, MetricBundle (Φ k).frame S} (D : ∀ k, End ℝ (SmoothSection (F₁ k))) (R : ℝ)
    (ρ : V ≃ₗᵢ[ℝ] S) (σ : W ≃ₗᵢ[ℝ] S) (L : F.jets →L[ℝ] Lp W 2 T.volume) : Prop :=
  ∀ (K : F.jets) (u : M → V), F.IsJet K.1 u → HasCompactSupport u → tsupport u ⊆ {x | R < τ x} →
    ∀ k (hv : (F₁ k).cylinder.IsSmooth fun p => ρ ((Φ k).pull u p)),
      ∀ᵐ p ∂(Φ k).frame.cylinder.volume, R < (Φ k).sign * p.1 → σ ((Φ k).pull (L K) p) =
        (F₁ k).cylinder.deriv 0 (fun p => ρ ((Φ k).pull u p)) p + D k (hv.path p.1) p.2

/-- **Integrals of functions which vanish outside the ends.** -/
theorem IsEndSystem.integral_eq_sum_pull [Fintype κ] (h : IsEndSystem τ Φ) {f : M → ℝ}
    (hf : Integrable f T.volume) (h0 : ∀ x, τ x ≤ 0 → f x = 0) :
    ∫ x, f x ∂T.volume = ∑ k, ∫ p, (Φ k).pull f p ∂(Φ k).frame.cylinder.volume := by
  rw [← h.setIntegral_eq_sum hf]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => h0 x (not_lt.1 hx)).symm

/-- **The norms of sections which vanish outside the ends.** -/
theorem IsEndSystem.norm_sq_jetValue [Fintype κ] (h : IsEndSystem τ Φ) {F : MetricBundle T V}
    {K : F.jets} {u : M → V} (hK : F.IsJet K.1 u) (h0 : ∀ x, τ x ≤ 0 → u x = 0) :
    ‖F.jetValue K‖ ^ 2 = ∑ k, ∫ p, ‖(Φ k).pull u p‖ ^ 2 ∂(Φ k).frame.cylinder.volume := by
  have h1 : ‖F.jetValue K‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂T.volume :=
    PropertyP.norm_sq_eq_integral hK.fst_ae_eq
  rw [h1, h.integral_eq_sum_pull (((Lp.memLp (F.jetValue K)).ae_eq hK.fst_ae_eq).integrable_norm_pow
    two_ne_zero) fun x hx => by rw [h0 x hx, norm_zero, zero_pow two_ne_zero]]
  simp only [MetricFrame.End.pull_norm_sq]

namespace IsEndOperator

open FurtherProofs.InstantonKnot (IsPathBounded)

variable {F : MetricBundle T V} {F₁ : ∀ k, MetricBundle (Φ k).frame S}
  {D D' : ∀ k, End ℝ (SmoothSection (F₁ k))} {R c : ℝ} {ρ : V ≃ₗᵢ[ℝ] S} {σ : W ≃ₗᵢ[ℝ] S}
  {L : F.jets →L[ℝ] Lp W 2 T.volume} (hL : IsEndOperator τ Φ D R ρ σ L) (h : IsEndSystem τ Φ)
  (hF : ∀ k, (Φ k).IsSliceBundle F (F₁ k) ρ) (hR : 0 < R) (hD : ∀ k, IsSliceOperator (D k) (D' k) c)
  (hc : 0 ≤ c)
include hL h hF hR hD hc

/-- **The lower bound** for smooth sections with compact support far out. -/
theorem mul_norm_jetValue_le [Finite κ] {K : F.jets} {u : M → V} (hK : F.IsJet K.1 u)
    (hu : HasCompactSupport u) (hs : tsupport u ⊆ {x | R < τ x}) :
    c * ‖F.jetValue K‖ ≤ ‖L K‖ := by
  cases nonempty_fintype κ
  have h0 (x : M) (hx : τ x ≤ R) : u x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => (hs hx').not_ge hx
  have h0' (k : κ) (p : ℝ × (Φ k).Slice) (hp : p ∈ (Φ k).map.source)
      (hpR : (Φ k).sign * p.1 ≤ R) : u ((Φ k).map p) = 0 := h0 _ (h.apply_map k p hp ▸ hpR)
  have hv (k : κ) := (hF k).isSmooth_pull hK.isSmooth hR (h0' k)
  have h1 (k : κ) := (hD k).mul_integral_le (hv k)
    ((h.hasCompactSupport_pull hu hR h0 k).comp_left (map_zero ρ))
  have h5 := (Lp.memLp (L K)).integrable_norm_pow two_ne_zero
  have h2 (k : κ) : ∫ p, ‖(F₁ k).cylinder.deriv 0 (fun p => ρ ((Φ k).pull u p)) p +
      D k ((hv k).path p.1) p.2‖ ^ 2 ∂(Φ k).frame.cylinder.volume ≤
        ∫ p, ‖(Φ k).pull (L K) p‖ ^ 2 ∂(Φ k).frame.cylinder.volume := by
    refine integral_mono_of_nonneg (ae_of_all _ fun p => by positivity)
      (((Φ k).isIdentification.memLp_indicator_comp (Lp.memLp (L K))).integrable_norm_pow
        two_ne_zero) ?_
    filter_upwards [hL K u hK hu hs k (hv k)] with p hp
    obtain hpR | hpR := lt_or_ge R ((Φ k).sign * p.1)
    · rw [← hp hpR, LinearIsometryEquiv.norm_map]
    · have h3 {w : M → V} (hw : ∀ x ∉ tsupport u, w x = 0) (y : (Φ k).Slice) :
          (Φ k).pull w (p.1, y) = 0 := by
        by_cases hy : (p.1, y) ∈ (Φ k).map.source
        · exact (MetricFrame.End.pull_apply w hy).trans
            (hw _ fun hx => (hs hx).not_ge ((h.apply_map k _ hy).trans_le hpR))
        · exact indicator_of_notMem hy _
      have h4 : (hv k).path p.1 = 0 := DFunLike.ext _ _ fun y =>
        (congrArg ρ (h3 (fun _ => image_eq_zero_of_notMem_tsupport) y)).trans (map_zero ρ)
      rw [h4, map_zero, (hF k).deriv_pull hK.isSmooth hR (h0' k),
        h3 (fun _ => MetricBundle.deriv_eq_zero_of_notMem_tsupport 0) p.2, map_zero]
      simp
  have h6 := h.setIntegral_eq_sum h5
  simp only [LinearIsometryEquiv.norm_map, MetricFrame.End.pull_norm_sq] at h1 h6
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [mul_pow, h.norm_sq_jetValue hK fun x hx => h0 x (hx.trans hR.le), Finset.mul_sum,
    PropertyP.norm_sq_eq_integral (ae_eq_refl (L K))]
  exact (Finset.sum_le_sum fun k _ => (h1 k).trans (h2 k)).trans (h6.symm.trans_le
    (setIntegral_le_integral h5 (ae_of_all _ fun x => by positivity)))

end IsEndOperator

end FurtherProofs.Orbifold
