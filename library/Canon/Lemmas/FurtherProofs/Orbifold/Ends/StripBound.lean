/-
Bounds for one-forms on strips of a cylinder over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.StripBound
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Local

/-!
# Bounds on strips over orbifolds

Let `a` be a one-form on a cylinder over a closed three-orbifold, with values in a bundle with
curvature at most `K`.  If `a` and `(d*, d⁺) a` are bounded by `m` on a strip of width `r ≤ 1`, then
on its central slice `a` is at most a constant times `(r + r² K) m` plus `r⁻²` times its norm in
`L²` over the strip.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_norm_le_strip`
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set MeasureTheory Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

open InstantonKnot (valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- The part of a uniformised set in a strip of the cylinder. -/
theorem OrbifoldSpace.IsUniformized.prod {W : Set (Cover I X)} {s : Finset (Move I X)}
    (h : IsUniformized W s) {O : Set ℝ} (hO : IsOpen O) :
    IsUniformized (I := 𝓘(ℝ, ℝ).prod I) (X := ℝ × X) (O ×ˢ W) s where
  isOpen := hO.prod h.isOpen
  subset_source hm _ hp := ⟨mem_univ _, h.subset_source hm hp.2⟩
  mapsTo hm _ hp := ⟨hp.1, h.mapsTo hm hp.2⟩
  surjOn {u} hu := by
    rintro p ⟨hp, hpu⟩
    obtain ⟨m, hm, hmp⟩ := h.surjOn hu.2 ⟨hp.2, congrArg Prod.snd hpu⟩
    exact ⟨m, hm, Prod.ext (congrArg Prod.fst hpu).symm hmp⟩
  injOn hu hu' m hm m' hm' h' := h.injOn hu.2 hu'.2 hm hm' (congrArg Prod.snd h')

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X]

/-- **Bounds on strips.**  A form on a cylinder at a time is bounded by its values on a strip of
width `r` about this time, where the equation `(d*, d⁺) a = 0` holds up to an error. -/
theorem MetricBundle.exists_norm_le_strip (T : MetricFrame I X 3) (V : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : MetricBundle T.cylinder V) (a : ℝ × X → PiLp 2 fun _ : Fin 4 => V)
      (t r K m : ℝ), F.forms.IsSmooth a → 0 < r → r ≤ 1 → (∀ p : ℝ × X, |p.1 - t| < r →
        (∀ i j, ‖F.curvatureMap i j p‖ ≤ K) ∧ ‖a p‖ ≤ m ∧
          ‖∑ i, valueSymbol V i (F.forms.deriv i a p)‖ ≤ m) →
      ∀ x, ‖a (t, x)‖ ≤ C * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ *
        √(∫ p in Ioo (t - r) (t + r) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume)) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := Cover I X) I
  choose O hO hOc hO' using fun x : X => exists_isOpen_mem_isCompact_closure (lift x : Cover I X)
  choose W s hxW hWO hW using fun x => exists_isUniformized_subset ((hO x).mem_nhds (hOc x))
  choose U hU C hC h using fun x => InstantonKnot.MetricBundle.exists_norm_le_strip_near T.cover V
    (hW x).isOpen (hxW x) ((hO' x).of_isClosed_subset isClosed_closure (closure_mono (hWO x)))
  obtain ⟨e, -, he⟩ := isCompact_univ.elim_nhds_subcover (fun x => proj '' U x) fun x _ => by
    have h1 := isOpenMap_proj.image_mem_nhds (hU x)
    rwa [proj_lift] at h1
  have hs (x : X) : 0 < C x * (1 + √(s x).card) := mul_pos (hC x) (by positivity)
  refine ⟨1 + ∑ x ∈ e, C x * (1 + √(s x).card), ?_, fun F a t r K m ha hr hr1 hm x => ?_⟩
  · have := Finset.sum_nonneg fun x (_ : x ∈ e) => (hs x).le
    positivity
  obtain ⟨z, hz, u, hu, rfl⟩ : ∃ z ∈ e, x ∈ proj '' U z := by simpa using he (mem_univ x)
  have hm0 := hm (t, proj u) (by simpa using hr)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hm0.1 0 0)
  have hm0 : 0 ≤ m := (norm_nonneg _).trans hm0.2.1
  set J := ∫ p in Ioo (t - r) (t + r) ×ˢ univ, ‖a p‖ ^ 2 ∂T.cylinder.volume
  have h1 := h z F.cover (a ∘ Prod.map id proj) t r K m ha hr hr1 (fun p hp _ => ?_) u hu
  · have hc : Continuous fun p => ‖a p‖ ^ 2 := ha.continuous_norm.pow 2
    have h2 := T.cylinder.setIntegral_comp_proj
      ((hW z).prod (isOpen_Ioo (a := t - r) (b := t + r))) hc.aestronglyMeasurable
    have h3 : ∫ p in Prod.map id proj '' Ioo (t - r) (t + r) ×ˢ W z, ‖a p‖ ^ 2 ∂T.cylinder.volume ≤
        J := by
      refine setIntegral_mono_set ((hc.continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono_left Ioo_subset_Icc_self))
          (.of_forall fun _ => sq_nonneg _) (LE.le.eventuallyLE ?_)
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨hp.1, mem_univ _⟩
    have h4 : √(∫ p in Ioo (t - r) (t + r) ×ˢ W z, ‖(a ∘ Prod.map id proj) p‖ ^ 2
        ∂T.cover.cylinder.volume) ≤ √(s z).card * √J := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      exact Real.sqrt_le_sqrt (h2.trans_le (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
    have h5 := Finset.single_le_sum (f := fun x => C x * (1 + √(s x).card))
      (fun x _ => (hs x).le) hz
    calc ‖a (t, proj u)‖ ≤ C z * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ * (√(s z).card * √J)) :=
          h1.trans (mul_le_mul_of_nonneg_left (by gcongr) (hC z).le)
      _ ≤ C z * (1 + √(s z).card) * ((r + r ^ 2 * K) * m + (r ^ 2)⁻¹ * √J) := by
          have h6 : 0 ≤ C z * √(s z).card * ((r + r ^ 2 * K) * m) := by have := hC z; positivity
          have h7 : 0 ≤ C z * ((r ^ 2)⁻¹ * √J) := by have := hC z; positivity
          linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have h2 := hm (Prod.map id proj p) hp
    refine ⟨fun i j => (congrArg norm (F.curvatureMap_proj i j p)).ge.trans (h2.1 i j), h2.2.1,
      (congrArg norm (Finset.sum_congr rfl fun i _ => congrArg (valueSymbol V i)
        (congrFun (ha.deriv_comp_proj i) p))).ge.trans h2.2.2⟩

end FurtherProofs.Orbifold
