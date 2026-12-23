/-
The change of coordinates between two embeddings of parts of space, and a half disc on one side.
-/
import Canon.Lemmas.Links2.Proofs.Meridian.Straighten
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Transition maps and sides

* `Published2.Links.Meridian.exists_transition`: two embeddings of open parts of space into a
  manifold that have a common value differ, near it, by a smooth map of space.
* `Published2.Links.Meridian.eventually_mem_of_isCompact`: near a point of a Hausdorff space only
  the parameters near those of the point matter.
* `Published2.Links.Meridian.eventually_nonpos`: a function on a square that vanishes at one inner
  point of a base and nowhere else near it has a constant sign there.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric RibbonGraphB

noncomputable section

namespace Published2.Links.Meridian

section Transition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- **Transition maps.**  Two embeddings of open parts of space into a manifold with a common value
differ near it by a smooth map `T` of space. -/
theorem exists_transition {o : Manifold.Orientation I F} {ψ β : ℝ × ℝ × ℝ → F}
    {U N : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ U)
    (hN : IsOpen N) (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β N)
    (hpos : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    {q₀ p₀ : ℝ × ℝ × ℝ} (hq : q₀ ∈ U) (hp : p₀ ∈ N) (h : ψ q₀ = β p₀) :
    ∃ T : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, T q₀ = p₀ ∧
      ∀ᶠ q in 𝓝 q₀, q ∈ U ∧ ContDiffAt ℝ ∞ T q ∧ T q ∈ N ∧ β (T q) = ψ q := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ β p₀ := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
      (Filter.Eventually.mono (hN.mem_nhds hp) fun y hy => hβ.contMDiffAt (hN.mem_nhds hy)) ?_
    obtain ⟨A, hA, -⟩ := hpos p₀ hp
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I β p₀) = ⇑A from funext fun w => (hA w).symm]
    exact A.bijective
  have hsrc : ψ q₀ ∈ hloc.localInverse.source := h ▸ hloc.localInverse_mem_source
  have h0 : hloc.localInverse (ψ q₀) = p₀ := by
    rw [h]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hsm : ∀ q ∈ U, ψ q ∈ hloc.localInverse.source →
      ContDiffAt ℝ ∞ (fun q => hloc.localInverse (ψ q)) q := fun q hq hq' => by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (hloc.localInverse_contMDiffOn.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hq')).comp q (hψ.contMDiffAt (hU.mem_nhds hq))
  refine ⟨fun q => hloc.localInverse (ψ q), h0, ?_⟩
  have h1 : ∀ᶠ q in 𝓝 q₀, ψ q ∈ hloc.localInverse.source :=
    (hψ.continuousOn.continuousAt (hU.mem_nhds hq)).eventually_mem
      (hloc.localInverse_open_source.mem_nhds hsrc)
  have h2 : ∀ᶠ q in 𝓝 q₀, hloc.localInverse (ψ q) ∈ N :=
    (hsm q₀ hq hsrc).continuousAt.eventually_mem (by rw [h0]; exact hN.mem_nhds hp)
  filter_upwards [hU.mem_nhds hq, h1, h2] with q hqU hqs hqN
  exact ⟨hqU, hsm q hqU hqs, hqN, hloc.localInverse_right_inv hqs⟩

end Transition

/-- If a continuous map of a compact set into a Hausdorff space takes the value `m` only in the open
set `U`, it takes all values near `m` only in `U`. -/
theorem eventually_mem_of_isCompact {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [T2Space M] {f : X → M} {S U : Set X} {m : M} (hS : IsCompact S) (hf : ContinuousOn f S)
    (hU : IsOpen U) (h : ∀ q ∈ S, f q = m → q ∈ U) : ∀ᶠ y in 𝓝 m, ∀ q ∈ S, f q = y → q ∈ U := by
  have hc : IsClosed (f '' (S \ U)) :=
    ((hS.diff hU).image_of_continuousOn (hf.mono sdiff_subset)).isClosed
  have hm : m ∉ f '' (S \ U) := by
    rintro ⟨q, ⟨hq, hqU⟩, hqm⟩
    exact hqU (h q hq hqm)
  filter_upwards [hc.isOpen_compl.mem_nhds hm] with y hy q hq hqy
  by_contra hqU
  exact hy ⟨q, ⟨hq, hqU⟩, hqy⟩

/-- **One side of a base.**  A real function on the unit square vanishes at an inner point `q₀` of a
base and at no other point of the square near `q₀`, and it grows in a direction that leaves the
square there.  Then it is not positive on the square near `q₀`. -/
theorem eventually_nonpos {z : ℝ × ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (top : Bool)
    (hz : ∀ᶠ q in 𝓝 (x, level top), ContinuousAt z q)
    (hd : DifferentiableAt ℝ z (x, level top)) (h0 : z (x, level top) = 0)
    (hne : ∀ᶠ q in 𝓝 (x, level top), q ∈ unitSquare → z q = 0 → q = (x, level top))
    {a b : ℝ} (hb : 0 < b) (hpos : 0 < fderiv ℝ z (x, level top) (a, b * outward top)) :
    ∀ᶠ q in 𝓝 (x, level top), q ∈ unitSquare → z q ≤ 0 := by
  set q₀ : ℝ × ℝ := (x, level top) with hq₀
  set v : ℝ × ℝ := (a, b * outward top) with hv
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hz.and hne)
  -- a point of the square just inside where the function is negative
  have hline : HasDerivAt (fun t : ℝ => z (q₀ + t • v)) (fderiv ℝ z q₀ v) 0 :=
    hd.hasFDerivAt.hasLineDerivAt v
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos
    (f := fun t : ℝ => z (q₀ + t • v)) (x₀ := 0) (by rw [hline.deriv]; exact hpos)
    (by simpa using h0)
  have hcont : Tendsto (fun t : ℝ => q₀ + t • v) (𝓝 0) (𝓝 q₀) := by
    have : Continuous fun t : ℝ => q₀ + t • v := by fun_prop
    simpa using this.tendsto 0
  have hfst : ∀ᶠ t : ℝ in 𝓝 0, (q₀ + t • v).1 ∈ Ioo (0 : ℝ) 1 :=
    ((continuous_fst.tendsto q₀).comp hcont).eventually_mem (isOpen_Ioo.mem_nhds hx)
  have hsnd : ∀ᶠ t : ℝ in 𝓝 0, |t * b| < 1 := by
    have : Tendsto (fun t : ℝ => |t * b|) (𝓝 0) (𝓝 |0 * b|) :=
      (continuous_abs.comp (continuous_id.mul continuous_const)).tendsto 0
    exact this.eventually_lt_const (by simp)
  obtain ⟨t, ⟨⟨⟨hts, htf⟩, htb⟩, htδ⟩, ht⟩ := (((((hsign.and hfst).and hsnd).and
    (hcont.eventually_mem (ball_mem_nhds q₀ hδ))).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[<] 0, t ∈ Iio 0)).exists
  set q₁ := q₀ + t • v with hq₁
  have ht' : t < 0 := ht
  have hz₁ : z q₁ < 0 := by
    rw [sub_zero, sign_neg ht', sign_eq_neg_one_iff] at hts
    exact hts
  rw [abs_lt] at htb
  have htb' : t * b < 0 := mul_neg_of_neg_of_pos ht' hb
  have hin : q₁.2 ∈ Ioo (0 : ℝ) 1 := by
    have : q₁.2 = level top + t * (b * outward top) := rfl
    rw [this]
    cases top <;> simp only [level, outward] <;> constructor <;> norm_num <;> linarith
  have hsq₁ : q₁ ∈ unitSquare := ⟨Ioo_subset_Icc_self htf, Ioo_subset_Icc_self hin⟩
  filter_upwards [ball_mem_nhds q₀ hδ] with q hq hqs
  by_contra hlt
  rw [not_le] at hlt
  have hseg : segment ℝ q₁ q ⊆ ball q₀ δ := (convex_ball q₀ δ).segment_subset htδ hq
  obtain ⟨q₂, hq₂, hz₂⟩ := (convex_segment q₁ q).isPreconnected.intermediate_value
    (left_mem_segment ℝ q₁ q) (right_mem_segment ℝ q₁ q)
    (fun p hp => (hball p (hseg hp)).1.continuousWithinAt) (⟨hz₁.le, hlt.le⟩ : (0 : ℝ) ∈ Icc _ _)
  have hconv : Convex ℝ unitSquare := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have he : q₂ = q₀ := (hball q₂ (hseg hq₂)).2 (hconv.segment_subset hsq₁ hqs hq₂) hz₂
  obtain ⟨s, s', hs, hs', hss, rfl⟩ := hq₂
  have h2 : s * q₁.2 + s' * q.2 = level top := congrArg Prod.snd he
  have hs0 : s = 0 := by
    by_contra hs0
    have hs1 : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hq2 := hqs.2
    cases top
    · simp only [level] at h2
      norm_num at h2
      nlinarith [mul_pos hs1 hin.1, mul_nonneg hs' hq2.1]
    · simp only [level] at h2
      norm_num at h2
      nlinarith [mul_pos hs1 (sub_pos.2 hin.2), mul_nonneg hs' (sub_nonneg.2 hq2.2)]
  rw [hs0, zero_add] at hss
  rw [hs0, hss, zero_smul, zero_add, one_smul] at he
  rw [he, h0] at hlt
  exact lt_irrefl _ hlt

end Published2.Links.Meridian

end
