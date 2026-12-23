/-
Families of curves on the surface of a bordered diagram, and the diagrams of crossing families.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Admissibility
import Canon.Lemmas.FloerTheory.BorderedMoves.Steps

/-!
# Curves on the surface of a bordered diagram

The moves are made on the surface of one diagram `H`.  A family of α-curves, or of β-circles, of
radius `r` on it has the properties of those of `H` with the chart at the puncture replaced by
the disc of radius `r` in it.  Two such families that cross transversely form a diagram, with the
chart shrunk to that disc, and the identity of the surface matches any two of these diagrams.

## Main definitions

* `FloerTheory.BorderedMoves.AlphaCurves`, `FloerTheory.BorderedMoves.BetaCurves`: the families.
* `FloerTheory.BorderedMoves.AlphaCurves.Crosses`: transversality.
* `FloerTheory.BorderedMoves.AlphaCurves.diagram`: the diagram of two crossing families.

## Main results

* `FloerTheory.BorderedMoves.surfaceMatchOfChart`: the identity matches the diagrams.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Metric HeegaardFloer BorderedFloer

noncomputable section

namespace FloerTheory.BorderedMoves

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- The open disc of radius `r` of the chart at the puncture. -/
def endDisc (r : ℝ) : Set H.Surface :=
  H.endChart.symm '' ball 0 r

/-- α-curves on the surface of `H` with its rays in the disc of radius `r` at the puncture. -/
structure AlphaCurves (r : ℝ) where
  /-- The circles. -/
  alpha : Fin H.alphaCount → Circle → H.Surface
  /-- The arcs, closed up at the parameter one by the puncture. -/
  arc : Fin (2 * k) → Circle → H.Surface
  /-- The circles are smooth, miss the disc and are disjoint. -/
  circle_spec : (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (alpha i) ∧
      Disjoint (range (alpha i)) (endDisc H r)) ∧
    Pairwise fun i i' => Disjoint (range (alpha i)) (range (alpha i'))
  /-- The arcs are simple, smooth away from the puncture, meet only there and miss the
  circles. -/
  arc_spec : (∀ i, Topology.IsEmbedding (arc i) ∧ arc i 1 = H.puncture ∧
      (∀ s, s ≠ 1 → ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (arc i) s ∧ velocity (arc i) s ≠ 0) ∧
      ∀ i', Disjoint (range (arc i)) (range (alpha i'))) ∧
    ∀ i i', i ≠ i' → range (arc i) ∩ range (arc i') = {H.puncture}
  /-- In the disc each arc is its two rays. -/
  arc_rays : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, H.endChart.symm ((r : ℂ) * z) ∈ range (arc i) ↔
    z = 0 ∨ ∃ q, Z.matching q = i ∧ z = (‖z‖ : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I)
  /-- The curves do not cut the surface. -/
  connected : IsConnected ({H.puncture} ∪ (⋃ i, range (alpha i)) ∪ ⋃ i, range (arc i))ᶜ

/-- β-circles on the surface of `H` off the disc of radius `r` at the puncture. -/
structure BetaCurves (r : ℝ) where
  /-- The circles. -/
  beta : Fin H.genus → Circle → H.Surface
  /-- The circles are smooth, miss the disc and are disjoint. -/
  circle_spec : (∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (beta j) ∧
      Disjoint (range (beta j)) (endDisc H r)) ∧
    Pairwise fun j j' => Disjoint (range (beta j)) (range (beta j'))
  /-- The circles do not cut the punctured surface. -/
  connected : IsConnected ({H.puncture} ∪ ⋃ j, range (beta j))ᶜ

variable {H} {r s : ℝ}

/-- A smaller disc lies in the larger one. -/
theorem endDisc_mono (h : s ≤ r) : endDisc H s ⊆ endDisc H r :=
  image_mono (ball_subset_ball h)

/-- The discs lie in the chart. -/
theorem endDisc_subset_source (hr : r ≤ 1) : endDisc H r ⊆ H.endChart.source := by
  rintro _ ⟨z, hz, rfl⟩
  exact H.endChart.map_target (H.endChart_spec.2.2.1 ▸ ball_subset_ball hr hz)

/-- The puncture is in every disc. -/
theorem puncture_mem_endDisc (hr : 0 < r) : H.puncture ∈ endDisc H r :=
  ⟨0, mem_ball_self hr, by
    conv_lhs => rw [← H.endChart_spec.2.1]
    exact H.endChart.left_inv H.endChart_spec.1⟩

/-- The discs are neighbourhoods of the puncture. -/
theorem endDisc_mem_nhds (hr : r ∈ Ioc (0 : ℝ) 1) : endDisc H r ∈ 𝓝 H.puncture :=
  (H.endChart.isOpen_image_symm_of_subset_target isOpen_ball
    (H.endChart_spec.2.2.1 ▸ ball_subset_ball hr.2)).mem_nhds (puncture_mem_endDisc hr.1)

/-- Scaled rays are rays. -/
theorem ray_iff_scaled {t : ℝ} (ht : 0 < t) (z : ℂ) (θ : ℝ) :
    z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ↔
      (t : ℂ) * z = (‖(t : ℂ) * z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.ofReal_mul,
    mul_assoc, mul_right_inj' ht']

/-- The α-curves of the diagram itself. -/
def AlphaCurves.self (H : AnalyticBorderedDiagram Z) : AlphaCurves H 1 where
  alpha := H.alpha
  arc := H.arc
  circle_spec := ⟨fun i => ⟨(H.circle_spec.2.1 i).1,
    (H.circle_spec.2.1 i).2.mono_right (endDisc_subset_source le_rfl)⟩, H.circle_spec.2.2.2⟩
  arc_spec := H.arc_spec
  arc_rays i z hz := by rw [Complex.ofReal_one, one_mul]; exact H.arc_rays i z hz
  connected := H.connected.1

/-- The β-circles of the diagram itself. -/
def BetaCurves.self (H : AnalyticBorderedDiagram Z) : BetaCurves H 1 where
  beta := H.beta
  circle_spec := ⟨fun j => ⟨(H.circle_spec.1 j).1,
    (H.circle_spec.1 j).2.mono_right (endDisc_subset_source le_rfl)⟩, H.circle_spec.2.2.1⟩
  connected := H.connected.2

/-- The same curves with a smaller disc. -/
def AlphaCurves.shrink (A : AlphaCurves H r) (hs : 0 < s) (h : s ≤ r) : AlphaCurves H s where
  alpha := A.alpha
  arc := A.arc
  circle_spec := ⟨fun i => ⟨(A.circle_spec.1 i).1,
    (A.circle_spec.1 i).2.mono_right (endDisc_mono h)⟩, A.circle_spec.2⟩
  arc_spec := A.arc_spec
  arc_rays i z hz := by
    have hr : 0 < r := hs.trans_le h
    have ht : 0 < s / r := div_pos hs hr
    have hmem : ((s / r : ℝ) : ℂ) * z ∈ ball (0 : ℂ) 1 :=
      AnalyticBorderedDiagram.mul_mem_ball ⟨ht, (div_le_one hr).2 h⟩ hz
    have hsz : (s : ℂ) * z = (r : ℂ) * (((s / r : ℝ) : ℂ) * z) := by
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_div_cancel₀ s hr.ne']
    rw [hsz, A.arc_rays i _ hmem, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.2 ht.ne')]
    exact or_congr Iff.rfl (exists_congr fun q => and_congr_right fun _ =>
      (ray_iff_scaled ht z _).symm)
  connected := A.connected

/-- The same circles with a smaller disc. -/
def BetaCurves.shrink (B : BetaCurves H r) (h : s ≤ r) : BetaCurves H s where
  beta := B.beta
  circle_spec := ⟨fun j => ⟨(B.circle_spec.1 j).1,
    (B.circle_spec.1 j).2.mono_right (endDisc_mono h)⟩, B.circle_spec.2⟩
  connected := B.connected

namespace AlphaCurves

/-- The points of the curves, with the puncture. -/
def points (A : AlphaCurves H r) : Set H.Surface :=
  {H.puncture} ∪ (⋃ i, range (A.alpha i)) ∪ ⋃ i, range (A.arc i)

/-- The curves cross the β-circles transversely. -/
def Crosses (A : AlphaCurves H r) (B : BetaCurves H s) : Prop :=
  (∀ i j u t, A.alpha i u = B.beta j t →
      (conj (velocity (A.alpha i) u) * velocity (B.beta j) t).im ≠ 0) ∧
    ∀ i j u t, A.arc i u = B.beta j t →
      (conj (velocity (A.arc i) u) * velocity (B.beta j) t).im ≠ 0

variable (A : AlphaCurves H r) (B : BetaCurves H r)

/-- The positive real axis of the chart misses the curves in the disc. -/
theorem symm_ofReal_notMem_points (hr : r ≤ 1) {u : ℝ} (hu : u ∈ Ioo 0 r) :
    H.endChart.symm (u : ℂ) ∉ A.points := by
  obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
  have hu' : (u : ℂ) ∈ ball (0 : ℂ) r := by simpa [abs_of_pos hu.1] using hu.2
  have hmem : H.endChart.symm (u : ℂ) ∈ endDisc H r := mem_image_of_mem _ hu'
  have hut : (u : ℂ) ∈ H.endChart.target := htgt ▸ ball_subset_ball hr hu'
  rintro ((h | h) | h)
  · have h' := congrArg H.endChart (mem_singleton_iff.1 h)
    rw [H.endChart.right_inv hut, hp0] at h'
    exact hu.1.ne' (by exact_mod_cast h')
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (A.circle_spec.1 i).2 hi hmem
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have hr0 : 0 < r := hu.1.trans hu.2
    have hz : ((u / r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (div_pos hu.1 hr0).le]
      exact (div_lt_one hr0).2 hu.2
    rw [← mul_div_cancel₀ u hr0.ne', Complex.ofReal_mul, A.arc_rays i _ hz] at hi
    obtain ⟨q, -, hq⟩ := hi.resolve_left (Complex.ofReal_ne_zero.2 (div_pos hu.1 hr0).ne')
    rw [Complex.norm_real, Real.norm_of_nonneg (div_pos hu.1 hr0).le] at hq
    have h1 : Complex.exp ((H.angle q : ℂ) * Complex.I) = 1 :=
      mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_pos hu.1 hr0).ne')
        (by rw [mul_one]; exact hq.symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
    have hm' : H.angle q = m * (2 * π) := by
      have := congrArg Complex.im hm
      simpa using this
    obtain ⟨ha, hb⟩ := H.angle_spec.2 q
    rw [hm'] at ha hb
    have hπ := Real.two_pi_pos
    have h0 : m < 0 := by
      by_contra hn
      exact hb.not_ge (mul_nonneg (by exact_mod_cast not_lt.1 hn) hπ.le)
    have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith

/-- **The diagram of crossing curves**, with the chart shrunk to the disc. -/
def diagram (hr : r ∈ Ioc (0 : ℝ) 1) (h : A.Crosses B) : AnalyticBorderedDiagram Z where
  Surface := H.Surface
  alphaCount := H.alphaCount
  genus_spec := H.genus_spec
  puncture := H.puncture
  endChart := H.shrunkChart hr.1.ne'
  endChart_spec := by
    obtain ⟨hp, hp0, htgt, hd, hd'⟩ := H.endChart_spec
    have hsrc := H.shrunkChart_source hr
    refine ⟨hsrc ▸ puncture_mem_endDisc hr.1,
      by simp [AnalyticBorderedDiagram.shrunkChart_apply, hp0], H.shrunkChart_target hr, ?_, ?_⟩
    · have hm : Differentiable ℂ fun z : ℂ => (r : ℂ)⁻¹ * z := differentiable_id.const_mul _
      rw [hsrc]
      exact hm.mdifferentiable.comp_mdifferentiableOn (hd.mono (endDisc_subset_source hr.2))
    · rw [AnalyticBorderedDiagram.shrunkChart_target H hr]
      have hm : Differentiable ℂ fun z : ℂ => (r : ℂ) * z := differentiable_id.const_mul _
      refine (hd'.comp (hm.mdifferentiable.mdifferentiableOn (s := ball (0 : ℂ) 1))
        fun z hz => ?_).congr fun z _ => H.shrunkChart_symm_apply hr.1.ne' z
      rw [htgt]
      exact AnalyticBorderedDiagram.mul_mem_ball hr hz
  angle := H.angle
  angle_spec := H.angle_spec
  beta := B.beta
  alpha := A.alpha
  arc := A.arc
  circle_spec := by
    rw [H.shrunkChart_source hr]
    exact ⟨B.circle_spec.1, A.circle_spec.1, B.circle_spec.2, A.circle_spec.2⟩
  arc_spec := A.arc_spec
  arc_rays i z hz := by
    rw [H.shrunkChart_symm_apply]
    exact A.arc_rays i z hz
  transverse := h
  connected := ⟨A.connected, B.connected⟩

end AlphaCurves

/-- The identity matches two diagrams on one surface whose charts at the puncture differ by a
positive factor. -/
def surfaceMatchOfChart {ρ ρ' : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) (hρ' : ρ' ∈ Ioc (0 : ℝ) 1)
    {A : AlphaCurves H ρ} {B : BetaCurves H ρ} {A' : AlphaCurves H ρ'} {B' : BetaCurves H ρ'}
    (h : A.Crosses B) (h' : A'.Crosses B') :
    SurfaceMatch (A.diagram B hρ h) (A'.diagram B' hρ' h') where
  map := Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞
  positive := (SurfaceMatch.refl H).positive
  map_puncture := rfl
  map_end q := eventually_of_mem (Ioo_mem_nhdsGT (div_pos hρ'.1 hρ.1)) fun u hu =>
    ⟨ρ / ρ' * u, ⟨mul_pos (div_pos hρ.1 hρ'.1) hu.1, by
      rw [div_mul_eq_mul_div, div_lt_one hρ'.1, mul_comm]
      exact (lt_div_iff₀ hρ.1).1 hu.2⟩, by
      show (H.shrunkChart hρ.1.ne').symm _ = (H.shrunkChart hρ'.1.ne').symm _
      simp only [AnalyticBorderedDiagram.shrunkChart_symm_apply]
      congr 1
      rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        ← mul_assoc ρ' (ρ / ρ') u, mul_div_cancel₀ ρ hρ'.1.ne']
      rfl⟩

/-- The identity matches a diagram with the diagrams of curves on its surface. -/
def surfaceMatchOfSelf {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) {A : AlphaCurves H ρ}
    {B : BetaCurves H ρ} (h : A.Crosses B) : SurfaceMatch H (A.diagram B hρ h) where
  map := Diffeomorph.refl 𝓘(ℝ, ℂ) H.Surface ∞
  positive := (SurfaceMatch.refl H).positive
  map_puncture := rfl
  map_end q := eventually_of_mem (Ioo_mem_nhdsGT hρ.1) fun u hu =>
    ⟨u / ρ, ⟨div_pos hu.1 hρ.1, (div_lt_one hρ.1).2 hu.2⟩, by
      show H.endChart.symm _ = (H.shrunkChart hρ.1.ne').symm _
      rw [AnalyticBorderedDiagram.shrunkChart_symm_apply, ← mul_assoc, ← Complex.ofReal_mul,
        mul_div_cancel₀ u hρ.1.ne']
      rfl⟩

end FloerTheory.BorderedMoves

end
