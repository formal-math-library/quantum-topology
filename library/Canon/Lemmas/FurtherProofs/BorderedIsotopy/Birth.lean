/-
Twisted diagrams from isotopies in a disc.
-/
import Canon.Lemmas.Manifold.SupportedExtension
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.GraphPush
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.OfIsotopy
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# Births

In a chart onto the plane the α-curves are the line of height one and the β-circles a graph, and a
vertical isotopy with compact support carries the real line to this graph.  Its twist undoes the
isotopy far down, where no crossing is left in the disc.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc`: such a chart with its isotopy.
* `BorderedFloer.Isotopy.BirthDisc.ofGraph`: the isotopy of a graph with compact support.
* `BorderedFloer.Isotopy.BirthDisc.twisted`: the twisted diagram.
* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth`: the twisted diagrams of this form.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- A disc of the surface in which the β-circles are pushed over the α-curves. -/
structure BirthDisc (H : AnalyticBorderedDiagram Z) where
  /-- The chart. -/
  chart : OpenPartialHomeomorph H.Surface ℂ
  /-- It is smooth. -/
  chart_mem : chart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface
  /-- It preserves the orientation. -/
  planeDet_pos : ∀ a ∈ chart.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) chart a)
  /-- It is onto the plane. -/
  target_eq : chart.target = univ
  /-- It is far from the puncture. -/
  disjoint_source : Disjoint chart.source H.endChart.source
  /-- The height of the β-circles. -/
  profile : ℝ → ℝ
  /-- It is smooth. -/
  contDiff_profile : ContDiff ℝ ∞ profile
  /-- The α-curves are a line. -/
  mem_alphaSet_iff : ∀ a ∈ chart.source, a ∈ H.alphaSet ↔ (chart a).im = 1
  /-- The β-circles are a graph. -/
  mem_betaSet_iff : ∀ a ∈ chart.source, a ∈ H.betaSet ↔ (chart a).im = profile (chart a).re
  /-- The isotopy. -/
  isotopy : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface
  /-- It is smooth. -/
  contMDiff_isotopy : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    fun p : ℝ × H.Surface => isotopy p.1 p.2
  /-- It is vertical. -/
  re_isotopy : ∀ t, ∀ a ∈ chart.source, (chart (isotopy t a)).re = (chart a).re
  /-- It starts at the identity. -/
  isotopy_zero : ∀ a, isotopy 0 a = a
  /-- The real line becomes the graph. -/
  isotopy_line : ∀ t (x : ℝ), chart (isotopy t (chart.symm x)) =
    x + (Real.smoothTransition t * profile x : ℝ) * Complex.I
  /-- It ends with circles that came from the real line. -/
  straight : ∀ a ∈ H.betaSet, (isotopy 1).symm a ∈ chart.source →
    (chart ((isotopy 1).symm a)).im = 0
  /-- The half width of a box. -/
  size : ℝ
  /-- The line of the α-curves crosses the box. -/
  one_lt_size : 1 < size
  /-- So do the β-circles, from the left to the right. -/
  abs_profile_lt : ∀ x, |x| ≤ size → |profile x| < size
  /-- Nothing moves off the box. -/
  isotopy_of_notMem : ∀ t, ∀ a ∉ chart.symm '' box size, isotopy t a = a

namespace BirthDisc

variable {H : AnalyticBorderedDiagram Z} (D : BirthDisc H)

/-- The box in the surface. -/
def disc : Set H.Surface := D.chart.symm '' box D.size

/-- It lies in the chart. -/
theorem disc_subset : D.disc ⊆ D.chart.source := by
  rintro _ ⟨z, -, rfl⟩
  exact D.chart.map_target (D.target_eq ▸ mem_univ z)

/-- It is closed. -/
theorem isClosed_disc : IsClosed D.disc :=
  ((isCompact_box D.size).image (continuousOn_univ.1
    (D.target_eq ▸ D.chart.continuousOn_symm))).isClosed

/-- The puncture is not in the chart. -/
theorem puncture_notMem : H.puncture ∉ D.chart.source := fun h =>
  disjoint_left.1 D.disjoint_source h H.endChart_spec.1

/-- The point above the box. -/
private theorem above (f : ℝ → ℝ) (hf : f 0 < D.size) {A : Set H.Surface}
    (hA : ∀ a ∈ D.chart.source, a ∈ A ↔ (D.chart a).im = f (D.chart a).re) :
    (A ∪ D.disc)ᶜ.Nonempty := by
  have ht : ∀ z, z ∈ D.chart.target := fun z => D.target_eq ▸ mem_univ z
  set z : ℂ := ((D.size + 1 : ℝ) : ℂ) * Complex.I
  have hz : z.re = 0 ∧ z.im = D.size + 1 := by simp [z]
  refine ⟨D.chart.symm z, ?_⟩
  rintro (h | ⟨w, hw, h⟩)
  · rw [hA _ (D.chart.map_target (ht z)), D.chart.right_inv (ht z), hz.1, hz.2] at h
    linarith
  · have h' : w = z := by rw [← D.chart.right_inv (ht w), h, D.chart.right_inv (ht z)]
    have h2 := (le_abs_self _).trans hw.2
    rw [h', hz.2] at h2
    linarith

/-- The twist of the isotopy. -/
def twist : Twist H :=
  Twist.ofIsotopy D.isotopy D.contMDiff_isotopy D.isClosed_disc
    (D.disjoint_source.mono_left D.disc_subset) D.isotopy_of_notMem

/-- Far up nothing moves. -/
theorem twist_top (z : ℂ) (a : H.Surface) : D.twist.top z a = a :=
  Twist.ofIsotopy_top (hΦ := D.contMDiff_isotopy) (hfix := D.isotopy_of_notMem) z a

/-- Far down on the left edge the isotopy is undone. -/
theorem twist_bot (t : ℝ) (a : H.Surface) :
    D.twist.bot (t * Complex.I) a = (D.isotopy 1).symm a := by
  have h := Twist.ofIsotopy_bot (hΦ := D.contMDiff_isotopy) (hK := D.isClosed_disc)
    (hdisj := D.disjoint_source.mono_left D.disc_subset) (hfix := D.isotopy_of_notMem)
    D.isotopy_zero t ((D.isotopy 1).symm a)
  rwa [Diffeomorph.apply_symm_apply] at h

/-- **The diagram with the twist of the isotopy.** -/
@[reducible] def twisted : TwistedDiagram Z where
  toAnalyticBorderedDiagram := H
  twist := D.twist
  connected_support := by
    have hm : 0 < D.size := one_pos.trans D.one_lt_size
    have hβ : ∀ a ∈ D.chart.source, a ∈ {H.puncture} ∪ H.betaSet ↔
        (D.chart a).im = D.profile (D.chart a).re := fun a ha => by
      rw [← D.mem_betaSet_iff a ha, mem_union, mem_singleton_iff]
      exact or_iff_right fun h => D.puncture_notMem (h ▸ ha)
    exact ⟨⟨D.above (fun _ => 1) D.one_lt_size D.mem_alphaSet_iff,
        isPreconnected_compl_union_box D.chart D.target_eq H.connected.1.isPreconnected
          continuous_const D.mem_alphaSet_iff hm fun _ _ => by simpa using D.one_lt_size⟩,
      ⟨D.above D.profile (abs_lt.1 (D.abs_profile_lt 0 (by simpa using hm.le))).2 hβ,
        isPreconnected_compl_union_box D.chart D.target_eq H.connected.2.isPreconnected
          D.contDiff_profile.continuous hβ hm D.abs_profile_lt⟩⟩
  free_below := by
    rintro _ ha ⟨b, hb, rfl⟩ hs
    have h0 : D.twist.bot 0 b = (D.isotopy 1).symm b := by simpa using D.twist_bot 0 b
    rw [h0] at ha hs
    have h1 := D.straight b hb (D.disc_subset hs)
    rw [(D.mem_alphaSet_iff _ (D.disc_subset hs)).1 ha] at h1
    exact one_ne_zero h1

end BirthDisc

/-- The twisted diagrams of births. -/
def TwistedDiagram.IsBirth (H : TwistedDiagram Z) : Prop :=
  ∃ (H₀ : AnalyticBorderedDiagram Z) (D : BirthDisc H₀), H = D.twisted

section Graph

variable {H : AnalyticBorderedDiagram Z} (c : OpenPartialHomeomorph H.Surface ℂ)
  (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (ht : c.target = univ) {f : ℝ → ℝ}
  (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
include hc ht hf hfc

/-- The vertical push of the real line onto a graph, in a chart. -/
private theorem exists_chartPush :
    ∃ (Φ : ℝ → H.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ H.Surface) (m : ℝ), 1 < m ∧ (∀ x, |f x| < m) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × H.Surface => Φ p.1 p.2) ∧
      (∀ t, ∀ a ∈ c.source, Φ t a ∈ c.source ∧ (c (Φ t a)).re = (c a).re) ∧ (∀ a, Φ 0 a = a) ∧
      (∀ t, ∀ a ∉ c.symm '' box m, Φ t a = a) ∧
      (∀ t (x : ℝ), c (Φ t (c.symm x)) = x + (Real.smoothTransition t * f x : ℝ) * Complex.I) ∧
      ∀ a ∈ c.source, (c (Φ 1 a)).im = f (c (Φ 1 a)).re ↔ (c a).im = 0 := by
  obtain ⟨g, m, hm, hfm, hg, hbij, hd, hout, h0, hre, h1⟩ := exists_graphPush hf hfc
  have ht' : ∀ z, z ∈ c.target := fun z => ht ▸ mem_univ z
  have hcs : Continuous c.symm := continuousOn_univ.1 (ht ▸ c.continuousOn_symm)
  have hψo : Topology.IsOpenEmbedding c.symm := .of_continuous_injective_isOpenMap hcs
    (fun v w h => by rw [← c.right_inv (ht' v), h, c.right_inv (ht' w)])
    fun _ hU => c.isOpen_image_symm_of_subset_target hU fun v _ => ht' v
  have hψs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm := by
    rw [← contMDiffOn_univ, ← ht]
    exact contMDiffOn_symm_of_mem_maximalAtlas hc
  obtain ⟨Φ, hΦ, hin, hid, hfix⟩ := Manifold.exists_diffeomorph_family_extend (P := ℝ)
    (I := 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ)) (M := ℂ) (N := H.Surface) hψo hψs
    (fun v => ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (show IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ c.symm v from
        ⟨{ c.symm.toPartialEquiv with
            open_source := c.open_target
            open_target := c.open_source
            contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas hc
            contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas hc },
          ht' v, fun _ _ => rfl⟩) (by simp))).bijective) (g := g)
    (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact hg.contMDiff)
    hbij (fun t v => by rw [mfderiv_eq_fderiv]; exact hd t v) (isCompact_box m) hout
  have e : ∀ t, ∀ a ∈ c.source, Φ t a = c.symm (g t (c a)) := fun t a ha => by
    rw [← hin, c.left_inv ha]
  have h1' : ∀ x : ℝ, g 1 x = x + f x * Complex.I := fun x => by
    rw [h1, Real.smoothTransition.one, one_mul]
  refine ⟨Φ, m, hm, hfm, hΦ, fun t a ha => ?_, hid 0 h0, hfix, fun t x => ?_, fun a ha => ?_⟩
  · rw [e t a ha, c.right_inv (ht' _), hre]
    exact ⟨c.map_target (ht' _), rfl⟩
  · rw [e t _ (c.map_target (ht' _)), c.right_inv (ht' _), c.right_inv (ht' _), h1]
  · rw [e 1 a ha, c.right_inv (ht' _), hre]
    constructor
    · intro h
      have h2 : g 1 (c a) = g 1 (c a).re :=
        Complex.ext (by rw [hre, hre, Complex.ofReal_re]) (by rw [h, h1']; simp)
      rw [(hbij 1).1 h2, Complex.ofReal_im]
    · intro h
      have h2 : c a = (c a).re := Complex.ext rfl (by simp [h])
      rw [h2, h1']
      simp

variable (hdet : ∀ a ∈ c.source, 0 < CPT.planeDet (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c a))
  (hd : Disjoint c.source H.endChart.source)
  (hα : ∀ a ∈ c.source, a ∈ H.alphaSet ↔ (c a).im = 1)
  (hβ : ∀ a ∈ c.source, a ∈ H.betaSet ↔ (c a).im = f (c a).re)

/-- **The disc of a chart in which the β-circles are the graph of a smooth function with compact
support.** -/
def BirthDisc.ofGraph : BirthDisc H :=
  let h := exists_chartPush c hc ht hf hfc
  let hs := h.choose_spec.choose_spec
  { chart := c
    chart_mem := hc
    planeDet_pos := hdet
    target_eq := ht
    disjoint_source := hd
    profile := f
    contDiff_profile := hf
    mem_alphaSet_iff := hα
    mem_betaSet_iff := hβ
    isotopy := h.choose
    contMDiff_isotopy := hs.2.2.1
    re_isotopy := fun t a ha => (hs.2.2.2.1 t a ha).2
    isotopy_zero := hs.2.2.2.2.1
    isotopy_line := hs.2.2.2.2.2.2.1
    straight := fun a ha hb => by
      obtain ⟨h1, -⟩ := hs.2.2.2.1 1 _ hb
      refine (hs.2.2.2.2.2.2.2 _ hb).1 ((hβ _ h1).1 ?_)
      rwa [Diffeomorph.apply_symm_apply]
    size := h.choose_spec.choose
    one_lt_size := hs.1
    abs_profile_lt := fun x _ => hs.2.1 x
    isotopy_of_notMem := hs.2.2.2.2.2.1 }

/-- The circles came from the real line. -/
theorem BirthDisc.ofGraph_isotopy_mem_betaSet_iff {a : H.Surface} (ha : a ∈ c.source) :
    (ofGraph c hc ht hf hfc hdet hd hα hβ).isotopy 1 a ∈ H.betaSet ↔ (c a).im = 0 :=
  let hs := (exists_chartPush c hc ht hf hfc).choose_spec.choose_spec
  (hβ _ (hs.2.2.2.1 1 a ha).1).trans (hs.2.2.2.2.2.2.2 a ha)

end Graph

end BorderedFloer.Isotopy
