/-
Isomorphisms of G-graphs close to the strata.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FurtherTheory.GraphHQFT.ThickEnd

/-!
# Isomorphisms of `G`-graphs close to the strata

An isomorphism of `G`-graphs carries the framing of a stratum to that of its image, so what is
close above a stratum, in a thin wedge, goes to what is close above the image.  The image of a track
can be read off there.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.wedge`: thin wedges above strata.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.exists_wedge`: thin wedges go to thin wedges.
* `FurtherTheory.GraphHQFT.GGraph.Iso.place_mem_Ioo`: inner places go to inner places.
* `FurtherTheory.GraphHQFT.GGraph.Iso.mapsTrack_of_wedge`: images of tracks, read off in a wedge.
-/

open Set Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)

/-- The thin wedge of the width `η` above a stratum, close to the place `a` of the stratum. -/
def wedge (e : Γ.Stratum) (a : ℝ × ℝ) (η : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p ∈ box | 0 < p.2.2 ∧ dist p (a.1, a.2, 0) < η ∧
    ∃ b ∈ Γ.face e, dist (p.1, p.2.1) b ≤ η * p.2.2}

/-- Wedges are convex. -/
theorem convex_wedge (e : Γ.Stratum) (a : ℝ × ℝ) (η : ℝ) : Convex ℝ (Γ.wedge e a η) := by
  rintro p ⟨hp, hp0, hpa, b, hb, hpb⟩ q ⟨hq, hq0, hqa, c, hc, hqc⟩ s t hs ht hst
  refine ⟨convex_box hp hq hs ht hst, ?_, ?_, s • b + t • c, Γ.convex_face e hb hc hs ht hst, ?_⟩
  · exact (convex_Ioi (0 : ℝ)) hp0 hq0 hs ht hst
  · exact (convex_ball _ _) hpa hqa hs ht hst
  · have e : (s • p + t • q).2.2 = s * p.2.2 + t * q.2.2 := rfl
    have e' : (((s • p + t • q).1, (s • p + t • q).2.1) : ℝ × ℝ) =
        s • (p.1, p.2.1) + t • (q.1, q.2.1) := rfl
    rw [e, e']
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    have h₁ := mul_le_mul_of_nonneg_left hpb hs
    have h₂ := mul_le_mul_of_nonneg_left hqc ht
    linarith

/-- Wedges are above the stratum. -/
theorem wedge_subset_upper (e : Γ.Stratum) (a : ℝ × ℝ) (η : ℝ) : Γ.wedge e a η ⊆ upper :=
  fun _ hp => ⟨hp.1, hp.2.1⟩

/-- The lines along the framing through the places of a stratum start in its wedges. -/
theorem mk_mem_wedge (e : Γ.Stratum) {a b : ℝ × ℝ} (hb : b ∈ Γ.face e) {η z : ℝ}
    (hη : dist b a < η) (hz : 0 < z) (hz₁ : z < η) (hz₂ : z ≤ 1) :
    (b.1, b.2, z) ∈ Γ.wedge e a η := by
  refine ⟨Γ.face_subset e hb ⟨by linarith, hz₂⟩, hz, ?_, b, hb, ?_⟩
  · rw [Prod.dist_eq, max_lt_iff] at hη ⊢
    refine ⟨hη.1, ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hη.2, by simpa [Real.dist_eq, abs_of_pos hz] using hz₁⟩
  · have : 0 < η := dist_nonneg.trans_lt hη
    simp only [Prod.mk.eta, dist_self]
    positivity

/-- A place of a thickened stratum is close to another one if the points are. -/
theorem exists_nhds (e : Γ.Stratum) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝 (Γ.thick e q), ∀ p ∈ box, Γ.thick e p ∈ V → dist p q < ε := by
  have hK : IsClosed (Γ.thick e '' (box \ Metric.ball q ε)) :=
    ((isCompact_box.diff Metric.isOpen_ball).image_of_continuousOn
      ((Γ.continuousOn_thick e).mono sdiff_subset)).isClosed
  refine ⟨_, hK.isOpen_compl.mem_nhds ?_, fun p hp hpV => ?_⟩
  · rintro ⟨p, ⟨hp, hpq⟩, h⟩
    exact hpq (Γ.injOn_thick e hp hq h ▸ Metric.mem_ball_self hε)
  · by_contra h
    exact hpV ⟨p, ⟨hp, h⟩, rfl⟩

/-- A thickened stratum covers a neighbourhood of its inner points. -/
theorem image_box_mem_nhds (e : Γ.Stratum) {b : ℝ × ℝ} (hb : b ∈ Γ.face e)
    (hb₁ : b.1 ∈ Ioo (0 : ℝ) 1) (hb₂ : b.2 ∈ Ioo (0 : ℝ) 1) :
    Γ.thick e '' box ∈ 𝓝 (Γ.rise e b 0) := by
  obtain ⟨F, hF⟩ := Γ.exists_isThick e
  refine image_mem_nhds hF (Γ.face_subset e hb (by norm_num)) ?_ (prod_mem_nhds
    (Icc_mem_nhds hb₁.1 hb₁.2) (prod_mem_nhds (Icc_mem_nhds hb₂.1 hb₂.2)
      (Icc_mem_nhds (by norm_num) (by norm_num))))
  rintro (_ | _) - h
  exacts [hb₂.1.ne' h, hb₂.2.ne h]

/-- A thickened arc covers a neighbourhood of its ends on the boundary. -/
theorem image_box_mem_nhds_end {r : Fin Γ.arcs} {l : Bool} (h : ∀ c top, (r, l) ∉ Γ.legs c top) :
    Γ.thick (.inl r) '' box ∈ 𝓝 (Γ.rise (.inl r) (1 / 2, level l) 0) := by
  have hl := level_mem l
  have hc : Continuous fun p : ℝ × ℝ × ℝ => |p.2.1 - level l| := by fun_prop
  have hB : Icc 0 1 ×ˢ univ ×ˢ Icc (-1 : ℝ) 1 ∩ {p : ℝ × ℝ × ℝ | |p.2.1 - level l| ≤ 1} ∈
      𝓝 ((1 / 2, level l, 0) : ℝ × ℝ × ℝ) :=
    inter_mem (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) (prod_mem_nhds univ_mem
      (Icc_mem_nhds (by norm_num) (by norm_num)))) (hc.continuousAt.eventually_le_const (by simp))
  refine mem_of_superset ((Γ.isThick_arc r).image_mem_nhds_end h ⟨by norm_num, hl, by norm_num⟩ rfl
    hB) (image_mono ?_)
  rintro p ⟨⟨hp, hp'⟩, hw⟩
  obtain ⟨h₁, h₂⟩ := abs_le.1 (show |p.2.1 - level l| ≤ 1 from hp')
  refine ⟨hp.1, ?_, hp.2.2⟩
  cases l
  · simp only [level, Bool.false_eq_true, if_false] at h₂
    exact ⟨hw.1 h, by linarith⟩
  · simp only [level, if_true] at h₁
    exact ⟨by linarith, hw.2 h⟩

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

namespace GGraph.Iso

variable (f : P.Iso Q) {e : P.graph.Stratum} {e' : Q.graph.Stratum}
  (he : e.map f.arc f.coupon = e')

include he

/-- The image of a place of a stratum. -/
theorem exists_place {a : ℝ × ℝ} (ha : a ∈ P.graph.face e) : ∃ b ∈ Q.graph.face e',
    f.toDiffeomorph (P.graph.rise e a 0) = Q.graph.rise e' b 0 := by
  subst he
  obtain ⟨b, hb, h⟩ := (f.image_face e).subset ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  exact ⟨b, hb, h.symm⟩

/-- **Images of wedges.**  What is close above a stratum is carried to what is close above its
image. -/
theorem exists_wedge {a b : ℝ × ℝ} (ha : a ∈ P.graph.face e) (hb : b ∈ Q.graph.face e')
    (h : f.toDiffeomorph (P.graph.rise e a 0) = Q.graph.rise e' b 0)
    (hn : Q.graph.thick e' '' box ∈ 𝓝 (Q.graph.rise e' b 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ p ∈ P.graph.wedge e a η,
      f.toDiffeomorph (P.graph.thick e p) ∈ Q.graph.thick e' '' Q.graph.wedge e' b ε := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have ha₀ := P.graph.face_subset e ha h0
  have hb₀ := Q.graph.face_subset e' hb h0
  obtain ⟨F, hF⟩ := P.graph.exists_isThick e
  obtain ⟨F', hF'⟩ := Q.graph.exists_isThick e'
  obtain ⟨c, hc, H⟩ := hF.exists_close hF' f.toDiffeomorph ha₀ hb₀ h
    (by subst he; exact (f.framing_eq e a ha b hb h).2)
  obtain ⟨η₁, hη₁, H⟩ := H (min (c / 2) (ε * (c / 2))) (by positivity)
  obtain ⟨V, hV, HV⟩ := Q.graph.exists_nhds e' hb₀ (ε := min η₁ ε) (by positivity)
  have hN : V ∩ Q.graph.thick e' '' box ∈ 𝓝 (f.toDiffeomorph (P.graph.rise e a 0)) :=
    h ▸ inter_mem hV hn
  have hcont : ContinuousWithinAt (fun p => f.toDiffeomorph (P.graph.thick e p)) box
      (a.1, a.2, 0) :=
    f.toDiffeomorph.continuous.continuousAt.comp_continuousWithinAt
      (P.graph.continuousOn_thick e _ ha₀)
  obtain ⟨η₂, hη₂, H₂⟩ := Metric.mem_nhdsWithin_iff.1 (hcont hN)
  set η := min 1 (min (η₁ / 2) (η₂ / 2))
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 := min_le_left _ _
  have hη₁' : η ≤ η₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₂' : η ≤ η₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η, hη, ?_⟩
  rintro ⟨s, t, z⟩ ⟨hp, hz, hpa, a', ha', hpa'⟩
  change 0 < z at hz
  have hz' : z < η := by
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero, abs_of_pos hz] at hpa
    exact hpa.2.2
  have hpa₁ : dist (s, t) a' ≤ η := hpa'.trans (by
    change η * z ≤ η
    nlinarith)
  have hpp : dist ((s, t, z) : ℝ × ℝ × ℝ) (a'.1, a'.2, 0) ≤ η := by
    simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, sub_zero, abs_of_pos hz] at hpa₁ ⊢
    exact ⟨hpa₁.1, hpa₁.2, hz'.le⟩
  have hp₀ : dist ((a'.1, a'.2, 0) : ℝ × ℝ × ℝ) (a.1, a.2, 0) < 2 * η := by
    have := dist_triangle_left ((a'.1, a'.2, 0) : ℝ × ℝ × ℝ) (a.1, a.2, 0) (s, t, z)
    linarith
  have ha'₀ := P.graph.face_subset e ha' h0
  obtain ⟨b', hb', hab'⟩ := f.exists_place he ha'
  have hb'₀ := Q.graph.face_subset e' hb' h0
  obtain ⟨hpV, q, hq, hpq⟩ := H₂ ⟨(by linarith : dist (s, t, z) (a.1, a.2, 0) < η₂), hp⟩
  obtain ⟨hp₀V, -⟩ := H₂ ⟨(by linarith :
    dist ((a'.1, a'.2, 0) : ℝ × ℝ × ℝ) (a.1, a.2, 0) < η₂), ha'₀⟩
  have hqb := HV q hq (hpq.symm ▸ hpV)
  have hqV : Q.graph.rise e' b' 0 ∈ V := hab' ▸ hp₀V
  have hqb' := HV _ hb'₀ hqV
  have key := H (s, t, z) ⟨hp, (by linarith : dist (s, t, z) (a.1, a.2, 0) < η₁)⟩ _
    ⟨ha'₀, (by linarith : dist _ _ < η₁)⟩ q
    ⟨hq, hqb.trans_le (min_le_left _ _)⟩ _ ⟨hb'₀, hqb'.trans_le (min_le_left _ _)⟩ hpq.symm hab'
    z hz.le (by
      have h₁ : η * z ≤ η₁ * z := by gcongr; linarith
      have h₂ := hpa'.trans h₁
      simp only [Prod.dist_eq, max_le_iff, Real.dist_eq] at h₂
      simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Prod.smul_mk, Prod.mk_sub_mk,
        smul_eq_mul, mul_zero, mul_one, sub_zero, sub_self, abs_zero]
      exact ⟨h₂.1, h₂.2, by positivity⟩)
  obtain ⟨s', t', z'⟩ := q
  simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul,
    mul_zero, sub_zero] at key
  have h₁ : min (c / 2) (ε * (c / 2)) * z ≤ c / 2 * z := by gcongr; exact min_le_left _ _
  have h₂ : min (c / 2) (ε * (c / 2)) * z ≤ ε * (c / 2) * z := by gcongr; exact min_le_right _ _
  have h₃ : c / 2 * z ≤ z' := by linarith [(abs_le.1 (key.2.2.trans h₁)).1]
  have h₄ : ε * (c / 2) * z ≤ ε * z' := by rw [mul_assoc]; gcongr
  refine ⟨(s', t', z'), ⟨hq, lt_of_lt_of_le (by positivity) h₃, hqb.trans_le (min_le_right _ _), b',
    hb', ?_⟩, hpq⟩
  simp only [Prod.dist_eq, max_le_iff, Real.dist_eq]
  exact ⟨key.1.trans (h₂.trans h₄), key.2.1.trans (h₂.trans h₄)⟩

/-- An isomorphism carries inner places of strata to inner places. -/
theorem place_mem_Ioo {a b : ℝ × ℝ} (ha : a ∈ P.graph.face e) (hb : b ∈ Q.graph.face e')
    (h : f.toDiffeomorph (P.graph.rise e a 0) = Q.graph.rise e' b 0) (ha₁ : a.1 ∈ Ioo (0 : ℝ) 1)
    (ha₂ : a.2 ∈ Ioo (0 : ℝ) 1) : b.1 ∈ Ioo (0 : ℝ) 1 ∧ b.2 ∈ Ioo (0 : ℝ) 1 := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  constructor
  · rcases e' with r' | c'
    · rw [show b.1 = 1 / 2 from hb.1]
      norm_num
    obtain ⟨c, rfl⟩ : ∃ c, e = .inr c := by
      cases e with
      | inl r => cases he
      | inr c => exact ⟨c, rfl⟩
    let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
    have hU : ∀ u ∈ U, u ∈ P.graph.face (.inr c) := fun u hu =>
      ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩
    choose! g hg hg' using fun (u : ℝ × ℝ) (hu : u ∈ U) => f.exists_place he (hU u hu)
    have hi : InjOn g U := fun u hu v hv huv => by
      have := P.graph.injOn_thick (.inr c) (P.graph.face_subset _ (hU u hu) h0)
        (P.graph.face_subset _ (hU v hv) h0) (f.toDiffeomorph.injective
          ((hg' u hu).trans ((congrArg (Q.graph.rise (.inr c') · 0) huv).trans (hg' v hv).symm)))
      exact Prod.ext (congrArg (·.1) this) (congrArg (·.2.1) this)
    have hc : ContinuousOn g U := by
      have : CompactSpace box := isCompact_iff_compactSpace.1 RibbonGraph.isCompact_box
      have hj : IsClosedEmbedding fun p : box => Q.graph.thick (.inr c') p :=
        (continuousOn_iff_continuous_domRestrict.1 (Q.graph.continuousOn_thick _)).isClosedEmbedding
          (injOn_iff_injective.1 (Q.graph.injOn_thick _))
      have hl : Continuous fun u : U =>
          (⟨((g u).1, (g u).2, 0), Q.graph.face_subset _ (hg u u.2) h0⟩ : box) := by
        refine hj.isEmbedding.continuous_iff.2 (Continuous.congr ?_ fun u => hg' u u.2)
        exact f.toDiffeomorph.continuous.comp ((P.graph.continuousOn_thick (.inr c)).comp_continuous
          (f := fun u : U => ((u : ℝ × ℝ).1, (u : ℝ × ℝ).2, (0 : ℝ))) (by fun_prop)
          fun u => P.graph.face_subset _ (hU u u.2) h0)
      have hl' := continuous_subtype_val.comp hl
      exact continuousOn_iff_continuous_domRestrict.2 (hl'.fst.prodMk hl'.snd.fst)
    have hb' : b = g a := by
      have := Q.graph.injOn_thick (.inr c') (Q.graph.face_subset _ hb h0)
        (Q.graph.face_subset _ (hg a ⟨ha₁, ha₂⟩) h0) (h.symm.trans (hg' a ⟨ha₁, ha₂⟩))
      exact Prod.ext (congrArg (·.1) this) (congrArg (·.2.1) this)
    have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (isOpen_Ioo.prod isOpen_Ioo) hc hi
    have hs : g '' U ⊆ interior (Icc 0 1 ×ˢ Icc 0 1) :=
      interior_maximal (image_subset_iff.2 hg) ho
    rw [interior_prod_eq, interior_Icc] at hs
    exact (hb' ▸ hs ⟨a, ⟨ha₁, ha₂⟩, rfl⟩).1
  · have hb₂ : b.2 ∈ Icc (0 : ℝ) 1 := by cases e' <;> exact hb.2
    have hl : ∀ l, a.2 = level l ↔ b.2 = level l := by
      subst he
      exact (f.framing_eq e a ha b hb h).1
    refine ⟨hb₂.1.lt_of_ne fun h => ?_, hb₂.2.lt_of_ne fun h => ?_⟩
    · exact ha₂.1.ne' ((hl false).2 h.symm)
    · exact ha₂.2.ne ((hl true).2 h)

omit he in
/-- **Images of tracks, read off in a wedge.**  Let `f` carry what is close above the place `a` of a
stratum to what is above its image.  Then the image of a track can be read off there. -/
theorem mapsTrack_of_wedge {a : ℝ × ℝ} {η : ℝ}
    (H : ∀ p ∈ P.graph.wedge e a η, f.toDiffeomorph (P.graph.thick e p) ∈ Q.graph.above e')
    {a₁ b₁ : ℝ × ℝ} (ha₁ : a₁ ∈ P.graph.face e) (hη : dist a₁ a < η) (hb₁ : b₁ ∈ Q.graph.face e')
    (h₁ : b₁.1 ∈ Ioo (0 : ℝ) 1) (h₂ : b₁.2 ∈ Ioo (0 : ℝ) 1)
    (h : f.toDiffeomorph (P.graph.rise e a₁ 0) = Q.graph.rise e' b₁ 0) {p : P.Point} {q : Q.Point}
    (hpq : q.1 = f.mapCompl p.1) {w : ↥P.graph.supportᶜ}
    (hw : (w : P.space.W) ∈ P.graph.thick e '' P.graph.wedge e a η) (δ : Path p.1 w)
    {ρ : Path w (P.graph.copy e)} (hρ : ∀ s, (ρ s : P.space.W) ∈ P.graph.above e)
    {ρ' : Path (f.mapCompl w) (Q.graph.copy e')}
    (hρ' : ∀ s, (ρ' s : Q.space.W) ∈ Q.graph.above e') :
    f.MapsTrack (p := p) (q := q) (.mk (δ.trans ρ))
      (.mk (((δ.map f.mapCompl.continuous).cast hpq rfl).trans ρ')) := by
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = f.mapCompl p.1 := hpq
  have hη₀ : 0 < η := dist_nonneg.trans_lt hη
  set z₀ := min 1 (η / 2)
  have hz₀ : z₀ ∈ Ioc (0 : ℝ) 1 := ⟨by positivity, min_le_left _ _⟩
  have hz₁ : z₀ < η := (min_le_right _ _).trans_lt (half_lt_self hη₀)
  have hz : ∀ z ∈ Ioc 0 z₀, (a₁.1, a₁.2, z) ∈ P.graph.wedge e a η := fun z hz =>
    P.graph.mk_mem_wedge e ha₁ hη hz.1 (hz.2.trans_lt hz₁) (hz.2.trans hz₀.2)
  let w₁ : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem e ha₁ hz₀⟩
  obtain ⟨τ, hτ⟩ := P.graph.exists_path_of_convex
    ((P.graph.continuousOn_thick e).mono fun p hp => hp.1) (P.graph.convex_wedge e a η)
    (fun p hp => P.graph.thick_notMem e hp.1 hp.2.1.ne') hw (y := w₁)
    ⟨_, hz z₀ ⟨hz₀.1, le_rfl⟩, rfl⟩
  have hτ₁ : ∀ s, (τ s : P.space.W) ∈ P.graph.above e := fun s =>
    image_mono (P.graph.wedge_subset_upper e a η) (hτ s)
  have hτ₂ : ∀ s, (f.mapCompl (τ s) : Q.space.W) ∈ Q.graph.above e' := fun s => by
    obtain ⟨p, hp, hs⟩ := hτ s
    exact (congrArg (fun w => f.toDiffeomorph w ∈ Q.graph.above e') hs).mp (H p hp)
  refine (f.mapsTrackAt_iff hb₁ h₁ h₂).1 ⟨w₁, f.mapCompl w₁, δ.trans τ,
    (δ.trans τ).map f.mapCompl.continuous, τ.symm.trans ρ,
    (τ.map f.mapCompl.continuous).symm.trans ρ', ?_, ?_, fun _ => rfl, fun s => ⟨?_, ?_⟩, a₁, ha₁,
    z₀, hz₀, h, rfl, fun z h => H _ (hz z h)⟩
  · exact trans_cancel _ _ _
  · rw [Path.map_trans]
    exact trans_cancel _ _ _
  · exact P.graph.trans_mem_above (α := τ.symm) (fun s => hτ₁ _) hρ s
  · exact Q.graph.trans_mem_above (α := (τ.map f.mapCompl.continuous).symm) (fun s => hτ₂ _) hρ' s

end GGraph.Iso

end FurtherTheory.GraphHQFT
