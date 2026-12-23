import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.Class
import Canon.Lemmas.FurtherTheorems.AnnularNets.Agreement
import Canon.Lemmas.FurtherTheorems.AnnularNets.Stack

/-!
# Vertical strands under changes of the height

A band of vertical strands is carried to such a band by every change of the height, and two graphs
with the same vertical strands agree in the band.

## Main definitions and results

* `FurtherTheorems.AnnularNets.heightMap`: the change of the height by an order isomorphism.
* `FurtherTheorems.AnnularNets.isStraight_mapData`: the image of a band of vertical strands.
* `FurtherTheorems.AnnularNets.IsStraight.agreeOutside`: two graphs with the same strands.
* `FurtherTheorems.AnnularNets.agreeOutside_mapData`: the images of a graph under two maps.
* `FurtherTheorems.AnnularNets.agreeOutside_of_joint`: vertical strands that are joined.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology Filter
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe v u

/-- The change of the height by an order isomorphism. -/
noncomputable def heightMap (f : ℝ ≃o ℝ) : Cylinder ≃ₜ Cylinder where
  toFun x := (x.1, f x.2)
  invFun x := (x.1, f.symm x.2)
  left_inv x := Prod.ext rfl (f.symm_apply_apply x.2)
  right_inv x := Prod.ext rfl (f.apply_symm_apply x.2)
  continuous_toFun := continuous_fst.prodMk (f.continuous.comp continuous_snd)
  continuous_invFun := continuous_fst.prodMk (f.symm.continuous.comp continuous_snd)

theorem isSurfaceAut_heightMap (f : ℝ ≃o ℝ) {α β : ℝ} (hα : 0 < α)
    (h : ∀ x, f x = x ∨ f x = α * x + β) : IsSurfaceAut orientation (heightMap f) := by
  obtain ⟨φ, hφ, e⟩ := exists_heightAut f.continuous f.symm.continuous f.symm_apply_apply
    f.apply_symm_apply hα h
  have : φ = heightMap f := Homeomorph.ext fun x => congrFun e x
  exact this ▸ hφ

/-- The larger one of the height and an affine function of it. -/
theorem exists_orderIso_max {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ f : ℝ ≃o ℝ, (∀ x, f x = max x (α * x + β)) ∧ IsSurfaceAut orientation (heightMap f) := by
  have hm : StrictMono fun x => max x (α * x + β) := fun x y h => max_lt_max h (by nlinarith)
  refine ⟨hm.orderIsoOfSurjective _ fun y => ?_, fun x => rfl, isSurfaceAut_heightMap _ hα fun x =>
    max_choice _ _⟩
  have hy : α * ((y - β) / α) + β = y := by
    field_simp
    ring
  rcases le_total y ((y - β) / α) with h | h
  · exact ⟨y, max_eq_left (by nlinarith)⟩
  · exact ⟨(y - β) / α, by simp only [hy]; exact max_eq_right h⟩

/-- The smaller one of the height and an affine function of it. -/
theorem exists_orderIso_min {α : ℝ} (hα : 0 < α) (β : ℝ) :
    ∃ f : ℝ ≃o ℝ, (∀ x, f x = min x (α * x + β)) ∧ IsSurfaceAut orientation (heightMap f) := by
  have hm : StrictMono fun x => min x (α * x + β) := fun x y h => min_lt_min h (by nlinarith)
  refine ⟨hm.orderIsoOfSurjective _ fun y => ?_, fun x => rfl, isSurfaceAut_heightMap _ hα fun x =>
    min_choice _ _⟩
  have hy : α * ((y - β) / α) + β = y := by
    field_simp
    ring
  rcases le_total y ((y - β) / α) with h | h
  · exact ⟨(y - β) / α, by simp only [hy]; exact min_eq_right h⟩
  · exact ⟨y, min_eq_left (by nlinarith)⟩

/-- The squeezing upwards that also lifts the height `-1` to the height `1 / 2`. -/
theorem exists_liftUp {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℝ ≃o ℝ, f (-1) = 1 / 2 ∧
    (∀ x, δ ≤ x → f x = max x ((x + 1) / 2)) ∧ IsSurfaceAut orientation (heightMap f) := by
  obtain ⟨u, hu, hu'⟩ := exists_orderIso_max (α := 1 / 2) (by norm_num) (1 / 2)
  have hα : 0 < δ / (1 + δ) := by positivity
  obtain ⟨g, hg, hg'⟩ := exists_orderIso_max hα (1 / 2)
  refine ⟨u.trans g, ?_, fun x hx => ?_, hu'.trans hg'⟩
  · rw [OrderIso.trans_apply, hg, hu]
    norm_num
  · rw [OrderIso.trans_apply, hg, hu]
    have h1 : (1 / 2 : ℝ) * x + 1 / 2 = (x + 1) / 2 := by ring
    rw [h1, max_eq_left]
    have h2 : (x + 1) / 2 ≤ max x ((x + 1) / 2) := le_max_right _ _
    set y := max x ((x + 1) / 2)
    have h3 : (1 + δ) / 2 ≤ y := by linarith
    have h4 : δ / (1 + δ) * y + 1 / 2 = y - (1 / (1 + δ)) * (y - (1 + δ) / 2) := by
      field_simp
      ring
    rw [h4]
    have : 0 ≤ 1 / (1 + δ) * (y - (1 + δ) / 2) := mul_nonneg (by positivity) (by linarith)
    linarith

/-- The squeezing downwards that also lowers the height `2` to the height `1 / 2`. -/
theorem exists_lowerDown {δ : ℝ} (hδ : 0 < δ) : ∃ f : ℝ ≃o ℝ, f 2 = 1 / 2 ∧
    (∀ x, x ≤ 1 - δ → f x = min x (x / 2)) ∧ IsSurfaceAut orientation (heightMap f) := by
  obtain ⟨u, hu, hu'⟩ := exists_orderIso_min (α := 1 / 2) (by norm_num) 0
  have hα : 0 < δ / (1 + δ) := by positivity
  obtain ⟨g, hg, hg'⟩ := exists_orderIso_min hα (1 / 2 - δ / (1 + δ))
  refine ⟨u.trans g, ?_, fun x hx => ?_, hu'.trans hg'⟩
  · rw [OrderIso.trans_apply, hg, hu]
    norm_num
  · rw [OrderIso.trans_apply, hg, hu]
    have h1 : (1 / 2 : ℝ) * x + 0 = x / 2 := by ring
    rw [h1, min_eq_left]
    have h2 : min x (x / 2) ≤ x / 2 := min_le_right _ _
    set y := min x (x / 2)
    have h3 : y ≤ (1 - δ) / 2 := by linarith
    have h4 : δ / (1 + δ) * y + (1 / 2 - δ / (1 + δ)) =
        y + (1 / (1 + δ)) * ((1 - δ) / 2 - y) := by
      field_simp
      ring
    rw [h4]
    have : 0 ≤ 1 / (1 + δ) * ((1 - δ) / 2 - y) := mul_nonneg (by positivity) (by linarith)
    linarith

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The image of a band of vertical strands under a change of the height. -/
theorem IsStraight.mapData {G : GraphData C Cylinder} {P : List (ℝ × C)} {s t : ℝ}
    (H : IsStraight G P s t) (hst : s < t) (f : ℝ ≃o ℝ) :
    IsStraight (mapData (heightMap f) G) P (f s) (f t) where
  strand x hx := by
    obtain ⟨e, φ, hc, hm, hco, hma, he⟩ := H.strand x hx
    have hts : 0 < t - s := by linarith
    have hf : f s < f t := f.strictMono hst
    have hy : ∀ u ∈ Icc (0 : ℝ) 1, f.symm (f t + u * (f s - f t)) ∈ Icc s t := fun u hu =>
      ⟨f.le_symm_apply.2 (by nlinarith [hu.2]), f.symm_apply_le.2 (by nlinarith [hu.1])⟩
    have hI : MapsTo (fun u => (t - f.symm (f t + u * (f s - f t))) / (t - s)) (Icc 0 1)
        (Icc 0 1) := fun u hu => ⟨div_nonneg (by linarith [(hy u hu).2]) hts.le,
          (div_le_one hts).2 (by linarith [(hy u hu).1])⟩
    refine ⟨e, φ ∘ _, hc, hm.comp (fun u _ v _ huv => ?_) hI, hco.comp ?_ hI, hma.comp hI,
      fun u hu => ?_⟩
    · have : f.symm (f t + v * (f s - f t)) < f.symm (f t + u * (f s - f t)) :=
        f.symm.strictMono (by nlinarith)
      exact div_lt_div_of_pos_right (by linarith) hts
    · have := f.symm.continuous
      fun_prop
    · refine (congrArg (heightMap f) (he _ (hI hu))).trans (Prod.ext rfl ?_)
      change f (t + (t - f.symm (f t + u * (f s - f t))) / (t - s) * (s - t)) = _
      rw [← neg_sub t s, mul_neg, div_mul_cancel₀ _ hts.ne', ← sub_eq_add_neg, sub_sub_cancel,
        f.apply_symm_apply]
      rfl
  support x y hy hxy := by
    rw [support_mapData] at hxy
    obtain ⟨z, hz, e⟩ := hxy
    refine H.support x (f.symm y) ⟨f.le_symm_apply.2 hy.1, f.symm_apply_le.2 hy.2⟩ ?_
    rwa [show proj ⟨x, f.symm y⟩ = z from (heightMap f).injective (e ▸ Prod.ext rfl
      (f.apply_symm_apply y))]
  vertex v hv := H.vertex v ⟨f.le_iff_le.1 hv.1, f.le_iff_le.1 hv.2⟩

/-- The images of all closed bands of vertical strands in an open one. -/
theorem isStraight_mapData {G : GraphData C Cylinder} {P : List (ℝ × C)} {a b : ℝ} (f : ℝ ≃o ℝ)
    (H : ∀ s t, a < s → s < t → t < b → IsStraight G P s t) {s t : ℝ} (hs : f a < s) (hst : s < t)
    (ht : t < f b) : IsStraight (mapData (heightMap f) G) P s t := by
  have h := (H (f.symm s) (f.symm t) (f.lt_symm_apply.2 hs) (f.symm.strictMono hst)
    (f.symm_apply_lt.2 ht)).mapData (f.symm.strictMono hst) f
  rwa [f.apply_symm_apply, f.apply_symm_apply] at h

section

variable {S T : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}
  [TopologicalSpace T]

/-- One direction of `agreeOutside_mapData`. -/
theorem occursOutside_mapData (G : ColouredGraph C σ U) {φ ψ : S → T} (hφ : Continuous φ)
    {K : Set T} (hK : IsClosed K) (h : ∀ x, φ x ∉ K → φ x = ψ x) :
    (mapData φ G.toGraphData).OccursOutside (mapData ψ G.toGraphData) K := by
  refine ⟨fun e a ha b hb hab hn => ⟨e, id, rfl, strictMono_id.strictMonoOn _, continuousOn_id,
    fun t ht => ⟨ha.1.trans ht.1, ht.2.trans hb.2⟩, fun t ht => (h _ (hn t ht)).symm⟩, fun v hv =>
      ⟨v, (h _ hv).symm, rfl, Category.comp_id _, fun i a ha => ?_⟩⟩
  have hg : ContinuousOn (G.germ a) (Icc 0 1) := by
    obtain ⟨e, b⟩ := a
    cases b
    · exact (continuousOn_graph_edge G e).comp (f := fun t => 1 - t) (by fun_prop) fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact continuousOn_graph_edge G e
  have h0 : G.germ a 0 = G.vertex v := by
    have hv := (G.mem_halfEdges v a).1 (List.mem_of_getElem? ha)
    obtain ⟨e, b⟩ := a
    cases b
    · obtain rfl : G.target e = v := hv
      simpa [GraphData.germ] using G.edge_one e
    · obtain rfl : G.source e = v := hv
      exact G.edge_zero e
  have hn := (hφ.comp_continuousOn hg 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin
    (hK.isOpen_compl.mem_nhds (show φ (G.germ a 0) ∈ Kᶜ from h0 ▸ hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hn
  have hm : 0 < min 1 (δ / 2) := lt_min one_pos (by linarith)
  refine ⟨a, ha, min 1 (δ / 2), ⟨hm, min_le_left _ _⟩, id, rfl, strictMono_id.strictMonoOn _,
    continuousOn_id, fun t ht => ⟨ht.1, ht.2.trans (min_le_left _ _)⟩, fun t ht => (h _ (hball
      ⟨?_, ht.1, ht.2.trans (min_le_left _ _)⟩)).symm⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
  linarith [ht.2.trans (min_le_right _ _)]

/-- The images of a graph under two maps agree outside a closed set if the maps are equal at the
points which one of them carries to the outside. -/
theorem agreeOutside_mapData (G : ColouredGraph C σ U) {φ ψ : S → T} (hφ : Continuous φ)
    (hψ : Continuous ψ) {K : Set T} (hK : IsClosed K) (h : ∀ x, φ x ∉ K → φ x = ψ x)
    (h' : ∀ x, ψ x ∉ K → φ x = ψ x) :
    (mapData φ G.toGraphData).AgreeOutside (mapData ψ G.toGraphData) K :=
  ⟨occursOutside_mapData G hφ hK h, occursOutside_mapData G hψ hK fun x hx => (h' x hx).symm⟩

end

/-- Two graphs with the same vertical strands in a band agree there. -/
theorem IsStraight.agreeOutside {G G' : ColouredGraph C orientation (univ : Set Cylinder)}
    {P : List (ℝ × C)} {s t : ℝ} (hst : s < t) (H : IsStraight G.toGraphData P s t)
    (H' : IsStraight G'.toGraphData P s t) :
    G.AgreeOutside G'.toGraphData {x | height x ∉ Icc s t} := by
  have key : ∀ {G G' : ColouredGraph C orientation (univ : Set Cylinder)},
      IsStraight G.toGraphData P s t → IsStraight G'.toGraphData P s t →
      G.OccursOutside G'.toGraphData {x | height x ∉ Icc s t} := by
    intro G G' H H'
    refine ⟨fun e a ha b hb hab hK => ?_, fun v hv => absurd (not_not.1 hv) (H.vertex v)⟩
    replace hK : ∀ τ ∈ Icc a b, height (G.edge e τ) ∈ Icc s t := fun τ hτ => not_not.1 (hK τ hτ)
    have hI : ∀ τ ∈ Icc a b, τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => ⟨ha.1.trans hτ.1, hτ.2.trans hb.2⟩
    have hcont : ContinuousOn (G.edge e) (Icc a b) := (continuousOn_graph_edge G e).mono hI
    -- the strand on which a point is
    have hp : ∀ τ ∈ Icc a b, ∃ p ∈ P, G.edge e τ = proj ⟨p.1, height (G.edge e τ)⟩ := fun τ hτ => by
      obtain ⟨⟨x, y⟩, hxy⟩ := surjective_proj (G.edge e τ)
      have hy : height (G.edge e τ) = y := by rw [← hxy]; rfl
      obtain ⟨p, hp, m, rfl⟩ := H.support x y (hy ▸ hK τ hτ)
        (hxy ▸ edge_mem_support G.toGraphData e (hI τ hτ))
      refine ⟨p, hp, ?_⟩
      rw [hy, ← hxy]
      exact proj_eq_iff.2 ⟨⟨m, by simp⟩, rfl⟩
    obtain ⟨p, hpP, hpa⟩ := hp a (left_mem_Icc.2 hab.le)
    have hsame : ∀ τ ∈ Icc a b, G.edge e τ = proj ⟨p.1, height (G.edge e τ)⟩ := fun τ hτ => by
      have hfin : ((fun p : ℝ × C => (proj ⟨p.1, 0⟩).1) '' {p | p ∈ P}).Finite :=
        (List.finite_toSet P).image _
      have hc := isPreconnected_Icc.constant_of_mapsTo hfin.isDiscrete
        (f := fun τ => (G.edge e τ).1) (continuous_fst.comp_continuousOn hcont) (fun τ hτ => by
          obtain ⟨p, hp, h⟩ := hp τ hτ
          exact ⟨p, hp, (congrArg Prod.fst h).symm⟩) hτ (left_mem_Icc.2 hab.le)
      have hpa' := congrArg Prod.fst hpa
      exact Prod.ext (hc.trans hpa') rfl
    have hts : 0 < t - s := by linarith
    set u : ℝ → ℝ := fun τ => (t - height (G.edge e τ)) / (t - s) with hu
    have huI : ∀ τ ∈ Icc a b, u τ ∈ Icc (0 : ℝ) 1 := fun τ hτ =>
      ⟨div_nonneg (by linarith [(hK τ hτ).2]) hts.le,
        (div_le_one hts).2 (by linarith [(hK τ hτ).1])⟩
    have hut : ∀ τ ∈ Icc a b, proj ⟨p.1, t + u τ * (s - t)⟩ = G.edge e τ := fun τ hτ => by
      rw [hsame τ hτ]
      congr 2
      rw [hu, div_mul_eq_mul_div, add_div' _ _ _ hts.ne', div_eq_iff hts.ne']
      ring
    obtain ⟨e₁, φ, hc₁, hm₁, -, hI₁, he₁⟩ := H.strand p hpP
    obtain ⟨e₂, φ', hc₂, hm₂, hco₂, hI₂, he₂⟩ := H'.strand p hpP
    have hφ : ∀ τ ∈ Icc a b, e₁ = e ∧ φ (u τ) = τ := fun τ hτ => by
      have hv : ∀ w, G.vertex w ≠ G.edge e τ := fun w hw => H.vertex w (hw ▸ hK τ hτ)
      refine eq_of_edge_eq G ⟨(hI τ hτ).1.lt_of_ne ?_, (hI τ hτ).2.lt_of_ne ?_⟩ (hI₁ (huI τ hτ))
        ((hut τ hτ).symm.trans (he₁ _ (huI τ hτ)).symm)
      · rintro rfl
        exact hv _ (G.edge_zero e).symm
      · rintro rfl
        exact hv _ (G.edge_one e).symm
    obtain rfl := (hφ a (left_mem_Icc.2 hab.le)).1
    refine ⟨e₂, φ' ∘ u, hc₂.trans hc₁.symm, fun x hx y hy hxy => hm₂ (huI x hx) (huI y hy)
      ((hm₁.lt_iff_lt (huI x hx) (huI y hy)).1 (by rwa [(hφ x hx).2, (hφ y hy).2])),
      hco₂.comp ?_ huI, hI₂.comp huI, fun τ hτ => (he₂ _ (huI τ hτ)).trans (hut τ hτ)⟩
    exact (continuousOn_const.sub (continuous_snd.comp_continuousOn hcont)).div_const _
  exact ⟨key H H', key H' H⟩

/-- Graphs in the set agree outside it. -/
theorem agreeOutside_of_support_subset {S : Type*} {G G' : GraphData C S} {K : Set S}
    (h : G.support ⊆ K) (h' : G'.support ⊆ K) : G.AgreeOutside G' K := by
  have key : ∀ {G G' : GraphData C S}, G.support ⊆ K → G.OccursOutside G' K := fun {G G'} h =>
    ⟨fun e a ha b hb hab hn => absurd (h (edge_mem_support G e ha)) (hn a (left_mem_Icc.2 hab.le)),
      fun v hv => absurd (h (.inl ⟨v, rfl⟩)) hv⟩
  exact ⟨key h, key h'⟩

/-- **Strands that are joined**: a graph that above a height and below it consists of the same
vertical strands, which meet there, agrees with every graph of such strands. -/
theorem agreeOutside_of_joint {J R S₁ S₂ : ColouredGraph C orientation (univ : Set Cylinder)}
    {P : List (ℝ × C)} {a m b : ℝ} (ham : a < m) (hmb : m < b)
    (h₁ : J.AgreeOutside S₁.toGraphData {x | height x ≤ m})
    (h₂ : J.AgreeOutside S₂.toGraphData {x | m ≤ height x})
    (s₁ : ∀ s t, m < s → s < t → t < b → IsStraight S₁.toGraphData P s t)
    (s₂ : ∀ s t, a < s → s < t → t < m → IsStraight S₂.toGraphData P s t)
    (r : ∀ s t, a < s → s < t → t < b → IsStraight R.toGraphData P s t)
    (hv : ∀ v, height (J.vertex v) ≠ m)
    (hJ : ∀ x, proj ⟨x, m⟩ ∈ J.support → ∃ p ∈ P, ∃ n : ℤ, x = p.1 + n) :
    J.AgreeOutside R.toGraphData {x | height x ∉ Ioo a b} := by
  obtain ⟨a', haa', ha'm⟩ := exists_between ham
  obtain ⟨b', hmb', hb'b⟩ := exists_between hmb
  refine agreeOutside_of_finite J R (F := (fun p : ℝ × C => proj ⟨p.1, m⟩) '' {p | p ∈ P})
    ((List.finite_toSet P).image _) (disjoint_left.2 ?_) (disjoint_left.2 ?_)
    (agreeOutside_of_local J R fun x hx => ?_)
  · rintro _ ⟨p, -, rfl⟩ ⟨v, hvp⟩
    exact hv v (congrArg height hvp)
  · rintro _ ⟨p, -, rfl⟩ ⟨v, hvp⟩
    exact (r a' b' haa' (ha'm.trans hmb') hb'b).vertex v (hvp ▸ ⟨ha'm.le, hmb'.le⟩)
  obtain ⟨hx, hxF⟩ := not_or.1 hx
  obtain ⟨hxa, hxb⟩ := not_not.1 hx
  have hN : ∀ {s t : ℝ}, s < height x → height x < t →
      {x | height x ∈ Icc s t} ∈ 𝓝 x := fun hs ht =>
    continuous_snd.continuousAt.preimage_mem_nhds (Icc_mem_nhds hs ht)
  rcases lt_trichotomy (height x) m with hlt | heq | hgt
  · obtain ⟨s, has, hsx⟩ := exists_between hxa
    obtain ⟨t, hxt, htm⟩ := exists_between hlt
    refine ⟨_, hN hsx hxt, AgreeOutside.trans (agreeOutside_mono (fun y hy => ?_) h₂)
      ((s₂ s t has (hsx.trans hxt) htm).agreeOutside (hsx.trans hxt)
        (r s t has (hsx.trans hxt) (htm.trans hmb)))⟩
    exact fun hy' => absurd hy'.2 (not_le.2 (htm.trans_le hy))
  · have hc : IsClosed (J.support ∪ R.support) := (isClosed_support J).union (isClosed_support R)
    refine ⟨(J.support ∪ R.support)ᶜ, hc.isOpen_compl.mem_nhds ?_, ?_⟩
    · obtain ⟨⟨z, y⟩, rfl⟩ := surjective_proj x
      obtain rfl : y = m := heq
      have hxF' : ∀ p ∈ P, ∀ n : ℤ, z ≠ p.1 + n := by
        rintro p hp n rfl
        exact hxF ⟨p, hp, proj_eq_iff.2 ⟨⟨-n, by simp⟩, rfl⟩⟩
      rintro (h | h)
      · obtain ⟨p, hp, n, h⟩ := hJ _ h
        exact hxF' p hp n h
      · obtain ⟨p, hp, n, h⟩ := (r a' b' haa' (ha'm.trans hmb') hb'b).support _ _
          ⟨ha'm.le, hmb'.le⟩ h
        exact hxF' p hp n h
    · rw [compl_compl]
      exact agreeOutside_of_support_subset subset_union_left subset_union_right
  · obtain ⟨s, hms, hsx⟩ := exists_between hgt
    obtain ⟨t, hxt, htb⟩ := exists_between hxb
    refine ⟨_, hN hsx hxt, AgreeOutside.trans (agreeOutside_mono (fun y hy => ?_) h₁)
      ((s₁ s t hms (hsx.trans hxt) htb).agreeOutside (hsx.trans hxt)
        (r s t (ham.trans hms) (hsx.trans hxt) htb))⟩
    exact fun hy' => absurd hy'.1 (not_le.2 (lt_of_le_of_lt hy hms))

end FurtherTheorems.AnnularNets
