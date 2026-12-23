import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerBand
import Canon.Lemmas.FurtherTheorems.AnnularNets.Basic

/-!
# Bands of vertical strands

In a band of the cylinder in which a graph consists of vertical strands downwards the value of a
rectangle is that of parallel strands. Every net on the annulus is of this kind near the two
circles of its boundary.

## Main definitions and results

* `FurtherTheorems.AnnularNets.patch`: the rectangles of the cylinder.
* `FurtherTheorems.AnnularNets.IsStraight`, `IsStraight.isParallel`: bands of vertical strands.
* `FurtherTheorems.AnnularNets.Net.exists_isStraight`: the ends of a net.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe v u

/-- The rectangle `[a, b] × [s, t]` of the cylinder. -/
noncomputable abbrev patch (a b s t : ℝ) : ℂ → Cylinder :=
  proj ∘ rectMap a b s t

theorem patch_apply (a b s t : ℝ) (z : ℂ) :
    patch a b s t z = proj ⟨a + (b - a) * z.re, s + (t - s) * z.im⟩ :=
  congrArg proj (rectMap_apply a b s t z)

theorem det_rectMap (a b s t : ℝ) :
    LinearMap.det (rectMap a b s t).linear = (b - a) * (t - s) := by
  rw [det_eq_cross]
  simp [rectMap, stretchRe, stretchIm, cross]

/-- A rectangle of width less than one is a disc. -/
theorem isEmbeddedDisc_patch {a b s t : ℝ} (hab : a < b) (hb : b < a + 1) (hst : s < t)
    {U : Set Cylinder} (hU : ∀ x ∈ Icc a b, ∀ y ∈ Icc s t, proj ⟨x, y⟩ ∈ U) :
    IsEmbeddedDisc orientation U (patch a b s t) :=
  isEmbeddedDisc_proj (by rw [det_rectMap]; exact mul_pos (by linarith) (by linarith))
    (fun z hz w hw => by linarith [(rectMap_mem hab.le hst.le hz).1.2,
      (rectMap_mem hab.le hst.le hw).1.1])
    fun z hz => hU _ (rectMap_mem hab.le hst.le hz).1 _ (rectMap_mem hab.le hst.le hz).2

/-- A rectangle moved once round the cylinder. -/
theorem patch_add_one (a b s t : ℝ) : patch (a + 1) (b + 1) s t = patch a b s t :=
  funext fun z => proj_eq_iff.2 ⟨⟨1, by simp [rectMap_apply]⟩, by simp [rectMap_apply]⟩

section Bands

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Between the heights `s` and `t` the graph consists of vertical strands downwards at the
coloured points of the list. -/
structure IsStraight (G : GraphData C Cylinder) (P : List (ℝ × C)) (s t : ℝ) : Prop where
  /-- The strands. -/
  strand : ∀ x ∈ P, ∃ (e : Fin G.numEdges) (φ : ℝ → ℝ), G.colour e = x.2 ∧
    StrictMonoOn φ (Icc 0 1) ∧ ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G.edge e (φ u) = proj ⟨x.1, t + u * (s - t)⟩
  /-- There is nothing else. -/
  support : ∀ x y : ℝ, y ∈ Icc s t → proj ⟨x, y⟩ ∈ G.support → ∃ p ∈ P, ∃ m : ℤ, x = p.1 + m
  /-- In particular no vertices. -/
  vertex : ∀ v, height (G.vertex v) ∉ Icc s t

/-- The points of the strands are on the graph. -/
theorem IsStraight.mem_support {G : GraphData C Cylinder} {P : List (ℝ × C)} {s t : ℝ}
    (H : IsStraight G P s t) (hst : s < t) {x : ℝ × C} (hx : x ∈ P) {y : ℝ} (hy : y ∈ Icc s t) :
    proj ⟨x.1, y⟩ ∈ G.support := by
  obtain ⟨e, φ, -, -, -, hma, he⟩ := H.strand x hx
  have hts : 0 < t - s := by linarith
  have hI : (t - y) / (t - s) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [hy.2]) hts.le, (div_le_one hts).2 (by linarith [hy.1])⟩
  refine .inr (mem_iUnion.2 ⟨e, φ ((t - y) / (t - s)), hma hI, ?_⟩)
  rw [he _ hI]
  congr 2
  field_simp
  ring

/-- One strand across a rectangle. -/
theorem IsStraight.isStrand {G : GraphData C Cylinder} {P : List (ℝ × C)} {s t : ℝ}
    (H : IsStraight G P s t) (hst : s < t) {a b : ℝ} (hab : a < b) {x : ℝ × C} (hx : x ∈ P)
    (hxab : x.1 ∈ Ioo a b) (hP : ∀ p ∈ P, ∀ m : ℤ, p.1 + m ∈ Icc a b → p.1 + m = x.1) :
    IsStrand G (patch a b s t) unitSquare ⟨(x.1 - a) / (b - a), 1⟩ ⟨(x.1 - a) / (b - a), 1 / 2⟩
      ⟨(x.1 - a) / (b - a), 0⟩ x.2 := by
  have hba : 0 < b - a := by linarith
  have h0 : 0 < (x.1 - a) / (b - a) := div_pos (by linarith [hxab.1]) hba
  have h1 : (x.1 - a) / (b - a) < 1 := (div_lt_one hba).2 (by linarith [hxab.2])
  have hcanc : (b - a) * ((x.1 - a) / (b - a)) = x.1 - a := mul_div_cancel₀ _ hba.ne'
  obtain ⟨e, φ, hc, hm, hco, hma, he⟩ := H.strand x hx
  have half : ∀ {f : ℝ → ℝ}, Continuous f → StrictMono f → MapsTo f (Icc 0 1) (Icc 0 1) →
      StrictMonoOn (φ ∘ f) (Icc 0 1) ∧ ContinuousOn (φ ∘ f) (Icc 0 1) ∧
        MapsTo (φ ∘ f) (Icc 0 1) (Icc 0 1) := fun hf hf' hI =>
    ⟨hm.comp (hf'.strictMonoOn _) hI, hco.comp hf.continuousOn hI, hma.comp hI⟩
  obtain ⟨m₁, c₁, i₁⟩ := half (f := fun u => u / 2) (by fun_prop)
    (fun u v h => by linarith) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨m₂, c₂, i₂⟩ := half (f := fun u => (1 + u) / 2) (by fun_prop)
    (fun u v h => by linarith) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨?_, ⟨subset_closure ⟨⟨h0.le, h1.le⟩, by norm_num, by norm_num⟩, ?_⟩,
    ⟨subset_closure ⟨⟨h0.le, h1.le⟩, by norm_num, by norm_num⟩, ?_⟩,
    ⟨e, _, _, hc, ?_, m₁, c₁, i₁, m₂, c₂, i₂, fun u hu => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [interior_unitSquare]
    exact ⟨⟨h0, h1⟩, by norm_num, by norm_num⟩
  · rw [interior_unitSquare]
    exact fun h => lt_irrefl _ h.2.2
  · rw [interior_unitSquare]
    exact fun h => lt_irrefl _ h.2.1
  · simp
  · rw [Function.comp_apply, he _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, patch_apply]
    congr 1
    apply Complex.ext
    · simp
      linear_combination -hcanc
    · simp
      ring
  · rw [Function.comp_apply, he _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, patch_apply]
    congr 1
    apply Complex.ext
    · simp
      linear_combination -hcanc
    · simp
      ring
  · rintro _ ⟨hz, z, hzQ, rfl⟩
    have hzr := rectMap_mem hab.le hst.le hzQ
    rw [rectMap_apply] at hzr
    rw [patch_apply] at hz
    obtain ⟨p, hp, m, hpm⟩ := H.support _ _ hzr.2 hz
    have hre : a + (b - a) * z.re = x.1 := by
      rw [hpm]
      exact hP p hp m (hpm ▸ hzr.1)
    have hre' : z.re = (x.1 - a) / (b - a) := by
      rw [eq_div_iff hba.ne']
      linarith
    refine mem_image_of_mem _ ?_
    rcases le_total (1 / 2) z.im with h | h
    · refine .inl ⟨2 * z.im - 1, 2 - 2 * z.im, by linarith, by linarith [hzQ.2.2], by ring,
        Complex.ext ?_ ?_⟩ <;> simp [hre'] <;> ring
    · refine .inr ⟨2 * z.im, 1 - 2 * z.im, by linarith [hzQ.2.1], by linarith, by ring,
        Complex.ext ?_ ?_⟩ <;> simp [hre'] <;> ring
  · rw [disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨z, hz, he⟩
    exact H.vertex v (he ▸ (rectMap_mem hab.le hst.le hz).2)

/-- The points of the list `P` between the abscissae `a` and `b` are those of `Q`, in their order,
and none of their translates is there. -/
structure IsPart (P : List (ℝ × C)) (a b : ℝ) (Q : List (ℝ × C)) : Prop where
  pairwise : Q.Pairwise fun x y => x.1 < y.1
  mem : ∀ x ∈ Q, x ∈ P ∧ x.1 ∈ Ioo a b
  of_mem : ∀ p ∈ P, ∀ m : ℤ, p.1 + m ∈ Icc a b → m = 0 ∧ p ∈ Q

/-- The line of strands downwards with the colours of the list. -/
abbrev downLine (Q : List (ℝ × C)) : List (C × Bool) :=
  Q.map fun x => (x.2, true)

/-- A straight band meets the sides of a rectangle nowhere. -/
theorem IsStraight.notMem_side {G : GraphData C Cylinder} {P Q : List (ℝ × C)} {s t a b : ℝ}
    (H : IsStraight G P s t) (hQ : IsPart P a b Q) (hab : a < b) {x y : ℝ} (hx : x = a ∨ x = b)
    (hy : y ∈ Icc s t) : proj ⟨x, y⟩ ∉ G.support := fun h => by
  obtain ⟨p, hp, m, rfl⟩ := H.support x y hy h
  obtain ⟨rfl, hpQ⟩ := hQ.of_mem p hp m (by rcases hx with e | e <;> rw [e] <;> simp [hab.le])
  have := (hQ.mem p hpQ).2
  rcases hx with e | e <;> simp at e <;> linarith [this.1, this.2]

variable [PivotalCategoryB C]

/-- A rectangle off the strands. -/
theorem IsStraight.isParallel_nil {G : GraphData C Cylinder} {P : List (ℝ × C)} {s t : ℝ}
    (H : IsStraight G P s t) (hst : s < t) {a b : ℝ} (hab : a < b)
    (hP : ∀ p ∈ P, ∀ m : ℤ, p.1 + m ∉ Icc a b) : IsParallel G (patch a b s t) [] := by
  refine ⟨[], [], [], [], ⟨.nil, .nil, .nil, .nil, by simp, by simp, by simp, by simp⟩, rfl, rfl,
    rfl, rfl, hasValue_congr (.empty (disjoint_left.2 ?_)) rfl _ _ ?_⟩
  · rintro _ hz ⟨z, hzQ, rfl⟩
    have hzr := rectMap_mem hab.le hst.le hzQ
    rw [rectMap_apply] at hzr
    rw [patch_apply] at hz
    obtain ⟨p, hp, m, hpm⟩ := H.support _ _ hzr.2 hz
    exact hP p hp m (hpm ▸ hzr.1)
  · exact (comp_castLine_heq (linePairing.cup (oppositeLine [])) _).symm

/-- **The strands in a rectangle.** -/
theorem IsStraight.isParallel (G : ColouredGraph C orientation univ) {P : List (ℝ × C)} {s t : ℝ}
    (H : IsStraight G.toGraphData P s t) (hst : s < t) : ∀ {Q : List (ℝ × C)} {a b : ℝ}, a < b →
      b < a + 1 → IsPart P a b Q → IsParallel G.toGraphData (patch a b s t) (downLine Q)
  | [], a, b, hab, hb, hQ =>
    H.isParallel_nil hst hab fun p hp m hm => List.not_mem_nil (hQ.of_mem p hp m hm).2
  | x :: Q, a, b, hab, hb, ⟨ho, hQ, hP⟩ => by
    obtain ⟨hxQ, hoQ⟩ := List.pairwise_cons.1 ho
    obtain ⟨hxP, hxa, hxb⟩ := hQ x List.mem_cons_self
    obtain ⟨c, hxc, hcb, hcQ⟩ : ∃ c, x.1 < c ∧ c < b ∧ ∀ y ∈ Q, c < y.1 := by
      rcases Q with _ | ⟨y, Q⟩
      · exact ⟨(x.1 + b) / 2, by linarith, by linarith, by simp⟩
      have hy := hxQ y List.mem_cons_self
      refine ⟨(x.1 + y.1) / 2, by linarith,
        by linarith [(hQ y (List.mem_cons_of_mem _ List.mem_cons_self)).2.2], fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      exacts [by linarith, by linarith [(List.pairwise_cons.1 hoQ).1 z hz]]
    have hba : 0 < b - a := by linarith
    have e : a + (b - a) * ((c - a) / (b - a)) = c := by
      rw [mul_div_cancel₀ _ hba.ne']
      ring
    obtain ⟨e₁, e₂⟩ := rectMap_comp_stretchRe a b s t ((c - a) / (b - a))
    rw [e] at e₁ e₂
    refine IsParallel.hcomp (T₁ := [(x.2, true)]) G
      (isEmbeddedDisc_patch (U := univ) hab hb hst fun _ _ _ _ => trivial)
      (x₀ := (c - a) / (b - a)) (div_pos (by linarith) hba) ((div_lt_one hba).2 (by linarith)) ?_ ?_
    · rw [Function.comp_assoc, e₁]
      have hs := H.isStrand hst (b := c) (by linarith) hxP ⟨hxa, hxc⟩ fun p hp m hm => by
        obtain ⟨rfl, hp'⟩ := hP p hp m ⟨hm.1, hm.2.trans hcb.le⟩
        rcases List.mem_cons.1 hp' with rfl | hp'
        · simp
        · have := hcQ p hp'
          have := hm.2
          simp at this
          linarith
      have hca : 0 < c - a := by linarith
      have hI : (x.1 - a) / (c - a) ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos (by linarith) hca, (div_lt_one hca).2 (by linarith)⟩
      refine IsParallel.of_turnOn (a := (x.2, true)) hI hI ?_
      rw [turnOn_eq_cup]
      exact hs.hasValue
    · rw [Function.comp_assoc, e₂]
      refine H.isParallel G hst hcb (by linarith) ⟨hoQ,
        fun y hy => ⟨(hQ y (List.mem_cons_of_mem _ hy)).1, hcQ y hy,
          (hQ y (List.mem_cons_of_mem _ hy)).2.2⟩, fun p hp m hm => ?_⟩
      obtain ⟨rfl, hp'⟩ := hP p hp m ⟨by linarith [hm.1], hm.2⟩
      refine ⟨rfl, (List.mem_cons.1 hp').resolve_left ?_⟩
      rintro rfl
      have := hm.1
      simp at this
      linarith

end Bands

section Ends

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The points of a graph outside a closed set in a graph in which it occurs. -/
theorem mem_support_of_occursOutside {U : Set Cylinder} (G : ColouredGraph C orientation U)
    {G' : GraphData C Cylinder} {K : Set Cylinder} (hK : IsClosed K)
    (ho : G.toGraphData.OccursOutside G' K) {x : Cylinder} (hx : x ∈ G.support) (hxK : x ∉ K) :
    x ∈ G'.support := by
  rcases hx with ⟨v, rfl⟩ | hx
  · obtain ⟨v', hv', -⟩ := ho.2 v hxK
    exact .inl ⟨v', hv'⟩
  obtain ⟨e, τ, hτ, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuousOn_graph_edge G e τ hτ).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hxK))
  have h0 := hτ.1
  have h1 := hτ.2
  obtain ⟨a, b, ha, hb, hab, hI, hδ'⟩ : ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ a < b ∧ τ ∈ Icc a b ∧
      ∀ t ∈ Icc a b, |t - τ| < δ :=
    ⟨max 0 (τ - δ / 2), min 1 (τ + δ / 2), le_max_left _ _, min_le_left _ _,
      max_lt (lt_min one_pos (by linarith)) (lt_min (by linarith) (by linarith)),
      ⟨max_le h0 (by linarith), le_min h1 (by linarith)⟩, fun t ht => abs_lt.2
        ⟨by linarith [(le_max_right _ _).trans ht.1], by linarith [ht.2.trans (min_le_right _ _)]⟩⟩
  obtain ⟨e', ψ, -, -, -, hmaps, heq⟩ := ho.1 e a ⟨ha, by linarith⟩ b ⟨by linarith, hb⟩ hab
    fun t ht => hball ⟨hδ' t ht, ha.trans ht.1, ht.2.trans hb⟩
  exact .inr (mem_iUnion.2 ⟨e', ψ τ, hmaps hI, heq τ hI⟩)

variable [Preadditive C]

/-- The vertices of a graph of segments are their ends. -/
theorem exists_vertex_segments (L : List (ℂ × ℂ × C)) (v : Fin (segments L).numVertices) :
    ∃ p ∈ L, (segments L).vertex v = proj p.1 ∨ (segments L).vertex v = proj p.2.1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) v
  · exact ⟨_, L.getElem_mem i.2, .inl (by simp only [Fin.addCases_left]; rfl)⟩
  · exact ⟨_, L.getElem_mem i.2, .inr (by simp only [Fin.addCases_right]; rfl)⟩

/-- The points of a graph of segments. -/
theorem exists_of_mem_support_segments {L : List (ℂ × ℂ × C)} {x : Cylinder}
    (hx : x ∈ (segments L).support) :
    ∃ p ∈ L, ∃ τ ∈ Icc (0 : ℝ) 1, proj (AffineMap.lineMap p.1 p.2.1 τ) = x := by
  rcases hx with ⟨v, rfl⟩ | hx
  · obtain ⟨p, hp, h | h⟩ := exists_vertex_segments L v
    · exact ⟨p, hp, 0, by simp, (congrArg proj (AffineMap.lineMap_apply_zero _ _)).trans h.symm⟩
    · exact ⟨p, hp, 1, by simp, (congrArg proj (AffineMap.lineMap_apply_one _ _)).trans h.symm⟩
  · obtain ⟨e, τ, hτ, rfl⟩ := mem_iUnion.1 hx
    exact ⟨_, L.getElem_mem e.2, τ, hτ, rfl⟩

/-- A graph is straight in a band where it consists of segments that cross the band downwards. -/
theorem isStraight_of_agreeOutside (G : ColouredGraph C orientation univ) {L : List (ℂ × ℂ × C)}
    {K : Set Cylinder} (hK : IsClosed K) (ha : G.AgreeOutside (segments L) K) {s t h₀ h₁ : ℝ}
    (hst : s < t) (hs : ∀ x, height x ∈ Icc s t → x ∉ K) (ht : t < h₀) (hs' : h₁ < s)
    {P : List (ℝ × C)} (hP : ∀ x ∈ P, ((⟨x.1, h₀⟩, ⟨x.1, h₁⟩, x.2) : ℂ × ℂ × C) ∈ L)
    (hL : ∀ p ∈ L, (∃ x ∈ P, p = (⟨x.1, h₀⟩, ⟨x.1, h₁⟩, x.2)) ∨ (t < p.1.im ∧ t < p.2.1.im) ∨
      (p.1.im < s ∧ p.2.1.im < s)) : IsStraight G.toGraphData P s t where
  strand x hx := by
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem (hP x hx)
    have hh : 0 < h₀ - h₁ := by linarith
    have hline : ∀ τ : ℝ, (segments L).edge ⟨i, hi⟩ τ =
        proj ⟨x.1, h₀ + τ * (h₁ - h₀)⟩ := fun τ => by
      change proj (AffineMap.lineMap L[i].1 L[i].2.1 τ) = _
      rw [he, AffineMap.lineMap_apply]
      congr 1
      apply Complex.ext <;> simp
      ring
    have hinv : ∀ y : ℝ, h₀ + (h₀ - y) / (h₀ - h₁) * (h₁ - h₀) = y := fun y => by
      field_simp
      ring
    set a := (h₀ - t) / (h₀ - h₁) with hadef
    set b := (h₀ - s) / (h₀ - h₁) with hbdef
    have hab : a < b := div_lt_div_of_pos_right (by linarith) hh
    have h0a : 0 ≤ a := div_nonneg (by linarith) hh.le
    have hb1 : b ≤ 1 := (div_le_one hh).2 (by linarith)
    have hI : ∀ τ ∈ Icc a b, h₀ + τ * (h₁ - h₀) ∈ Icc s t := fun τ hτ =>
      ⟨by nlinarith [hinv s, hτ.2], by nlinarith [hinv t, hτ.1]⟩
    obtain ⟨e, ψ, hc, hm, hco, hma, heq⟩ := ha.2.1 ⟨i, hi⟩ a ⟨h0a, hab.le.trans hb1⟩ b
      ⟨h0a.trans hab.le, hb1⟩ hab fun τ hτ => hs _ (by rw [hline]; exact hI τ hτ)
    have hmaps : MapsTo (fun u : ℝ => a + u * (b - a)) (Icc 0 1) (Icc a b) := fun u hu =>
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    refine ⟨e, ψ ∘ fun u => a + u * (b - a), hc.trans (congrArg (·.2.2) he),
      hm.comp (fun u _ v _ huv => by nlinarith) hmaps, hco.comp (by fun_prop) hmaps,
      hma.comp hmaps, fun u hu => ?_⟩
    rw [Function.comp_apply, heq _ (hmaps hu), hline]
    congr 2
    linear_combination (1 - u) * hinv t + u * hinv s
  support x y hy hxy := by
    obtain ⟨p, hp, τ, hτ, he⟩ := exists_of_mem_support_segments
      (mem_support_of_occursOutside G hK ha.1 hxy (hs _ hy))
    obtain ⟨⟨m, hm⟩, him⟩ := proj_eq_iff.1 he
    rw [AffineMap.lineMap_apply] at hm him
    simp only [vsub_eq_sub, vadd_eq_add, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.sub_re, Complex.sub_im] at hm him
    rcases hL p hp with ⟨q, hq, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨q, hq, -m, ?_⟩
      simp at hm
      push_cast
      linarith
    · have : t < (1 - τ) * p.1.im + τ * p.2.1.im :=
        convex_Ioi t h1 h2 (by linarith [hτ.2]) hτ.1 (by ring)
      linarith [hy.2]
    · have : (1 - τ) * p.1.im + τ * p.2.1.im < s :=
        convex_Iio s h1 h2 (by linarith [hτ.2]) hτ.1 (by ring)
      linarith [hy.1]
  vertex v hv := by
    obtain ⟨v', hv', -⟩ := ha.1.2 v (hs _ hv)
    obtain ⟨p, hp, h⟩ := exists_vertex_segments L v'
    rw [hv'] at h
    have him : height (G.vertex v) = p.1.im ∨ height (G.vertex v) = p.2.1.im :=
      h.imp (fun h => congrArg height h) fun h => congrArg height h
    rcases hL p hp with ⟨q, hq, rfl⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases him with h | h <;> rw [h] at hv <;> simp only [mem_Icc] at hv <;> linarith

/-- **The ends of a net** consist of vertical strands at its boundary points. -/
theorem Net.exists_isStraight {V W : CirclePoints C} (G : Net V W) : ∃ ε > (0 : ℝ),
    (∀ s t, 1 - ε < s → s < t → t < 2 → IsStraight G.toGraphData V.points s t) ∧
      ∀ s t, -1 < s → s < t → t < ε → IsStraight G.toGraphData W.points s t := by
  obtain ⟨ε, hε, ha⟩ := G.agree
  have hK : IsClosed {x | height x ∈ Icc ε (1 - ε)} := isClosed_Icc.preimage continuous_snd
  refine ⟨min ε (1 / 4), lt_min hε (by norm_num), fun s t hs hst ht => ?_, fun s t hs hst ht => ?_⟩
  · have h1 := min_le_left ε (1 / 4)
    have h2 := min_le_right ε (1 / 4)
    refine isStraight_of_agreeOutside G.toColouredGraph hK ha hst (h₀ := 2) (h₁ := 3 / 4)
      (fun x hx hxK => ?_) ht (by linarith) (fun x hx => ?_) fun p hp => ?_
    · linarith [hx.1, hxK.2]
    · exact List.mem_append_left _ (List.mem_map_of_mem hx)
    · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr (.inr ⟨by simp only; linarith, by simp only; linarith⟩)
  · obtain ⟨h1, h2⟩ := lt_min_iff.1 ht
    refine isStraight_of_agreeOutside G.toColouredGraph hK ha hst (h₀ := 1 / 4) (h₁ := -1)
      (fun x hx hxK => ?_) h2 hs (fun x hx => ?_) fun p hp => ?_
    · linarith [hx.2, hxK.1]
    · exact List.mem_append_right _ (List.mem_map_of_mem hx)
    · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      · exact .inr (.inl ⟨by simp only; linarith, by simp only; linarith⟩)
      · exact .inl ⟨x, hx, rfl⟩

end Ends

end FurtherTheorems.AnnularNets
