import Canon.Lemmas.BordismPresentation.StringNet.Closed.WindowAgree
import Canon.Lemmas.BordismPresentation.StringNet.Words.BendRight
import Canon.Lemmas.FurtherTheorems.AnnularNets.Heights

/-!
# One strand across a radius

Between two angles a graph on the cylinder may consist of one strand that runs counterclockwise at
the height `1 / 2`. Then the value of a rectangle does not change when its sides are moved there,
and two such graphs with one colour agree there.

## Main definitions and results

* `FurtherTheorems.AnnularNets.IsBar`: one strand between two angles.
* `FurtherTheorems.AnnularNets.IsBar.extend_left`, `IsBar.extend_right`: a rectangle made wider.
* `FurtherTheorems.AnnularNets.IsBar.agreeOutside`: two graphs with one strand.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Autonomous
open BordismPresentation.StringNet BordismPresentation.StringNets

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

section Glue

variable [PivotalCategoryB C] {X X' b r t l : List (C × Bool)}

/-- Parallel strands on the left of a rectangle do not change its value. -/
theorem hGlue_parallel_left (eX : X' = oppositeLine X)
    (e : revFlip opposite X' ++ X' = [] ++ (X ++ ([] ++ X')))
    (c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ X')))) :
    HEq (hGlue eX (linePairing.cup X' ≫ castLine e) c) c := by
  have eX' : X = revFlip opposite X' := by
    rw [eX]
    exact (linePairing.revFlip_revFlip' X).symm
  rw [hGlue, linePairing.bend_turn_eq_bendRight linePairing_isCyclic eX _ _ _ eX', castLine_eq,
    Category.assoc, castIso_comp_inWord]
  have h : b ++ (r ++ (t ++ X')) = (b ++ (r ++ t)) ++ X' := by simp
  refine HEq.trans ?_ (heq_of_eq (linePairing.unbendRight_bendRight eX' h c))
  exact comp_inWord_heq rfl (by simp) _ _ _ _ _ _

/-- Parallel strands on the right of a rectangle do not change its value. -/
theorem hGlue_parallel_right (eX : X' = oppositeLine X)
    (e : revFlip opposite X' ++ X' = [] ++ (X ++ ([] ++ X')))
    (c : 𝟙_ C ⟶ lineObj (b ++ (X ++ (t ++ l)))) :
    HEq (hGlue eX c (linePairing.cup X' ≫ castLine e)) c := by
  have eX' : X = revFlip opposite X' := by
    rw [eX]
    exact (linePairing.revFlip_revFlip' X).symm
  rw [hGlue, linePairing.bend_turn_eq_bendRight linePairing_isCyclic eX _ _ _ eX', castLine_eq,
    linePairing.bendRight_congr (show [] ++ (X ++ []) = X by simp) rfl rfl _ _ eX' (by simp),
    linePairing.bendRight_cup, Category.id_comp, castIso_hom_trans,
    inWord_castIso _ _ _ _ (by simp)]
  exact comp_castLine_heq c (by simp)

end Glue

section Bar

/-- Between the angles `a` and `b` the graph is one strand coloured `X`, which runs counterclockwise
at the height `1 / 2`. -/
structure IsBar (G : GraphData C Cylinder) (a b : ℝ) (X : C) : Prop where
  /-- The strand. -/
  strand : ∃ (e : Fin G.numEdges) (φ : ℝ → ℝ), G.colour e = X ∧ StrictMonoOn φ (Icc 0 1) ∧
    ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G.edge e (φ u) = proj ⟨a + u * (b - a), 1 / 2⟩
  /-- There is nothing else. -/
  support : ∀ x ∈ Icc a b, ∀ y, proj ⟨x, y⟩ ∈ G.support → y = 1 / 2
  /-- In particular no vertices. -/
  vertex : ∀ x ∈ Icc a b, ∀ y v, G.vertex v ≠ proj ⟨x, y⟩

variable {G G' : GraphData C Cylinder} {a b : ℝ} {X : C}

/-- The strand between closer angles. -/
theorem IsBar.mono (H : IsBar G a b X) {a' b' : ℝ} (ha : a ≤ a') (hab : a' < b') (hb : b' ≤ b) :
    IsBar G a' b' X := by
  obtain ⟨⟨e, φ, hc, hm, hco, hma, he⟩, hs, hv⟩ := H
  have hba : 0 < b - a := by linarith
  have hI : MapsTo (fun u => ((1 - u) * (a' - a) + u * (b' - a)) / (b - a)) (Icc 0 1) (Icc 0 1) :=
    fun u hu => ⟨div_nonneg (by nlinarith [hu.1, hu.2]) hba.le,
      (div_le_one hba).2 (by nlinarith [hu.1, hu.2])⟩
  refine ⟨⟨e, φ ∘ _, hc, hm.comp (fun u _ v _ huv => ?_) hI,
    hco.comp (by fun_prop) hI, hma.comp hI, fun u hu => ?_⟩,
    fun x hx => hs x ⟨ha.trans hx.1, hx.2.trans hb⟩,
    fun x hx => hv x ⟨ha.trans hx.1, hx.2.trans hb⟩⟩
  · exact div_lt_div_of_pos_right (by nlinarith) hba
  · rw [Function.comp_apply, he _ (hI hu)]
    congr 2
    field_simp
    ring

/-- The strand seen once round the cylinder. -/
theorem IsBar.add_one (H : IsBar G a b X) : IsBar G (a + 1) (b + 1) X := by
  have hp : ∀ x y : ℝ, proj ⟨x + 1, y⟩ = proj ⟨x, y⟩ := fun x y =>
    proj_eq_iff.2 ⟨⟨1, by simp⟩, rfl⟩
  obtain ⟨⟨e, φ, hc, hm, hco, hma, he⟩, hs, hv⟩ := H
  refine ⟨⟨e, φ, hc, hm, hco, hma, fun u hu => ?_⟩, fun x hx y hy => hs (x - 1)
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ y ?_, fun x hx y v hv' => hv (x - 1)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ y v ?_⟩
  · rw [he u hu, ← hp]
    congr 2
    ring
  · rwa [← hp, sub_add_cancel]
  · rwa [← hp, sub_add_cancel]

/-- The strand in a graph that agrees with the first one between the angles. -/
theorem IsBar.of_agreeOutside (H : IsBar G a b X) (hab : a ≤ b) {K : Set Cylinder}
    (ha : G.AgreeOutside G' K) (hs : G'.support \ K ⊆ G.support)
    (hK : ∀ x ∈ Icc a b, ∀ y, proj ⟨x, y⟩ ∉ K) : IsBar G' a b X := by
  obtain ⟨⟨e, φ, hc, hm, hco, hma, he⟩, hs', hv⟩ := H
  have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hx : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc a b := fun u hu =>
    ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  obtain ⟨e', ψ, hc', hm', hco', hma', he'⟩ := ha.1.1 e (φ 0) (hma h0) (φ 1) (hma h1)
    (hm h0 h1 one_pos) fun t ht => by
      obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hco ht
      rw [he u hu]
      exact hK _ (hx u hu) _
  have hI : MapsTo φ (Icc 0 1) (Icc (φ 0) (φ 1)) := fun u hu =>
    ⟨hm.monotoneOn h0 hu hu.1, hm.monotoneOn hu h1 hu.2⟩
  refine ⟨⟨e', ψ ∘ φ, hc'.trans hc, hm'.comp hm hI, hco'.comp hco hI, hma'.comp hI,
    fun u hu => (he' _ (hI hu)).trans (he u hu)⟩, fun x hx y hy => hs' x hx y (hs ⟨hy, hK x hx y⟩),
    fun x hx y v hvx => ?_⟩
  obtain ⟨w, hw, -⟩ := ha.2.2 v (hvx ▸ hK x hx y)
  exact hv x hx y w (hw.trans hvx)

/-- The strand in a rectangle. -/
theorem IsBar.isStrand (H : IsBar G a b X) (hab : a < b) {s t : ℝ} (hs : s < 1 / 2)
    (ht : 1 / 2 < t) : IsStrand G (patch a b s t) unitSquare ⟨0, (1 / 2 - s) / (t - s)⟩
      ⟨1 / 2, (1 / 2 - s) / (t - s)⟩ ⟨1, (1 / 2 - s) / (t - s)⟩ X := by
  have hts : 0 < t - s := by linarith
  have h0 : 0 < (1 / 2 - s) / (t - s) := div_pos (by linarith) hts
  have h1 : (1 / 2 - s) / (t - s) < 1 := (div_lt_one hts).2 (by linarith)
  have hcanc : (t - s) * ((1 / 2 - s) / (t - s)) = 1 / 2 - s := mul_div_cancel₀ _ hts.ne'
  obtain ⟨⟨e, φ, hc, hm, hco, hma, he⟩, hsupp, hv⟩ := H
  have half : ∀ {f : ℝ → ℝ}, Continuous f → StrictMono f → MapsTo f (Icc 0 1) (Icc 0 1) →
      StrictMonoOn (φ ∘ f) (Icc 0 1) ∧ ContinuousOn (φ ∘ f) (Icc 0 1) ∧
        MapsTo (φ ∘ f) (Icc 0 1) (Icc 0 1) := fun hf hf' hI =>
    ⟨hm.comp (hf'.strictMonoOn _) hI, hco.comp hf.continuousOn hI, hma.comp hI⟩
  obtain ⟨m₁, c₁, i₁⟩ := half (f := fun u => u / 2) (by fun_prop)
    (fun u v h => by linarith) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  obtain ⟨m₂, c₂, i₂⟩ := half (f := fun u => (1 + u) / 2) (by fun_prop)
    (fun u v h => by linarith) fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨?_, ⟨subset_closure ⟨by norm_num, h0.le, h1.le⟩, ?_⟩,
    ⟨subset_closure ⟨by norm_num, h0.le, h1.le⟩, ?_⟩,
    ⟨e, _, _, hc, ?_, m₁, c₁, i₁, m₂, c₂, i₂, fun u hu => ⟨?_, ?_⟩⟩, ?_, ?_⟩
  · rw [interior_unitSquare]
    exact ⟨by norm_num, h0, h1⟩
  · rw [interior_unitSquare]
    exact fun h => lt_irrefl _ h.1.1
  · rw [interior_unitSquare]
    exact fun h => lt_irrefl _ h.1.2
  · simp
  · rw [Function.comp_apply, he _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, patch_apply]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp
      linear_combination -hcanc
  · rw [Function.comp_apply, he _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, patch_apply]
    congr 1
    apply Complex.ext
    · simp
      ring
    · simp
      linear_combination -hcanc
  · rintro _ ⟨hz, z, hzQ, rfl⟩
    have hzr := rectMap_mem hab.le (by linarith) hzQ
    rw [rectMap_apply] at hzr
    rw [patch_apply] at hz
    have him : z.im = (1 / 2 - s) / (t - s) := by
      rw [eq_div_iff hts.ne']
      linarith [hsupp _ hzr.1 _ hz]
    refine mem_image_of_mem _ ?_
    rcases le_total (1 / 2) z.re with h | h
    · refine .inr ⟨2 - 2 * z.re, 2 * z.re - 1, by linarith [hzQ.1.2], by linarith, by ring,
        Complex.ext ?_ ?_⟩ <;> simp [him] <;> ring
    · refine .inl ⟨1 - 2 * z.re, 2 * z.re, by linarith, by linarith [hzQ.1.1], by ring,
        Complex.ext ?_ ?_⟩ <;> simp [him] <;> ring
  · rw [disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨z, hz, he⟩
    exact hv _ (rectMap_mem hab.le (by linarith) hz).1 _ v he.symm

/-- The strand as a run. -/
theorem IsBar.isRun (H : IsBar G a b X) : IsRun G proj ⟨a, 1 / 2⟩ ⟨b, 1 / 2⟩ X := by
  obtain ⟨e, φ, hc, hm, hco, hma, he⟩ := H.strand
  refine fun s u hs hsu hu => ?_
  have hI : Icc s u ⊆ Icc 0 1 := Icc_subset_Icc hs.le hu.le
  refine ⟨e, φ, hc, hm.mono hI, hco.mono hI, hma.mono_left hI, fun t ht => ?_⟩
  rw [he t (hI ht)]
  congr 1
  apply Complex.ext <;> simp <;> ring

/-- The part of the cylinder between two angles. -/
def column (a b : ℝ) : Set Cylinder :=
  proj '' {z | z.re ∈ Ioo a b}

theorem isOpen_column (a b : ℝ) : IsOpen (column a b) :=
  isLocalHomeomorph_proj.isOpenMap _ (isOpen_Ioo.preimage Complex.continuous_re)

/-- One direction of `IsBar.agreeOutside`. -/
theorem IsBar.occursOutside {G G' : ColouredGraph C orientation univ}
    (H : IsBar G.toGraphData a b X) (H' : IsBar G'.toGraphData a b X) :
    G.OccursOutside G'.toGraphData (column a b)ᶜ := by
  refine ⟨fun e s hs u hu hsu hn => ?_, fun v hv => ?_⟩
  · -- the edge is on the strand
    have key : ∀ t ∈ Icc s u, ∃ l ∈ Ioo (0 : ℝ) 1, a + l * (b - a) ∈ Icc a b ∧
        G.edge e t = proj ⟨a + l * (b - a), 1 / 2⟩ := fun t ht => by
      obtain ⟨z, hz, hzt⟩ := not_not.1 (hn t ht)
      have hba : 0 < b - a := by linarith [hz.1, hz.2]
      have him : z.im = 1 / 2 := H.support z.re (Ioo_subset_Icc_self hz) z.im (by
        rw [Complex.eta, hzt]
        exact edge_mem_support _ e (Icc_subset_Icc hs.1 hu.2 ht))
      have hre : a + (z.re - a) / (b - a) * (b - a) = z.re := by
        rw [div_mul_cancel₀ _ hba.ne', add_sub_cancel]
      exact ⟨(z.re - a) / (b - a), ⟨div_pos (by linarith [hz.1]) hba,
        (div_lt_one hba).2 (by linarith [hz.2])⟩, by
          rw [hre]; exact Ioo_subset_Icc_self hz,
        by rw [hre, ← him, Complex.eta, hzt]⟩
    refine isTraced_of_isRun (h := proj) G G' hs.1 hu.2 hsu (fun t ht => ?_) ?_
    · obtain ⟨l, hl, hx, he⟩ := key t ht
      obtain ⟨e', φ, -, -, -, hma, he'⟩ := H'.strand
      have hlI := Ioo_subset_Icc_self hl
      rw [he]
      exact ⟨he' l hlI ▸ edge_mem_support _ e' (hma hlI), fun ⟨v, hv⟩ => H.vertex _ hx _ v hv,
        fun ⟨v, hv⟩ => H'.vertex _ hx _ v hv⟩
    · obtain ⟨t, ht⟩ := exists_between hsu
      obtain ⟨l, hl, -, he⟩ := key t (Ioo_subset_Icc_self ht)
      refine ⟨t, ht, _, _, X, H.isRun, H'.isRun, l, hl, he.trans (congrArg proj ?_)⟩
      apply Complex.ext <;> simp <;> ring
  · obtain ⟨z, hz, hzv⟩ := not_not.1 hv
    exact (H.vertex z.re (Ioo_subset_Icc_self hz) z.im v (by rw [Complex.eta, hzv])).elim

/-- **Two graphs with one strand of the same colour** agree between the angles. -/
theorem IsBar.agreeOutside {G G' : ColouredGraph C orientation univ}
    (H : IsBar G.toGraphData a b X) (H' : IsBar G'.toGraphData a b X) :
    G.AgreeOutside G'.toGraphData (column a b)ᶜ :=
  ⟨H.occursOutside H', H'.occursOutside H⟩

variable [PivotalCategoryB C]

/-- The value of the strand. -/
theorem IsBar.isSquareValue (H : IsBar G a b X) (hab : a < b) {s t : ℝ} (hs : s < 1 / 2)
    (ht : 1 / 2 < t) : IsSquareValue G (patch a b s t) [] [(X, true)] [] [(X, false)]
      (linePairing.cup [(X, false)] ≫ castLine rfl) := by
  have hts : 0 < t - s := by linarith
  have h0 : (1 / 2 - s) / (t - s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith) hts, (div_lt_one hts).2 (by linarith)⟩
  refine ⟨[], [⟨⟨1, (1 / 2 - s) / (t - s)⟩, (X, true)⟩], [],
    [⟨⟨0, (1 / 2 - s) / (t - s)⟩, (X, false)⟩], ⟨.nil, List.pairwise_singleton _ _, .nil,
      List.pairwise_singleton _ _, by simp, by simpa using h0, by simp, by simpa using h0⟩,
    rfl, rfl, rfl, rfl, ?_⟩
  exact (congrArg (HasValue G _ _ _) ((Category.comp_id _).trans (Category.comp_id _))).mpr
    (H.isStrand hab hs ht).hasValue

variable (G : ColouredGraph C orientation univ) {m s t : ℝ} {w r u l : List (C × Bool)}
  {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))}

/-- The left side of a rectangle moved to the left along the strand. -/
theorem IsBar.extend_left (H : IsBar G.toGraphData a m X) (ham : a < m) (hmb : m < b)
    (hb : b < a + 1) (hs : s < 1 / 2) (ht : 1 / 2 < t)
    (hc : IsSquareValue G.toGraphData (patch m b s t) w r u l c) :
    l = [(X, false)] ∧ IsSquareValue G.toGraphData (patch a b s t) w r u l c := by
  obtain ⟨eX, H'⟩ := hcomp_patch G ham hmb hb (hs.trans ht) (H.isSquareValue ham hs ht) hc
  obtain rfl : l = [(X, false)] := eX
  exact ⟨rfl, isSquareValue_congr H' rfl rfl (List.append_nil u) rfl
    (hGlue_parallel_left (X' := [(X, false)]) rfl rfl c)⟩

/-- The right side of a rectangle moved to the right along the strand. -/
theorem IsBar.extend_right (H : IsBar G.toGraphData m b X) (ham : a < m) (hmb : m < b)
    (hb : b < a + 1) (hs : s < 1 / 2) (ht : 1 / 2 < t)
    (hc : IsSquareValue G.toGraphData (patch a m s t) w r u l c) :
    r = [(X, true)] ∧ IsSquareValue G.toGraphData (patch a b s t) w r u l c := by
  obtain ⟨eX, H'⟩ := hcomp_patch G ham hmb hb (hs.trans ht) hc (H.isSquareValue hmb hs ht)
  have hr : r = [(X, true)] := by
    rw [← linePairing.revFlip_revFlip' r]
    exact congrArg (revFlip opposite) eX.symm
  subst hr
  exact ⟨rfl, isSquareValue_congr H' (List.append_nil w) rfl rfl rfl
    (hGlue_parallel_right (X' := [(X, false)]) rfl rfl c)⟩

end Bar

end FurtherTheorems.AnnularNets
