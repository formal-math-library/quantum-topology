import Canon.Lemmas.BordismPresentation.StringNet.Surgery.Replace
import Canon.Lemmas.FurtherTheorems.AnnularNets.Frontier
import Canon.Lemmas.FurtherTheorems.AnnularNets.Heights
import Canon.Lemmas.FurtherTheorems.AnnularNets.TwoBars

/-!
# Nets with given values in two columns

A value of a net in a column can be changed to any morphism, and the rest of the net stays. So there
are nets with given strands across two radii and given values in the two columns between them.

## Main results

* `FurtherTheorems.AnnularNets.Net.exists_replace`: the value in a column changed.
* `FurtherTheorems.AnnularNets.exists_twoColumns`: nets with given strands and values.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Vertical strands in a graph that agrees with the first one in their band. -/
theorem IsStraight.of_agreeOutside {G G' : GraphData C Cylinder} {P : List (ℝ × C)} {s t : ℝ}
    (H : IsStraight G P s t) (hst : s ≤ t) {K : Set Cylinder} (ha : G.AgreeOutside G' K)
    (hs : G'.support \ K ⊆ G.support) (hK : ∀ x, height x ∈ Icc s t → x ∉ K) :
    IsStraight G' P s t where
  strand x hx := by
    obtain ⟨e, φ, hc, hm, hco, hma, he⟩ := H.strand x hx
    have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
    have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
    have hx : ∀ u ∈ Icc (0 : ℝ) 1, t + u * (s - t) ∈ Icc s t := fun u hu =>
      ⟨by nlinarith [hu.2], by nlinarith [hu.1]⟩
    obtain ⟨e', ψ, hc', hm', hco', hma', he'⟩ := ha.1.1 e (φ 0) (hma h0) (φ 1) (hma h1)
      (hm h0 h1 one_pos) fun t ht => by
        obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hco ht
        rw [he u hu]
        exact hK _ (hx u hu)
    have hI : MapsTo φ (Icc 0 1) (Icc (φ 0) (φ 1)) := fun u hu =>
      ⟨hm.monotoneOn h0 hu hu.1, hm.monotoneOn hu h1 hu.2⟩
    exact ⟨e', ψ ∘ φ, hc'.trans hc, hm'.comp hm hI, hco'.comp hco hI, hma'.comp hI,
      fun u hu => (he' _ (hI hu)).trans (he u hu)⟩
  support x y hy h := H.support x y hy (hs ⟨h, hK _ hy⟩)
  vertex v hv := by
    obtain ⟨w, hw, -⟩ := ha.2.2 v (hK _ hv)
    exact H.vertex w (hw ▸ hv)

variable [PivotalCategoryB C]

/-- The value of a square changed. -/
theorem exists_replace_square (G : ColouredGraph C orientation univ) {h : ℂ → Cylinder}
    (hd : IsEmbeddedDisc orientation univ h) {w r u l : List (C × Bool)}
    {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))} (H : IsSquareValue G.toGraphData h w r u l c)
    (c' : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))) :
    ∃ G' : ColouredGraph C orientation univ,
      G.AgreeOutside G'.toGraphData (h '' openUnitSquare) ∧
        G'.support \ h '' openUnitSquare ⊆ G.support ∧
          IsSquareValue G'.toGraphData h w r u l c' := by
  obtain ⟨Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv⟩ := H
  obtain ⟨G', v, ha, hv', -⟩ := exists_starReplace G hd hv squareCentre_mem
    (c' ≫ castLine (by simp [eb, er, et, el]))
  have hP := hasLegs_of_hasValue G hd hv isPiece_unitSquare
  have hP' := hasLegs_of_hasValue G' hd hv' isPiece_unitSquare
  rw [← interior_unitSquare]
  exact ⟨G', agreeOutside_interior G G' hP hP' ha, support_sdiff_interior_subset G' G
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)).isClosed hP' hP
    ⟨ha.2, ha.1⟩, Lb, Lr, Lt, Ll, hs, eb, er, et, el, hv'⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- The points off a column. -/
theorem notMem_column {a b x : ℝ} (h : x ∉ Ioo a b) (hb : b ≤ x + 1) (ha : x ≤ a + 1) (y : ℝ) :
    proj ⟨x, y⟩ ∉ column a b := fun ⟨z, hz, e⟩ => by
  have e' : z.re = x := re_eq_of_proj e (hz.2.trans_le hb) (by simp only; linarith [hz.1])
  exact h (e' ▸ hz)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- A rectangle without its sides is in the column between them. -/
theorem patch_subset_column {a b s t : ℝ} (hab : a < b) :
    patch a b s t '' openUnitSquare ⊆ column a b := by
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, ⟨by simp only; nlinarith [hz.1.1], by simp only; nlinarith [hz.1.2]⟩,
    (patch_apply _ _ _ _ _).symm⟩

variable [Preadditive C] {V W : CirclePoints C} {a b : ℝ}

/-- **The value of a net in a column changed** and the rest of the net kept. -/
theorem Net.exists_replace (hC : IsUnitCentral C) (N : Net V W) (hab : a < b) (hb : b < a + 1)
    {Q Q' : List (ℝ × C)} (hQ : IsPart V.points a b Q) (hQ' : IsPart W.points a b Q')
    {w r u l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))}
    (H : IsSquareValue N.toGraphData (patch a b 0 1) w r u l c)
    (c' : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))) :
    ∃ N' : Net V W, N.AgreeOutside N'.toGraphData (column a b) ∧
      N'.support \ column a b ⊆ N.support ∧
        IsSquareValue N'.toGraphData (patch a b 0 1) w r u l c' := by
  obtain ⟨ε, hε, hh⟩ := N.exists_heights hC
  obtain ⟨ε', hε', htop, hbot⟩ := N.exists_isStraight
  obtain ⟨s, hs0, hs⟩ := exists_between (show 0 < min ε (min ε' (1 / 2)) from
    lt_min hε (lt_min hε' one_half_pos))
  obtain ⟨hs1, hs⟩ := lt_min_iff.1 hs
  obtain ⟨hs2, hs3⟩ := lt_min_iff.1 hs
  have hst : s < 1 - s := by linarith
  have hd : IsEmbeddedDisc orientation univ (patch a b s (1 - s)) :=
    isEmbeddedDisc_patch hab hb hst fun _ _ _ _ => trivial
  obtain ⟨G', ha, hs, hG'⟩ := exists_replace_square N.toColouredGraph hd
    (hh hab hb hQ hQ' ⟨by norm_num, hε⟩ ⟨by linarith, by norm_num⟩ ⟨by linarith, hs1⟩
      ⟨by linarith, by linarith⟩ H) c'
  obtain ⟨N', rfl⟩ := N.exists_of_agreeOutside G' (K := patch a b s (1 - s) '' unitSquare)
    (isCompact_unitSquare.image_of_continuousOn (continuousOn_disc hd)) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [patch_apply]
      change s + _ ∈ _
      constructor <;> nlinarith [hz.2.1, hz.2.2])
    (agreeOutside_mono (image_mono openUnitSquare_subset) ⟨ha.2, ha.1⟩)
  have hK : ∀ x ∈ patch a b s (1 - s) '' openUnitSquare, height x ∈ Ioo s (1 - s) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [patch_apply]
    change s + _ ∈ _
    constructor <;> nlinarith [hz.2.1, hz.2.2]
  refine ⟨N', agreeOutside_mono (patch_subset_column hab) ha,
    (sdiff_subset_sdiff_right (patch_subset_column hab)).trans hs, ?_⟩
  have h0 := (hbot 0 s (by norm_num) hs0 hs2).of_agreeOutside hs0.le ha hs
    fun x hx hxK => (hK x hxK).1.not_ge hx.2
  have h1 := (htop (1 - s) 1 (by linarith) (by linarith) (by norm_num)).of_agreeOutside
    (by linarith) ha hs fun x hx hxK => (hK x hxK).2.not_ge hx.1
  exact h1.extend_up N'.toColouredGraph (by linarith) (by linarith) hab hb hQ
    (h0.extend_down N'.toColouredGraph hs0 hst hab hb hQ' hG')

/-- **The value of a column between two strands.** -/
theorem Net.exists_column_of_isBar (N : Net V W) {p q : ℝ} {X Y : C}
    (HX : IsBar N.toGraphData a p X) (HY : IsBar N.toGraphData q b Y) (hap : a < p) (hpq : p ≤ q)
    (hqb : q < b) (hb : b < a + 1) {Q Q' : List (ℝ × C)} (hQ : IsPart V.points a b Q)
    (hQ' : IsPart W.points a b Q') (hp : ∀ x ∈ Q, x.1 ∈ Icc p q) (hp' : ∀ x ∈ Q', x.1 ∈ Icc p q) :
    ∃ c, IsSquareValue N.toGraphData (patch a b 0 1) (downLine Q') [(Y, true)]
      (oppositeLine (downLine Q)) [(X, false)] c := by
  obtain ⟨B, hB, hcol⟩ := N.exists_column (show a < b by linarith) hb
  obtain ⟨a', ⟨ha', hap'⟩, haB⟩ := ((Ioo_infinite hap).sdiff hB).nonempty
  obtain ⟨b', ⟨hb', hbb'⟩, hbB⟩ := ((Ioo_infinite hqb).sdiff hB).nonempty
  have hpart : ∀ {P R : List (ℝ × C)}, IsPart P a b R → (∀ x ∈ R, x.1 ∈ Icc p q) →
      IsPart P a' b' R := fun hR hx =>
    ⟨hR.pairwise, fun x h => ⟨(hR.mem x h).1, by linarith [(hx x h).1], by linarith [(hx x h).2]⟩,
      fun x h m hm => hR.of_mem x h m ⟨by linarith [hm.1], by linarith [hm.2]⟩⟩
  obtain ⟨r, l, c, hc⟩ := hcol a' b' haB hbB ha' (by linarith) hbb' (hpart hQ hp) (hpart hQ' hp')
  obtain ⟨rfl, h₁⟩ := (HX.mono le_rfl ha' hap'.le).extend_left N.toColouredGraph ha'
    (b := b') (by linarith) (by linarith) one_half_pos (by norm_num) hc
  obtain ⟨rfl, h₂⟩ := (HY.mono hb'.le hbb' le_rfl).extend_right N.toColouredGraph (a := a)
    (by linarith) hbb' hb one_half_pos (by norm_num) h₁
  exact ⟨c, h₂⟩

/-- **Nets with given strands across two radii** and given values in the two columns between them,
where all boundary points are in the second column. -/
theorem exists_twoColumns (hC : IsUnitCentral C) {a₁ b₁ a₂ b₂ β : ℝ} (h0 : 0 < a₁) (h₁ : a₁ < b₁)
    (h₁₂ : b₁ < a₂) (h₂ : a₂ < b₂) (hβ : b₂ < β) (hVW : IsBase V W β) {X Y : C}
    (f : 𝟙_ C ⟶ lineObj ([] ++ ([(Y, true)] ++ ([] ++ [(X, false)]))))
    (g : 𝟙_ C ⟶ lineObj (downLine W.points ++ ([(X, true)] ++
      (oppositeLine (downLine V.points) ++ [(Y, false)])))) :
    ∃ N : Net V W, IsBar N.toGraphData a₁ b₁ X ∧ IsBar N.toGraphData a₂ b₂ Y ∧
      IsSquareValue N.toGraphData (patch b₁ a₂ 0 1) [] [(Y, true)] [] [(X, false)] f ∧
        IsSquareValue N.toGraphData (patch b₂ (a₁ + 1) 0 1) (downLine W.points) [(X, true)]
          (oppositeLine (downLine V.points)) [(Y, false)] g := by
  have hβ1 := hVW.lt_one
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (show 0 < min a₁ (min ((a₂ - b₁) / 2) (β - b₂)) from
    lt_min h0 (lt_min (by linarith) (by linarith)))
  obtain ⟨hδ₁, hδ'⟩ := lt_min_iff.1 hδ'
  obtain ⟨hδ₂, hδ₃⟩ := lt_min_iff.1 hδ'
  obtain ⟨N₀, HX, HY⟩ := exists_twoBars (V := V) (W := W) (a₁ := a₁ - δ) (b₁ := b₁ + δ)
    (a₂ := a₂ - δ) (b₂ := b₂ + δ) (by linarith) (by linarith) (by linarith) (by linarith)
    ⟨by linarith, by linarith, fun x hx => by linarith [hVW.top x hx],
      fun x hx => by linarith [hVW.bottom x hx]⟩ X Y
  have nil : ∀ (P : CirclePoints C), (∀ x ∈ P.points, β < x.1) → IsPart P.points b₁ a₂ [] :=
    fun P hP => isPart_nil (by linarith) fun x hx => by linarith [hP x hx]
  have all : ∀ (P : CirclePoints C), (∀ x ∈ P.points, β < x.1) →
      IsPart P.points b₂ (a₁ + 1) P.points := fun P hP =>
    ⟨P.pairwise, fun x hx => ⟨hx, by linarith [hP x hx], by linarith [(P.mem x hx).2]⟩,
      fun x hx m hm => ⟨by
        have h1 : (m : ℝ) < 1 := by linarith [hm.2, hP x hx]
        have h2 : (-1 : ℝ) < m := by linarith [hm.1, (P.mem x hx).2]
        norm_cast at h1 h2
        omega, hx⟩⟩
  -- the first column
  obtain ⟨c, hc⟩ := N₀.exists_column_of_isBar (a := b₁) (b := a₂) (p := b₁ + δ) (q := a₂ - δ)
    (HX.mono (by linarith) (by linarith) le_rfl) (HY.mono le_rfl (by linarith) (by linarith))
    (by linarith) (by linarith) (by linarith) (by linarith) (nil V hVW.top) (nil W hVW.bottom)
    (by simp) (by simp)
  obtain ⟨N₁, ha, hs, hf⟩ := N₀.exists_replace hC h₁₂ (by linarith) (nil V hVW.top)
    (nil W hVW.bottom) hc f
  have HX₁ := (HX.mono le_rfl (by linarith) (show b₁ ≤ b₁ + δ by linarith)).of_agreeOutside
    (by linarith) ha hs fun x hx => notMem_column (fun h => by linarith [h.1, hx.2])
      (by linarith [hx.1]) (by linarith [hx.2])
  have HY₁ := (HY.mono (show a₂ - δ ≤ a₂ by linarith) (by linarith) le_rfl).of_agreeOutside
    (by linarith) ha hs fun x hx => notMem_column (fun h => by linarith [h.2, hx.1])
      (by linarith [hx.1]) (by linarith [hx.2])
  -- the second column
  obtain ⟨c', hc'⟩ := N₁.exists_column_of_isBar (a := b₂) (b := a₁ + 1) (p := b₂ + δ)
    (q := a₁ - δ + 1) (HY₁.mono (by linarith) (by linarith) le_rfl)
    (HX₁.add_one.mono le_rfl (by linarith) (by linarith))
    (by linarith) (by linarith) (by linarith) (by linarith) (all V hVW.top) (all W hVW.bottom)
    (fun x hx => ⟨by linarith [hVW.top x hx], by linarith [(V.mem x hx).2]⟩)
    (fun x hx => ⟨by linarith [hVW.bottom x hx], by linarith [(W.mem x hx).2]⟩)
  obtain ⟨N₂, ha', hs', hg⟩ := N₁.exists_replace hC (by linarith) (by linarith) (all V hVW.top)
    (all W hVW.bottom) hc' g
  refine ⟨N₂, (HX₁.mono (by linarith) h₁ le_rfl).of_agreeOutside h₁.le ha' hs' fun x hx =>
      notMem_column (fun h => by linarith [h.1, hx.2]) (by linarith [hx.1]) (by linarith [hx.2]),
    (HY₁.mono le_rfl h₂ (by linarith)).of_agreeOutside h₂.le ha' hs' fun x hx =>
      notMem_column (fun h => by linarith [h.1, hx.2]) (by linarith [hx.1]) (by linarith [hx.2]),
    hf.of_agreeOutside N₂.toColouredGraph (isOpen_column a₁ b₂).isClosed_compl
      (agreeOutside_mono ?_ ha') ?_, hg⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact notMem_column (fun h => by linarith [h.2, hz.1]) (by linarith [hz.1])
      (by linarith [hz.2]) z.im
  · refine disjoint_compl_right_iff_subset.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, ⟨by simp only; nlinarith [hz.1.1], by simp only; nlinarith [hz.1.2]⟩,
      (patch_apply _ _ _ _ _).symm⟩

end FurtherTheorems.AnnularNets
