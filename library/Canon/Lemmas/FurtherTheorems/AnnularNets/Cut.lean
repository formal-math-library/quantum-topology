import Canon.Lemmas.FurtherTheorems.AnnularNets.Agreement
import Canon.Lemmas.FurtherTheorems.AnnularNets.Bundling

/-!
# Nets with one strand across a radius and their value off it

A net on the annulus with one strand between two angles before all boundary points has a value in
the rest of the annulus. This value determines the class of the net.

## Main definitions and results

* `FurtherTheorems.AnnularNets.IsCut`: the strand and the value.
* `FurtherTheorems.AnnularNets.Net.exists_isCut`: the value exists.
* `FurtherTheorems.AnnularNets.sum_mk_eq_zero_of_isCut`: it determines the class.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set Topology
open BordismPresentation.StringNet BordismPresentation.StringNets

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {V W : CirclePoints C} {a b : ℝ} {X : C}

/-- The net has one strand coloured `X` between the angles `a` and `b` and the value `c` in the rest
of the annulus. -/
structure IsCut (G : Net V W) (a b : ℝ) (X : C) (c : 𝟙_ C ⟶ lineObj (downLine W.points ++
    ([(X, true)] ++ (oppositeLine (downLine V.points) ++ [(X, false)])))) : Prop where
  /-- The strand. -/
  bar : IsBar G.toGraphData a b X
  /-- The value. -/
  value : IsSquareValue G.toGraphData (patch b (a + 1) 0 1) (downLine W.points) [(X, true)]
    (oppositeLine (downLine V.points)) [(X, false)] c

omit [PivotalCategoryB C] in
/-- The boundary points of a net with one strand between two angles are in the rest. -/
theorem IsBar.isPart {G : Net V W} (H : IsBar G.toGraphData a b X) (hab : a < b)
    (hVW : IsBase V W b) :
    IsPart V.points b (a + 1) V.points ∧ IsPart W.points b (a + 1) W.points := by
  have key : ∀ (P : CirclePoints C) (y : ℝ), y ≠ 1 / 2 → (∀ x ∈ P.points, b < x.1) →
      (∀ x ∈ P.points, proj ⟨x.1, y⟩ ∈ G.support) → IsPart P.points b (a + 1) P.points := by
    intro P y hy hP hs
    have hlt : ∀ x ∈ P.points, x.1 < a + 1 := fun x hx => by
      by_contra hle
      refine hy (H.support (x.1 - 1) ⟨by linarith, by linarith [(P.mem x hx).2, hVW.pos]⟩ y ?_)
      have e : proj ⟨x.1 - 1, y⟩ = proj ⟨x.1, y⟩ := proj_eq_iff.2 ⟨⟨-1, by simp⟩, rfl⟩
      exact e ▸ hs x hx
    refine ⟨P.pairwise, fun x hx => ⟨hx, hP x hx, hlt x hx⟩, fun p hp m hm => ?_⟩
    have h1 : (-1 : ℝ) < m := by linarith [hm.1, hlt p hp]
    have h2 : (m : ℝ) < 1 := by linarith [hm.2, hP p hp]
    norm_cast at h1 h2
    exact ⟨by omega, hp⟩
  exact ⟨key V 1 (by norm_num) hVW.top fun x hx => G.top_mem_support hx,
    key W 0 (by norm_num) hVW.bottom fun x hx => G.bottom_mem_support hx⟩

/-- **A net with one strand across a radius has a value in the rest** of the annulus. -/
theorem Net.exists_isCut (G : Net V W) {a' b' : ℝ} (H : IsBar G.toGraphData a' b' X)
    (hVW : IsBase V W b') (h0 : 0 < b) (ha : a' < a) (hab : a < b) (hb : b < b') (hb1 : b < a + 1) :
    ∃ c, IsCut G a b X c := by
  obtain ⟨B, hB, hcol⟩ := G.exists_column hb1 (by linarith)
  obtain ⟨u, ⟨hbu, hu⟩, huB⟩ := ((Ioo_infinite (lt_min hb hb1)).sdiff hB).nonempty
  obtain ⟨hub, hua⟩ := lt_min_iff.1 hu
  obtain ⟨v, ⟨hv, hva⟩, hvB⟩ := ((Ioo_infinite
    (max_lt (by linarith : a' + 1 < a + 1) hua)).sdiff hB).nonempty
  obtain ⟨hva', huv⟩ := max_lt_iff.1 hv
  obtain ⟨hV, hW⟩ := (H.mono (a' := v - 1) (b' := u) (by linarith) (by linarith) hub.le).isPart
    (by linarith) (hVW.of_lt (by linarith) hub)
  rw [sub_add_cancel] at hV hW
  obtain ⟨r, l, c, hc⟩ := hcol u v huB hvB hbu huv hva hV hW
  obtain ⟨rfl, h₁⟩ := (H.mono (a' := b) (b' := u) (by linarith) hbu hub.le).extend_left
    G.toColouredGraph hbu huv (by linarith) (by norm_num) (by norm_num) hc
  have H' := (H.mono (a' := v - 1) (b' := a) (by linarith) (by linarith) (by linarith)).add_one
  rw [sub_add_cancel] at H'
  obtain ⟨rfl, h₂⟩ := H'.extend_right G.toColouredGraph (by linarith) hva (by linarith)
    (by norm_num) (by norm_num) h₁
  exact ⟨c, H.mono ha.le hab hb.le, h₂⟩

/-- **The value off the strand determines the class**: linear relations between the values of nets
with strands of one colour between the same angles hold between their classes. -/
theorem sum_mk_eq_zero_of_isCut (k : Type w) [Field k] [Linear k C] (hC : IsUnitCentral C)
    (hab : a < b) (hb : b < a + 1) (hVW : IsBase V W b) {n : ℕ} (q : Fin n → k)
    (G : Fin n → Net V W) {c : Fin n → (𝟙_ C ⟶ lineObj (downLine W.points ++
      ([(X, true)] ++ (oppositeLine (downLine V.points) ++ [(X, false)]))))}
    (hG : ∀ i, IsCut (G i) a b X (c i)) (h : ∑ i, q i • c i = 0) :
    ∑ i, q i • NetHom.mk k (G i) = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with he | ⟨⟨i₀⟩⟩
  · exact Fintype.sum_empty _
  choose ε hε hheight using fun i => (G i).exists_heights hC
  choose ε' hε' hagree using fun i => (G i).agree
  obtain ⟨δ, ⟨hδ0, hδ2⟩, hδ⟩ : ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ i, δ < ε i ∧ δ < ε' i :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT one_half_pos) (Filter.eventually_all.2 fun i =>
      Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_min (hε i) (hε' i)))
        fun _ h => lt_min_iff.1 h.2)).exists
  obtain ⟨a', ha', hab'⟩ := exists_between hab
  obtain ⟨b', hb', hbb'⟩ := exists_between hab'
  have hd : IsEmbeddedDisc orientation {x | height x ∈ Ioo 0 1}
      (patch b' (a' + 1) (δ / 2) (1 - δ / 2)) :=
    isEmbeddedDisc_patch (by linarith) (by linarith) (by linarith) fun _ _ y hy =>
      ⟨show 0 < y by linarith [hy.1], show y < 1 by linarith [hy.2]⟩
  have hval : ∀ i, IsSquareValue (G i).toGraphData (patch b' (a' + 1) (δ / 2) (1 - δ / 2))
      (downLine W.points) [(X, true)] (oppositeLine (downLine V.points)) [(X, false)] (c i) := by
    intro i
    obtain ⟨hV, hW⟩ := (hG i).bar.isPart hab hVW
    have H := hheight i hb (by linarith) hV hW ⟨by norm_num, hε i⟩
      ⟨by linarith [hε i], by norm_num⟩ (show δ / 2 ∈ Ioo (-1) (ε i) from
        ⟨by linarith, by linarith [(hδ i).1]⟩) (show 1 - δ / 2 ∈ Ioo (1 - ε i) 2 from
          ⟨by linarith [(hδ i).1], by linarith⟩) (hG i).value
    have H₁ := (((hG i).bar.mono (a' := b') (b' := b) (by linarith) hbb' le_rfl).extend_left
      (G i).toColouredGraph hbb' hb (by linarith) (by linarith) (by linarith) H).2
    exact ((((hG i).bar.mono (a' := a) (b' := a') le_rfl ha' hab'.le).add_one).extend_right
      (G i).toColouredGraph (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
        H₁).2
  have hag : ∀ i j, (G i).AgreeOutside (G j).toGraphData
      ((column a b)ᶜ ∩ {x | height x ∈ Icc δ (1 - δ)}) := fun i j =>
    agreeOutside_inter (G i).toColouredGraph (G j).toColouredGraph
      (isOpen_column a b).isClosed_compl (isClosed_Icc.preimage continuous_snd)
      ((hG i).bar.agreeOutside (hG j).bar)
      (AgreeOutside.trans (agreeOutside_mono (fun x hx => ⟨by linarith [hx.1, (hδ i).2],
        by linarith [hx.2, (hδ i).2]⟩) (hagree i)) (agreeOutside_mono (fun x hx =>
          ⟨by linarith [hx.1, (hδ j).2], by linarith [hx.2, (hδ j).2]⟩)
            ⟨(hagree j).2, (hagree j).1⟩))
  have hK : IsClosed ((column a b)ᶜ ∩ {x | height x ∈ Icc δ (1 - δ)}) :=
    (isOpen_column a b).isClosed_compl.inter (isClosed_Icc.preimage continuous_snd)
  have hsub : (column a b)ᶜ ∩ {x | height x ∈ Icc δ (1 - δ)} ⊆
      patch b' (a' + 1) (δ / 2) (1 - δ / 2) '' openUnitSquare := by
    rintro x ⟨hx, hxh⟩
    obtain ⟨z, rfl⟩ := surjective_proj x
    obtain ⟨x, hx0, hx1, e⟩ : ∃ x : ℝ, b ≤ x ∧ x < b + 1 ∧ proj ⟨x, z.im⟩ = proj z :=
      ⟨z.re - ⌊z.re - b⌋, by linarith [Int.floor_le (z.re - b)],
        by linarith [Int.lt_floor_add_one (z.re - b)],
        proj_eq_iff.2 ⟨⟨-⌊z.re - b⌋, by push_cast; ring⟩, rfl⟩⟩
    have hxa : x ≤ a + 1 := by
      by_contra hlt
      refine hx ⟨⟨x - 1, z.im⟩, ⟨by simp only; linarith, by simp only; linarith⟩, e ▸ ?_⟩
      exact proj_eq_iff.2 ⟨⟨-1, by simp⟩, rfl⟩
    have hzh : z.im ∈ Icc δ (1 - δ) := hxh
    exact e ▸ proj_mem_patch ⟨by linarith, by linarith⟩ ⟨by linarith [hzh.1], by linarith [hzh.2]⟩
  have hfr : Disjoint (patch b' (a' + 1) (δ / 2) (1 - δ / 2) '' frontier unitSquare)
      ((column a b)ᶜ ∩ {x | height x ∈ Icc δ (1 - δ)}) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzK
    obtain ⟨w, hw, hwz⟩ := hsub hzK
    obtain ⟨h1, h2⟩ := frontier_unitSquare_subset hz
    exact h2 (hd.injOn (openUnitSquare_subset hw) h1 hwz ▸ hw)
  obtain ⟨L, e, hL⟩ := exists_common_legs hC (hd.mono (subset_univ _))
    (fun i => (G i).toColouredGraph) hK hfr hag hval i₀
  refine NetHom.sum_smul_mk_eq_zero k q G hd hL (fun i j => agreeOutside_mono
    (hsub.trans (image_mono openUnitSquare_subset)) (hag i j)) ?_
  simp only [← Linear.smul_comp, ← Preadditive.sum_comp, h, Limits.zero_comp]

end FurtherTheorems.AnnularNets
