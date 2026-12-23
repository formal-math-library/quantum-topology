/-
Webs drawn with segments in which one sees the same colours as in a web drawn by layers.
-/
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.SegmentEnds
import Canon.Lemmas.FoamCategories.Sl2.DrawnWebs.WebSegments
import Canon.Lemmas.Skein.Spider.Drawing.View

/-!
# Seeing the same colours

A homeomorphism that carries the points of a web drawn with segments onto those of a web drawn by
layers carries thicknesses and directions if one sees the same colours from corresponding points.

* `FoamCat.Sl2.exists_index_of_mem_strands`: the straight strands consist of segments.
* `FoamCat.Sl2.isCarried_of_sees`: **thicknesses and directions are carried with the colours.**
-/

open Set Filter Topology Skein Skein.WebDrawing Skein.PlanarWebSignature

noncomputable section

namespace FoamCat.Sl2

variable {s t : List webSignature.Colour} {d : List webSignature.Layer}

/-- The label of a strand of a word. -/
theorem getD_wordLabels {u : List webSignature.Colour} {i : ℕ} {c : webSignature.Colour}
    (h : u[i]? = some c) : (wordLabels u).getD i 0 = c.1 := by
  rw [List.getD_eq_getElem?_getD]
  exact congrArg (Option.getD · 0) (List.getElem?_map.trans (congrArg (Option.map Subtype.val) h))

/-- A straight strand consists of segments with its colour. -/
theorem exists_index_of_mem_strands (hd : webSignature.IsWeb s t d)
    {T : ℂ × ℂ × webSignature.Colour} (hT : T ∈ strands d) {w : ℂ} (hw : w ∈ segment ℝ T.1 T.2.1) :
    ∃ g : (webSegments s d).Index, strandColour s d g.1.1 g.1.2.1 = T.2.2.1 ∧
      (w.re, w.im) ∈ (webSegments s d).carrier g := by
  obtain ⟨j, x, hx, h⟩ := mem_strands_iff.1 hT
  obtain ⟨p, q, c⟩ := T
  dsimp only at h hw ⊢
  rw [← mem_segment_translate ℝ (-((2 * (j + 1) - 2 * d.length) * Complex.I)), neg_add_eq_sub,
    neg_add_eq_sub, neg_add_eq_sub] at hw
  have hre : (w - (2 * (j + 1) - 2 * d.length) * Complex.I).re = w.re := by simp
  have him : (w - (2 * (j + 1) - 2 * d.length) * Complex.I).im =
      w.im - 2 * (j + 1 - d.length) := by
    simp
    ring
  obtain ⟨y, hy⟩ : ∃ y, y = w.im - 2 * (j + 1 - d.length) := ⟨_, rfl⟩
  have hlow {i : ℕ} (hi : (x.1 ++ x.2.1.dom ++ x.2.2)[i]? = some c) (h0 : -2 ≤ y) (h1 : y ≤ -1)
      (h : w.re = (-1 - y) * i + (y + 2) * middle x.1.length x.2.1.dom.length x.2.1.cod.length i) :
      ∃ g : (webSegments s d).Index, strandColour s d g.1.1 g.1.2.1 = c.1 ∧
        (w.re, w.im) ∈ (webSegments s d).carrier g := by
    have h₁ : strandColour s d j i = c.1 := by
      rw [(strandColour_layer hd hx).1, getD_wordLabels hi]
    refine ⟨⟨(j, i, true), by rw [h₁]; exact c.2.1⟩, h₁, mem_carrier_webSegments.2
      ⟨y + 2, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩⟩
    · rw [h]
      simp only [halfStrand, layerMiddle, layerShape_natCast hx]
      ring
    · simp only [halfStrand, cond_true, hy]
      push_cast
      ring
  have hup {i : ℕ} (hi : (x.1 ++ x.2.1.cod ++ x.2.2)[i]? = some c) (h0 : -1 ≤ y) (h1 : y ≤ 0)
      (h : w.re = (y + 1) * i - y * middle x.1.length x.2.1.cod.length x.2.1.dom.length i) :
      ∃ g : (webSegments s d).Index, strandColour s d g.1.1 g.1.2.1 = c.1 ∧
        (w.re, w.im) ∈ (webSegments s d).carrier g := by
    have h₁ : strandColour s d (j + 1) i = c.1 := by
      rw [(strandColour_layer hd hx).2, getD_wordLabels hi]
    refine ⟨⟨(j + 1, i, false), by rw [h₁]; exact c.2.1⟩, h₁, mem_carrier_webSegments.2
      ⟨-y, ⟨by linarith, by linarith⟩, Prod.ext ?_ ?_⟩⟩
    · rw [h]
      simp only [halfStrand, layerMiddle, add_sub_cancel_right, layerShape_natCast hx]
      ring
    · simp only [halfStrand, cond_false, hy]
      push_cast
      ring
  have hl {m n i : ℕ} (h : i < x.1.length) : middle x.1.length m n i = i := if_pos h
  have hm {m n i : ℕ} (h : i < m) :
      middle x.1.length m n (x.1.length + i) = x.1.length + (m + n - 1) / 2 := by
    rw [middle, if_neg (by omega), if_pos (by omega)]
  have hr {m n i : ℕ} :
      middle x.1.length m n (x.1.length + m + i) = (x.1.length + m + i : ℕ) + (n - m) / 2 := by
    rw [middle, if_neg (by omega), if_neg (by omega)]
  have hP : (piecePoint x).im = -1 ∧ (piecePoint x).re =
      x.1.length + (x.2.1.dom.length + x.2.1.cod.length - 1) / 2 := by
    simp [piecePoint]
  obtain ⟨i, c', h⟩ := h
  simp only [Prod.mk.injEq] at h
  rcases h with ⟨hi, e₁, e₂, rfl⟩ | ⟨hi, e₁, e₂, rfl⟩ | ⟨hi, e₁, e₂, rfl⟩ | ⟨hi, e₁, e₂, rfl⟩ <;>
    have hi' := (List.getElem?_eq_some_iff.1 hi).1 <;>
    rw [e₁, e₂, PlanarWebSignature.mem_segment_iff (by simp [hP]), hre, him, ← hy] at hw <;>
    simp [hP] at hw
  · have g (u v : List webSignature.Colour) : (x.1 ++ u ++ v)[i]? = some c := by
      rwa [List.append_assoc, List.getElem?_append_left hi']
    rcases le_total y (-1) with h | h
    · exact hlow (g _ _) hw.1 h (by rw [hl hi']; linarith [hw.2.2])
    · exact hup (g _ _) h hw.2.1 (by rw [hl hi']; linarith [hw.2.2])
  · have g (u : List webSignature.Colour) :
        (x.1 ++ u ++ x.2.2)[x.1.length + u.length + i]? = some c := by
      rwa [List.getElem?_append_right (by simp), List.length_append, Nat.add_sub_cancel_left]
    rcases le_total y (-1) with h | h
    · refine hlow (g _) hw.1 h ?_
      rw [hr]
      push_cast
      linarith [hw.2.2]
    · refine hup (g _) h hw.2.1 ?_
      rw [hr]
      push_cast
      linarith [hw.2.2]
  · have g : (x.1 ++ x.2.1.dom ++ x.2.2)[x.1.length + i]? = some c := by
      rwa [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hi']
    refine hlow g hw.1 hw.2.1 ?_
    rw [hm hi']
    push_cast
    linarith [hw.2.2]
  · have g : (x.1 ++ x.2.1.cod ++ x.2.2)[x.1.length + i]? = some c := by
      rwa [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
        List.getElem?_append_left hi']
    refine hup g hw.1 hw.2.1 ?_
    rw [hm hi']
    push_cast
    linarith [hw.2.2]

/-- The direction of a segment is that of its colour: down if it is positive. -/
theorem snd_point_sub (f : (webSegments s d).Index) (u v : ℝ) :
    ((webSegments s d).point f v).2 - ((webSegments s d).point f u).2 =
      if 0 < strandColour s d f.1.1 f.1.2.1 then u - v else v - u := by
  rw [point_webSegments, point_webSegments]
  by_cases h : 0 < strandColour s d f.1.1 f.1.2.1 <;> cases hρ : f.1.2.2 <;>
    (simp [halfStrand, h, hρ]; try ring)

variable (s d) in
/-- When one looks from `z` at `w` one sees an edge of the drawn web whose colour, read from `z`, is
`c`. -/
def Sees (z w : ℂ) (c : ℤ) : Prop :=
  ∃ g : (webSegments s d).Index, (w.re, w.im) ∈ (webSegments s d).carrier g ∧
    (z.im < w.im ∧ strandColour s d g.1.1 g.1.2.1 = c ∨
      w.im < z.im ∧ strandColour s d g.1.1 g.1.2.1 = -c)

/-- The colours that one sees between the ends of a web. -/
theorem sees_of_mem_view (hd : webSignature.IsWeb s t d) {z w : ℂ} {c : webSignature.Colour}
    (h : .inl c ∈ view d z w) : Sees s d z w c.1 := by
  rcases h with ⟨T, hT, -, hw, h⟩ | ⟨_, _, _, _, h, -⟩
  · obtain ⟨g, hg, hgw⟩ := exists_index_of_mem_strands hd hT hw
    refine ⟨g, hgw, h.imp (And.imp_right fun h => ?_) (And.imp_right fun h => ?_)⟩
    · rw [hg, Sum.inl_injective h]
    · rw [hg, Sum.inl_injective h]
      exact (neg_neg _).symm
  · simp at h

/-- The colours that one sees at the straight ends. -/
theorem exists_carrier_of_ray (hd : webSignature.IsWeb s t d) {w : ℂ} {k : ℕ}
    {c : webSignature.Colour} (hk : w.re = k)
    (h : 0 < w.im ∧ t[k]? = some c ∨ w.im < -(2 * d.length) ∧ s[k]? = some c) :
    ∃ g : (webSegments s d).Index, (w.re, w.im) ∈ (webSegments s d).carrier g ∧
      strandColour s d g.1.1 g.1.2.1 = c.1 := by
  have hw : w ∈ planeDrawing s t d := by
    rcases h with ⟨h₀, h⟩ | ⟨h₀, h⟩
    exacts [.inr (.inl ⟨h₀.le, k, (List.getElem?_eq_some_iff.1 h).1, hk⟩),
      .inr (.inr ⟨h₀.le, k, (List.getElem?_eq_some_iff.1 h).1, hk⟩)]
  obtain ⟨g, hg⟩ := mem_iUnion.1 ((mem_planeDrawing_iff_mem_support hd).1 hw)
  refine ⟨g, hg, ?_⟩
  obtain ⟨y, ⟨hy₀, hy₁⟩, hy'⟩ := mem_carrier_webSegments.1 hg
  obtain ⟨⟨L, i, σ⟩, hg'⟩ := g
  have h₁ := congrArg Prod.fst hy'
  have h₂ := congrArg Prod.snd hy'
  simp only [halfStrand] at h₁ h₂ ⊢
  -- there is no layer at this height
  have hL : (0 < w.im ∧ (d.length : ℤ) ≤ L ∨ w.im < -(2 * d.length) ∧ L ≤ 0) ∧
      layerMiddle d L i σ = i := by
    have key {N M : ℤ} (h : (N : ℝ) < M + 1) : N ≤ M := Int.lt_add_one_iff.1 (by exact_mod_cast h)
    have h' : 0 < w.im ∨ w.im < -(2 * d.length) := h.imp And.left And.left
    cases σ <;> simp only [cond_true, cond_false] at h₂
    · have h₃ : 0 < w.im ∧ (d.length + 1 : ℤ) ≤ L ∨ w.im < -(2 * d.length) ∧ L ≤ 0 :=
        h'.imp (fun h => ⟨h, key (by push_cast; linarith)⟩)
          fun h => ⟨h, key (by push_cast; linarith)⟩
      refine ⟨h₃.imp_left fun h => ⟨h.1, by omega⟩, ?_⟩
      simp only [layerMiddle, layerShape_eq_zero (d := d) (L := L - 1) (by omega), Prod.fst_zero,
        Prod.snd_zero, middle_zero]
    · have h₃ : 0 < w.im ∧ (d.length : ℤ) ≤ L ∨ w.im < -(2 * d.length) ∧ L ≤ -1 :=
        h'.imp (fun h => ⟨h, key (by push_cast; linarith)⟩)
          fun h => ⟨h, key (by push_cast; linarith)⟩
      refine ⟨h₃.imp_right fun h => ⟨h.1, by omega⟩, ?_⟩
      simp only [layerMiddle, layerShape_eq_zero (d := d) (L := L) (by omega), Prod.fst_zero,
        Prod.snd_zero, middle_zero]
  rw [hL.2, hk] at h₁
  obtain rfl : i = k := by
    have : (i : ℝ) = k := by linarith
    exact_mod_cast this
  have hn : (0 : ℝ) ≤ d.length := Nat.cast_nonneg _
  rcases h with ⟨h₀, h⟩ | ⟨h₀, h⟩
  · rw [strandColour_of_ge hd (hL.1.resolve_right fun h' => by linarith [h'.1]).2,
      getD_wordLabels h]
  · rw [strandColour_of_nonpos (hL.1.resolve_left fun h' => by linarith [h'.1]).2,
      getD_wordLabels h]

/-- **Thicknesses and directions are carried with the colours.** Let `ψ` carry the points of the
segments `S` onto those of the drawn web. If one sees the colour of a segment, read in its
direction, from each of its images to the next ones, then `ψ` carries thicknesses and directions. -/
theorem isCarried_of_sees {S : ThickSegments} (hS : S.IsEmbedded) (hd : webSignature.IsWeb s t d)
    {ψ : (ℝ × ℝ) ≃ₜ ℂ} (hψ : ∀ z, ψ z ∈ planeDrawing s t d ↔ z ∈ S.support)
    (hsee : ∀ e, ∀ u ∈ Ioo (0 : ℝ) 1, (∀ N : ℤ, (ψ (S.point e u)).im ≠ N) →
      ∃ᶠ v in 𝓝[>] u, Sees s d (ψ (S.point e u)) (ψ (S.point e v)) (-S.thickness e)) :
    IsCarried (ψ.trans Complex.equivRealProdCLM.toHomeomorph) S (webSegments s d) := by
  have hS' := isEmbedded_webSegments s d
  refine isCarried_of_follows hS hS' (fun z => ?_) fun e f σ a b ha hab hb hf => ?_
  · rw [← hψ z, mem_planeDrawing_iff_mem_support hd]
    rfl
  have hu : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  generalize (a + b) / 2 = u at *
  obtain ⟨τ, -, hτ, hσ⟩ := hf
  have hτ' {v : ℝ} (hv : v ∈ Ioo a b) : τ v ∈ Ioo (0 : ℝ) 1 := by
    have ha := left_mem_Icc.2 hab.le
    have hb := right_mem_Icc.2 hab.le
    have hv' := Ioo_subset_Icc_self hv
    cases σ
    · have hσ : StrictAntiOn τ (Icc a b) := hσ
      exact ⟨(hτ b hb).1.1.trans_lt (hσ hv' hb hv.2), (hσ ha hv' hv.1).trans_le (hτ a ha).1.2⟩
    · have hσ : StrictMonoOn τ (Icc a b) := hσ
      exact ⟨(hτ a ha).1.1.trans_lt (hσ ha hv' hv.1), (hσ hv' hb hv.2).trans_le (hτ b hb).1.2⟩
  have hua := Ioo_subset_Icc_self hu
  obtain ⟨v, ⟨g, hgw, h⟩, huv, hvb⟩ := ((hsee e u ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩ fun N =>
    (congrArg Prod.snd (hτ u hua).2).symm.trans_ne (snd_point_ne_intCast (hτ' hu) N)).and_eventually
      (Ioo_mem_nhdsGT hu.2)).exists
  have hva : v ∈ Ioo a b := ⟨hu.1.trans huv, hvb⟩
  obtain rfl : g = f := hS'.eq_of_point_mem (hτ' hva) (by
    rw [(hτ v (Ioo_subset_Icc_self hva)).2]
    exact hgw)
  have him := snd_point_sub g (τ u) (τ v)
  rw [(hτ u hua).2, (hτ v (Ioo_subset_Icc_self hva)).2] at him
  change (ψ (S.point e v)).im - (ψ (S.point e u)).im = _ at him
  have hk : (webSegments s d).thickness g = (strandColour s d g.1.1 g.1.2.1).natAbs := rfl
  have hne := g.2
  obtain ⟨hT, hlt⟩ : (webSegments s d).thickness g = S.thickness e ∧ τ u < τ v := by
    rw [hk]
    rcases h with ⟨h₁, h⟩ | ⟨h₁, h⟩
    · rw [h, if_neg (by omega)] at him
      rw [h, Int.natAbs_neg, Int.natAbs_natCast]
      exact ⟨rfl, by linarith⟩
    · rw [neg_neg] at h
      rw [h, if_pos (by omega)] at him
      rw [h, Int.natAbs_natCast]
      exact ⟨rfl, by linarith⟩
  refine ⟨hT, ?_⟩
  cases σ
  · exact absurd ((show StrictAntiOn τ (Icc a b) from hσ) hua (Ioo_subset_Icc_self hva) huv)
      hlt.not_gt
  · rfl

end FoamCat.Sl2
