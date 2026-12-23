import Canon.Lemmas.FurtherTheorems.AnnularNets.Columns

/-!
# The heights of the ends of a column

Near the two circles of the boundary a net consists of vertical strands. So the value of a column
does not change when its bottom and its top are moved there.

## Main results

* `FurtherTheorems.AnnularNets.vGlue_parallel_left`, `vGlue_parallel_right`: parallel strands below
  and above a rectangle.
* `FurtherTheorems.AnnularNets.IsStraight.extend_down`, `IsStraight.extend_up`: a rectangle made
  longer through vertical strands.
* `FurtherTheorems.AnnularNets.Net.exists_heights`: the value of a column between other heights.
-/

namespace FurtherTheorems.AnnularNets

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

omit [PivotalCategoryB C] in
/-- A value followed by the same morphism inside two spellings of one word. -/
theorem comp_inWord_heq {L M M' P P' W X Y : List (C × Bool)} (eP : P = P') (eM : M = M')
    (k : L = P ++ (X ++ W)) (h : M = P ++ (Y ++ W)) (k' : L = P' ++ (X ++ W))
    (h' : M' = P' ++ (Y ++ W)) (x : 𝟙_ C ⟶ lineObj L) (f : lineObj X ⟶ lineObj Y) :
    HEq (x ≫ inWord (o := lineLetter) P W k h f) (x ≫ inWord (o := lineLetter) P' W k' h' f) := by
  subst eP eM
  rfl

/-- Parallel strands below a rectangle do not change its value. -/
theorem vGlue_parallel_left {T X' r t l : List (C × Bool)}
    (eX : X' = oppositeLine (oppositeLine T))
    (e : revFlip opposite (oppositeLine T) ++ oppositeLine T = T ++ ([] ++ (oppositeLine T ++ [])))
    (c : 𝟙_ C ⟶ lineObj (X' ++ (r ++ (t ++ l)))) :
    HEq (vGlue eX (linePairing.cup (oppositeLine T) ≫ castLine e) c) c := by
  have eT : T = revFlip opposite (oppositeLine T) := (linePairing.revFlip_revFlip' T).symm
  have eL : X' ++ (r ++ (t ++ l)) = revFlip opposite (oppositeLine T) ++ (r ++ (t ++ l)) := by
    rw [eX]
    rfl
  have key := linePairing.unbend_bend (X := oppositeLine T) (V := r ++ (t ++ l)) eL c
  rw [vGlue, Category.assoc, castLine_eq, castIso_comp_inWord]
  refine (comp_inWord_heq (by rw [List.append_nil]; exact eT) ?_ _ _ _ _ _ _).trans
    ((heq_of_eq key).trans (comp_castLine_heq c eL))
  rw [← eT]
  simp

/-- Parallel strands above a rectangle do not change its value. -/
theorem vGlue_parallel_right {T X b r l : List (C × Bool)} (eX : T = oppositeLine X)
    (e : revFlip opposite (oppositeLine T) ++ oppositeLine T = T ++ ([] ++ (oppositeLine T ++ [])))
    (c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (X ++ l)))) :
    HEq (vGlue eX c (linePairing.cup (oppositeLine T) ≫ castLine e)) c := by
  have eT : oppositeLine T = X := by rw [eX]; exact linePairing.revFlip_revFlip' X
  rw [vGlue, castLine_eq, LetterPairing.bend_castIso,
    LetterPairing.bend_target _ (V' := oppositeLine T) (by simp) _ (by rw [eT]),
    LetterPairing.bend_cup' _ eT.symm, Autonomous.castIso_hom_trans,
    inWord_castIso _ _ _ _ (by simp [eT])]
  exact comp_castLine_heq c (by simp [eT])

/-- A value of a square for equal lines. -/
theorem isSquareValue_congr {S : Type s} {G : GraphData C S} {h : ℂ → S}
    {b r t l b' r' t' l' : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (b ++ (r ++ (t ++ l)))}
    {c' : 𝟙_ C ⟶ lineObj (b' ++ (r' ++ (t' ++ l')))} (H : IsSquareValue G h b r t l c)
    (eb : b = b') (er : r = r') (et : t = t') (el : l = l') (ec : HEq c c') :
    IsSquareValue G h b' r' t' l' c' := by
  subst eb er et el
  obtain rfl := eq_of_heq ec
  exact H

variable (G : ColouredGraph C orientation univ) {P Q : List (ℝ × C)} {a b s t p : ℝ}
  {w r t' l : List (C × Bool)} {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (t' ++ l)))}

/-- The bottom of a rectangle moved down through vertical strands. -/
theorem IsStraight.extend_down (H : IsStraight G.toGraphData P s p) (hsp : s < p) (hpt : p < t)
    (hab : a < b) (hb : b < a + 1) (hQ : IsPart P a b Q)
    (hc : IsSquareValue G.toGraphData (patch a b p t) w r t' l c) :
    IsSquareValue G.toGraphData (patch a b s t) w r t' l c := by
  obtain ⟨eX, H'⟩ := IsSquareValue.vcomp_rectMap G (isEmbeddedDisc_patch (U := univ) hab hb
    (hsp.trans hpt) fun _ _ _ _ => trivial) (p := p)
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
    (H.isParallel G hsp hab hb hQ) hc
  exact isSquareValue_congr H' (by rw [eX]; exact (linePairing.revFlip_revFlip' _).symm) rfl rfl
    (List.append_nil l) (vGlue_parallel_left eX _ c)

/-- The top of a rectangle moved up through vertical strands. -/
theorem IsStraight.extend_up (H : IsStraight G.toGraphData P p t) (hsp : s < p) (hpt : p < t)
    (hab : a < b) (hb : b < a + 1) (hQ : IsPart P a b Q)
    (hc : IsSquareValue G.toGraphData (patch a b s p) w r t' l c) :
    IsSquareValue G.toGraphData (patch a b s t) w r t' l c := by
  obtain ⟨eX, H'⟩ := IsSquareValue.vcomp_rectMap G (isEmbeddedDisc_patch (U := univ) hab hb
    (hsp.trans hpt) fun _ _ _ _ => trivial) (p := p)
    ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩ hc
    (H.isParallel G hpt hab hb hQ)
  exact isSquareValue_congr H' rfl (List.append_nil r)
    (by rw [eX]; exact linePairing.revFlip_revFlip' _) rfl (vGlue_parallel_right eX _ c)

/-- **The value of a column between other heights.** -/
theorem Net.exists_heights [Preadditive C] {V W : CirclePoints C} (hC : IsUnitCentral C)
    (G : Net V W) : ∃ ε > (0 : ℝ), ∀ {a b : ℝ}, a < b → b < a + 1 → ∀ {Q Q' : List (ℝ × C)},
      IsPart V.points a b Q → IsPart W.points a b Q' → ∀ {s t s' t' : ℝ}, s ∈ Ioo (-1) ε →
        t ∈ Ioo (1 - ε) 2 → s' ∈ Ioo (-1) ε → t' ∈ Ioo (1 - ε) 2 → ∀ {w r u l : List (C × Bool)}
          {c : 𝟙_ C ⟶ lineObj (w ++ (r ++ (u ++ l)))},
          IsSquareValue G.toGraphData (patch a b s t) w r u l c →
            IsSquareValue G.toGraphData (patch a b s' t') w r u l c := by
  obtain ⟨ε, hε, htop, hbot⟩ := G.exists_isStraight
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), fun {a b} hab hb {Q Q'} hQ hQ' {s t s' t'} hs ht
    hs' ht' {w r u l c} H => ?_⟩
  have h1 := min_le_left ε (1 / 2)
  have h2 := min_le_right ε (1 / 2)
  set η := min ε (1 / 2)
  have hd : ∀ {x y}, x < y → IsEmbeddedDisc orientation univ (patch a b x y) := fun hy =>
    isEmbeddedDisc_patch hab hb hy fun _ _ _ _ => trivial
  obtain ⟨B, hB, hrow⟩ := H.exists_two_rows hC G.toColouredGraph (hd (by linarith [hs.2, ht.1]))
  obtain ⟨p, ⟨hp0, hp⟩, hpB⟩ := ((Ioo_infinite (max_lt hs.2 hs'.2)).sdiff hB).nonempty
  obtain ⟨hp1, hp2⟩ := max_lt_iff.1 hp0
  obtain ⟨b₁, r₁, X, l₁, X', r₂, t₂, l₂, c₁, c₂, eX, -, H₂, -⟩ :=
    hrow p hpB hp1 (by linarith [ht.1])
  obtain ⟨B', hB', hrow'⟩ := H₂.exists_two_rows hC G.toColouredGraph (hd (by linarith [ht.1]))
  obtain ⟨q, ⟨hq, hq0⟩, hqB⟩ := ((Ioo_infinite (lt_min ht.1 ht'.1)).sdiff hB').nonempty
  obtain ⟨hq1, hq2⟩ := lt_min_iff.1 hq0
  obtain ⟨b₃, r₃, Y, l₃, Y', r₄, t₄, l₄, c₃, c₄, eY, H₃, -⟩ :=
    hrow' q hqB (by linarith) hq1
  have ext : ∀ {x y}, -1 < x → x < p → q < y → y < 2 →
      IsSquareValue G.toGraphData (patch a b x y) b₃ r₃ Y l₃ c₃ := fun hx hxp hqy hy =>
    (htop _ _ (by linarith) hqy hy).extend_up G.toColouredGraph (by linarith) hqy hab hb hQ
      ((hbot _ _ hx hxp (by linarith)).extend_down G.toColouredGraph hxp (by linarith) hab hb hQ'
        H₃)
  obtain ⟨rfl, rfl, rfl, rfl, ec⟩ := (ext hs.1 hp1 hq1 ht.2).eq hC G.toColouredGraph
    (hd (by linarith)) H
  obtain rfl := eq_of_heq ec
  exact ext hs'.1 hp2 hq2 ht'.2

end FurtherTheorems.AnnularNets
