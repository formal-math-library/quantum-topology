/-
The relations of foams hold beside further sheets.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Dots
import Canon.Lemmas.FoamCategories.FoamCalculus.Sheets
import Canon.Lemmas.FoamCategories.PresentedFunctor.CellTranslate

/-!
# Foams side by side

The relations of foams are local, so they hold beside any further sheets: a combination of foams
that is zero stays zero when sheets are added to its left and to its right.

* `FurtherTheory.Sheeted.beside`: a combination of foams beside further sheets.
* `FurtherTheory.Sheeted.beside_mem_ideal`: relations that hold beside sheets have consequences that
  do.
* `FurtherTheory.Sheeted.beside_mem_bulletFoamRel`: the relations of `nFoam•` hold beside sheets.
-/

universe u

open PresentedBicategory FoamCat

noncomputable section

namespace FurtherTheory.Sheeted

variable {k : Type u} [CommRing k] (A B : List ℕ)

section Words

variable (L : List ℕ) (a b c e : ℕ)

/-- A merge beside sheets. -/
@[simp]
theorem map_shift_mergeWord : (mergeWord L a b).map (WebStep.shift (eraseZeros A).length) =
    mergeWord (A ++ L) a b := by
  unfold mergeWord
  split_ifs <;> simp [WebStep.shift]

/-- A split beside sheets. -/
@[simp]
theorem map_shift_splitWord : (splitWord L a b).map (WebStep.shift (eraseZeros A).length) =
    splitWord (A ++ L) a b := by
  unfold splitWord
  split_ifs <;> simp [WebStep.shift]

/-- Two merges beside sheets. -/
@[simp]
theorem map_shift_mergeLeft : (mergeLeft L a b c).map (WebStep.shift (eraseZeros A).length) =
    mergeLeft (A ++ L) a b c := by
  simp [mergeLeft]

/-- Two merges beside sheets, the right one first. -/
@[simp]
theorem map_shift_mergeRight : (mergeRight L a b c).map (WebStep.shift (eraseZeros A).length) =
    mergeRight (A ++ L) a b c := by
  simp [mergeRight]

/-- A merge and a split beside sheets. -/
@[simp]
theorem map_shift_squareI : (squareI L a c e).map (WebStep.shift (eraseZeros A).length) =
    squareI (A ++ L) a c e := by
  simp [squareI]

/-- A split and a merge beside sheets. -/
@[simp]
theorem map_shift_squareN : (squareN L a c e).map (WebStep.shift (eraseZeros A).length) =
    squareN (A ++ L) a c e := by
  simp [squareN]

end Words

variable (k) in
/-- A combination of foams beside sheets over `A` to its left and over `B` to its right. -/
abbrev beside : FoamCell k →ₐ[k] FoamCell k := sheeted k (eraseZeros A) (eraseZeros B)

/-- A piece beside sheets. -/
@[simp]
theorem beside_pieceCell (L : List ℕ) (π : FoamPiece) (R : List ℕ) :
    beside k A B (pieceCell k L π R) = pieceCell k (A ++ L) π (R ++ B) := by
  rw [beside, sheeted_pieceCell (by simp [eraseZeros]) (by simp [eraseZeros])]
  exact pieceCell_congr π (by simp) (by simp)

/-- Foams with webs on their two sides, beside sheets. -/
@[simp]
theorem beside_whisk (u v : List WebStep) (m : FoamCell k) :
    beside k A B (whisk k u v m) = whisk k (u.map (WebStep.shift (eraseZeros A).length))
      (v.map (WebStep.shift (eraseZeros A).length)) (beside k A B m) :=
  sheeted_whisk _ _ u v m

/-- A piece in a web, beside sheets. -/
@[simp]
theorem beside_placed (u : List WebStep) (L : List ℕ) (π : FoamPiece) (R : List ℕ)
    (v : List WebStep) : beside k A B (placed k u L π R v) =
      placed k (u.map (WebStep.shift (eraseZeros A).length)) (A ++ L) π (R ++ B)
        (v.map (WebStep.shift (eraseZeros A).length)) := by
  simp only [placed, beside_whisk, beside_pieceCell]

/-- A decorated facet beside sheets. -/
@[simp]
theorem beside_facetDecor (L : List ℕ) (a : ℕ) (R : List ℕ) (P : MvPolynomial (Fin a) k) :
    beside k A B (facetDecor k L a R P) = facetDecor k (A ++ L) a (R ++ B) P := by
  simp only [facetDecor, map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def,
    map_pow, beside_pieceCell]

/-- A sum over the partitions of a box, beside sheets. -/
theorem beside_boxSum (a b : ℕ)
    {f g : MvPolynomial (Fin a) k → MvPolynomial (Fin b) k → FoamCell k}
    (h : ∀ P Q, beside k A B (f P Q) = g P Q) :
    beside k A B (boxSum k a b f) = boxSum k a b g := by
  simp only [boxSum, map_sum, map_smul, h]

variable (L : List ℕ) (a b c e : ℕ) (R : List ℕ)

/-- The seam crossing `mergeAssoc` beside sheets. -/
@[simp]
theorem beside_mergeAssoc : beside k A B (mergeAssoc k L a b c R) =
    mergeAssoc k (A ++ L) a b c (R ++ B) := by
  simp [mergeAssoc]

/-- The seam crossing `mergeCoassoc` beside sheets. -/
@[simp]
theorem beside_mergeCoassoc : beside k A B (mergeCoassoc k L a b c R) =
    mergeCoassoc k (A ++ L) a b c (R ++ B) := by
  simp [mergeCoassoc]

/-- The seam crossing `mergeAssocAlt` beside sheets. -/
@[simp]
theorem beside_mergeAssocAlt : beside k A B (mergeAssocAlt k L a b c R) =
    mergeAssocAlt k (A ++ L) a b c (R ++ B) := by
  simp [mergeAssocAlt]

/-- The seam crossing `mergeCoassocAlt` beside sheets. -/
@[simp]
theorem beside_mergeCoassocAlt : beside k A B (mergeCoassocAlt k L a b c R) =
    mergeCoassocAlt k (A ++ L) a b c (R ++ B) := by
  simp [mergeCoassocAlt]

/-- The foam `squareToN` beside sheets. -/
@[simp]
theorem beside_squareToN : beside k A B (squareToN k L a c e R) =
    squareToN k (A ++ L) a c e (R ++ B) := by
  simp [squareToN]

/-- The foam `squareToI` beside sheets. -/
@[simp]
theorem beside_squareToI : beside k A B (squareToI k L a c e R) =
    squareToI k (A ++ L) a c e (R ++ B) := by
  simp [squareToI]

/-- A vertex sliding to the left of a web, beside sheets. -/
@[simp]
theorem beside_slideLeftVertex (n : ℕ) (w : Vertex) (M : List ℕ) :
    ∀ (z : List WebStep) (s : List ℕ), beside k A B (slideLeftVertex k n L w M R z s) =
      slideLeftVertex k n (eraseZeros A ++ L) w M (R ++ eraseZeros B) z s
  | [], _ => by simp [slideLeftVertex]
  | _ :: z, s => by
    simp [slideLeftVertex, beside_slideLeftVertex n w M z, Nat.add_assoc]

/-- A vertex sliding to the right of a web, beside sheets. -/
@[simp]
theorem beside_slideRightVertex (n : ℕ) (M : List ℕ) (w : Vertex) :
    ∀ (z : List WebStep) (s : List ℕ), beside k A B (slideRightVertex k n L M w R z s) =
      slideRightVertex k n (eraseZeros A ++ L) M w (R ++ eraseZeros B) z s
  | [], _ => by simp [slideRightVertex]
  | _ :: z, s => by
    simp [slideRightVertex, beside_slideRightVertex n M w z]

/-- The foam `squareSum` beside sheets. -/
@[simp]
theorem beside_squareSum (d : ℕ) (W : List WebStep) :
    beside k A B (squareSum k L a b c d R W) = squareSum k (A ++ L) a b c d (R ++ B)
      (W.map (WebStep.shift (eraseZeros A).length)) :=
  beside_boxSum A B _ _ fun P Q => by simp

variable {n : ℕ}

/-- The foam `tripleFirstA` beside sheets. -/
@[simp]
theorem beside_tripleFirstA :
    beside k A B (tripleFirstA k n L e R) = tripleFirstA k n (A ++ L) e (R ++ B) := by
  unfold tripleFirstA
  split_ifs <;> simp

/-- The foam `tripleSecondA` beside sheets. -/
@[simp]
theorem beside_tripleSecondA :
    beside k A B (tripleSecondA k L e R) = tripleSecondA k (A ++ L) e (R ++ B) := by
  cases e <;> simp [tripleSecondA]

/-- The foam `tripleFirstB` beside sheets. -/
@[simp]
theorem beside_tripleFirstB :
    beside k A B (tripleFirstB k n L e R) = tripleFirstB k n (A ++ L) e (R ++ B) := by
  unfold tripleFirstB
  split_ifs <;> simp

/-- The foam `tripleSecondB` beside sheets. -/
@[simp]
theorem beside_tripleSecondB :
    beside k A B (tripleSecondB k L e R) = tripleSecondB k (A ++ L) e (R ++ B) := by
  cases e <;> simp [tripleSecondB]

variable {L a b c e R} {t : List ℕ} {x y : List WebStep} {ρ : FoamCell k}

/-- The labels of an object beside sheets. -/
theorem object_beside {L M R : List ℕ} (h : some t = some (eraseZeros (L ++ M ++ R))) :
    some (eraseZeros A ++ t ++ eraseZeros B) = some (eraseZeros (A ++ L ++ M ++ (R ++ B))) := by
  cases h
  simp [eraseZeros_append]

/-- Isotopies hold beside sheets. -/
theorem beside_mem_isotopyRel (h : ρ ∈ isotopyRel k n (some t) x y) :
    beside k A B ρ ∈ isotopyRel k n (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  refine h.imp ?_ (Or.imp ?_ (Or.imp ?_ (Or.imp ?_ (Or.imp ?_ ?_))))
  · rintro ⟨L, a, b, R, ho, rfl, rfl, rfl | rfl⟩
    exacts [⟨A ++ L, a, b, R ++ B, object_beside A B ho, by simp, by simp, .inl (by simp)⟩,
      ⟨A ++ L, a, b, R ++ B, object_beside A B ho, by simp, by simp, .inr (by simp)⟩]
  · rintro ⟨L, a, b, R, ho, rfl, rfl, rfl | rfl⟩
    exacts [⟨A ++ L, a, b, R ++ B, object_beside A B ho, by simp, by simp, .inl (by simp)⟩,
      ⟨A ++ L, a, b, R ++ B, object_beside A B ho, by simp, by simp, .inr (by simp)⟩]
  · rintro ⟨L, u, M, v, R, ho, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    exacts [⟨eraseZeros A ++ L, u, M, v, R ++ eraseZeros B, by simp_all [FoamGen.reg],
        .inl ⟨by simp [FoamGen.dom], by simp [FoamGen.dom], by simp⟩⟩,
      ⟨eraseZeros A ++ L, u, M, v, R ++ eraseZeros B, by simp_all [FoamGen.reg],
        .inr ⟨by simp [FoamGen.cod], by simp [FoamGen.cod], by simp⟩⟩]
  · rintro ⟨L, w, M, π, R, ho, rfl, rfl, rfl⟩
    exact ⟨eraseZeros A ++ L, w, M, π, R ++ eraseZeros B, by simp_all,
      by simp [Nat.add_assoc, Vertex.shift_step], by simp [Nat.add_assoc, Vertex.shift_step],
      by simp [Vertex.shift_step]⟩
  · rintro ⟨L, π, M, w, R, ho, rfl, rfl, rfl⟩
    exact ⟨eraseZeros A ++ L, π, M, w, R ++ eraseZeros B, by simp_all,
      by simp [Nat.add_assoc, Vertex.shift_step], by simp [Nat.add_assoc, Vertex.shift_step],
      by simp [Nat.add_assoc, Vertex.shift_step]⟩
  · rintro ⟨L, a, b, c, R, ho, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    exacts [⟨A ++ L, a, b, c, R ++ B, object_beside A B ho, .inl ⟨by simp, by simp, by simp⟩⟩,
      ⟨A ++ L, a, b, c, R ++ B, object_beside A B ho, .inr ⟨by simp, by simp, by simp⟩⟩]

/-- The relations of seams hold beside sheets. -/
theorem beside_mem_seamRel (h : ρ ∈ seamRel k (some t) x y) :
    beside k A B ρ ∈ seamRel k (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  obtain ⟨L, a, b, c, R, ho, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  exacts [⟨A ++ L, a, b, c, R ++ B, object_beside A B ho, .inl ⟨by simp, by simp, by simp⟩⟩,
    ⟨A ++ L, a, b, c, R ++ B, object_beside A B ho, .inr ⟨by simp, by simp, by simp⟩⟩]

/-- The relations of decorations hold beside sheets. -/
theorem beside_mem_decorationRel (h : ρ ∈ decorationRel k (some t) x y) :
    beside k A B ρ ∈ decorationRel k (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  refine h.imp ?_ (Or.imp ?_ ?_)
  · rintro ⟨L, a, b, R, j, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, a, b, R ++ B, j, object_beside A B ho, by simp, by simp, by simp⟩
  · rintro ⟨L, b, R, α, hα, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, b, R ++ B, α, hα, object_beside A B ho, by simp, by simp, by simp⟩
  · rintro ⟨L, a, b, R, _, _, ⟨d, rfl⟩, ⟨d', rfl⟩, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, a, b, R ++ B, _, _, ⟨d, rfl⟩, ⟨d', rfl⟩, object_beside A B ho, by simp, by simp,
      by simp⟩

/-- The nilHecke relations hold beside sheets. -/
theorem beside_mem_nilHeckeFoamRel (h : ρ ∈ nilHeckeFoamRel k (some t) x y) :
    beside k A B ρ ∈ nilHeckeFoamRel k (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  refine h.imp ?_ ?_
  · rintro ⟨L, a, b, R, ho, rfl, rfl, rfl⟩
    refine ⟨A ++ L, a, b, R ++ B, object_beside A B ho, by simp, by simp, ?_⟩
    rw [map_sub, map_one, beside_boxSum]
    intro P Q
    simp
  · rintro ⟨L, a, b, c, d, R, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, a, b, c, d, R ++ B, object_beside A B ho, by simp, by simp, by simp⟩

/-- The pitchfork relations hold beside sheets. -/
theorem beside_mem_pitchforkRel (h : ρ ∈ pitchforkRel k (some t) x y) :
    beside k A B ρ ∈ pitchforkRel k (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  refine h.imp ?_ ?_ <;> rintro ⟨L, a, b, d, e, R, ho, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  exacts [⟨A ++ L, a, b, d, e, R ++ B, object_beside A B ho, .inl ⟨by simp, by simp, by simp⟩⟩,
    ⟨A ++ L, a, b, d, e, R ++ B, object_beside A B ho, .inr ⟨by simp, by simp, by simp⟩⟩,
    ⟨A ++ L, a, b, d, e, R ++ B, object_beside A B ho, .inl ⟨by simp, by simp, by simp⟩⟩,
    ⟨A ++ L, a, b, d, e, R ++ B, object_beside A B ho, .inr ⟨by simp, by simp, by simp⟩⟩]

/-- The KLR relations hold beside sheets, on webs that are not zero. -/
theorem beside_mem_klrFoamRel {t' : List ℕ} (hx : wordAct (webAct n) x (some t) = some t')
    (h : ρ ∈ klrFoamRel k n (some t) x y) :
    beside k A B ρ ∈ klrFoamRel k n (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  refine ⟨by rw [wordAct_map_shift hx]; exact Option.some_ne_none _,
    h.2.imp ?_ (Or.imp ?_ (Or.imp ?_ (Or.imp ?_ ?_)))⟩
  · rintro ⟨L, a, c, e, R, ha, hc, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, a, c, e, R ++ B, ha, hc, object_beside A B ho, by simp, by simp, by simp⟩
  · rintro ⟨L, a, b, c, d, R, ha, hc, hs, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, a, b, c, d, R ++ B, ha, hc, hs, object_beside A B ho, by simp, by simp, by simp⟩
  · rintro ⟨L, a, c, e, R, ha, hc, ho, rfl, rfl, rfl⟩
    refine ⟨A ++ L, a, c, e, R ++ B, ha, hc, object_beside A B ho, by simp, by simp, ?_⟩
    split_ifs <;> simp
  · rintro ⟨L, e, R, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, e, R ++ B, object_beside A B ho, by simp, by simp, by simp⟩
  · rintro ⟨L, e, R, ho, rfl, rfl, rfl⟩
    exact ⟨A ++ L, e, R ++ B, object_beside A B ho, by simp, by simp, by simp⟩

/-- The relations of foams on webs that are not zero hold beside further sheets. -/
theorem beside_mem_foamRel {t' : List ℕ} (hx : wordAct (webAct n) x (some t) = some t')
    (h : ρ ∈ foamRel k n (some t) x y) :
    beside k A B ρ ∈ foamRel k n (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  rcases h with ((((⟨ho, -, -⟩ | h) | h) | (h | h)) | h) | h
  · simp [hx] at ho
  · exact .inl (.inl (.inl (.inl (.inr (beside_mem_isotopyRel A B h)))))
  · exact .inl (.inl (.inl (.inr (beside_mem_seamRel A B h))))
  · exact .inl (.inl (.inr (.inl (beside_mem_decorationRel A B h))))
  · exact .inl (.inl (.inr (.inr (beside_mem_nilHeckeFoamRel A B h))))
  · exact .inl (.inr (beside_mem_klrFoamRel A B hx h))
  · exact .inr (beside_mem_pitchforkRel A B h)

/-- The relations of `nFoam•` on webs that are not zero hold beside further sheets. -/
theorem beside_mem_bulletFoamRel {t' : List ℕ} (hx : wordAct (webAct n) x (some t) = some t')
    (h : ρ ∈ bulletFoamRel k n (some t) x y) :
    beside k A B ρ ∈ bulletFoamRel k n (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  refine h.imp (beside_mem_foamRel A B hx) ?_
  rintro ⟨L, R, ho, rfl, rfl, rfl⟩
  exact ⟨A ++ L, R ++ B, object_beside A B ho, rfl, rfl, by simp⟩

/-- The interchange law holds beside further sheets. -/
theorem beside_mem_exch {t' : List ℕ} (hx : wordAct (webAct n) x (some t) = some t')
    (h : ρ ∈ exch k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (some t) x y) :
    beside k A B ρ ∈ exch k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod
      (some (eraseZeros A ++ t ++ eraseZeros B)) (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  obtain ⟨p, g, q, g', r, h₁, h₂, rfl⟩ := h
  refine ⟨p.map (WebStep.shift (eraseZeros A).length),
    ⟨eraseZeros A ++ g.left, g.piece, g.right ++ eraseZeros B⟩,
    q.map (WebStep.shift (eraseZeros A).length),
    ⟨eraseZeros A ++ g'.left, g'.piece, g'.right ++ eraseZeros B⟩,
    r.map (WebStep.shift (eraseZeros A).length), ?_, ?_, ?_⟩
  · simpa [FoamGen.dom, FoamGen.cod] using isDiag_sheeted (eraseZeros A) (eraseZeros B) hx h₁
  · simpa [FoamGen.dom, FoamGen.cod] using isDiag_sheeted (eraseZeros A) (eraseZeros B) hx h₂
  · simp [FoamGen.dom, FoamGen.cod]

/-- **Consequences of relations hold beside further sheets**, if the relations do. -/
theorem beside_mem_ideal
    {R : Option (List ℕ) → List WebStep → List WebStep → Set (FoamCell k)} {t' : List ℕ}
    (hR : ∀ {t t' : List ℕ} {x y : List WebStep} {ρ : FoamCell k},
      wordAct (webAct n) x (some t) = some t' → ρ ∈ R (some t) x y →
        beside k A B ρ ∈ R (some (eraseZeros A ++ t ++ eraseZeros B))
          (x.map (WebStep.shift (eraseZeros A).length))
          (y.map (WebStep.shift (eraseZeros A).length)))
    (hx : wordAct (webAct n) x (some t) = some t')
    (h : ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod R (some t) x y) :
    beside k A B ρ ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod R
      (some (eraseZeros A ++ t ++ eraseZeros B))
      (x.map (WebStep.shift (eraseZeros A).length))
      (y.map (WebStep.shift (eraseZeros A).length)) := by
  induction h using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul c p _ hp => rw [map_smul]; exact Submodule.smul_mem _ c hp
  | mem m hm =>
    obtain ⟨u, v, x', y', ρ, α, β, hρ, hρc, hα, hβ, rfl⟩ := hm
    by_cases hw : wordAct (webAct n) x (some t) = wordAct (webAct n) (u ++ x' ++ v) (some t)
    swap
    · rw [eq_zero_of_mem_cells_of_wordAct_ne hα hw, zero_mul, zero_mul, map_zero]
      exact zero_mem _
    rw [hx] at hw
    obtain ⟨r, hr, hur⟩ := exists_of_wordAct_append hw.symm
    obtain ⟨s, hs, -⟩ := exists_of_wordAct_append hur
    rw [hr] at hρ hρc
    by_cases hy : wordAct (webAct n) x' (some r) = wordAct (webAct n) y' (some r)
    swap
    · rw [eq_zero_of_mem_cells_of_wordAct_ne hρc hy, map_zero, mul_zero, zero_mul, map_zero]
      exact zero_mem _
    have hw' : wordAct (webAct n) (u ++ y' ++ v) (some t) = some t' := by
      rw [hw, wordAct_append, wordAct_append, wordAct_append, wordAct_append, hr, hy]
    have hv := wordAct_map_shift hr (eraseZeros A) (eraseZeros B)
    refine Submodule.subset_span ⟨u.map (WebStep.shift (eraseZeros A).length),
      v.map (WebStep.shift (eraseZeros A).length), x'.map (WebStep.shift (eraseZeros A).length),
      y'.map (WebStep.shift (eraseZeros A).length), beside k A B ρ, beside k A B α, beside k A B β,
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv]
      exact hρ.imp (hR hs) (beside_mem_exch A B hs)
    · rw [hv]
      exact sheeted_mem _ _ hs hρc
    · simpa using sheeted_mem (eraseZeros A) (eraseZeros B) hx hα
    · simpa using sheeted_mem (eraseZeros A) (eraseZeros B) hw' hβ
    · simp

end FurtherTheory.Sheeted
