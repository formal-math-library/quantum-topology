/-
The levels of the bands at a site, their saddles and the dots on the other bundle.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandMaps
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPairs
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkDots
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SiteArrows

/-!
# Bands at a site

At a site the bundle of `i` and the one beside it carry a band about the boundary between them.
For each number of its caps this gives a tower; the canonical classes between two bands lift to
saddles between the towers, the lifts compose as the classes do, dots at either end pass
them, and a saddle back followed by the saddle is the sum of the dots at the ends of the arc that
it makes.

## Main definitions

* `FoamCat.TangleMarking.IsBandSite.bandArrow`: the tower of a band, for each colour of `i`.
* `FoamCat.TangleMarking.IsBandSite.bandSaddle`: the lift of the canonical class between two.
* `FoamCat.TangleMarking.IsBandSite.bandDotAt`: the lift of a dot at an end of a strand.
* `FoamCat.TangleMarking.IsBandSite.bandLevel`, `FoamCat.TangleMarking.IsBandSite.levelDown`,
  `FoamCat.TangleMarking.IsBandSite.levelBack`, `FoamCat.TangleMarking.IsBandSite.levelDot`: the
  levels of the bands with free parallels, as levels of `FoamCat.BandLevels`.

## Main results

* `FoamCat.TangleMarking.IsBandSite.bandSaddle_comp`: composites.
* `FoamCat.TangleMarking.IsBandSite.bandDotAt_saddle`: dots pass.
* `FoamCat.TangleMarking.IsBandSite.exists_bandSaddle_back`: a saddle back and the saddle.
* `FoamCat.TangleMarking.IsBandSite.exists_levelBack_down`: the same at a level.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (i : Fin r) (P₀ : ℕ)

/-- The place beside the mark at a site. -/
def besidePlace : ℕ := if (M.point i).2 = P₀ then P₀ + 1 else P₀

/-- The first strand of the band with `j` caps about the boundary between the `N` parallels of
`i` and the `w` beside them. -/
def bandStart (N w j : ℕ) : ℕ := if (M.point i).2 = P₀ then N - j else w - j

/-- The strand of the parallel `p` beside `i`, counted from the boundary. -/
def besideStrand (N w p : ℕ) : ℕ := if (M.point i).2 = P₀ then N + p else w - 1 - p

/-- The strand of the free parallel next to the band with `j` caps. -/
def freeStrand (N w j : ℕ) : ℕ := if (M.point i).2 = P₀ then N - j - 1 else w + j

/-- The band with `j` caps, or straight strands if the bundles are too narrow. -/
def levelBand (N w j : ℕ) : List PlanarPiece :=
  if j ≤ N ∧ j ≤ w then bandWord (M.bandStart i P₀ N w j) j else []

variable {M i P₀} {m : Fin r → ℕ} {a w : ℕ} (h : M.IsBandSite m i a P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w)

include h

/-- The site with any number of parallels of `i`. -/
theorem IsBandSite.colour (N : ℕ) : M.IsBandSite (Function.update m i N) i 0 P₀ :=
  ⟨Nat.zero_le _, h.pos, h.lt, h.inRange, h.mark, h.off⟩

include hw

/-- The two bundles have `N` and `w` parallels. -/
theorem IsBandSite.offset_add_le (N : ℕ) :
    M.siteOffset (Function.update m i N) i P₀ + (N + w) ≤
      M.siteStrands (Function.update m i N) i := by
  obtain ⟨y, hy, hyi, -⟩ := M.exists_markStrand i
  have hlt := h.inRange
  set L := levelWord u T.layers (M.point i).1
  set f := fun z : Option (Fin r) × Bool => cableBase (Function.update m i N) z.1
  have hb : M.besidePlace i P₀ = P₀ ∨ M.besidePlace i P₀ = P₀ + 1 := by
    rw [besidePlace]
    split_ifs <;> omega
  have hbm : M.besidePlace i P₀ ≠ (M.point i).2 := by
    rw [besidePlace]
    rcases h.mark with e | e <;> split_ifs <;> omega
  obtain ⟨z, hz, hzw⟩ : ∃ z, L[M.besidePlace i P₀]? = some z ∧ cableBase m z.1 = w := by
    simpa [siteLevel] using hw
  have hfy : f y = N := by simp [f, hyi, cableBase]
  have hfz : f z = w := by
    have hne : z.1 ≠ some i := h.off _ _ hb hbm hz
    show cableBase (Function.update m i N) z.1 = w
    rw [← hzw]
    match hc : z.1 with
    | none => rfl
    | some c => simp [cableBase, show c ≠ i from fun e => hne (by rw [hc, e])]
  have hsum : M.siteStrands (Function.update m i N) i =
      M.siteOffset (Function.update m i N) i P₀ + (((L.drop P₀).map f).sum) := by
    rw [siteOffset, siteStrands, siteLevel, ← List.sum_append, ← List.map_append,
      List.take_append_drop]
  rw [hsum]
  rw [List.drop_eq_getElem_cons (show P₀ < L.length by omega),
    List.drop_eq_getElem_cons (show P₀ + 1 < L.length from hlt)]
  simp only [List.map_cons, List.sum_cons]
  obtain ⟨hy', ey⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨hz', ez⟩ := List.getElem?_eq_some_iff.1 hz
  subst ey ez
  rcases h.mark with e | e
  · simp only [besidePlace, e, if_true] at hfy hfz
    omega
  · simp only [besidePlace, e, Nat.succ_ne_self, if_false] at hfy hfz
    omega

/-- The band fits at the site. -/
theorem IsBandSite.isSiteWord_levelBand (N j : ℕ) :
    M.IsSiteWord (Function.update m i N) i P₀ (M.levelBand i P₀ N w j) := by
  have hle := h.offset_add_le hw N
  rw [IsSiteWord, levelBand]
  split_ifs with hj
  · rw [map_move_bandWord]
    refine isPlanarWord_bandWord ?_
    rw [bandStart]
    split_ifs <;> omega
  · exact ⟨trivial, rfl, rfl⟩

variable (k : Type) [Field k] (q q' : ℕ → ℤ)

/-- **The tower of a band** with the shift `g` in the middle, at `N` parallels of `i`. -/
abbrev IsBandSite.bandArrow (N j : ℕ) (g : ℤ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  (h.colour N).siteArrow k q q' g (h.isSiteWord_levelBand hw N j)

/-- **The saddle between two bands**: the lift of the canonical class, zero if there is none. -/
def IsBandSite.bandSaddle {N N' : ℕ} (e : N = N') (j j' : ℕ) (g g' : ℤ) :
    h.bandArrow hw k q q' N j g ⟶ h.bandArrow hw k q q' N' j' g' := by
  subst e
  classical
  exact if ht : IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) g)
      (planarObj k (h.isSiteWord_levelBand hw N j') g') then
    ((h.colour N).exists_siteLift (topClass 0 ht)).choose else 0

/-- **The dot at an end of a strand** of a band, at the bottom unless `top`, zero off the
strands. -/
def IsBandSite.bandDotAt (N j : ℕ) (g g' : ℤ) (x : ℕ) (top : Bool := false) :
    h.bandArrow hw k q q' N j g ⟶ h.bandArrow hw k q q' N j g' := by
  classical
  exact if hg : g + 2 = g' then
    if hx : M.siteOffset (Function.update m i N) i P₀ + x <
        M.siteStrands (Function.update m i N) i then
      ((h.colour N).exists_siteLift (g := g) (g₁ := g + 2)
        (hβ₁ := h.isSiteWord_levelBand hw N j)
        (stageDot (k := k) 0 g _ (h.isSiteWord_levelBand hw N j).after
          (boundaryEquiv _ _ (cond top (Sum.inr ⟨_, hx⟩) (Sum.inl ⟨_, hx⟩))))).choose ≫
        eqToHom (by rw [hg])
    else 0
  else 0

variable {k q q'}

/-- Where there is a canonical class the saddle is its lift. -/
theorem IsBandSite.isLift_bandSaddle {N j j' : ℕ} {g g' : ℤ}
    (ht : IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) g)
      (planarObj k (h.isSiteWord_levelBand hw N j') g')) :
    IsLift (2 * (M.point i).1 + 1) (topClass 0 ht)
      (h.bandSaddle hw k q q' (rfl : N = N) j j' g g') := by
  unfold bandSaddle
  rw [dif_pos ht]
  exact ((h.colour N).exists_siteLift (topClass 0 ht)).choose_spec

/-- A dot at an end is the lift of the dot of the stage. -/
theorem IsBandSite.isLift_bandDotAt {N j : ℕ} {g : ℤ} {x : ℕ}
    (hx : M.siteOffset (Function.update m i N) i P₀ + x <
      M.siteStrands (Function.update m i N) i) (top : Bool := false) :
    IsLift (2 * (M.point i).1 + 1)
      (stageDot (k := k) 0 g _ (h.isSiteWord_levelBand hw N j).after
        (boundaryEquiv _ _ (cond top (Sum.inr ⟨_, hx⟩) (Sum.inl ⟨_, hx⟩))))
      (h.bandDotAt hw k q q' N j g (g + 2) x top) := by
  unfold bandDotAt
  rw [dif_pos rfl, dif_pos hx, eqToHom_refl, Category.comp_id]
  exact ((h.colour N).exists_siteLift (g := g) (g₁ := g + 2)
    (hβ₁ := h.isSiteWord_levelBand hw N j) _).choose_spec

/-- The canonical classes between bands. -/
theorem IsBandSite.isTopPair_levelBand {N j j' : ℕ} (hj : j ≤ N ∧ j ≤ w) (hj' : j' ≤ N ∧ j' ≤ w)
    {g g' : ℤ} (hg : g - g' = -(((j : ℤ) - j').natAbs : ℤ)) :
    IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) g)
      (planarObj k (h.isSiteWord_levelBand hw N j') g') := by
  have hle := h.offset_add_le hw N
  have key : ∀ {n c c' : ℕ} {x x' : List PlanarPiece} (hx : IsPlanarWord n n x)
      (hx' : IsPlanarWord n n x'), x = bandWord c j → x' = bandWord c' j' → c + j = c' + j' →
      c + 2 * j ≤ n → c' + 2 * j' ≤ n →
      IsTopPair (planarObj k hx g) (planarObj k hx' g') := by
    rintro n c c' _ _ hx hx' rfl rfl he h₁ h₂
    exact isTopPair_bandWord he h₁ h₂ hg
  refine key _ _ (by rw [levelBand, if_pos hj, map_move_bandWord])
    (by rw [levelBand, if_pos hj', map_move_bandWord]) ?_ ?_ ?_
  all_goals simp only [bandStart]; split_ifs <;> omega

/-- A band closes no circle. -/
theorem IsBandSite.exists_hasSmoothing_levelBand {N j : ℕ} (hj : j ≤ N ∧ j ≤ w) :
    ∃ D, HasSmoothing k (M.siteStrands (Function.update m i N) i)
        ((M.levelBand i P₀ N w j).map
          (PlanarPiece.move (M.siteOffset (Function.update m i N) i P₀))) D 0 ∧
      IsBandDiagram (M.siteOffset (Function.update m i N) i P₀ + M.bandStart i P₀ N w j) j D := by
  have hle := h.offset_add_le hw N
  rw [levelBand, if_pos hj, map_move_bandWord]
  refine exists_hasSmoothing_bandWord k ?_
  rw [bandStart]
  split_ifs <;> omega

/-- **Composites of saddles** in one direction are saddles. -/
theorem IsBandSite.bandSaddle_comp {N N' N'' : ℕ} (e : N = N') (e' : N' = N'') {j j' j'' : ℕ}
    (hj : j ≤ N ∧ j ≤ w) (hj' : j' ≤ N ∧ j' ≤ w) (hj'' : j'' ≤ N ∧ j'' ≤ w)
    (mono : (j ≤ j' ∧ j' ≤ j'') ∨ (j'' ≤ j' ∧ j' ≤ j)) {g g' g'' : ℤ}
    (hg : g - g' = -(((j : ℤ) - j').natAbs : ℤ))
    (hg' : g' - g'' = -(((j' : ℤ) - j'').natAbs : ℤ)) :
    h.bandSaddle hw k q q' e j j' g g' ≫ h.bandSaddle hw k q q' e' j' j'' g' g'' =
      h.bandSaddle hw k q q' (e.trans e') j j'' g g'' := by
  subst e e'
  obtain ⟨D, hD, -⟩ := h.exists_hasSmoothing_levelBand hw (k := k) hj'
  have ht := h.isTopPair_levelBand hw (k := k) hj hj' hg
  have ht' := h.isTopPair_levelBand hw (k := k) hj' hj'' hg'
  have ht'' : IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) g)
      (planarObj k (h.isSiteWord_levelBand hw N j'') g'') :=
    h.isTopPair_levelBand hw hj hj'' (by omega)
  have := (h.isLift_bandSaddle hw (q := q) (q' := q') ht).comp
    (h.isLift_bandSaddle hw (q := q) (q' := q') ht')
  rw [topClass_comp_of_isTopPair 0 ht ht' hD ht''] at this
  exact this.eq (h.isLift_bandSaddle hw ht'')

/-- **Dots at the ends pass the saddles.** -/
theorem IsBandSite.bandDotAt_saddle {N N' : ℕ} (e : N = N') {j j' : ℕ} {g g₂ g' g₂' : ℤ}
    (hg : g + 2 = g₂) (hg' : g' + 2 = g₂') (x : ℕ) (top : Bool := false) :
    h.bandDotAt hw k q q' N j g g₂ x top ≫ h.bandSaddle hw k q q' e j j' g₂ g₂' =
      h.bandSaddle hw k q q' e j j' g g' ≫ h.bandDotAt hw k q q' N' j' g' g₂' x top := by
  subst e hg hg'
  by_cases hx : M.siteOffset (Function.update m i N) i P₀ + x <
      M.siteStrands (Function.update m i N) i
  · by_cases ht : IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) g)
        (planarObj k (h.isSiteWord_levelBand hw N j') g')
    · have ht₂ : IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) (g + 2))
          (planarObj k (h.isSiteWord_levelBand hw N j') (g' + 2)) := by
        show g + 2 - (g' + 2) = _
        rw [add_sub_add_right_eq_sub]
        exact ht
      have := (h.isLift_bandDotAt hw (q := q) (q' := q') (j := j) (g := g) hx top).comp
        (h.isLift_bandSaddle hw (q := q) (q' := q') ht₂)
      rw [stageDot_topClass 0 ht ht₂] at this
      exact this.eq ((h.isLift_bandSaddle hw ht).comp (h.isLift_bandDotAt hw hx top))
    · have ht₂ : ¬ IsTopPair (planarObj k (h.isSiteWord_levelBand hw N j) (g + 2))
          (planarObj k (h.isSiteWord_levelBand hw N j') (g' + 2)) := by
        intro H
        refine ht ?_
        show g - g' = _
        rw [← add_sub_add_right_eq_sub g g' 2]
        exact H
      unfold bandSaddle
      rw [dif_neg ht, dif_neg ht₂, Limits.comp_zero, Limits.zero_comp]
  · simp [bandDotAt, hx]

/-- **A saddle back and the saddle** are the dots at the free parallel and at the parallel beside
it across the band, up to one unit. -/
theorem IsBandSite.exists_bandSaddle_back {N N' : ℕ} (e : N = N') {j : ℕ} (hj : j < w)
    (hN : j < N) {g g₁ g₂ : ℤ} (hg : g - g₁ = -1) (hg₂ : g₂ = g + 2) :
    ∃ c : kˣ, h.bandSaddle hw k q q' e j (j + 1) g g₁ ≫
        h.bandSaddle hw k q q' e.symm (j + 1) j g₁ g₂ =
      (c : k) • (h.bandDotAt hw k q q' N j g g₂ (M.freeStrand i P₀ N w j) +
        h.bandDotAt hw k q q' N j g g₂ (M.besideStrand i P₀ N w j)) := by
  subst e hg₂
  have hle := h.offset_add_le hw N
  obtain ⟨D, hs, hD⟩ := h.exists_hasSmoothing_levelBand hw (k := k)
    (show j ≤ N ∧ j ≤ w by omega)
  obtain ⟨D₁, hs₁, hD₁⟩ := h.exists_hasSmoothing_levelBand hw (k := k)
    (show j + 1 ≤ N ∧ j + 1 ≤ w by omega)
  have hc : M.bandStart i P₀ N w j = M.bandStart i P₀ N w (j + 1) + 1 ∧
      M.bandStart i P₀ N w (j + 1) + 2 * (j + 1) ≤ N + w := by
    simp only [bandStart]
    split_ifs <;> omega
  rw [hc.1, ← Nat.add_assoc] at hD
  obtain ⟨eu, hu⟩ := hD.ne_outer hD₁ (by omega)
  have ht := h.isTopPair_levelBand hw (k := k) (show j ≤ N ∧ j ≤ w by omega)
    (show j + 1 ≤ N ∧ j + 1 ≤ w by omega) (g := g) (g' := g₁) (by omega)
  have ht' := h.isTopPair_levelBand hw (k := k) (show j + 1 ≤ N ∧ j + 1 ≤ w by omega)
    (show j ≤ N ∧ j ≤ w by omega) (g := g₁) (g' := g + 2) (by omega)
  obtain ⟨c, A, B, hA, hB, hcAB⟩ := (h.colour N).siteLift_comp_back (q := q) (q' := q') hg rfl hs
    hs₁ hu (topClass_ne_zero 0 ht) (topClass_ne_zero 0 ht') (h.isLift_bandSaddle hw ht)
    (h.isLift_bandSaddle hw ht')
  rw [eqToHom_refl, Category.comp_id] at hcAB
  refine ⟨c, ?_⟩
  have hA' : M.siteOffset (Function.update m i N) i P₀ + M.bandStart i P₀ N w (j + 1) <
      M.siteStrands (Function.update m i N) i := by omega
  have hB' : M.siteOffset (Function.update m i N) i P₀ +
      (M.bandStart i P₀ N w (j + 1) + 2 * j + 1) < M.siteStrands (Function.update m i N) i := by
    omega
  obtain rfl : A = h.bandDotAt hw k q q' N j g (g + 2) (M.bandStart i P₀ N w (j + 1)) :=
    hA.eq (h.isLift_bandDotAt hw hA')
  obtain rfl : B = h.bandDotAt hw k q q' N j g (g + 2) (M.bandStart i P₀ N w (j + 1) + 2 * j + 1) :=
    hB.eq (by rw [eu]; simpa [Nat.add_assoc] using h.isLift_bandDotAt hw (j := j) (g := g) hB')
  rw [hcAB]
  by_cases hl : (M.point i).2 = P₀
  · simp only [bandStart, freeStrand, besideStrand, if_pos hl,
      show N - (j + 1) = N - j - 1 by omega, show N - j - 1 + 2 * j + 1 = N + j by omega]
  · simp only [bandStart, freeStrand, besideStrand, if_neg hl,
      show w - (j + 1) = w - 1 - j by omega, show w - 1 - j + 2 * j + 1 = w + j by omega]
    exact congrArg _ (add_comm _ _)

/-- **Off the band the two ends of a strand carry one dot.** -/
theorem IsBandSite.bandDotAt_straight {N j : ℕ} (hj : j ≤ N ∧ j ≤ w) {g g' : ℤ} {x : ℕ}
    (hx : x < M.bandStart i P₀ N w j ∨ M.bandStart i P₀ N w j + 2 * j ≤ x) (top : Bool) :
    h.bandDotAt hw k q q' N j g g' x top = h.bandDotAt hw k q q' N j g g' x := by
  unfold bandDotAt
  split_ifs with hg hlt
  · obtain ⟨D, hD, bD⟩ := h.exists_hasSmoothing_levelBand hw (k := k) hj
    cases top
    · rfl
    · have e := stageDot_eq_of_arc (h.isSiteWord_levelBand hw N j) hD 0 g
        (Sum.inl ⟨M.siteOffset (Function.update m i N) i P₀ + x, hlt⟩)
      rw [bD.straight _ (by simp only; omega)] at e
      simp only [cond_true, cond_false, e]
  all_goals rfl

/-- No saddle is the identity. -/
theorem IsBandSite.bandSaddle_self {N j : ℕ} (hj : j ≤ N ∧ j ≤ w) (g : ℤ) :
    h.bandSaddle hw k q q' (rfl : N = N) j j g g = 𝟙 _ := by
  obtain ⟨D, hD, -⟩ := h.exists_hasSmoothing_levelBand hw (k := k) hj
  have ht := h.isTopPair_levelBand hw (k := k) hj hj (g := g) (g' := g) (by simp)
  have l := h.isLift_bandSaddle hw (q := q) (q' := q') ht
  rw [topClass_self 0 hD ht] at l
  obtain ⟨pre, post, hpre, hpost, eS, eS', hl, -⟩ := id l
  exact l.eq (hl ▸ IsLift.id_lift eS hpre hpost)

/-! ### The levels -/

variable (k q q')

/-- The level of `j` caps with `n` free parallels, the middle shifted by `g₀ - t`. -/
abbrev IsBandSite.bandLevel (g₀ : ℤ) (j : ℕ) (t : ℤ) (n : ℕ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  h.bandArrow hw k q q' (n + j) j (g₀ - t)

/-- The saddle out of a band at a level. -/
abbrev IsBandSite.levelDown (g₀ : ℤ) (j : ℕ) {t s : ℤ} {n m' : ℕ} (_ : t - s = 1)
    (hn : n + 1 = m') :
    h.bandLevel hw k q q' g₀ (j + 1) t n ⟶ h.bandLevel hw k q q' g₀ j s m' :=
  h.bandSaddle hw k q q' (show n + (j + 1) = m' + j by omega) (j + 1) j (g₀ - t) (g₀ - s)

/-- The saddle back at a level. -/
abbrev IsBandSite.levelBack (g₀ : ℤ) (j : ℕ) {t s : ℤ} {n m' : ℕ} (_ : t - s = 1)
    (hn : n + 1 = m') :
    h.bandLevel hw k q q' g₀ j t m' ⟶ h.bandLevel hw k q q' g₀ (j + 1) s n :=
  h.bandSaddle hw k q q' (show m' + j = n + (j + 1) by omega) j (j + 1) (g₀ - t) (g₀ - s)

/-- The dot at a parallel beside `i` at a level, counted from the middle of the band, at the end
on the side where a turnback of `i` enters: the bottom where `i` runs up, the top where down. -/
abbrev IsBandSite.levelDot (g₀ : ℤ) (j p : ℕ) {t s : ℤ} {n : ℕ}
    (_ : DottedTLGen.dot.degree = t - s) :
    h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j s n :=
  h.bandDotAt hw k q q' (n + j) j (g₀ - t) (g₀ - s) (M.besideStrand i P₀ (n + j) w p)
    (!M.runsUp (M.point i))

variable {k q q'}

/-- The dot beside `i` passes a saddle back. -/
theorem IsBandSite.levelDot_back (g₀ : ℤ) (j p : ℕ) {t s t' s' : ℤ} {n m' : ℕ} (ht : t - t' = 1)
    (hs : s - s' = 1) (hn : n + 1 = m') (hd : DottedTLGen.dot.degree = t - s)
    (hd' : DottedTLGen.dot.degree = t' - s') :
    h.levelBack hw k q q' g₀ j ht hn ≫ h.levelDot hw k q q' g₀ (j + 1) p hd' =
      (1 : k) • (h.levelDot hw k q q' g₀ j p hd ≫ h.levelBack hw k q q' g₀ j hs hn) := by
  have d₁ := hd
  have d₂ := hd'
  simp only [DottedTLGen.degree] at d₁ d₂
  rw [one_smul, IsBandSite.levelDot, IsBandSite.levelDot,
    show M.besideStrand i P₀ (n + (j + 1)) w p = M.besideStrand i P₀ (m' + j) w p by
      rw [show n + (j + 1) = m' + j by omega]]
  exact (h.bandDotAt_saddle hw _ (by omega) (by omega) _ _).symm

/-- The dot beside `i` passes a saddle out. -/
theorem IsBandSite.levelDot_down (g₀ : ℤ) (j p : ℕ) {t s t' s' : ℤ} {n m' : ℕ} (ht : t - t' = 1)
    (hs : s - s' = 1) (hn : n + 1 = m') (hd : DottedTLGen.dot.degree = t - s)
    (hd' : DottedTLGen.dot.degree = t' - s') :
    h.levelDown hw k q q' g₀ j ht hn ≫ h.levelDot hw k q q' g₀ j p hd' =
      (1 : k) • (h.levelDot hw k q q' g₀ (j + 1) p hd ≫ h.levelDown hw k q q' g₀ j hs hn) := by
  have d₁ := hd
  have d₂ := hd'
  simp only [DottedTLGen.degree] at d₁ d₂
  obtain rfl : m' = n + 1 := hn.symm
  rw [one_smul, IsBandSite.levelDot, IsBandSite.levelDot,
    show M.besideStrand i P₀ (n + (j + 1)) w p = M.besideStrand i P₀ (n + 1 + j) w p by
      rw [show n + (j + 1) = n + 1 + j by omega]]
  exact (h.bandDotAt_saddle hw _ (by omega) (by omega) _ _).symm

/-- **A saddle back and the saddle at a level** are a unit times any map `d` that is a unit times
the dot at the free parallel by the band, plus a multiple of the dot beside it. -/
theorem IsBandSite.exists_levelBack_down (g₀ : ℤ) {j : ℕ} (hj : j < w) {t t₁ t₂ : ℤ} {n m' : ℕ}
    (h₁ : t - t₁ = 1) (h₂ : t₁ - t₂ = 1) (hn : n + 1 = m')
    (hd : DottedTLGen.dot.degree = t - t₂)
    {d : h.bandLevel hw k q q' g₀ j t m' ⟶ h.bandLevel hw k q q' g₀ j t₂ m'}
    (hfree : ∃ c : kˣ, d = (c : k) • h.bandDotAt hw k q q' (m' + j) j (g₀ - t) (g₀ - t₂)
      (M.freeStrand i P₀ (m' + j) w j)) :
    ∃ (c : kˣ) (e : k), h.levelBack hw k q q' g₀ j h₁ hn ≫ h.levelDown hw k q q' g₀ j h₂ hn =
      (c : k) • d + e • h.levelDot hw k q q' g₀ j j hd := by
  obtain ⟨c₀, rfl⟩ := hfree
  obtain ⟨c, hc⟩ := h.exists_bandSaddle_back hw (k := k) (q := q) (q' := q')
    (show m' + j = n + (j + 1) by omega) hj (by omega) (g := g₀ - t) (g₁ := g₀ - t₁)
    (g₂ := g₀ - t₂) (by omega) (by omega)
  refine ⟨c * c₀⁻¹, c, hc.trans ?_⟩
  rw [IsBandSite.levelDot, h.bandDotAt_straight hw (show j ≤ m' + j ∧ j ≤ w by omega)
    (x := M.besideStrand i P₀ (m' + j) w j)
    (by simp only [besideStrand, bandStart]; split_ifs <;> omega) (!M.runsUp (M.point i))]
  rw [smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one, smul_add]

end FoamCat.TangleMarking

end
