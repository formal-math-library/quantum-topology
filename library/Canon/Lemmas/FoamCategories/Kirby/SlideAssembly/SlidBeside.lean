/-
The words of the rings of the component beside the mark among the caps of a band.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.SlidSites

/-!
# Rings of the component beside the mark among the caps of a band

A ring of the component beside the mark that leaves `j` parallels between itself and the other
bundle is born at any band of `j + o` caps.  Its circle leaves the band, and at the end of the way
it is the band with the turnback in it at `o + 1` outer caps, a saddle away from the one of `o`.

## Main results

* `FoamCat.ne_of_turned_bands`: turnbacks at two bands with one centre differ.
* `FoamCat.TangleMarking.IsBandSite.exists_smoothings_besideRing`: the smoothings.
* `FoamCat.TangleMarking.IsBandSite.isApartPair_besideRing`: rings at neighbouring bands.
* `FoamCat.TangleMarking.IsBandSite.ne_besideRing`: turnbacks two caps apart differ.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (move)
open TemperleyLiebB (Diagram skipTwo skipTwo_injective)

/-- **Turnbacks at one place beside two bands with one centre differ**, if the bands do. -/
theorem ne_of_turned_bands {k : Type} [CommRing k] [Nontrivial k] {S x c l c' l' : ℕ}
    (he : c + l = c' + l') (hl : l' < l) (hc : c + 2 * l + 2 ≤ S) (hx : x + 2 ≤ S)
    {D D' : Diagram S S} (hD : HasSmoothing k S (.cap x :: bandWord c l ++ [.cup x]) D 0)
    (hD' : HasSmoothing k S (.cap x :: bandWord c' l' ++ [.cup x]) D' 0) : D ≠ D' := by
  obtain ⟨n, rfl⟩ : ∃ n, S = n + 2 := ⟨S - 2, by omega⟩
  obtain ⟨B, hB, hb⟩ := exists_hasSmoothing_bandWord k (show c + 2 * l ≤ n by omega)
  obtain ⟨B', hB', hb'⟩ := exists_hasSmoothing_bandWord k (show c' + 2 * l' ≤ n by omega)
  have hxn : x ≤ n := by omega
  obtain ⟨rfl, -⟩ := hD.unique ((hB.snoc_cup hxn).cons_cap hxn)
  obtain ⟨rfl, -⟩ := hD'.unique ((hB'.snoc_cup hxn).cons_cap hxn)
  intro e
  have low : ∀ (E : Diagram n n) (z : Fin n),
      ((Diagram.capAt x hxn).comp (E.comp (Diagram.cupAt x hxn))).1 (Sum.inl (skipTwo x z)) =
        Sum.map (skipTwo x) (skipTwo x) (E.1 (Sum.inl z)) := fun E z => by
    obtain ⟨-, hF, -⟩ := TemperleyLiebB.capAtPartner_stack_spec hxn
      (E.comp (Diagram.cupAt x hxn)).isPairing
    obtain ⟨-, hG, -⟩ := TemperleyLiebB.capAtPartner_stack_spec hxn E.flip.isPairing
    have eE : E.comp (Diagram.cupAt x hxn) = ((Diagram.capAt x hxn).comp E.flip).flip := by
      rw [Diagram.flip_comp, Diagram.flip_flip]
      rfl
    refine (hF (Sum.inl z)).trans ?_
    have : (E.comp (Diagram.cupAt x hxn)).1 (Sum.inl z) =
        Sum.map id (skipTwo x) (E.1 (Sum.inl z)) := by
      rw [eE]
      refine (congrArg Sum.swap (hG (Sum.inr z))).trans ?_
      show Sum.swap (Sum.map (skipTwo x) id (Sum.swap (E.1 (Sum.inl z)))) = _
      cases E.1 (Sum.inl z) <;> rfl
    rw [this]
    cases E.1 (Sum.inl z) <;> rfl
  have := congrArg (fun E : Diagram (n + 2) (n + 2) => E.1 (Sum.inl (skipTwo x ⟨c, by omega⟩))) e
  simp only [low] at this
  rw [hb.bottom ⟨c, by omega⟩ ⟨c + 2 * l - 1, by omega⟩ le_rfl
      (show c ≤ c + 2 * l - 1 by omega) (show c + (c + 2 * l - 1) + 1 = 2 * (c + l) by omega),
    hb'.straight ⟨c, by omega⟩ (Or.inl (show c < c' by omega))] at this
  exact Sum.inl_ne_inr this

namespace TangleMarking.IsBandSite

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {m : Fin r → ℕ} {i c : Fin r} {a₀ P₀ w j o N b : ℕ} {left : Bool}
  (h : M.IsBandSite m i a₀ P₀)
  (hc : M.point c = ((M.point i).1, M.besidePlace i P₀)) (hci : c ≠ i) (hmc : m c = w)
  (hl : decide ((M.point i).2 = P₀) = left)
  (hJ : M.IsBandSite (Function.update m i N) c b P₀)

include hc

/-- Words of the two bundles are words there, whichever component is marked. -/
theorem isSiteWord_beside {m₂ : Fin r → ℕ} {W : List PlanarPiece} (hW : M.IsSiteWord m₂ i P₀ W) :
    M.IsSiteWord m₂ c P₀ W := by
  simpa [IsSiteWord, siteStrands, siteOffset, siteLevel, hc] using hW

include h hci hmc hJ

omit hl in
/-- The bundles seen from the component beside the mark, and their room at both ends. -/
theorem besideWidths :
    hJ.siteWidth = N + w + (if M.runsUp (M.point c) then 0 else 2) ∧
      hJ.siteWidth' = N + w + (if M.runsUp (M.point c) then 2 else 0) ∧
      M.siteOffset (Function.update m i N) c P₀ + (N + w) ≤
        M.siteStrands (Function.update m i N) c ∧
      M.siteOffset (Function.update (Function.update m i N) c
          (Function.update m i N c + 2)) c P₀ + (N + w + 2) ≤
        M.siteStrands (Function.update (Function.update m i N) c
          (Function.update m i N c + 2)) c := by
  have hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N := by
    simpa using siteLevel_beside hc h.mark (Function.update m i N)
  have ec : Function.update m i N c = w := by simp [hci, hmc]
  obtain ⟨n, e₁, e₂, -, en⟩ := hJ.exists_siteWidth
  obtain ⟨-, eb⟩ := hJ.bundles_colour hwJ w
  have h₀ := hJ.offset_add_le hwJ w
  rw [show Function.update (Function.update m i N) c w = Function.update m i N by
    rw [← ec, Function.update_eq_self]] at eb h₀
  have h₂ := hJ.offset_add_le hwJ (w + 2)
  rw [ec]
  exact ⟨by omega, by omega, by omega, by omega⟩

include hl

/-- The turnback of the component stands `j` parallels from the other bundle. -/
theorem markPlace_beside (hb : b = M.ringPlace c P₀ j 0 (w - j)) (hj : j ≤ w) :
    M.markOffset (Function.update m i N) c P₀ +
        (if M.runsUp (M.point c) then b else Function.update m i N c - b) =
      if left then N + j else w - j := by
  have hwJ : (M.siteLevel (Function.update m i N) c)[M.besidePlace c P₀]? = some N := by
    simpa using siteLevel_beside hc h.mark (Function.update m i N)
  have ec : Function.update m i N c = w := by simp [hci, hmc]
  obtain ⟨-, hp⟩ := hJ.ringPlace_spec hwJ (j := j) (a := 0) (b := w - j)
  rw [show 0 + (w - j) + j = w by omega, show Function.update (Function.update m i N) c w =
    Function.update m i N by rw [← ec, Function.update_eq_self], ← hb, Nat.add_zero] at hp
  rw [ec, hp, ← hl]
  rcases h.mark with e | e <;> simp [hc, besidePlace, e]

/-- **The smoothings of a ring at the band of `j + o` caps.** -/
theorem exists_smoothings_besideRing (k : Type) [CommRing k] [Nontrivial k]
    (hb : b = M.ringPlace c P₀ j 0 (w - j)) (hoN : j + o ≤ N) (ho : j + o ≤ w) :
    let m₂ := Function.update m i N
    let m₃ := Function.update m₂ c (m₂ c + 2)
    let β := M.levelBand i P₀ N w (j + o)
    let μ := M.ringWord m₂ c b P₀ β
    ∃ (E : Diagram (M.siteStrands m₂ c) (M.siteStrands m₂ c))
      (D Dt : Diagram (M.siteStrands m₃ c) (M.siteStrands m₃ c)),
      HasSmoothing k _ (β.map (move (M.siteOffset m₂ c P₀))) E 0 ∧
      HasSmoothing k _ ((M.startWord m₂ c b P₀ μ).map (move (M.siteOffset m₂ c P₀))) E 1 ∧
      HasSmoothing k _ ((M.endWord m₂ c b P₀ μ).map (move (M.siteOffset m₃ c P₀))) D 0 ∧
      HasSmoothing k _ ((slidTurn left N w j (o + 1)).map (move (M.siteOffset m₃ c P₀))) D 0 ∧
      HasSmoothing k _ ((slidTurn left N w j o).map (move (M.siteOffset m₃ c P₀))) Dt 0 ∧
      IsApart (-1) D 0 Dt 0 := by
  intro m₂ m₃ β μ
  obtain ⟨-, -, h₀, h₁⟩ := h.besideWidths hc hci hmc hJ
  replace h₀ : M.siteOffset m₂ c P₀ + (N + w) ≤ M.siteStrands m₂ c := h₀
  replace h₁ : M.siteOffset m₃ c P₀ + (N + w + 2) ≤ M.siteStrands m₃ c := h₁
  have ep := h.markPlace_beside hc hci hmc hl hJ hb (by omega)
  have eβ : β = bandWord (if left then N - (j + o) else w - (j + o)) (j + o) := by
    simp only [β]
    rw [levelBand, if_pos ⟨hoN, ho⟩, bandStart, ← hl]
    simp
  obtain ⟨E, hE, hup, hdown⟩ := exists_hasSmoothing_band_circle k (n := M.siteStrands m₂ c)
    (c := M.siteOffset m₂ c P₀ + if left then N - (j + o) else w - (j + o)) (j := j + o)
    (p := M.siteOffset m₂ c P₀ + if left then N + j else w - j) (by split_ifs <;> omega)
    (by split_ifs <;> omega)
  obtain ⟨Dt, D, hDt, hD, hap⟩ :=
    (isApartPair_slidTurn k left hoN ho).exists_smoothings_amongStraight h₁
  refine ⟨E, D, Dt, by rwa [eβ, map_move_bandWord], ?_, hD.of_wordMove ?_ ?_, hD, hDt, hap.symm⟩
  · simp only [μ, startWord, ringWord, eβ]
    cases hu : M.runsUp (M.point c) <;>
      simp only [hu, Bool.false_eq_true, if_false, if_true] at ep ⊢ <;> rw [ep]
    · simpa [map_move_bandWord] using hdown
    · simpa [map_move_bandWord] using hup
  · refine wordMove_amongStraight ?_ h₁
    simp only [μ, endWord_ringWord]
    rw [ep, eβ]
    exact wordMove_turned_slidTurn left hoN ho
  · simp only [μ, endWord_ringWord, wordCrossings_move]
    simp [eβ, bandWord, PlanarPiece.crossings, wordCrossings_move,
      wordCrossings_of_caps (forall_cap_nestedCaps _),
      wordCrossings_of_cups (forall_cup_nestedCups _)]

omit hl in
/-- **The ring words at neighbouring bands are a saddle apart.** -/
theorem isApartPair_besideRing (k : Type) [CommRing k] [Nontrivial k]
    (hoN : j + o + 1 ≤ N) (ho : j + o + 1 ≤ w) :
    IsApartPair k hJ.siteWidth hJ.siteWidth'
      (M.ringWord (Function.update m i N) c b P₀ (M.levelBand i P₀ N w (j + o + 1)))
      (M.ringWord (Function.update m i N) c b P₀ (M.levelBand i P₀ N w (j + o))) (-1) := by
  obtain ⟨e₁, e₂, -, -⟩ := h.besideWidths hc hci hmc hJ
  obtain ⟨n, f₁, f₂, hle, -⟩ := hJ.exists_siteWidth
  have hn : n = N + w := by omega
  have hb : IsApartPair k (N + w) (N + w) (M.levelBand i P₀ N w (j + o + 1))
      (M.levelBand i P₀ N w (j + o)) (-1) := by
    rw [levelBand, levelBand, if_pos ⟨hoN, ho⟩, if_pos ⟨by omega, by omega⟩,
      show M.bandStart i P₀ N w (j + o) = M.bandStart i P₀ N w (j + o + 1) + 1 by
        simp only [bandStart]; split_ifs <;> omega]
    refine (isApartPair_bandWord k ?_).swap
    simp only [bandStart]
    split_ifs <;> omega
  have hbc := hJ.place_le
  rw [e₁, e₂, ringWord, ringWord]
  cases M.runsUp (M.point c) <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · exact hb.consCap (by omega)
  · exact hb.snocCup (by omega)

/-- **The turnback at the band of one more is not the band with the turnback two caps below.** -/
theorem ne_besideRing (k : Type) [CommRing k] [Nontrivial k]
    (hb : b = M.ringPlace c P₀ j 0 (w - j)) (hoN : j + o + 1 ≤ N) (ho : j + o + 1 ≤ w) :
    let m₂ := Function.update m i N
    let m₃ := Function.update m₂ c (m₂ c + 2)
    ∀ {D D' : Diagram (M.siteStrands m₃ c) (M.siteStrands m₃ c)},
      HasSmoothing k _ ((M.endWord m₂ c b P₀ (M.ringWord m₂ c b P₀
        (M.levelBand i P₀ N w (j + o + 1)))).map (move (M.siteOffset m₃ c P₀))) D 0 →
      HasSmoothing k _ ((slidTurn left N w j o).map (move (M.siteOffset m₃ c P₀))) D' 0 →
      D ≠ D' := by
  intro m₂ m₃ D D' hD hD'
  obtain ⟨-, -, -, h₁⟩ := h.besideWidths hc hci hmc hJ
  replace h₁ : M.siteOffset m₃ c P₀ + (N + w + 2) ≤ M.siteStrands m₃ c := h₁
  have ep := h.markPlace_beside hc hci hmc hl hJ hb (by omega)
  have eb : ∀ l, l ≤ N → l ≤ w → M.levelBand i P₀ N w l =
      bandWord (if left then N - l else w - l) l := fun l h₂ h₃ => by
    rw [levelBand, if_pos ⟨h₂, h₃⟩, bandStart, ← hl]
    simp
  rw [endWord_ringWord, ep, eb _ hoN ho] at hD
  simp only [List.map_cons, List.map_append, List.map_nil, map_move_bandWord,
    PlanarPiece.move_cap, PlanarPiece.move_cup] at hD
  rcases Nat.eq_zero_or_pos o with rfl | hpos
  · rw [slidTurn_zero, map_move_bandWord] at hD'
    obtain ⟨n, hn⟩ : ∃ n, M.siteStrands m₃ c = n + 2 := ⟨M.siteStrands m₃ c - 2, by omega⟩
    revert D D' h₁
    generalize M.siteStrands m₃ c = S at hn ⊢
    subst hn
    intro D D' h₁ hD' hD
    obtain ⟨B, hB, hBd⟩ := exists_hasSmoothing_bandWord k (n := n + 2) (m := j)
      (c := M.siteOffset m₃ c P₀ + if left then N - j else w + 2 - j) (by split_ifs <;> omega)
    obtain ⟨rfl, -⟩ := hD'.unique hB
    have hcn : (M.siteOffset m₃ c P₀ + if left then N - (j + 0 + 1) else w - (j + 0 + 1)) +
        2 * (j + 0 + 1) ≤ n := by split_ifs <;> omega
    have hx : (M.siteOffset m₃ c P₀ + if left then N + j else w - j) ≤ n := by
      split_ifs <;> omega
    have pc : IsPlanarWord n (n + 2)
        [PlanarPiece.cup (M.siteOffset m₃ c P₀ + if left then N + j else w - j)] :=
      ⟨⟨by simpa [PlanarPiece.place, PlanarPiece.ins] using hx, trivial⟩, rfl,
        by simp [wordAfter, PlanarPiece.after]⟩
    exact HasSmoothing.ne_band_of_cap ((isPlanarWord_bandWord hcn).append pc)
      (by simpa using hD) hx hBd (by cases left <;> simp <;> omega)
  · obtain ⟨o, rfl⟩ : ∃ o', o = o' + 1 := ⟨o - 1, by omega⟩
    have hm := wordMove_amongStraight (wordMove_turned_slidTurn left (N := N) (w := w) (j := j)
      (o := o) (by omega) (by omega)) h₁
    simp only [List.map_cons, List.map_append, List.map_nil, map_move_bandWord,
      PlanarPiece.move_cap, PlanarPiece.move_cup] at hm
    refine ne_of_turned_bands ?_ (by omega) ?_ ?_ hD (hD'.of_wordMove hm ?_)
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · simp [bandWord, PlanarPiece.crossings, wordCrossings_move,
        wordCrossings_of_caps (forall_cap_nestedCaps _),
        wordCrossings_of_cups (forall_cup_nestedCups _)]

end TangleMarking.IsBandSite

end FoamCat

end
