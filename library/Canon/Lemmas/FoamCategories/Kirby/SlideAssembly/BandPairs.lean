/-
Pairs of bands, turnbacks beside bands and the saddles between them.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.BandPlanar
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PassRows
import Canon.Lemmas.FoamCategories.Kirby.Planar.WordSlide
import Canon.Lemmas.FoamCategories.Kirby.States.TurnedWord

/-!
# Saddles at bands

A band with one cap and cup more is a saddle away from the band, also with a cup above or a cap
below.  So is a turnback beside a band from straight strands there, and a band with a turnback on
both sides differs from the bands that are straight at one of its legs.

## Main results

* `FoamCat.IsApartPair.ofSaddleAbove`, `FoamCat.IsApartPair.ofSaddleBelow`: saddles.
* `FoamCat.IsApartPair.appendCups`, `FoamCat.IsApartPair.prependCaps`: more caps and cups.
* `FoamCat.isApartPair_bandWord`: two bands with one centre.
* `FoamCat.isApartPair_turn_right`, `FoamCat.isApartPair_turn_left`: closing a turnback.
* `FoamCat.exists_hasSmoothing_turn`: a turnback beside a band and no turnback there.
* `FoamCat.HasSmoothing.inl_cap`, `FoamCat.HasSmoothing.inr_cup`: the arc of a turnback.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

open PlanarPiece
open TemperleyLiebB (Diagram)

variable {k : Type} [CommRing k] {n n' m b c p : ℕ} {w w' β β₁ γ γ₁ : List PlanarPiece} {δ : ℤ}

/-- Caps followed by cups among further straight strands. -/
theorem IsCapsCups.amongStraight (h : IsCapsCups n w) (c d : ℕ) :
    IsCapsCups (c + (n + d)) (w.map (PlanarPiece.move c)) := by
  obtain ⟨hc, u, v, hu, hv, hf, he⟩ := h
  refine ⟨by rwa [wordCrossings_move], _, _, forall_cap_map_move hu c,
    forall_cup_map_move hv c, ?_, ?_⟩
  · simpa using (hf.pad d).move c
  · simpa using (he.pad d).move c

/-- Caps, then cups. -/
theorem isCapsCups_of_forall {u v : List PlanarPiece} (hu : ∀ x ∈ u, ∃ i, x = PlanarPiece.cap i)
    (hv : ∀ x ∈ v, ∃ i, x = PlanarPiece.cup i) (hf : Fits n (u ++ v)) : IsCapsCups n (u ++ v) :=
  ⟨by rw [wordCrossings_append, wordCrossings_of_caps hu, wordCrossings_of_cups hv],
    u, v, hu, hv, hf, .refl _ _⟩

/-- A band is caps followed by cups. -/
theorem isCapsCups_bandWord (h : c + 2 * m ≤ n) : IsCapsCups n (bandWord c m) := by
  have hf := (isPlanarWord_bandWord h).fits
  rw [bandWord, List.map_append] at hf ⊢
  exact isCapsCups_of_forall (forall_cap_map_move (forall_cap_nestedCaps m) c)
    (forall_cup_map_move (forall_cup_nestedCups m) c) hf

/-- A band among straight strands is a band. -/
theorem map_move_bandWord (c d m : ℕ) :
    (bandWord c m).map (PlanarPiece.move d) = bandWord (d + c) m := by
  simp [bandWord, List.map_map]

/-- Moved nested caps have room. -/
theorem fits_map_move_nestedCaps {μ d : ℕ} (h : d + 2 * μ ≤ n) :
    Fits n ((nestedCaps μ).map (PlanarPiece.move d)) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = d + (2 * μ + e) := ⟨n - (d + 2 * μ), by omega⟩
  exact ((fits_nestedCaps μ).1.pad e).move d

/-- Moved nested cups have room. -/
theorem fits_map_move_nestedCups {μ d : ℕ} (h : d ≤ n) :
    Fits n ((nestedCups μ).map (PlanarPiece.move d)) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = d + (0 + e) := ⟨n - d, by omega⟩
  exact ((fits_nestedCups μ).1.pad e).move d

/-- The band of one more, with the outer cap and cup inside the word. -/
theorem bandWord_succ_outer (c m : ℕ) :
    bandWord c (m + 1) = (nestedCaps m).map (PlanarPiece.move (c + 1)) ++
      [.cap c, .cup c] ++ (nestedCups m).map (PlanarPiece.move (c + 1)) := by
  simp [bandWord, nestedCaps, nestedCups]

/-- Planar words stay planar under the moves. -/
theorem IsPlanarWord.of_wordMove (h : IsPlanarWord n b w) (hm : WordMove n w' w)
    (hc : wordCrossings w' = 0) : IsPlanarWord n b w' :=
  ⟨hm.fits_iff.2 h.fits, hc, hm.wordAfter_eq.symm.trans h.after⟩

namespace IsApartPair

variable [Nontrivial k]

omit [Nontrivial k] in
/-- The other order. -/
theorem swap (h : IsApartPair k n n' β β₁ δ) : IsApartPair k n n' β₁ β δ :=
  ⟨h.planar₁, h.planar, h.capsCups₁, h.capsCups, h.le, fun c d _ _ hD hD' =>
    (h.apart c d hD' hD).symm⟩

omit [Nontrivial k] in
/-- **The moves keep a pair.** -/
theorem ofWordMove (h : IsApartPair k n n' β β₁ δ) (hm : WordMove n γ β)
    (hm₁ : WordMove n γ₁ β₁) (hc : wordCrossings γ = 0) (hc₁ : wordCrossings γ₁ = 0) :
    IsApartPair k n n' γ γ₁ δ := by
  refine ⟨h.planar.of_wordMove hm hc, h.planar₁.of_wordMove hm₁ hc₁, h.capsCups.of_move hm hc,
    h.capsCups₁.of_move hm₁ hc₁, h.le, fun c d _ _ hD hD' => h.apart c d ?_ ?_⟩
  · exact hD.of_wordMove ((hm.pad d).move c).symm (by simp [h.planar.crossings])
  · exact hD'.of_wordMove ((hm₁.pad d).move c).symm (by simp [h.planar₁.crossings])

/-- **A saddle on top of caps and cups.** -/
theorem ofSaddleAbove {j : ℕ} (hj : j ≤ m) (hw : IsPlanarWord n (m + 2) w)
    (hc : IsCapsCups n w) (hm : WordMove n w' (w ++ [.cap j, .cup j])) (hc' : IsCapsCups n w') :
    IsApartPair k n (m + 2) w w' (-1) := by
  have hsad : IsPlanarWord (m + 2) (m + 2) [PlanarPiece.cap j, .cup j] :=
    ⟨⟨by simp [place, ins]; omega, by simp [place, ins, PlanarPiece.after]; omega, trivial⟩, rfl,
      by simp [wordAfter, PlanarPiece.after]⟩
  refine ⟨hw, (hw.append hsad).of_wordMove hm hc'.1, hc, hc', le_rfl, fun c d D D' hD hD' => ?_⟩
  have h' : HasSmoothing k (c + (n + d))
      (w.map (PlanarPiece.move c) ++ [.cap (c + j), .cup (c + j)]) D' 0 :=
    hD'.of_wordMove (by simpa using ((hm.pad d).move c).symm)
      (by simp [hw.crossings, PlanarPiece.crossings])
  have key : ∀ {N B M i : ℕ} {u : List PlanarPiece} {X X' : Diagram N B}, B = M + 2 → i ≤ M →
      HasSmoothing k N u X 0 → HasSmoothing k N (u ++ [.cap i, .cup i]) X' 0 →
      IsApart (-1) X 0 X' 0 := by
    rintro N _ M i u X X' rfl hi h h'
    exact h.isApart_saddle_above hi h'
  exact key (M := c + (m + d)) (by omega) (by omega) hD h'

/-- **A saddle below caps and cups.** -/
theorem ofSaddleBelow {j : ℕ} (hj : j ≤ m) (hw : IsPlanarWord (m + 2) n' w)
    (hc : IsCapsCups (m + 2) w) (hm : WordMove (m + 2) w' ([.cap j, .cup j] ++ w))
    (hc' : IsCapsCups (m + 2) w') : IsApartPair k (m + 2) n' w w' (-1) := by
  have hsad : IsPlanarWord (m + 2) (m + 2) [PlanarPiece.cap j, .cup j] :=
    ⟨⟨by simp [place, ins]; omega, by simp [place, ins, PlanarPiece.after]; omega, trivial⟩, rfl,
      by simp [wordAfter, PlanarPiece.after]⟩
  refine ⟨hw, (hsad.append hw).of_wordMove hm hc'.1, hc, hc', le_rfl, fun c d D D' hD hD' => ?_⟩
  have h' : HasSmoothing k (c + ((m + 2) + d))
      ([.cap (c + j), .cup (c + j)] ++ w.map (PlanarPiece.move c)) D' 0 :=
    hD'.of_wordMove (by simpa using ((hm.pad d).move c).symm)
      (by simp [hw.crossings, PlanarPiece.crossings])
  have key : ∀ {N B M i : ℕ} {u : List PlanarPiece} {X X' : Diagram N B}, N = M + 2 → i ≤ M →
      HasSmoothing k N u X 0 → HasSmoothing k N ([.cap i, .cup i] ++ u) X' 0 →
      IsApart (-1) X 0 X' 0 := by
    rintro _ B M i u X X' rfl hi h h'
    exact h.isApart_saddle_below hi h'
  exact key (M := c + (m + d)) (by omega) (by omega) hD h'

/-- **Cups above both words.** -/
theorem appendCups (h : IsApartPair k n n' β β₁ δ) {v : List PlanarPiece}
    (hv : ∀ x ∈ v, ∃ i, x = PlanarPiece.cup i) (hf : Fits n' v) (hb : wordAfter n' v = b) :
    IsApartPair k n b (β ++ v) (β₁ ++ v) δ := by
  have pv : IsPlanarWord n' b v := ⟨hf, wordCrossings_of_cups hv, hb⟩
  have hc : ∀ {x : List PlanarPiece}, IsPlanarWord n n' x → IsCapsCups n x →
      IsCapsCups n (x ++ v) := fun hx hx' =>
    hx'.append (hx.after.symm ▸ movesToCups_of_forall hv hf)
  refine ⟨h.planar.append pv, h.planar₁.append pv, hc h.planar h.capsCups,
    hc h.planar₁ h.capsCups₁, h.le, fun c d D D' hD hD' => ?_⟩
  have lift : ∀ {N B : ℕ} {x : List PlanarPiece}, IsPlanarWord N B x → IsPlanarWord
      (c + (N + d)) (c + (B + d)) (x.map (PlanarPiece.move c)) := fun {N B x} hx =>
    ⟨(hx.fits.pad d).move c, by simpa using hx.crossings,
      by rw [(hx.fits.pad d).wordAfter_move, hx.fits.wordAfter_pad, hx.after]⟩
  have ex : ∀ {x : List PlanarPiece}, IsPlanarWord n n' x → IsCapsCups n x →
      ∃ E : Diagram (c + (n + d)) (c + (n' + d)),
        HasSmoothing k (c + (n + d)) (x.map (PlanarPiece.move c)) E 0 := by
    intro x hx hx'
    obtain ⟨b', E, hE⟩ := (hx'.amongStraight c d).exists_hasSmoothing k
    obtain rfl : b' = c + (n' + d) := hE.wordAfter_eq.symm.trans (lift hx).after
    exact ⟨E, hE⟩
  obtain ⟨E, hE⟩ := ex h.planar h.capsCups
  obtain ⟨E', hE'⟩ := ex h.planar₁ h.capsCups₁
  rw [List.map_append] at hD hD'
  exact (h.apart c d hE hE').append_right hE hE' (lift h.planar) (lift h.planar₁) (lift pv)
    hD hD' h.le

/-- **Caps below both words.** -/
theorem prependCaps (h : IsApartPair k n n' β β₁ δ) {N : ℕ} {u : List PlanarPiece}
    (hu : ∀ x ∈ u, ∃ i, x = PlanarPiece.cap i) (hf : Fits N u) (ha : wordAfter N u = n) :
    IsApartPair k N n' (u ++ β) (u ++ β₁) δ := by
  have pu : IsPlanarWord N n u := ⟨hf, wordCrossings_of_caps hu, ha⟩
  have hc : ∀ {x : List PlanarPiece}, IsCapsCups n x → IsCapsCups N (u ++ x) := fun hx' =>
    IsCapsCups.prepend (movesToCaps_of_forall hu hf) (by rwa [ha])
  refine ⟨pu.append h.planar, pu.append h.planar₁, hc h.capsCups, hc h.capsCups₁, h.le,
    fun c d D D' hD hD' => ?_⟩
  have lift : ∀ {N B : ℕ} {x : List PlanarPiece}, IsPlanarWord N B x → IsPlanarWord
      (c + (N + d)) (c + (B + d)) (x.map (PlanarPiece.move c)) := fun {N B x} hx =>
    ⟨(hx.fits.pad d).move c, by simpa using hx.crossings,
      by rw [(hx.fits.pad d).wordAfter_move, hx.fits.wordAfter_pad, hx.after]⟩
  have ex : ∀ {x : List PlanarPiece}, IsPlanarWord n n' x → IsCapsCups n x →
      ∃ E : Diagram (c + (n + d)) (c + (n' + d)),
        HasSmoothing k (c + (n + d)) (x.map (PlanarPiece.move c)) E 0 := by
    intro x hx hx'
    obtain ⟨b', E, hE⟩ := (hx'.amongStraight c d).exists_hasSmoothing k
    obtain rfl : b' = c + (n' + d) := hE.wordAfter_eq.symm.trans (lift hx).after
    exact ⟨E, hE⟩
  obtain ⟨E, hE⟩ := ex h.planar h.capsCups
  obtain ⟨E', hE'⟩ := ex h.planar₁ h.capsCups₁
  rw [List.map_append] at hD hD'
  exact (h.apart c d hE hE').append_left hE hE' (lift h.planar) (lift h.planar₁) (lift pu)
    hD hD' h.le

/-- One more cup above. -/
theorem snocCup (h : IsApartPair k n n' β β₁ δ) (hp : p ≤ n') :
    IsApartPair k n (n' + 2) (β ++ [.cup p]) (β₁ ++ [.cup p]) δ :=
  h.appendCups (by simp) ⟨by simpa [place, ins] using hp, trivial⟩
    (by simp [wordAfter, PlanarPiece.after])

/-- One more cap below. -/
theorem consCap (h : IsApartPair k n n' β β₁ δ) (hp : p ≤ n) :
    IsApartPair k (n + 2) n' (.cap p :: β) (.cap p :: β₁) δ :=
  h.prependCaps (u := [.cap p]) (by simp) ⟨by simp [place, ins]; omega, trivial⟩
    (by simp [wordAfter, PlanarPiece.after])

omit [Nontrivial k] in
/-- **The smoothings of the two words** without padding, and their distance. -/
theorem exists_hasSmoothing (h : IsApartPair k n n' β β₁ δ) :
    ∃ D D' : Diagram n n', HasSmoothing k n β D 0 ∧ HasSmoothing k n β₁ D' 0 ∧
      IsApart δ D 0 D' 0 := by
  have ex : ∀ {x : List PlanarPiece}, IsPlanarWord n n' x → IsCapsCups n x →
      ∃ E : Diagram n n', HasSmoothing k n x E 0 := by
    intro x hx hx'
    obtain ⟨b', E, hE⟩ := hx'.exists_hasSmoothing k
    obtain rfl : b' = n' := hE.wordAfter_eq.symm.trans hx.after
    exact ⟨E, hE⟩
  obtain ⟨D, hD⟩ := ex h.planar h.capsCups
  obtain ⟨D', hD'⟩ := ex h.planar₁ h.capsCups₁
  have key : ∀ {N B : ℕ} {E E' : Diagram n n'}, n = N → n' = B →
      (∀ {F F' : Diagram N B}, HasSmoothing k N β F 0 → HasSmoothing k N β₁ F' 0 →
        IsApart δ F 0 F' 0) →
      HasSmoothing k n β E 0 → HasSmoothing k n β₁ E' 0 → IsApart δ E 0 E' 0 := by
    rintro _ _ E E' rfl rfl h' hE hE'
    exact h' hE hE'
  refine ⟨D, D', hD, hD', key (N := 0 + (n + 0)) (B := 0 + (n' + 0)) (by omega) (by omega)
    (fun hF hF' => h.apart 0 0 ?_ ?_) hD hD'⟩
  · simpa using hF
  · simpa using hF'

end IsApartPair

/-! ### The arc of a turnback -/

/-- **A cap below joins its two legs.** -/
theorem HasSmoothing.inl_cap [Nontrivial k] {D : Diagram (n + 2) b} {l : ℕ}
    (hw : IsPlanarWord n b w)
    (h : HasSmoothing k (n + 2) (.cap p :: w) D l) (hp : p ≤ n) :
    D.1 (Sum.inl ⟨p, by omega⟩) = Sum.inl ⟨p + 1, by omega⟩ := by
  obtain ⟨O, hO, -⟩ := hw.exists_smoothing (k := k)
  obtain ⟨rfl, -⟩ := h.unique (hO.cons_cap hp)
  exact (TemperleyLiebB.capAtPartner_stack_spec hp
    (O.toDiagram (m := n) (n := b)).isPairing).1

/-- **A cup above joins its two legs.** -/
theorem HasSmoothing.inr_cup [Nontrivial k] {D : Diagram n (b + 2)} {l : ℕ}
    (hw : IsPlanarWord n b w)
    (h : HasSmoothing k n (w ++ [.cup p]) D l) (hp : p ≤ b) :
    D.1 (Sum.inr ⟨p, by omega⟩) = Sum.inr ⟨p + 1, by omega⟩ := by
  obtain ⟨O, hO, -⟩ := hw.exists_smoothing (k := k)
  obtain ⟨rfl, -⟩ := h.unique (hO.snoc_cup hp)
  rw [Diagram.cupAt]
  rw [← Diagram.flip_flip (O.toDiagram (m := n) (n := b)), ← Diagram.flip_comp]
  exact congrArg Sum.swap (TemperleyLiebB.capAtPartner_stack_spec hp
    (O.toDiagram (m := n) (n := b)).flip.isPairing).1

/-- **A turnback below is not straight strands there**: a band beside it is another diagram. -/
theorem HasSmoothing.ne_band_of_cap [Nontrivial k] {D D' : Diagram (n + 2) (n + 2)} {l : ℕ}
    (hw : IsPlanarWord n (n + 2) w) (h : HasSmoothing k (n + 2) (.cap p :: w) D l) (hp : p ≤ n)
    (hD' : IsBandDiagram c m D') (hoff : p < c ∨ c + 2 * m ≤ p + 1) : D ≠ D' := fun e => by
  have e₁ := h.inl_cap hw hp
  rw [e] at e₁
  rcases hoff with hoff | hoff
  · rw [hD'.straight ⟨p, by omega⟩ (Or.inl hoff)] at e₁
    exact Sum.inr_ne_inl e₁
  · have e₂ := congrArg D'.1 e₁
    rw [D'.2.1, hD'.straight ⟨p + 1, by omega⟩ (Or.inr hoff)] at e₂
    exact Sum.inl_ne_inr e₂

/-- A band with a turnback beside it is caps followed by cups. -/
theorem isCapsCups_turn (h : c + 2 * m ≤ n) (hp : p ≤ n) :
    IsPlanarWord (n + 2) (n + 2) (.cap p :: bandWord c m ++ [.cup p]) ∧
      IsCapsCups (n + 2) (.cap p :: bandWord c m ++ [.cup p]) := by
  have pb := isPlanarWord_bandWord h
  refine ⟨(IsPlanarWord.append (m := n) (v := [.cap p]) ⟨⟨by simp [place, ins]; omega, trivial⟩,
      rfl, by simp [wordAfter, PlanarPiece.after]⟩ pb).append (c := n + 2)
        ⟨⟨by simpa [place, ins] using hp, trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩,
    ?_⟩
  refine IsCapsCups.prepend (u := [.cap p]) (movesToCaps_of_forall (by simp)
    ⟨by simp [place, ins]; omega, trivial⟩) ?_
  simp only [wordAfter, PlanarPiece.after, Nat.add_sub_cancel]
  exact (isCapsCups_bandWord h).append (pb.after.symm ▸
    movesToCups_of_forall (by simp) ⟨by simpa [place, ins] using hp, trivial⟩)

/-- **A band with a turnback beside it and a band that is straight there are different
diagrams**, so two saddles between them compose to a canonical class. -/
theorem exists_hasSmoothing_turn [Nontrivial k] {c' m' : ℕ} (h : c + 2 * m ≤ n) (hp : p ≤ n)
    (h' : c' + 2 * m' ≤ n + 2) (hoff : p < c' ∨ c' + 2 * m' ≤ p + 1) :
    ∃ D D' : Diagram (n + 2) (n + 2),
      HasSmoothing k (n + 2) (.cap p :: bandWord c m ++ [.cup p]) D 0 ∧
      HasSmoothing k (n + 2) (bandWord c' m') D' 0 ∧ IsBandDiagram c' m' D' ∧ D ≠ D' := by
  obtain ⟨pt, ct⟩ := isCapsCups_turn h hp
  obtain ⟨b', D, hD⟩ := ct.exists_hasSmoothing k
  obtain rfl : b' = n + 2 := hD.wordAfter_eq.symm.trans pt.after
  obtain ⟨D', hD', hb⟩ := exists_hasSmoothing_bandWord k h'
  refine ⟨D, D', hD, hD', hb, ?_⟩
  exact HasSmoothing.ne_band_of_cap (w := bandWord c m ++ [.cup p])
    ((isPlanarWord_bandWord h).append
      ⟨⟨by simpa [place, ins] using hp, trivial⟩, rfl, by simp [wordAfter, PlanarPiece.after]⟩)
    (by simpa using hD) hp hb hoff

/-! ### The pairs at bands -/

variable [Nontrivial k]

variable (k) in
/-- **Two bands with one centre**, one cap and cup apart. -/
theorem isApartPair_bandWord {j : ℕ} (h : c + 2 * (j + 1) ≤ n) :
    IsApartPair k n n (bandWord (c + 1) j) (bandWord c (j + 1)) (-1) := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 2 + 2 * j := ⟨n - 2 - 2 * j, by omega⟩
  have h₀ : IsApartPair k (e + 2) (e + 2) [] [.cap c, .cup c] (-1) :=
    IsApartPair.ofSaddleAbove (j := c) (by omega) ⟨trivial, rfl, rfl⟩ (isCapsCups_nil _)
      (.refl _ _) (isCapsCups_of_forall (u := [.cap c]) (v := [.cup c]) (by simp) (by simp)
        ⟨by simp [place, ins]; omega, by simp [place, ins, PlanarPiece.after]; omega, trivial⟩)
  have hu := forall_cap_map_move (forall_cap_nestedCaps j) (c + 1)
  have hv := forall_cup_map_move (forall_cup_nestedCups j) (c + 1)
  have fu := fits_map_move_nestedCaps (n := e + 2 + 2 * j) (μ := j) (d := c + 1) (by omega)
  have fv := fits_map_move_nestedCups (n := e + 2) (μ := j) (d := c + 1) (by omega)
  have := (h₀.appendCups hv fv (wordAfter_map_move_nestedCups (by omega))).prependCaps hu fu
    (by rw [wordAfter_map_move_nestedCaps (by omega)]; omega)
  rw [bandWord_succ_outer]
  simpa [bandWord] using this

variable (k) in
/-- **Closing a turnback to the right of a band.** -/
theorem isApartPair_turn_right (h : c + 2 * m ≤ p) (hp : p ≤ n) :
    IsApartPair k (n + 2) (n + 2) (bandWord c m) (.cap p :: bandWord c m ++ [.cup p]) (-1) := by
  refine IsApartPair.ofSaddleAbove (j := p) hp (isPlanarWord_bandWord (by omega))
    (isCapsCups_bandWord (by omega)) ?_ (isCapsCups_turn (by omega) hp).2
  have pb := isPlanarWord_bandWord (n := p) h
  have hm := WordMove.interchange pb.fits (m' := n + 2 - p) (v := [.cap 0])
    ⟨by simp [place, ins]; omega, trivial⟩
  rw [pb.after, show p + (n + 2 - p) = n + 2 by omega] at hm
  simp only [List.map_cons, List.map_nil, move_cap, Nat.add_zero, List.singleton_append] at hm
  simpa using (hm.append [.cup p]).symm

variable (k) in
/-- **Closing a turnback to the left of a band.** -/
theorem isApartPair_turn_left (hpc : p ≤ c) (h : c + 2 * m ≤ n) :
    IsApartPair k (n + 2) (n + 2) (bandWord (c + 2) m) (.cap p :: bandWord c m ++ [.cup p])
      (-1) := by
  refine IsApartPair.ofSaddleAbove (j := p) (by omega) (isPlanarWord_bandWord (by omega))
    (isCapsCups_bandWord (by omega)) ?_ (isCapsCups_turn h (by omega)).2
  have hm := WordMove.interchange (m := p + 2) (m' := n - p) (w := [.cap p])
    ⟨by simp [place, ins], trivial⟩ (isPlanarWord_bandWord (c := c - p) (n := n - p)
      (m := m) (by omega)).fits
  simp only [wordAfter, PlanarPiece.after, Nat.add_sub_cancel, map_move_bandWord] at hm
  rw [show p + (c - p) = c by omega, show p + 2 + (c - p) = c + 2 by omega,
    show p + 2 + (n - p) = n + 2 by omega] at hm
  simpa using hm.append [.cup p]

end FoamCat

end
