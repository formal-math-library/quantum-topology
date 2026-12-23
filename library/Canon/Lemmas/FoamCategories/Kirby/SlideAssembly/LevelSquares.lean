/-
Saddles between the levels of a band pass the rings on the free parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.LevelRings
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.RingSquares

/-!
# Rings past the saddles of a band

A saddle out of a band or back frees or takes a parallel next to it, so a ring on the free
parallels keeps its place among all of them.  The two ring words are a saddle apart, and the
turnback at the end of the way differs from both bands past two parallels more.  So saddles and
rings commute up to units: the generators of the levels pass the saddles.

## Main results

* `FoamCat.TangleMarking.IsBandSite.exists_levelRing_down`: rings pass a saddle out of the band.
* `FoamCat.TangleMarking.IsBandSite.exists_levelCup_back`: cups pass a saddle back.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

open PlanarPiece (move)
open TemperleyLiebB (Diagram)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}

/-- At the end of the way a ring word is its word between a cap and a cup at one place. -/
theorem endWord_ringWord (m : Fin r → ℕ) (i : Fin r) (a P₀ : ℕ) (β : List PlanarPiece) :
    M.endWord m i a P₀ (M.ringWord m i a P₀ β) =
      .cap (M.markOffset m i P₀ + if M.runsUp (M.point i) then a else m i - a) :: β ++
        [.cup (M.markOffset m i P₀ + if M.runsUp (M.point i) then a else m i - a)] := by
  simp only [endWord, ringWord]
  cases M.runsUp (M.point i) <;> simp

variable {m : Fin r → ℕ} {i : Fin r} {a₀ P₀ w : ℕ} (h : M.IsBandSite m i a₀ P₀)
  (hw : (M.siteLevel m i)[M.besidePlace i P₀]? = some w) {k : Type} [Field k]

include h hw

namespace IsBandSite

/-- **The ring words of neighbouring levels are a saddle apart.** -/
theorem isApartPair_levelRing {N j P : ℕ} (hj : j < w) (hjN : j < N) (hP : P ≤ N) :
    IsApartPair k (h.colourAt N P hP).siteWidth (h.colourAt N P hP).siteWidth'
      (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w j))
      (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w (j + 1))) (-1) := by
  obtain ⟨n, e₁, e₂, hle, en⟩ := (h.colourAt N P hP).exists_siteWidth
  rw [(h.bundles_colour hw N).2] at en
  rw [Function.update_self] at hle
  have hb : IsApartPair k n n (M.levelBand i P₀ N w j) (M.levelBand i P₀ N w (j + 1)) (-1) := by
    rw [levelBand, levelBand, if_pos ⟨hjN.le, hj.le⟩, if_pos ⟨hjN, hj⟩,
      show M.bandStart i P₀ N w j = M.bandStart i P₀ N w (j + 1) + 1 by
        simp only [bandStart]; split_ifs <;> omega]
    refine isApartPair_bandWord k ?_
    subst en
    simp only [bandStart]
    split_ifs <;> omega
  rw [e₁, e₂, ringWord, ringWord, Function.update_self]
  cases M.runsUp (M.point i) <;> simp only [Bool.false_eq_true, if_false, if_true, Nat.add_zero]
  · exact hb.consCap (by omega)
  · exact hb.snocCup (by omega)

/-- **The turnback round a band is no band past two parallels more** of at most one more cap. -/
theorem ne_levelBand_of_endWord {N j j' a b P : ℕ} (hj : j ≤ w) (hj' : j' ≤ w)
    (hj₁ : j' ≤ j + 1) (hN : a + b + j = N) (hP : M.ringPlace i P₀ j a b = P) :
    let m₀ := Function.update m i N
    let m₂ := Function.update m₀ i (m₀ i + 2)
    ∀ {D D' : Diagram (M.siteStrands m₂ i) (M.siteStrands m₂ i)},
      HasSmoothing k _ ((M.endWord m₀ i P P₀ (M.ringWord m₀ i P P₀
        (M.levelBand i P₀ N w j))).map (move (M.siteOffset m₂ i P₀))) D 0 →
      HasSmoothing k _ ((M.levelBand i P₀ (N + 2) w j').map
        (move (M.siteOffset m₂ i P₀))) D' 0 → D ≠ D' := by
  intro m₀ m₂ D D' hD hD'
  subst hN hP
  obtain ⟨-, hp⟩ := h.ringPlace_spec hw (j := j) (a := a) (b := b)
  rw [endWord_ringWord, show m₀ i = a + b + j from Function.update_self .., hp] at hD
  simp only [levelBand, show j ≤ a + b + j by omega, hj, and_self, if_true, List.map_cons,
    List.map_append, List.map_nil, map_move_bandWord, PlanarPiece.move_cap,
    PlanarPiece.move_cup] at hD
  simp only [levelBand, show j' ≤ a + b + j + 2 by omega, hj', and_self, if_true,
    map_move_bandWord] at hD'
  have hle := h.offset_add_le hw (a + b + j + 2)
  rw [show Function.update m i (a + b + j + 2) = m₂ by
    simp [m₂, m₀, Function.update_idem]] at hle
  have key : ∀ {S x c c' : ℕ} {E E' : Diagram S S}, c + 2 * j + 2 ≤ S → c' + 2 * j' ≤ S →
      x + 2 ≤ S → (x < c' ∨ c' + 2 * j' ≤ x + 1) →
      HasSmoothing k S (.cap x :: bandWord c j ++ [.cup x]) E 0 →
      HasSmoothing k S (bandWord c' j') E' 0 → E ≠ E' := by
    intro S x c c' E E' hc hc' hx hoff hE hE'
    obtain ⟨n, rfl⟩ : ∃ n, S = n + 2 := ⟨S - 2, by omega⟩
    obtain ⟨B, hB, hb⟩ := exists_hasSmoothing_bandWord k (show c' + 2 * j' ≤ n + 2 by omega)
    obtain ⟨rfl, -⟩ := hE'.unique hB
    exact HasSmoothing.ne_band_of_cap (w := bandWord c j ++ [.cup x])
      ((isPlanarWord_bandWord (n := n) (show c + 2 * j ≤ n by omega)).append
        ⟨⟨by simp [PlanarPiece.place, PlanarPiece.ins]; omega, trivial⟩, rfl,
          by simp [wordAfter, PlanarPiece.after]⟩)
      (by simpa using hE) (by omega) hb hoff
  refine key ?_ ?_ ?_ ?_ hD hD'
  all_goals by_cases hl : (M.point i).2 = P₀ <;> simp only [bandStart, hl, if_true, if_false] <;>
    omega

/-- The smoothings of a ring at a level, with names for the colour and the place. -/
theorem exists_smoothings_levelRingAt {N j a b P : ℕ} (hj : j ≤ w) (hN : a + b + j = N)
    (hP : M.ringPlace i P₀ j a b = P) :
    let m₀ := Function.update m i N
    let m₂ := Function.update m₀ i (m₀ i + 2)
    let β' := M.ringWord m₀ i P P₀ (M.levelBand i P₀ N w j)
    ∃ (E : Diagram (M.siteStrands m₀ i) (M.siteStrands m₀ i))
      (D' Dw : Diagram (M.siteStrands m₂ i) (M.siteStrands m₂ i)),
      HasSmoothing k _ ((M.levelBand i P₀ N w j).map (move (M.siteOffset m₀ i P₀))) E 0 ∧
      HasSmoothing k _ ((M.startWord m₀ i P P₀ β').map (move (M.siteOffset m₀ i P₀))) E 1 ∧
      HasSmoothing k _ ((M.endWord m₀ i P P₀ β').map (move (M.siteOffset m₂ i P₀))) D' 0 ∧
      HasSmoothing k _ ((M.levelBand i P₀ (N + 2) w j).map
        (move (M.siteOffset m₂ i P₀))) Dw 0 := by
  subst hN hP
  obtain ⟨-, E, D', Dw, h₁, h₂, h₃, h₄, -⟩ :=
    h.exists_smoothings_levelRing (k := k) hw (a := a) (b := b) hj
  exact ⟨E, D', Dw, h₁, h₂, h₄, h₃⟩

variable {q q' : ℕ → ℤ}

/-- The saddle of two bands past two parallels more, read at the cable of a ring. -/
theorem exists_lift_bandSaddle {N j j' : ℕ} (hj : j ≤ N ∧ j ≤ w) (hj' : j' ≤ N ∧ j' ≤ w)
    {g g' : ℤ} (hg : g - g' = -(((j : ℤ) - j').natAbs : ℤ)) {m₂ : Fin r → ℕ} {P : ℕ}
    (h₂ : M.IsBandSite m₂ i P P₀) (e : m₂ = Function.update m i N)
    {hW : M.IsSiteWord m₂ i P₀ (M.levelBand i P₀ N w j)}
    {hW' : M.IsSiteWord m₂ i P₀ (M.levelBand i P₀ N w j')}
    (E : h₂.siteArrow k q q' g hW = h.bandArrow hw k q q' N j g)
    (E' : h₂.siteArrow k q q' g' hW' = h.bandArrow hw k q q' N j' g') :
    ∃ (V : siteStage k g hW ⟶ siteStage k g' hW')
      (R : h₂.siteArrow k q q' g hW ⟶ h₂.siteArrow k q q' g' hW'),
      V ≠ 0 ∧ IsLift (2 * (M.point i).1 + 1) V R ∧
      R ≫ eqToHom E' = eqToHom E ≫ h.bandSaddle hw k q q' (rfl : N = N) j j' g g' := by
  subst e
  have ht := h.isTopPair_levelBand hw (k := k) hj hj' hg
  refine ⟨_, _, topClass_ne_zero 0 ht, h.isLift_bandSaddle hw ht, ?_⟩
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

variable {j j' a b a' b' N N' N₁ N₁' P P' : ℕ} {g g' : ℤ}

section

variable (hj : j ≤ w) (hj' : j' ≤ w) (hd : j + 1 = j' ∨ j' + 1 = j) (hN : a + b + j = N)
  (hN' : a' + b' + j' = N') (hP : M.ringPlace i P₀ j a b = P)
  (hP' : M.ringPlace i P₀ j' a' b' = P') (eP : P = P') (h₁ : N + 2 = N₁) (hPN : P ≤ N)
  (hPN' : P' ≤ N') (hg : g - g' = -1)
  {hβ' : IsPlanarWord (h.colourAt N P hPN).siteWidth (h.colourAt N P hPN).siteWidth'
    (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w j))}
  {hβ₁' : IsPlanarWord (h.colourAt N' P' hPN').siteWidth (h.colourAt N' P' hPN').siteWidth'
    (M.ringWord (Function.update m i N') i P' P₀ (M.levelBand i P₀ N' w j'))}
  {hW : M.IsSiteWord (Function.update (Function.update m i N) i
    (Function.update m i N i + 2)) i P₀ (M.levelBand i P₀ N₁ w j)}
  {hW₁ : M.IsSiteWord (Function.update (Function.update m i N') i
    (Function.update m i N' i + 2)) i P₀ (M.levelBand i P₀ N₁' w j')}

include hj hj' hd hN hN' hP hP' eP h₁ hg

/-- A saddle of bands passes a ring born. -/
theorem eqUpToUnit_bandSaddle_ringBirth (e : N = N') (e₁ : N₁ = N₁')
    (E : (h.colourAt N P hPN).update.siteArrow k q q' g hW = h.bandArrow hw k q q' N₁ j g)
    (E' : (h.colourAt N' P' hPN').update.siteArrow k q q' g' hW₁ =
      h.bandArrow hw k q q' N₁' j' g')
    {f : h.bandArrow hw k q q' N j g ⟶ (h.colourAt N P hPN).update.siteArrow k q q' g hW}
    {f' : h.bandArrow hw k q q' N' j' g' ⟶
      (h.colourAt N' P' hPN').update.siteArrow k q q' g' hW₁}
    (hf : (h.colourAt N P hPN).IsRingBirth (h.isSiteWord_levelBand hw N j) hβ' hW f)
    (hf' : (h.colourAt N' P' hPN').IsRingBirth (h.isSiteWord_levelBand hw N' j') hβ₁' hW₁ f') :
    EqUpToUnit k (h.bandSaddle hw k q q' e j j' g g' ≫ f' ≫ eqToHom E')
      ((f ≫ eqToHom E) ≫ h.bandSaddle hw k q q' e₁ j j' g g') := by
  subst e e₁ eP h₁
  obtain ⟨E₀, D, Dw, hE₀, hS, hD, hDw⟩ := h.exists_smoothings_levelRingAt (k := k) hw hj hN hP
  obtain ⟨E₁, D₁, Dw₁, hE₁, hS₁, hD₁, hDw₁⟩ :=
    h.exists_smoothings_levelRingAt (k := k) hw hj' hN' hP'
  have hp : IsApartPair k (h.colourAt N P hPN).siteWidth (h.colourAt N P hPN).siteWidth'
      (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w j))
      (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w j')) (-1) := by
    rcases hd with rfl | rfl
    · exact h.isApartPair_levelRing hw (by omega) (by omega) hPN
    · exact (h.isApartPair_levelRing hw (by omega) (by omega) hPN).swap
  have ht := h.isTopPair_levelBand hw (k := k) (show j ≤ N ∧ j ≤ w by omega)
    (show j' ≤ N ∧ j' ≤ w by omega) (g := g) (g' := g') (by omega)
  obtain ⟨V', R', hV', hR', eR⟩ := h.exists_lift_bandSaddle hw (k := k) (q := q) (q' := q')
    (show j ≤ N + 2 ∧ j ≤ w by omega) (show j' ≤ N + 2 ∧ j' ≤ w by omega) (g := g) (g' := g')
    (by omega) (h.colourAt N P hPN).update (by simp [Function.update_idem]) E E'
  have key := (IsRingBirth.eqUpToUnit_saddle (h.colourAt N P hPN) hE₀ hE₁ hS hS₁ hp hD hD₁ hDw hDw₁
    hg (topClass_ne_zero 0 ht) (h.isLift_bandSaddle hw ht) hV' hR'
    (h.ne_levelBand_of_endWord hw hj hj' (by omega) hN hP hD hDw₁) hf hf').comp_right (eqToHom E')
  simp only [Category.assoc, eR] at key ⊢
  exact key

/-- A saddle of bands passes a ring closed. -/
theorem eqUpToUnit_bandSaddle_ringDeath (e : N = N') (e₁ : N₁ = N₁')
    (E : h.bandArrow hw k q q' N₁ j g = (h.colourAt N P hPN).update.siteArrow k q q' g hW)
    (E' : h.bandArrow hw k q q' N₁' j' g' =
      (h.colourAt N' P' hPN').update.siteArrow k q q' g' hW₁)
    {f : (h.colourAt N P hPN).update.siteArrow k q q' g hW ⟶ h.bandArrow hw k q q' N j g}
    {f' : (h.colourAt N' P' hPN').update.siteArrow k q q' g' hW₁ ⟶
      h.bandArrow hw k q q' N' j' g'}
    (hf : (h.colourAt N P hPN).IsRingDeath (h.isSiteWord_levelBand hw N j) hβ' hW f)
    (hf' : (h.colourAt N' P' hPN').IsRingDeath (h.isSiteWord_levelBand hw N' j') hβ₁' hW₁ f') :
    EqUpToUnit k ((eqToHom E ≫ f) ≫ h.bandSaddle hw k q q' e j j' g g')
      (h.bandSaddle hw k q q' e₁ j j' g g' ≫ eqToHom E' ≫ f') := by
  subst e e₁ eP h₁
  obtain ⟨E₀, D, Dw, hE₀, hS, hD, hDw⟩ := h.exists_smoothings_levelRingAt (k := k) hw hj hN hP
  obtain ⟨E₁, D₁, Dw₁, hE₁, hS₁, hD₁, hDw₁⟩ :=
    h.exists_smoothings_levelRingAt (k := k) hw hj' hN' hP'
  have hp : IsApartPair k (h.colourAt N P hPN).siteWidth (h.colourAt N P hPN).siteWidth'
      (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w j))
      (M.ringWord (Function.update m i N) i P P₀ (M.levelBand i P₀ N w j')) (-1) := by
    rcases hd with rfl | rfl
    · exact h.isApartPair_levelRing hw (by omega) (by omega) hPN
    · exact (h.isApartPair_levelRing hw (by omega) (by omega) hPN).swap
  have ht := h.isTopPair_levelBand hw (k := k) (show j ≤ N ∧ j ≤ w by omega)
    (show j' ≤ N ∧ j' ≤ w by omega) (g := g) (g' := g') (by omega)
  obtain ⟨V', R', hV', hR', eR⟩ := h.exists_lift_bandSaddle hw (k := k) (q := q) (q' := q')
    (show j ≤ N + 2 ∧ j ≤ w by omega) (show j' ≤ N + 2 ∧ j' ≤ w by omega) (g := g) (g' := g')
    (by omega) (h.colourAt N P hPN).update (by simp [Function.update_idem]) E.symm E'.symm
  have key := (IsRingDeath.eqUpToUnit_saddle (h.colourAt N P hPN) hE₀ hE₁ hS hS₁ hp hD hD₁ hDw hDw₁
    hg (topClass_ne_zero 0 ht) (h.isLift_bandSaddle hw ht) hV' hR'
    (h.ne_levelBand_of_endWord hw hj' hj (by omega) hN' hP' hD₁ hDw).symm hf hf').comp_left
      (eqToHom E)
  have eR' : eqToHom E ≫ R' = h.bandSaddle hw k q q' (rfl : N + 2 = N + 2) j j' g g' ≫
      eqToHom E' := by
    have := congrArg (fun x => eqToHom E ≫ x ≫ eqToHom E') eR
    simpa using this
  rw [← Category.assoc _ R', eR', Category.assoc] at key
  simp only [Category.assoc] at key ⊢
  exact key

end

variable {g₀ t t' : ℤ} {n n' n₁ n₁' : ℕ}

/-- **A saddle of bands passes the cups of the levels.** -/
theorem eqUpToUnit_bandSaddle_levelCup (hj : j ≤ w) (hj' : j' ≤ w)
    (hd : j + 1 = j' ∨ j' + 1 = j) (hn : a + b = n) (hn' : a' + b' = n')
    (eP : M.ringPlace i P₀ j a b = M.ringPlace i P₀ j' a' b') (ht : t - t' = 1)
    (e : n + j = n' + j') (e₁ : n₁ + j = n₁' + j')
    {f : h.bandLevel hw k q q' g₀ j t n ⟶ h.bandLevel hw k q q' g₀ j t n₁}
    {f' : h.bandLevel hw k q q' g₀ j' t' n' ⟶ h.bandLevel hw k q q' g₀ j' t' n₁'}
    (hf : h.IsLevelCup hw k q q' g₀ j (M.ringPlace i P₀ j a b) f)
    (hf' : h.IsLevelCup hw k q q' g₀ j' (M.ringPlace i P₀ j' a' b') f') :
    EqUpToUnit k (h.bandSaddle hw k q q' e j j' (g₀ - t) (g₀ - t') ≫ f')
      (f ≫ h.bandSaddle hw k q q' e₁ j j' (g₀ - t) (g₀ - t')) := by
  obtain ⟨ha, hn₁, _, _, E, f₀, hr, rfl⟩ := hf
  obtain ⟨ha', -, _, _, E', f₀', hr', rfl⟩ := hf'
  exact h.eqUpToUnit_bandSaddle_ringBirth hw hj hj' hd (by omega) (by omega) rfl rfl eP
    (by omega) ha ha' (by omega) e e₁ E E' hr hr'

/-- **A saddle of bands passes the caps of the levels.** -/
theorem eqUpToUnit_bandSaddle_levelCap (hj : j ≤ w) (hj' : j' ≤ w)
    (hd : j + 1 = j' ∨ j' + 1 = j) (hn : a + b = n) (hn' : a' + b' = n')
    (eP : M.ringPlace i P₀ j a b = M.ringPlace i P₀ j' a' b') (ht : t - t' = 1)
    (e : n + j = n' + j') (e₁ : n₁ + j = n₁' + j')
    {f : h.bandLevel hw k q q' g₀ j t n₁ ⟶ h.bandLevel hw k q q' g₀ j t n}
    {f' : h.bandLevel hw k q q' g₀ j' t' n₁' ⟶ h.bandLevel hw k q q' g₀ j' t' n'}
    (hf : h.IsLevelCap hw k q q' g₀ j (M.ringPlace i P₀ j a b) f)
    (hf' : h.IsLevelCap hw k q q' g₀ j' (M.ringPlace i P₀ j' a' b') f') :
    EqUpToUnit k (f ≫ h.bandSaddle hw k q q' e j j' (g₀ - t) (g₀ - t'))
      (h.bandSaddle hw k q q' e₁ j j' (g₀ - t) (g₀ - t') ≫ f') := by
  obtain ⟨ha, hn₁, _, _, E, f₀, hr, rfl⟩ := hf
  obtain ⟨ha', -, _, _, E', f₀', hr', rfl⟩ := hf'
  exact h.eqUpToUnit_bandSaddle_ringDeath hw hj hj' hd (by omega) (by omega) rfl rfl eP
    (by omega) ha ha' (by omega) e e₁ E E' hr hr'

variable {s s' : ℤ} {n₂ n₃ : ℕ}

/-- **Rings pass a saddle out of the band**: the identities `gen_down` of the levels. -/
theorem exists_levelRing_down (hj : j < w) (c : DottedTLGen) (hc : c ≠ .dot)
    (hn : a + c.dom + b = n) (hm : a + c.cod + b = n₁) (hd : c.degree = t - s)
    (ht : t - t' = 1) (hs : s - s' = 1) (hn₂ : n + 1 = n₂) (hn₃ : n₁ + 1 = n₃)
    (hn' : a + 1 + c.dom + b = n₂) (hm' : a + 1 + c.cod + b = n₃) (hd' : c.degree = t' - s') :
    ∃ e : kˣ, h.levelGen hw k q q' g₀ (j + 1) c a b hn hm hd ≫
        h.levelDown hw k q q' g₀ j hs hn₃ =
      (e : k) • (h.levelDown hw k q q' g₀ j ht hn₂ ≫
        h.levelGen hw k q q' g₀ j c (a + 1) b hn' hm' hd') := by
  have eP : M.ringPlace i P₀ (j + 1) a b = M.ringPlace i P₀ j (a + 1) b := by
    simp only [ringPlace]
    split_ifs <;> omega
  match c, hc with
  | .dot, hc => exact absurd rfl hc
  | .cup, _ =>
    obtain rfl : s = t := by simp only [DottedTLGen.degree] at hd; omega
    obtain rfl : s' = t' := by omega
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn' hm'
    exact (h.eqUpToUnit_bandSaddle_levelCup hw hj hj.le (Or.inr rfl) (a := a) (b := b)
      (a' := a + 1) (b' := b) (by omega) (by omega) eP ht _ _
      (h.isLevelCup_levelGen_cup hw hj hn hm hd)
      (h.isLevelCup_levelGen_cup hw hj.le hn' hm' hd')).symm
  | .cap, _ =>
    obtain rfl : s = t := by simp only [DottedTLGen.degree] at hd; omega
    obtain rfl : s' = t' := by omega
    simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn' hm'
    exact h.eqUpToUnit_bandSaddle_levelCap hw hj hj.le (Or.inr rfl) (a := a) (b := b)
      (a' := a + 1) (b' := b) (by omega) (by omega) eP ht _ _
      (h.isLevelCap_levelGen_cap hw hj hn hm hd)
      (h.isLevelCap_levelGen_cap hw hj.le hn' hm' hd')

/-- **Cups pass a saddle back**: the identities `gen_back` of the levels at cups. -/
theorem exists_levelCup_back (hj : j < w) (hn : a + DottedTLGen.cup.dom + b = n)
    (hm : a + DottedTLGen.cup.cod + b = n₁) (hd : DottedTLGen.cup.degree = t - s)
    (ht : t' - t = 1) (hs : s' - s = 1) (hn₂ : n + 1 = n₂) (hn₃ : n₁ + 1 = n₃)
    (hn' : a + 1 + DottedTLGen.cup.dom + b = n₂) (hm' : a + 1 + DottedTLGen.cup.cod + b = n₃)
    (hd' : DottedTLGen.cup.degree = t' - s') :
    ∃ e : kˣ, h.levelGen hw k q q' g₀ j .cup (a + 1) b hn' hm' hd' ≫
        h.levelBack hw k q q' g₀ j hs hn₃ =
      (e : k) • (h.levelBack hw k q q' g₀ j ht hn₂ ≫
        h.levelGen hw k q q' g₀ (j + 1) .cup a b hn hm hd) := by
  have eP : M.ringPlace i P₀ j (a + 1) b = M.ringPlace i P₀ (j + 1) a b := by
    simp only [ringPlace]
    split_ifs <;> omega
  obtain rfl : s = t := by simp only [DottedTLGen.degree] at hd; omega
  obtain rfl : s' = t' := by omega
  simp only [DottedTLGen.dom, DottedTLGen.cod] at hn hm hn' hm'
  exact (h.eqUpToUnit_bandSaddle_levelCup hw hj.le hj (Or.inl rfl) (a := a + 1) (b := b)
    (a' := a) (b' := b) (by omega) (by omega) eP ht _ _
    (h.isLevelCup_levelGen_cup hw hj.le hn' hm' hd')
    (h.isLevelCup_levelGen_cup hw hj hn hm hd)).symm

end IsBandSite

end FoamCat.TangleMarking

end
