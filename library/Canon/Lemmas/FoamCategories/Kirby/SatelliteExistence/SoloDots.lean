/-
Dots in the family of turns alone.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDots

/-!
# Dots in the family of turns alone

The dot at a marked strand passes the birth, the slides and the saddle of a cup exactly, and
likewise those of a cap.  Two dots commute and two on one strand vanish.  Below the cap at the
mark the two new parallels carry one dot, so a dot slides along a cup and along a cap.

## Main results

* `FoamCat.TangleMarking.soloFamily_dot_dot`, `FoamCat.TangleMarking.soloFamily_dotSq`.
* `FoamCat.TangleMarking.soloFamily_dot_cup`, `FoamCat.TangleMarking.soloFamily_cap_dot`.
* `FoamCat.TangleMarking.soloFamily_dotCup`, `FoamCat.TangleMarking.soloFamily_dotCap`.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A dot between equal towers is the same dot. -/
theorem IsPointDot.comp_eqToHom {k : Type} [CommRing k] {n b pos : ℕ} {P : ℕ ⊕ ℕ}
    {S S' U U' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {hU : towerAfter n U = b} {hU' : towerAfter n U' = b}
    {D : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {D' : towerArrow k n U hU ⟶ towerArrow k n U' hU'} (hD : IsPointDot pos P D)
    (hD' : IsPointDot pos P D') (e : S = U) (e' : S' = U')
    (h : towerArrow k n S hS = towerArrow k n U hU)
    (h' : towerArrow k n S' hS' = towerArrow k n U' hU') :
    D ≫ eqToHom h' = eqToHom h ≫ D' := by
  subst e e'
  rw [eqToHom_refl _ h, eqToHom_refl _ h', Category.comp_id, Category.id_comp, hD.eq hD']

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {i j : Fin r} {a : ℕ} {m m' : Fin r → ℕ}

/-- The dot of a parallel at the ends of a turn alone, at the marked strands of the cables. -/
theorem exists_soloEndDots (ha : a ≤ m i) {c : Fin r} {x : ℕ} (hx : x < m c)
    {τ τ' σ σ' : Fin r → ℤ} (h : IsDotStep c τ τ') (h₀ : IsDotStep c σ σ') :
    ∃ (D₀ : M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 σ ⟶
          M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 σ')
      (D₁ : M.fullObj k ha τ ⟶ M.fullObj k ha τ'),
      M.IsParallelDot m a
          (M.turnMultiplicity m (M.soloPairs m i a a 0).1 (M.soloPairs m i a a 0).2) c x D₀ ∧
        IsPointDot (2 * (M.point c).1) (.inl (M.markedStrand m c x)) D₀ ∧
        M.IsParallelDot m a (M.turnMultiplicity m (M.soloPairs m i a a (M.lastStep i)).1
          (M.soloPairs m i a a (M.lastStep i)).2) c x D₁ ∧
        IsPointDot (2 * (M.point c).1)
          (.inl (M.markedStrand (addTwo m i) c (pastTurn i c a x))) D₁ := by
  have hβ := M.isTurnOn_absentTurn i m
  obtain ⟨D₀, hD₀⟩ := M.exists_turnDot (k := k) ha hβ rfl 0 hx h₀
  obtain ⟨D₁, hD₁⟩ := M.exists_turnDot (k := k) ha hβ rfl (M.lastStep i) hx h
  refine ⟨D₀, D₁, hD₀, ?_, hD₁, ?_⟩
  · have e' : M.markPlace m a
        (M.turnMultiplicity m (M.soloPairs m i a a 0).1 (M.soloPairs m i a a 0).2) c x false =
          Sum.inl (M.markedStrand m c x) := by
      rw [M.markPlace_markedStrand (m' := m) (by
        funext s
        simp [turnMultiplicity, turnExtra, leftPairs, runTurn])]
      simp [grownPlace]
    exact e' ▸ hD₀ false
  · have e' : M.markPlace m a (M.turnMultiplicity m (M.soloPairs m i a a (M.lastStep i)).1
        (M.soloPairs m i a a (M.lastStep i)).2) c x false =
          Sum.inl (M.markedStrand (addTwo m i) c (pastTurn i c a x)) :=
      M.markPlace_full (α := M.runTurn i a a (M.lastStep i)) (β := absentTurn i m)
        (by simp [runTurn, M.lastStep_eq i]) rfl (isTurnStep_addTwo m i) c x
    exact e' ▸ hD₁ false

variable {τ τ' : Fin r → ℤ} {p : ℕ}

namespace SoloMoves

variable {M} {ha : a ≤ m i} (S : M.SoloMoves k m i a ha)

/-- **A dot at a marked strand passes the cup of a turn alone.** -/
theorem comp_cupMap_dot (hp : p < m j) (h : IsDotStep j τ τ')
    {D : M.colourArrow k (τ - Pi.single i 1) m ⟶ M.colourArrow k (τ' - Pi.single i 1) m}
    (hD : IsPointDot (2 * (M.point j).1) (.inl (M.markedStrand m j p)) D)
    {D' : M.colourArrow k (τ - Pi.single i 1) (addTwo m i) ⟶
      M.colourArrow k (τ' - Pi.single i 1) (addTwo m i)}
    (hD' : IsPointDot (2 * (M.point j).1)
      (.inl (M.markedStrand (addTwo m i) j (pastTurn i j a p))) D') :
    D ≫ S.cupMap τ' = S.cupMap τ ≫ D' := by
  obtain ⟨D₀, D₁, hD₀, e₀, hD₁, e₁⟩ := M.exists_soloEndDots (k := k) (i := i) ha hp h
    (show IsDotStep j (τ - Pi.single i 1) (τ' - Pi.single i 1) by
      simpa [sub_eq_add_neg] using h.translate (-Pi.single i 1))
  have hc := S.isRun.comp_cupPart_dot (ha := ha) (hβ := M.isTurnOn_absentTurn i m)
    (hβ0 := rfl) (hx := hp) (h := h) hD₀ hD₁
  have hu := (S.isTopMove_up τ).comm_dot (S.isTopMove_up τ') e₁ hD'
  have h0 := hD.comp_eqToHom e₀
    (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm
    (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm
    (M.turnObj_soloPairs_zero ha (τ - Pi.single i 1)).symm
    (M.turnObj_soloPairs_zero ha (τ' - Pi.single i 1)).symm
  simp only [cupMap, Category.assoc]
  rw [reassoc_of% h0, reassoc_of% hc, hu]

/-- **A dot at a marked strand passes the cap of a turn alone.** -/
theorem capMap_comp_dot (hp : p < m j) (h : IsDotStep j τ τ')
    {D : M.colourArrow k (τ + Pi.single i 1) m ⟶ M.colourArrow k (τ' + Pi.single i 1) m}
    (hD : IsPointDot (2 * (M.point j).1) (.inl (M.markedStrand m j p)) D)
    {D' : M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶
      M.colourArrow k (τ' + Pi.single i 1) (addTwo m i)}
    (hD' : IsPointDot (2 * (M.point j).1)
      (.inl (M.markedStrand (addTwo m i) j (pastTurn i j a p))) D') :
    S.capMap τ ≫ D = D' ≫ S.capMap τ' := by
  obtain ⟨D₀, D₁, hD₀, e₀, hD₁, e₁⟩ :=
    M.exists_soloEndDots (k := k) (i := i) ha hp h (h.translate (Pi.single i 1))
  have hc := S.isRun.comp_capPart_dot (ha := ha) (hβ := M.isTurnOn_absentTurn i m)
    (hβ0 := rfl) (hx := hp) (h := h) hD₀ hD₁
  have hu := (S.isTopMove_down τ).comm_dot (S.isTopMove_down τ') hD' e₁
  have h0 := e₀.comp_eqToHom hD
    (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _)
    (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _)
    (M.turnObj_soloPairs_zero ha (τ + Pi.single i 1))
    (M.turnObj_soloPairs_zero ha (τ' + Pi.single i 1))
  simp only [capMap, Category.assoc]
  rw [← h0, ← reassoc_of% hc, reassoc_of% hu]

/-- **The dots of the two new parallels agree after a cup.** -/
theorem cupMap_comp_dot (h : IsDotStep i τ τ')
    {D D' : M.colourArrow k (τ - Pi.single i 1) (addTwo m i) ⟶
      M.colourArrow k (τ' - Pi.single i 1) (addTwo m i)}
    (hD : IsPointDot (2 * (M.point i).1) (.inl (M.markedStrand (addTwo m i) i a)) D)
    (hD' : IsPointDot (2 * (M.point i).1) (.inl (M.markedStrand (addTwo m i) i (a + 1))) D') :
    S.cupMap τ ≫ D = S.cupMap τ ≫ D' := by
  obtain ⟨f, hf, hf'⟩ := M.exists_turnbackDot (k := k)
    (M.isTurnOn_soloPairs ha ha (M.lastStep i)).1 (by simp [leftPairs, runTurn, M.lastStep_eq i])
    rfl (M.isTurnOn_soloPairs ha ha (M.lastStep i)).2 rfl (isTurnStep_addTwo m i) h
  simp only [cupMap, Category.assoc]
  rw [← (S.isTopMove_up τ).comm_dot (S.isTopMove_up τ') hf hD,
    ← (S.isTopMove_up τ).comm_dot (S.isTopMove_up τ') hf' hD']

/-- **The dots of the two new parallels agree before a cap.** -/
theorem comp_capMap_dot (h : IsDotStep i τ τ')
    {D D' : M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶
      M.colourArrow k (τ' + Pi.single i 1) (addTwo m i)}
    (hD : IsPointDot (2 * (M.point i).1) (.inl (M.markedStrand (addTwo m i) i a)) D)
    (hD' : IsPointDot (2 * (M.point i).1) (.inl (M.markedStrand (addTwo m i) i (a + 1))) D') :
    D ≫ S.capMap τ' = D' ≫ S.capMap τ' := by
  obtain ⟨f, hf, hf'⟩ := M.exists_turnbackDot (k := k)
    (M.isTurnOn_soloPairs ha ha (M.lastStep i)).1 (by simp [leftPairs, runTurn, M.lastStep_eq i])
    rfl (M.isTurnOn_soloPairs ha ha (M.lastStep i)).2 rfl (isTurnStep_addTwo m i) h
  simp only [capMap]
  rw [reassoc_of% ((S.isTopMove_down τ).comm_dot (S.isTopMove_down τ') hD hf),
    reassoc_of% ((S.isTopMove_down τ).comm_dot (S.isTopMove_down τ') hD' hf')]

end SoloMoves

variable (k) {t t' : Fin r → ℤ}

/-- **Two dots commute.** -/
theorem soloFamily_dot_dot {q : ℕ} {t₁ t₂ t₃ : Fin r → ℤ} (h : p < m i) (h' : q < m j)
    (hd : IsDotStep i t t₁) (hd₁ : IsDotStep j t₁ t₃) (hd' : IsDotStep j t t₂)
    (hd₂ : IsDotStep i t₂ t₃) :
    (M.soloFamily k).dot m h hd ≫ (M.soloFamily k).dot m h' hd₁ =
      (M.soloFamily k).dot m h' hd' ≫ (M.soloFamily k).dot m h hd₂ :=
  (M.isPointDot_soloFamily_dot k h hd).comm (M.isPointDot_soloFamily_dot k h' hd₁)
    (M.isPointDot_soloFamily_dot k h' hd') (M.isPointDot_soloFamily_dot k h hd₂)

/-- **Two dots on a strand vanish.** -/
theorem soloFamily_dotSq {t'' : Fin r → ℤ} (h : p < m i) (hd : IsDotStep i t t')
    (hd' : IsDotStep i t' t'') :
    (M.soloFamily k).dot m h hd ≫ (M.soloFamily k).dot m h hd' = 0 :=
  (M.isPointDot_soloFamily_dot k h hd).comp_self (M.isPointDot_soloFamily_dot k h hd')

/-- A dot of the family at a strand of a cable with a shift written otherwise. -/
theorem exists_isPointDot_colour (hp : p < m j) (hd : IsDotStep j t t') :
    ∃ D : M.colourArrow k t m ⟶ M.colourArrow k t' m,
      IsPointDot (2 * (M.point j).1) (.inl (M.markedStrand m j p)) D :=
  ⟨_, M.isPointDot_soloFamily_dot k hp hd⟩

/-- **A dot passes a cup.** -/
theorem soloFamily_dot_cup {p' : ℕ} (e : p' = pastTurn i j a p) (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hp : p < m j) (hp' : p' < m' j) (hd : IsDotStep j t t') :
    (M.soloFamily k).dot m hp hd ≫ (M.soloFamily k).cup t' h hs =
      (M.soloFamily k).cup t h hs ≫ (M.soloFamily k).dot m' hp' hd := by
  obtain rfl := hs.eq_addTwo
  subst e
  have hd₁ : IsDotStep j (t + Pi.single i 1 - Pi.single i 1) (t' + Pi.single i 1 - Pi.single i 1) :=
    by simpa using hd
  obtain ⟨D, hD⟩ := M.exists_isPointDot_colour k hp hd₁
  obtain ⟨D', hD'⟩ := M.exists_isPointDot_colour k hp' hd₁
  have key := (M.soloChoice k m i a h).comp_cupMap_dot hp (hd.translate _) hD hD'
  rw [M.soloFamily_cup k h hs, M.soloFamily_cup k h hs]
  simp only [soloCup, Category.assoc]
  rw [reassoc_of% ((M.isPointDot_soloFamily_dot k hp hd).comp_eqToHom hD
      (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right])
      (by rw [add_sub_cancel_right])),
    reassoc_of% key,
    hD'.comp_eqToHom (M.isPointDot_soloFamily_dot k hp' hd)
      (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right])
      (by rw [add_sub_cancel_right])]

/-- **A dot passes a cap.** -/
theorem soloFamily_cap_dot {p' : ℕ} (e : p' = pastTurn i j a p) (h : a ≤ m i)
    (hs : IsTurnStep i m m') (hp : p < m j) (hp' : p' < m' j) (hd : IsDotStep j t t') :
    (M.soloFamily k).cap t h hs ≫ (M.soloFamily k).dot m hp hd =
      (M.soloFamily k).dot m' hp' hd ≫ (M.soloFamily k).cap t' h hs := by
  obtain rfl := hs.eq_addTwo
  subst e
  have hd₁ : IsDotStep j (t - Pi.single i 1 + Pi.single i 1) (t' - Pi.single i 1 + Pi.single i 1) :=
    by simpa using hd
  obtain ⟨D, hD⟩ := M.exists_isPointDot_colour k hp hd₁
  obtain ⟨D', hD'⟩ := M.exists_isPointDot_colour k hp' hd₁
  have hd₂ : IsDotStep j (t - Pi.single i 1) (t' - Pi.single i 1) := by
    simpa [sub_eq_add_neg] using hd.translate (-Pi.single i 1)
  have key := (M.soloChoice k m i a h).capMap_comp_dot hp hd₂ hD hD'
  rw [M.soloFamily_cap k h hs, M.soloFamily_cap k h hs]
  simp only [soloCap, Category.assoc]
  rw [reassoc_of% ((M.isPointDot_soloFamily_dot k hp' hd).comp_eqToHom hD'
      (by rw [sub_add_cancel]) (by rw [sub_add_cancel]) (by rw [sub_add_cancel])
      (by rw [sub_add_cancel])),
    ← reassoc_of% key,
    hD.comp_eqToHom (M.isPointDot_soloFamily_dot k hp hd)
      (by rw [sub_add_cancel]) (by rw [sub_add_cancel]) (by rw [sub_add_cancel])
      (by rw [sub_add_cancel])]

/-- **A dot slides along a cup.** -/
theorem soloFamily_dotCup (h : a ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₀ : a < m' i) (h₁ : a + 1 < m' i) :
    (M.soloFamily k).cup t h hs ≫ (M.soloFamily k).dot m' h₀ hd =
      (M.soloFamily k).cup t h hs ≫ (M.soloFamily k).dot m' h₁ hd := by
  obtain rfl := hs.eq_addTwo
  have hd₁ : IsDotStep i (t + Pi.single i 1 - Pi.single i 1) (t' + Pi.single i 1 - Pi.single i 1) :=
    by simpa using hd
  obtain ⟨D, hD⟩ := M.exists_isPointDot_colour k h₀ hd₁
  obtain ⟨D', hD'⟩ := M.exists_isPointDot_colour k h₁ hd₁
  have key := (M.soloChoice k m i a h).cupMap_comp_dot (hd.translate _) hD hD'
  rw [M.soloFamily_cup k h hs]
  simp only [soloCup, Category.assoc]
  rw [← hD.comp_eqToHom (M.isPointDot_soloFamily_dot k h₀ hd)
      (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right])
      (by rw [add_sub_cancel_right]),
    ← hD'.comp_eqToHom (M.isPointDot_soloFamily_dot k h₁ hd)
      (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right]) (by rw [add_sub_cancel_right])
      (by rw [add_sub_cancel_right]), reassoc_of% key]

/-- **A dot slides along a cap.** -/
theorem soloFamily_dotCap (h : a ≤ m i) (hs : IsTurnStep i m m') (hd : IsDotStep i t t')
    (h₀ : a < m' i) (h₁ : a + 1 < m' i) :
    (M.soloFamily k).dot m' h₀ hd ≫ (M.soloFamily k).cap t' h hs =
      (M.soloFamily k).dot m' h₁ hd ≫ (M.soloFamily k).cap t' h hs := by
  obtain rfl := hs.eq_addTwo
  have hd₁ : IsDotStep i (t - Pi.single i 1 + Pi.single i 1) (t' - Pi.single i 1 + Pi.single i 1) :=
    by simpa using hd
  obtain ⟨D, hD⟩ := M.exists_isPointDot_colour k h₀ hd₁
  obtain ⟨D', hD'⟩ := M.exists_isPointDot_colour k h₁ hd₁
  have hd₂ : IsDotStep i (t - Pi.single i 1) (t' - Pi.single i 1) := by
    simpa [sub_eq_add_neg] using hd.translate (-Pi.single i 1)
  have key := (M.soloChoice k m i a h).comp_capMap_dot hd₂ hD hD'
  rw [M.soloFamily_cap k h hs]
  simp only [soloCap]
  rw [reassoc_of% ((M.isPointDot_soloFamily_dot k h₀ hd).comp_eqToHom hD
      (by rw [sub_add_cancel]) (by rw [sub_add_cancel]) (by rw [sub_add_cancel])
      (by rw [sub_add_cancel])),
    reassoc_of% ((M.isPointDot_soloFamily_dot k h₁ hd).comp_eqToHom hD'
      (by rw [sub_add_cancel]) (by rw [sub_add_cancel]) (by rw [sub_add_cancel])
      (by rw [sub_add_cancel])), reassoc_of% key]

end TangleMarking

end FoamCat

end
