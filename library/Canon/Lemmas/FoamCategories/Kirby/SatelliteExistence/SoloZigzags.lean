/-
The zigzags of the family of turns alone.
-/
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkSquares
import Canon.Lemmas.FoamCategories.Kirby.Windows.SideDots
import Canon.Lemmas.FoamCategories.Kirby.Windows.Zigzag

/-!
# Circles and zigzags of turns alone

A turn all the way round carries one dot at each parallel, seen from either side of the mark, and
one at its own two parallels.  So the round trip to two parallels and back is twice this dot, and
a circle is twice its value.  The two saddles of a zigzag pass through the turn with an end at
each of the two places; both round trips there are the dot of the turn plus that of the parallel
beside it, of which the second is carried back to the birth, where it dies.

## Main results

* `FoamCat.TangleMarking.exists_fullDot`: the dots of a turn all the way round.
* `FoamCat.TangleMarking.SoloMoves.circle_eq`: a circle is twice the value of the dot.
* `FoamCat.TangleMarking.up_down_eq_mixed`: both zigzags pass through the mixed turn.
* `FoamCat.TangleMarking.cupPart_roundTrip_capPart`: the two round trips there.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece (cap cup)

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}

namespace TangleMarking

variable (M : TangleMarking T) {k : Type} [Field k] {m : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- In a cable of colours a junction at a mark is a marked strand. -/
theorem junctionPlace_markedStrand (m m' : Fin r → ℕ) (c : Fin r) (above : Bool) (x : ℕ) :
    junctionPlace u T.layers (cableBase m) (segmentBase T.layers m') above (M.point c) x =
      (bif above then Sum.inr else Sum.inl) (M.markedStrand m' c x) := by
  obtain ⟨hj, d, hd⟩ := M.exists_point_strand c
  obtain ⟨eA, eB⟩ := sideMultiplicities_base (T := T) (m := m) (m' := m')
    (segmentBase T.layers m') hj
  rw [belowMultiplicities_colours m' hj] at eA
  rw [aboveMultiplicities_colours m'] at eB
  cases above <;> simp [junctionPlace, eA, eB, markedStrand, hd, cableBase, List.map_take,
    List.getD]

theorem turnMultiplicity_soloPairs (m : Fin r → ℕ) (i : Fin r) (a : ℕ) :
    M.turnMultiplicity m (M.soloPairs m i a a (M.lastStep i)).1
      (M.soloPairs m i a a (M.lastStep i)).2 = segmentBase T.layers (addTwo m i) :=
  M.turnMultiplicity_full (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl
    (isTurnStep_addTwo m i)

/-- **The dot of a parallel of a turn all the way round** is that seen from the first segment and
from both sides of the mark. -/
theorem exists_fullDot (ha : a ≤ m i) {x : ℕ} (hx : x < m i + 2) {τ τ' : Fin r → ℤ}
    (h : IsDotStep i τ τ') :
    ∃ f : M.fullObj k ha τ ⟶ M.fullObj k ha τ',
      M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) x f ∧
      ∀ above, IsPointDot (2 * (M.point i).1)
        ((bif above then Sum.inr else Sum.inl) (M.markedStrand (addTwo m i) i x)) f := by
  have hP := M.isTurnOn_soloPairs (m := m) (i := i) ha ha (M.lastStep i)
  obtain ⟨f, hf, hf'⟩ := M.exists_isFirstDot_around (k := k) hP (fun _ => x)
    (fun y hy => by
      rw [M.turnMultiplicity_path i _ _ hy]
      simp [leftPairs, runTurn, M.lastStep_eq i, hy]
      omega)
    (fun y hy => by
      rw [M.turnWords_interior hP (fun t ht _ => ?_) hy, strandAfter]
      rcases ht with rfl | rfl
      · exact Or.inr (by simp [leftPairs, runTurn, M.lastStep_eq i])
      · exact Or.inl rfl) h
  refine ⟨f, hf, fun above => ?_⟩
  unfold IsFirstDot at hf
  rw [M.turnMultiplicity_soloPairs, M.junctionPlace_markedStrand] at hf hf'
  have h0 := M.point_end i (Or.inl (Eq.refl 0))
  have h1 := M.point_end i (Or.inr (Eq.refl ((M.path i).length - 1)))
  have hne := M.stepLevel_last_ne i
  by_cases e : above = decide ((M.point i).1 = M.stepLevel i 0)
  · exact e ▸ hf
  · have e' : above = decide ((M.point i).1 = M.stepLevel i ((M.path i).length - 1)) := by
      cases above <;> simp at e ⊢ <;> omega
    exact e' ▸ hf'

/-- The two parallels of a turn all the way round carry one dot. -/
theorem exists_fullDot_pair (ha : a ≤ m i) {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ') :
    ∃ f : M.fullObj k ha τ ⟶ M.fullObj k ha τ',
      M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a f ∧
      ∀ x, x = a ∨ x = a + 1 → ∀ above, IsPointDot (2 * (M.point i).1)
        ((bif above then Sum.inr else Sum.inl) (M.markedStrand (addTwo m i) i x)) f := by
  have hP := M.isTurnOn_soloPairs (m := m) (i := i) ha ha (M.lastStep i)
  obtain ⟨f, hf, hfa⟩ := M.exists_fullDot (k := k) ha (x := a) (by omega) h
  obtain ⟨g, -, hga⟩ := M.exists_fullDot (k := k) ha (x := a + 1) (by omega) h
  obtain ⟨d, hd, hd'⟩ := M.exists_turnbackDot (k := k)
    (α := (M.soloPairs m i a a (M.lastStep i)).1) hP.1
    (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl hP.2 rfl (isTurnStep_addTwo m i) h
  obtain rfl : f = d := (hfa false).eq hd
  obtain rfl : g = f := (hga false).eq hd'
  exact ⟨g, hf, fun x hx => by rcases hx with rfl | rfl <;> assumption⟩

namespace SoloMoves

variable {M} {ha : a ≤ m i} (S : M.SoloMoves k m i a ha)

include S in
/-- **A parallel's dot between the halves is zero**, as a birth and a death are. -/
theorem cupPart_parallelDot_capPart
    (hzero : ∀ σ, S.run.cupPart σ ≫ S.run.capPart S.isRun σ = 0) {y : ℕ} (hy : y < m i)
    {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ') {f : M.fullObj k ha τ ⟶ M.fullObj k ha τ'}
    {above : Bool} (hf : IsPointDot (2 * (M.point i).1)
      ((bif above then Sum.inr else Sum.inl)
        (M.markedStrand (addTwo m i) i (pastTurn i i a y))) f) :
    S.run.cupPart τ ≫ f ≫ S.run.capPart S.isRun τ' = 0 := by
  obtain ⟨D₀, D₁, h₀, -, h₁, h₁'⟩ := M.exists_soloEndDots (k := k) ha hy h
    (h.translate (Pi.single i 1))
  obtain ⟨g, -, hg⟩ := M.exists_fullDot (k := k) ha
    (x := pastTurn i i a y) (by simp only [pastTurn]; split_ifs <;> omega) h
  obtain rfl : f = g := hf.eq (hg above)
  obtain rfl : f = D₁ := (hg false).eq h₁'
  rw [TurnRun.IsRun.comp_capPart_dot (ha := ha) (hβ := M.isTurnOn_absentTurn i m) rfl
    S.isRun hy h h₀ h₁, reassoc_of% hzero τ, Limits.zero_comp]

/-- **A circle** is twice the value of the dot of the turn. -/
theorem circle_eq {τ τ' : Fin r → ℤ} (e : τ' + Pi.single i 1 = τ - Pi.single i 1) {θ : k}
    (hθ : ∀ f : M.fullObj k ha τ ⟶ M.fullObj k ha τ',
      M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a f →
      S.run.cupPart τ ≫ f ≫ S.run.capPart S.isRun τ' =
        θ • eqToHom (by rw [e])) :
    S.cupMap τ ≫ eqToHom (by rw [e]) ≫ S.capMap τ' = (2 * θ) • eqToHom (by rw [e]) := by
  have h : IsDotStep i τ τ' := by
    have hx := congrFun (eq_sub_iff_add_eq.1 e)
    refine ⟨?_, fun j hj => ?_⟩
    · have := hx i
      simp at this
      omega
    · simpa [hj] using hx j
  obtain ⟨f, hf, hf'⟩ := M.exists_fullDot_pair (k := k) ha h
  obtain ⟨Db, Dt, hb, ht, hud⟩ := S.up_down e
  obtain rfl : Db = f := hb.eq (hf' a (Or.inl rfl) false)
  obtain rfl : Db = Dt := (hf' a (Or.inl rfl) true).eq ht
  simp only [cupMap, capMap, Category.assoc]
  rw [reassoc_of% hud]
  simp only [Preadditive.add_comp, Preadditive.comp_add, reassoc_of% hθ Db hf, Linear.smul_comp,
    Linear.comp_smul, eqToHom_trans, ← add_smul, two_mul]

end SoloMoves

/-! ### Two neighbouring places -/

section Zigzag

variable {M} {ha : a ≤ m i} {hb : a + 1 ≤ m i} (S : M.SoloMoves k m i a ha)
  (S' : M.SoloMoves k m i (a + 1) hb)

/-- The turn with the cap at a place and the cup at the next. -/
abbrev mixedObj (M : TangleMarking T) (k : Type) [CommRing k] (hb : a + 1 ≤ m i)
    (τ : Fin r → ℤ) : (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  M.turnObj k (α := ⟨i, a, a + 1, (M.path i).length⟩) ⟨Nat.le_of_succ_le hb, hb, le_rfl⟩
    (M.isTurnOn_absentTurn i m) τ

/-- The moves between a turn and the turn with the cap at a place and the cup at the next. -/
theorem exists_mixedMoves (hb : a + 1 ≤ m i) {x : ℕ} (hx : x ≤ m i) (hx' : x = a ∨ x = a + 1)
    {τ τ' : Fin r → ℤ} (e : τ' = τ - Pi.single i 1) :
    (∃ f : M.fullObj k hx τ ⟶ M.mixedObj k hb τ', IsTopMove (2 * (M.point i).1) f) ∧
      ∃ f : M.mixedObj k hb τ ⟶ M.fullObj k hx τ', IsTopMove (2 * (M.point i).1) f := by
  obtain ⟨⟨f, hf⟩, g, hg⟩ := M.exists_isTopMove_mixed (k := k) (Nat.le_of_succ_le hb) hb
    (Or.inl rfl) (M.isTurnOn_absentTurn i m) rfl hx' τ τ' e
  have et : ∀ σ, M.turnTower ⟨i, x, x, (M.path i).length⟩ (absentTurn i m) m σ =
      M.turnTower (M.soloPairs m i x x (M.lastStep i)).1 (M.soloPairs m i x x (M.lastStep i)).2
        m σ := fun σ => by
    simp [leftPairs, runTurn, M.lastStep_eq i]
  exact ⟨hf.exists_of_source (et τ) _, hg.exists_of_target (et τ') _⟩

include S S' in
/-- **The middle of the two zigzags**: both pass through the mixed turn. -/
theorem up_down_eq_mixed {τ τ₁ τ₂ : Fin r → ℤ} (e₁ : τ₁ = τ - Pi.single i 1)
    (e₂ : τ₂ + Pi.single i 1 = τ - Pi.single i 1)
    {G : M.fullObj k ha τ ⟶ M.mixedObj k hb τ₁} {H : M.mixedObj k hb τ₁ ⟶ M.fullObj k hb τ₂}
    {H₁ : M.fullObj k hb τ ⟶ M.mixedObj k hb τ₁} {G₁ : M.mixedObj k hb τ₁ ⟶ M.fullObj k ha τ₂}
    (hG : IsTopMove (2 * (M.point i).1) G) (hH : IsTopMove (2 * (M.point i).1) H)
    (hH₁ : IsTopMove (2 * (M.point i).1) H₁) (hG₁ : IsTopMove (2 * (M.point i).1) G₁) :
    S.up τ ≫ eqToHom (by rw [e₂]) ≫ S'.down τ₂ = G ≫ H ∧
      S'.up τ ≫ eqToHom (by rw [e₂]) ≫ S.down τ₂ = H₁ ≫ G₁ := by
  subst e₁
  have k₂ : τ₂ = τ - Pi.single i 1 - Pi.single i 1 := eq_sub_of_add_eq e₂
  have hA := M.isTurnOn_soloPairs ha ha (M.lastStep i)
  have hB := M.isTurnOn_soloPairs hb hb (M.lastStep i)
  have key : ∀ (σ : Fin r → ℤ) (eσ : τ - Pi.single i 1 = σ),
      (∀ g : M.colourArrow k σ (addTwo m i) ⟶ M.fullObj k hb τ₂,
          IsTopMove (2 * (M.point i).1) g → S.up τ ≫ eqToHom (by rw [eσ]) ≫ g = G ≫ H) ∧
        ∀ g : M.colourArrow k σ (addTwo m i) ⟶ M.fullObj k ha τ₂,
          IsTopMove (2 * (M.point i).1) g → S'.up τ ≫ eqToHom (by rw [eσ]) ≫ g = H₁ ≫ G₁ := by
    intro σ eσ
    subst eσ
    refine ⟨fun g hg => ?_, fun g hg => ?_⟩ <;> rw [eqToHom_refl, Category.id_comp]
    · exact zigzag_through hA.1 hA.2 rfl (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl
        (μ := ⟨i, a, a + 1, (M.path i).length⟩) ⟨ha, hb, le_rfl⟩ rfl rfl hB.1 rfl
        (by simp [leftPairs, runTurn, M.lastStep_eq i]) (Nat.ne_of_lt (Nat.lt_succ_self a))
        rfl rfl rfl rfl rfl k₂ (S.isTopMove_up τ) hg hG hH
    · exact zigzag_through hB.1 hB.2 rfl (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl
        (μ := ⟨i, a, a + 1, (M.path i).length⟩) ⟨ha, hb, le_rfl⟩ rfl rfl hA.1 rfl
        (by simp [leftPairs, runTurn, M.lastStep_eq i]) (Nat.ne_of_gt (Nat.lt_succ_self a))
        rfl rfl rfl rfl rfl k₂ (S'.isTopMove_up τ) hg hH₁ hG₁
  exact ⟨(key _ e₂.symm).1 _ (S'.isTopMove_down τ₂), (key _ e₂.symm).2 _ (S.isTopMove_down τ₂)⟩

include S S' in
/-- **The two round trips to the mixed turn**: the dot of the turn and that of a parallel, which
dies between the halves. -/
theorem cupPart_roundTrip_capPart {τ τ₁ τ₂ : Fin r → ℤ} (e₁ : τ₁ = τ - Pi.single i 1)
    (e₂ : τ₂ = τ₁ - Pi.single i 1) {θ θ' : k}
    (hzero : ∀ σ, S.run.cupPart σ ≫ S.run.capPart S.isRun σ = 0)
    (hzero' : ∀ σ, S'.run.cupPart σ ≫ S'.run.capPart S'.isRun σ = 0)
    (hθ : ∀ f : M.fullObj k ha τ ⟶ M.fullObj k ha τ₂,
      M.IsFirstDot m i (M.soloPairs m i a a (M.lastStep i)) a f →
      S.run.cupPart τ ≫ f ≫ S.run.capPart S.isRun τ₂ = θ • eqToHom (by
        rw [e₂, e₁, sub_add_cancel]))
    (hθ' : ∀ f : M.fullObj k hb τ ⟶ M.fullObj k hb τ₂,
      M.IsFirstDot m i (M.soloPairs m i (a + 1) (a + 1) (M.lastStep i)) (a + 1) f →
      S'.run.cupPart τ ≫ f ≫ S'.run.capPart S'.isRun τ₂ = θ' • eqToHom (by
        rw [e₂, e₁, sub_add_cancel]))
    {G : M.fullObj k ha τ ⟶ M.mixedObj k hb τ₁} {H : M.mixedObj k hb τ₁ ⟶ M.fullObj k hb τ₂}
    {H₁ : M.fullObj k hb τ ⟶ M.mixedObj k hb τ₁} {G₁ : M.mixedObj k hb τ₁ ⟶ M.fullObj k ha τ₂}
    (hG : IsTopMove (2 * (M.point i).1) G) (hH : IsTopMove (2 * (M.point i).1) H)
    (hH₁ : IsTopMove (2 * (M.point i).1) H₁) (hG₁ : IsTopMove (2 * (M.point i).1) G₁) :
    S.run.cupPart τ ≫ G ≫ G₁ ≫ S.run.capPart S.isRun τ₂ =
        θ • eqToHom (by rw [e₂, e₁, sub_add_cancel]) ∧
      S'.run.cupPart τ ≫ H₁ ≫ H ≫ S'.run.capPart S'.isRun τ₂ =
        θ' • eqToHom (by rw [e₂, e₁, sub_add_cancel]) := by
  obtain ⟨-, d, hd⟩ := M.exists_point_strand i
  have hA := M.isTurnOn_soloPairs ha ha (M.lastStep i)
  have hB := M.isTurnOn_soloPairs hb hb (M.lastStep i)
  have h : IsDotStep i τ τ₂ := by
    subst e₁ e₂
    exact ⟨by simp; ring, fun j hj => by simp [hj]⟩
  constructor
  · obtain ⟨f, hf, hf'⟩ := M.exists_fullDot_pair (k := k) ha h
    obtain ⟨g, -, hg⟩ := M.exists_fullDot (k := k) ha (x := a + 2) (by omega) h
    have hgg : G ≫ G₁ = f + g := zigzag_back_cap hA.1 hA.2 rfl
      (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl
      (μ := ⟨i, a, a + 1, (M.path i).length⟩) ⟨ha, hb, le_rfl⟩ rfl rfl rfl rfl
      (Nat.succ_ne_self a) hd rfl rfl rfl e₁ e₂ hG hG₁ (hf' (a + 1) (Or.inr rfl) d) (hg d)
    have hg0 := S.cupPart_parallelDot_capPart hzero (y := a) (by omega) h (f := g) (above := d)
      (by simpa [pastTurn] using hg d)
    rw [reassoc_of% hgg, Preadditive.add_comp, Preadditive.comp_add, hg0, add_zero, hθ f hf]
  · obtain ⟨f, hf, hf'⟩ := M.exists_fullDot_pair (k := k) hb h
    obtain ⟨g, -, hg⟩ := M.exists_fullDot (k := k) hb (x := a) (by omega) h
    have side : ∀ {x : ℕ}, (bif d then Sum.inl else Sum.inr) x =
        ((bif !d then Sum.inr else Sum.inl) x : ℕ ⊕ ℕ) := by cases d <;> simp
    have hgg : H₁ ≫ H = g + f := zigzag_back_cup hB.1 hB.2 rfl
      (by simp [leftPairs, runTurn, M.lastStep_eq i]) rfl
      (μ := ⟨i, a, a + 1, (M.path i).length⟩) ⟨ha, hb, le_rfl⟩ rfl rfl rfl rfl
      (Nat.succ_ne_self a).symm hd rfl rfl rfl e₁ e₂ hH₁ hH (side ▸ hg (!d))
      (side ▸ hf' (a + 1) (Or.inl rfl) (!d))
    have hg0 := S'.cupPart_parallelDot_capPart hzero' (y := a) (by omega) h (f := g)
      (above := !d) (by simpa [pastTurn] using hg (!d))
    rw [reassoc_of% hgg, Preadditive.add_comp, Preadditive.comp_add, hg0, zero_add, hθ' f hf]

end Zigzag

end TangleMarking

end FoamCat

end
