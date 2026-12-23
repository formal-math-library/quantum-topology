/-
The movie of an annulus through a mark turned twice.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OtherWay
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.TwiceTurned

/-!
# Movies seen from two marks

The towers of an annulus on its way are cables with pairs over the segments reached, the shift at
the mark moved while it is on the way.  The moves of the cup from a mark give steps between these
towers.  If the mark is turned twice, the steps of the later mark pass to those of the earlier one
through two changes of states, and every annulus born at the later mark is a multiple of its first
step, the changes, the steps seen from the earlier mark and the shift forth.

## Main results

* `FoamCat.TangleMarking.wayTower`: the towers.
* `FoamCat.TangleMarking.SoloMoves.exists_birthMoves`: the steps of a cup.
* `FoamCat.TangleMarking.IsMarkTurn.exists_twiceBirth`: **births seen from the earlier mark**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- Composites of renamed maps are renamed. -/
theorem seqComp_conj_range {C : Type*} [Category C] {X Y : ℕ → C} (f : ∀ p, X p ⟶ X (p + 1))
    (g : ∀ p, Y p ⟶ Y (p + 1)) : ∀ {n : ℕ} (e : ∀ p ≤ n, X p = Y p),
    (∀ p (hp : p < n), f p = eqToHom (e p hp.le) ≫ g p ≫ eqToHom (e (p + 1) hp).symm) →
      seqComp f n = eqToHom (e 0 (Nat.zero_le n)) ≫ seqComp g n ≫ eqToHom (e n le_rfl).symm
  | 0, e, _ => by simp [seqComp]
  | n + 1, e, hf => by
    have ih := seqComp_conj_range f g (fun p hp => e p (Nat.le_succ_of_le hp))
      fun p hp => hf p (Nat.lt_succ_of_lt hp)
    rw [seqComp, seqComp, ih, hf n (Nat.lt_succ_self n)]
    simp

/-- Renaming the towers of a local move keeps it one. -/
theorem IsStageMove.conj {k : Type} [Field k] {n b pos : ℕ} {S S' R R' : List TowerStage}
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsStageMove pos S S' hS hS' f)
    (e : R = S) (e' : S' = R') (hR : towerAfter n R = b) (hR' : towerAfter n R' = b) :
    IsStageMove pos R R' hR hR' (eqToHom (towerArrow_congr e hR hS) ≫ f ≫
      eqToHom (towerArrow_congr e' hS' hR') : towerArrow k n R hR ⟶ towerArrow k n R' hR') := by
  subst e e'
  simpa using h

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (t : Fin r → ℤ) (m : Fin r → ℕ) (c : Fin r) (a : ℕ)

/-- The tower of an annulus of `c` with `y` segments reached, the shift at its mark moved by `δ`
on the way. -/
abbrev wayTower (δ : ℤ) (y : ℕ) : List TowerStage :=
  levelTower u T.layers (cableBase m) (grownMultiplicity T.layers m ((M.path c).take y)) a
    (M.levelShift fun e =>
      -t e + if e = c then (if y = 0 ∨ (M.path c).length ≤ y then 0 else δ) else 0)

/-- These towers end on the top ends. -/
theorem towerAfter_wayTower (δ : ℤ) (y : ℕ) :
    towerAfter u.length (M.wayTower t m c a δ y) = v.length :=
  towerAfter_levelTower T.isPath rfl (fun s _ hs => by
    by_cases hJ : s ∈ (M.path c).take y <;> simp [grownMultiplicity, segmentBase, hs, hJ]) _ _

/-- The complex of such a tower. -/
abbrev wayArrow (k : Type) [CommRing k] (δ : ℤ) (y : ℕ) :
    (⟨u.length⟩ : TangleBicat k) ⟶ ⟨v.length⟩ :=
  towerArrow k u.length (M.wayTower t m c a δ y) (M.towerAfter_wayTower t m c a δ y)

variable {t m c a}

/-- Before the first step it is the cable. -/
theorem wayTower_zero (δ : ℤ) : M.wayTower t m c a δ 0 = M.colourTower t m := by
  rw [wayTower, ← M.turnbackTower_nil t m c a, turnbackTower_eq]
  simp
  rfl

/-- After the last step it is the cable with two parallels more. -/
theorem wayTower_full (δ : ℤ) {y : ℕ} (hy : (M.path c).length ≤ y) :
    M.wayTower t m c a δ y = M.colourTower t (addTwo m c) := by
  rw [wayTower, ← M.turnbackTower_nil t (addTwo m c) c a,
    ← M.turnbackTower_path t m c a (δ := 0) (tY := t) (mY := addTwo m c) (by simp [addTwo])
      (fun e he => ⟨rfl, by simp [addTwo, he]⟩) (sub_self _).symm, turnbackTower_eq,
    List.take_of_length_le hy]
  simp [hy]

/-- On the way it is a state of the turn. -/
theorem wayTower_middle (ha : a ≤ m c) (δ : ℤ) {y : ℕ} (h0 : 0 < y)
    (hy : y < (M.path c).length) {τ : Fin r → ℤ} (eτ : τ = t - Pi.single c δ) :
    M.wayTower t m c a δ y =
      M.turnTower (M.soloPairs m c a a y).1 (M.soloPairs m c a a y).2 m τ := by
  rw [eτ, M.turnTower_soloPairs ha hy, turnbackTower_eq, wayTower, if_neg (by omega)]

variable {M} {k : Type} [Field k] {ha : a ≤ m c} (S : M.SoloMoves k m c a ha) (τ : Fin r → ℤ)

/-- **The steps of a cup**: its birth, the slides, and the last slide with the saddle. -/
theorem SoloMoves.exists_birthMoves {N : ℕ} (hN : (M.path c).length = N + 2) :
    ∃ F : ∀ y, M.wayArrow (τ - Pi.single c 1) m c a k (-1) y ⟶
        M.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 1),
      (∀ y < (M.path c).length, IsStageMove (2 * M.stepLevel c y) _ _
        (M.towerAfter_wayTower _ m c a (-1) y) (M.towerAfter_wayTower _ m c a (-1) (y + 1))
          (F y)) ∧
      (∀ (e₀ : M.wayArrow (τ - Pi.single c 1) m c a k (-1) 0 = M.turnObj k
          (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2 (τ - Pi.single c 1))
        (e₁ : M.soloObj k ha 1 τ = M.wayArrow (τ - Pi.single c 1) m c a k (-1) 1),
        F 0 = eqToHom e₀ ≫ S.run.birth τ ≫ eqToHom e₁) ∧
      (∀ q < N, ∀ (e₁ : M.wayArrow (τ - Pi.single c 1) m c a k (-1) (q + 1) =
          M.soloObj k ha (q + 1) τ)
        (e₂ : M.soloObj k ha (q + 2) τ = M.wayArrow (τ - Pi.single c 1) m c a k (-1) (q + 2)),
        F (q + 1) = eqToHom e₁ ≫ S.run.slide q τ ≫ eqToHom e₂) ∧
      ∀ (e₁ : M.wayArrow (τ - Pi.single c 1) m c a k (-1) (N + 1) = M.soloObj k ha (N + 1) τ)
        (e₂ : M.soloObj k ha (N + 2) τ = M.fullObj k ha τ)
        (e₃ : M.colourArrow k (τ - Pi.single c 1) (addTwo m c) =
          M.wayArrow (τ - Pi.single c 1) m c a k (-1) (N + 2)),
        F (N + 1) = eqToHom e₁ ≫ (S.run.slide N τ ≫ eqToHom e₂ ≫ S.up τ) ≫ eqToHom e₃ := by
  have eτ : τ = (τ - Pi.single c 1) - Pi.single c (-1) := by simp [Pi.single_neg]
  have mid : ∀ q, q + 1 < (M.path c).length →
      M.wayArrow (τ - Pi.single c 1) m c a k (-1) (q + 1) = M.soloObj k ha (q + 1) τ :=
    fun q hq => towerArrow_congr (M.wayTower_middle ha _ q.succ_pos hq eτ) _ _
  have zero : M.wayArrow (τ - Pi.single c 1) m c a k (-1) 0 =
      M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2
        (τ - Pi.single c 1) :=
    (towerArrow_congr (M.wayTower_zero _) _ _).trans (M.turnObj_soloPairs_zero ha _).symm
  have full : M.colourArrow k (τ - Pi.single c 1) (addTwo m c) =
      M.wayArrow (τ - Pi.single c 1) m c a k (-1) (N + 2) :=
    (towerArrow_congr (M.wayTower_full _ hN.le) _ _).symm
  let F : ∀ y, M.wayArrow (τ - Pi.single c 1) m c a k (-1) y ⟶
      M.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 1) := fun
    | 0 => eqToHom zero ≫ S.run.birth τ ≫ eqToHom (mid 0 (by omega)).symm
    | q + 1 => if hq : q < N then
        eqToHom (mid q (by omega)) ≫ S.run.slide q τ ≫ eqToHom (mid (q + 1) (by omega)).symm
      else if hq' : q = N then
        eqToHom (mid q (by omega)) ≫ (S.run.slide q τ ≫
          eqToHom (towerArrow_congr (fullTower_eq_last (M := M) τ (q := q) (by omega)) _ _) ≫
            S.up τ) ≫ eqToHom (full.trans (by rw [hq']))
      else 0
  refine ⟨F, fun y hy => ?_, fun e₀ e₁ => ?_, fun q hq _ _ => ?_, fun _ _ _ => ?_⟩
  · have w := M.towerAfter_wayTower (τ - Pi.single c 1) m c a (-1)
    rcases y with _ | q
    · exact (S.isRun.birth_move τ).conj
        ((M.wayTower_zero (a := a) (c := c) (t := τ - Pi.single c 1) (m := m) (-1)).trans
          (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm)
        (M.wayTower_middle ha _ Nat.one_pos (by omega) eτ).symm (w 0) (w 1)
    · by_cases hq : q < N
      · have k₂ := (S.isRun.slide_move q τ hy).conj
          (M.wayTower_middle ha _ q.succ_pos hy eτ)
          (M.wayTower_middle ha _ (q + 1).succ_pos (by omega) eτ).symm (w (q + 1)) (w (q + 2))
        have e := (id (dif_pos hq) : F (q + 1) = _)
        exact e ▸ k₂
      · obtain rfl : q = N := by omega
        have k₂ := (S.slide_up_move τ hN.symm).conj (M.wayTower_middle ha _ q.succ_pos hy eτ)
          (M.wayTower_full (-1) (y := q + 2) hN.le).symm (w (q + 1)) (w (q + 2))
        have e := (id ((dif_neg (lt_irrefl q)).trans (dif_pos rfl)) : F (q + 1) = _)
        exact e ▸ k₂
  · exact (rfl : F 0 = _)
  · show (dite _ _ _) = _
    rw [dif_pos hq]
  · show (dite _ _ _) = _
    rw [dif_neg (lt_irrefl _), dif_pos rfl]

namespace IsMarkTurn

variable {M' M'' : TangleMarking T}

/-- **Births seen from a mark two segments back.**  The changes `A`, `B` take the towers of the
later mark to those of the earlier one, the steps of the two agree through them, and a birth at
the later mark is a multiple of the first step, the changes, the steps seen from the earlier mark
and the shift forth. -/
theorem exists_twiceBirth [CharZero k] (h : IsMarkTurn M M' c) (h' : IsMarkTurn M' M'' c)
    (ha : a ≤ m c) (hL : 4 ≤ (M.path c).length) {m₂ : Fin r → ℕ}
    (hm : m₂ = Function.update m c (m c + 2)) {G : M''.colourArrow k t m ⟶ M''.colourArrow k t m₂}
    (hG : IsBirthMovie M'' t t m m₂ c a (M''.towerAfter_colourTower _ _)
      (M''.towerAfter_colourTower _ _) G) :
    ∃ (F₂ : ∀ y, M''.wayArrow t m c a k (-1) y ⟶ M''.wayArrow t m c a k (-1) (y + 1))
      (F : ∀ y, M.wayArrow t m c a k (-1) y ⟶ M.wayArrow t m c a k (-1) (y + 1))
      (A : ∀ y, M''.wayArrow t m c a k (-1) y ⟶ M'.wayArrow t m c a k (-1) (y + 1))
      (B : ∀ y, M'.wayArrow t m c a k (-1) y ⟶ M.wayArrow t m c a k (-1) (y + 1))
      (E : M.colourArrow k t m₂ ⟶ M'.colourArrow k t m₂)
      (E' : M'.colourArrow k t m₂ ⟶ M''.colourArrow k t m₂),
      (∀ y < (M.path c).length, IsStageMove (2 * M''.stepLevel c y) _ _
          (M''.towerAfter_wayTower t m c a (-1) y) (M''.towerAfter_wayTower t m c a (-1) (y + 1))
            (F₂ y) ∧
        IsStageMove (2 * M.stepLevel c y) _ _ (M.towerAfter_wayTower t m c a (-1) y)
          (M.towerAfter_wayTower t m c a (-1) (y + 1)) (F y)) ∧
      (∀ y, 0 < y → y + 1 < (M.path c).length →
        (IsWindowIso (2 * M'.stepLevel c 0) 3 3 (A y) ∧ IsStageMove (2 * M'.stepLevel c 0) _ _
          (M''.towerAfter_wayTower t m c a (-1) y) (M'.towerAfter_wayTower t m c a (-1) (y + 1))
            (A y)) ∧
        IsWindowIso (2 * M.stepLevel c 0) 3 3 (B y) ∧ IsStageMove (2 * M.stepLevel c 0) _ _
          (M'.towerAfter_wayTower t m c a (-1) y) (M.towerAfter_wayTower t m c a (-1) (y + 1))
            (B y)) ∧
      (∀ q, q + 4 ≤ (M.path c).length → EqUpToUnit k
        (seqComp (X := fun y => M''.wayArrow t m c a k (-1) y) F₂ (q + 1) ≫ A (q + 1) ≫ B (q + 2))
        (seqComp (X := fun y => M''.wayArrow t m c a k (-1) y) F₂ 1 ≫ A 1 ≫ B 2 ≫
          seqComp (X := fun y => M.wayArrow t m c a k (-1) (y + 3)) (fun y => F (y + 3)) q)) ∧
      IsWindowIso (2 * M.stepLevel c 0) 3 3 E ∧ IsWindowIso (2 * M'.stepLevel c 0) 3 3 E' ∧
      ∃ (x : k) (e₀ : M''.colourArrow k t m = M''.wayArrow t m c a k (-1) 0)
        (eL : M.wayArrow t m c a k (-1) ((M.path c).length - 3 + 3) = M.colourArrow k t m₂),
        G = x • (eqToHom e₀ ≫ seqComp (X := fun y => M''.wayArrow t m c a k (-1) y) F₂ 1 ≫ A 1 ≫
          B 2 ≫ seqComp (X := fun y => M.wayArrow t m c a k (-1) (y + 3)) (fun y => F (y + 3))
            ((M.path c).length - 3) ≫ eqToHom eL ≫ E ≫ E') := by
  obtain ⟨τ, rfl⟩ : ∃ τ, t = τ - Pi.single c 1 := ⟨t + Pi.single c 1, by simp⟩
  obtain rfl : m₂ = addTwo m c := hm
  obtain ⟨S⟩ := M.nonempty_soloMoves (k := k) ha
  obtain ⟨S'⟩ := M'.nonempty_soloMoves (k := k) ha
  obtain ⟨S''⟩ := M''.nonempty_soloMoves (k := k) ha
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 4 := ⟨(M.path c).length - 4, by omega⟩
  have L' := h.length_path
  have L'' := h'.length_path.trans L'
  obtain ⟨F₂, hF₂, hF₂0, hF₂q, -⟩ :=
    S''.exists_birthMoves τ (N := N + 2) (L''.trans hN)
  obtain ⟨F, hF, -, hFq, hFL⟩ := S.exists_birthMoves τ (N := N + 2) hN
  obtain ⟨V, V', hV⟩ := h.exists_changePair h' (k := k) ha τ
  obtain ⟨_, E, hE, -⟩ := h.exists_shiftIso (k := k) (addTwo m c)
  obtain ⟨_, E', hE', -⟩ := h'.exists_shiftIso (k := k) (addTwo m c)
  have eτ : τ = (τ - Pi.single c 1) - Pi.single c (-1) := by simp [Pi.single_neg]
  have mid : ∀ (X : TangleMarking T) (q : ℕ), q + 1 < (X.path c).length →
      X.wayArrow (τ - Pi.single c 1) m c a k (-1) (q + 1) = X.soloObj k ha (q + 1) τ :=
    fun X q hq => towerArrow_congr (X.wayTower_middle ha _ q.succ_pos hq eτ) _ _
  let A : ∀ y, M''.wayArrow (τ - Pi.single c 1) m c a k (-1) y ⟶
      M'.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 1) := fun
    | 0 => 0
    | p + 1 => if hp : p + 2 < (M.path c).length then
        eqToHom (mid M'' p (by omega)) ≫ V' p ≫ eqToHom (mid M' (p + 1) (by omega)).symm else 0
  let B : ∀ y, M'.wayArrow (τ - Pi.single c 1) m c a k (-1) y ⟶
      M.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 1) := fun
    | 0 => 0
    | p + 1 => if hp : p + 2 < (M.path c).length then
        eqToHom (mid M' p (by omega)) ≫ V p ≫ eqToHom (mid M (p + 1) hp).symm else 0
  -- the steps seen from the earlier mark
  have slide_eq : ∀ {X : TangleMarking T} (Z : X.SoloMoves k m c a ha) {q q' : ℕ} (e : q = q'),
      Z.run.slide q τ = eqToHom (congrArg (fun x => X.soloObj k ha (x + 1) τ) e) ≫
        Z.run.slide q' τ ≫ eqToHom (congrArg (fun x => X.soloObj k ha (x + 2) τ) e.symm) := by
    rintro X Z q _ rfl
    simp
  have hmid : ∀ (q : ℕ) (_ : q ≤ N),
      seqComp (X := fun y => M.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 3))
        (fun y => F (y + 3)) q =
      eqToHom (mid M 2 (by omega)) ≫ seqComp (X := fun n => M.soloObj k ha (0 + n + 3) τ)
        (fun n => S.run.slide (0 + n + 2) τ) q ≫
          eqToHom ((congrArg (M.soloObj k ha · τ) (show 0 + q + 3 = q + 2 + 1 by omega)).trans
            (mid M (q + 2) (by omega)).symm) := fun q hq => by
    refine seqComp_conj_range (X := fun y => M.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 3))
      (Y := fun n => M.soloObj k ha (0 + n + 3) τ) (fun y => F (y + 3))
      (fun n => S.run.slide (0 + n + 2) τ) (n := q)
      (fun p hp => (mid M (p + 2) (by omega)).trans
        (congrArg (M.soloObj k ha · τ) (by omega))) fun p hp => ?_
    show F (p + 2 + 1) = _
    rw [hFq (p + 2) (by omega) (mid M (p + 2) (by omega)) (mid M (p + 3) (by omega)).symm,
      slide_eq S (show p + 2 = 0 + p + 2 by omega)]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  refine ⟨F₂, F, A, B, (E (τ - Pi.single c 1)).hom, (E' (τ - Pi.single c 1)).hom,
    fun y hy => ⟨hF₂ y (by omega), hF y hy⟩, fun y h0 hy => ?_, fun q hq => ?_, hE _, hE' _, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, y = p + 1 := ⟨y - 1, by omega⟩
    obtain ⟨⟨v₁, v₂⟩, w₁, w₂⟩ := hV p (by omega)
    simp only [A, B, dif_pos hy]
    exact ⟨⟨w₁.conj_eqToHom (M''.wayTower_middle ha _ p.succ_pos (by omega) eτ)
        (M'.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ).symm _ _,
      w₂.conj (M''.wayTower_middle ha _ p.succ_pos (by omega) eτ)
        (M'.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ).symm _ _⟩,
      v₁.conj_eqToHom (M'.wayTower_middle ha _ p.succ_pos (by omega) eτ)
        (M.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ).symm _ _,
      v₂.conj (M'.wayTower_middle ha _ p.succ_pos (by omega) eτ)
        (M.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ).symm _ _⟩
  · -- the squares
    have hsq := h.eqUpToUnit_slides_twice h' ha τ S S' S'' hV 0 q (by omega)
    have hlate : seqComp (X := fun y =>
          M''.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 1)) (fun y => F₂ (y + 1)) q =
        eqToHom (mid M'' 0 (by omega)) ≫ seqComp (X := fun n => M''.soloObj k ha (0 + n + 1) τ)
          (fun n => S''.run.slide (0 + n) τ) q ≫
            eqToHom ((congrArg (M''.soloObj k ha · τ) (show 0 + q + 1 = q + 1 by omega)).trans
              (mid M'' q (by omega)).symm) := by
      refine seqComp_conj_range (X := fun y =>
          M''.wayArrow (τ - Pi.single c 1) m c a k (-1) (y + 1))
        (Y := fun n => M''.soloObj k ha (0 + n + 1) τ) _ _
        (fun p hp => (mid M'' p (by omega)).trans
          (congrArg (M''.soloObj k ha · τ) (by omega))) fun p hp => ?_
      show F₂ (p + 1) = _
      rw [hF₂q p (by omega) (mid M'' p (by omega)) (mid M'' (p + 1) (by omega)).symm,
        slide_eq S'' (show p = 0 + p by omega)]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    have V'_eq : ∀ {x y : ℕ} (e : x = y), V' x =
        eqToHom (congrArg (fun x => M''.soloObj k ha (x + 1) τ) e) ≫ V' y ≫
          eqToHom (congrArg (fun x => M'.soloObj k ha (x + 2) τ) e.symm) := by
      rintro x _ rfl
      simp
    have V_eq : ∀ {x y : ℕ} (e : x = y), V x =
        eqToHom (congrArg (fun x => M'.soloObj k ha (x + 1) τ) e) ≫ V y ≫
          eqToHom (congrArg (fun x => M.soloObj k ha (x + 2) τ) e.symm) := by
      rintro x _ rfl
      simp
    rw [seqComp_succ' (X := fun y => M''.wayArrow (τ - Pi.single c 1) m c a k (-1) y) F₂ q,
      hlate, hmid q (by omega)]
    simp only [A, B, dif_pos (show q + 2 < (M.path c).length by omega),
      dif_pos (show q + 1 + 2 < (M.path c).length by omega),
      dif_pos (show 0 + 2 < (M.path c).length by omega),
      dif_pos (show 1 + 2 < (M.path c).length by omega)]
    have hF0 := hF₂0 ((towerArrow_congr (M''.wayTower_zero _) _ _).trans
      (M''.turnObj_soloPairs_zero ha _).symm) (mid M'' 0 (by omega)).symm
    rw [V'_eq (show q = 0 + q by omega), V_eq (show q + 1 = 0 + q + 1 by omega)]
    obtain ⟨ε, hε⟩ := hsq.symm
    refine ⟨ε, ?_⟩
    simp only [seqComp, Category.id_comp, Category.assoc, hF0, eqToHom_trans_assoc, eqToHom_refl,
      eqToHom_trans] at hε ⊢
    rw [reassoc_of% hε]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]
  · -- the birth
    obtain ⟨ω, hω⟩ := M''.exists_unit_of_isBirthMovie c ha (by simp [addTwo]) rfl
      (fun e he => ⟨rfl, by simp [addTwo, he]⟩) hG (S''.isBirthMovie_cupMap τ)
    obtain ⟨x, hx⟩ := h.exists_smul_cupMap_twice h' ha τ S S' S'' hV (R := N + 1) (by omega)
      (hE (τ - Pi.single c 1)) (hE' (τ - Pi.single c 1))
    refine ⟨(ω : k) * x, (towerArrow_congr (M''.wayTower_zero _) _ _).symm,
      towerArrow_congr (M.wayTower_full _ (by omega)) _ _, ?_⟩
    rw! [show (M.path c).length - 3 = N + 1 by omega]
    have hs : seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
          (fun n => S.run.slide (2 + n) τ) N =
        eqToHom (congrArg (M.soloObj k ha · τ) (show 2 + 0 + 1 = 0 + 0 + 3 by omega)) ≫
          seqComp (X := fun n => M.soloObj k ha (0 + n + 3) τ)
            (fun n => S.run.slide (0 + n + 2) τ) N ≫
          eqToHom (congrArg (M.soloObj k ha · τ) (show 0 + N + 3 = 2 + N + 1 by omega)) := by
      refine seqComp_conj_range (X := fun n => M.soloObj k ha (2 + n + 1) τ)
        (Y := fun n => M.soloObj k ha (0 + n + 3) τ) _ _
        (fun p _ => congrArg (M.soloObj k ha · τ) (by omega)) fun p _ => ?_
      exact slide_eq S (show 2 + p = 0 + p + 2 by omega)
    have hF0 := hF₂0 ((towerArrow_congr (M''.wayTower_zero _) _ _).trans
      (M''.turnObj_soloPairs_zero ha _).symm) (mid M'' 0 (by omega)).symm
    have hlast : F (N + 3) = _ := hFL (mid M (N + 2) (by omega))
      (congrArg (M.soloObj k ha · τ) ((M.lastStep_eq c).trans hN).symm)
      (towerArrow_congr (M.wayTower_full (-1) (y := N + 2 + 2) hN.le) _ _).symm
    rw [hω, hx]
    refine (smul_smul _ _ _).trans ?_
    congr 1
    simp only [seqComp, hmid N le_rfl, hs, hlast, hF0, A, B,
      dif_pos (show 0 + 2 < (M.path c).length by omega),
      dif_pos (show 1 + 2 < (M.path c).length by omega)]
    rw [slide_eq S (show 2 + N = N + 2 by omega)]
    simp only [Category.assoc, Category.id_comp, eqToHom_trans_assoc, eqToHom_refl]

end IsMarkTurn

end TangleMarking

end FoamCat

end
