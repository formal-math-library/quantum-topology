/-
The movie of an annulus dying through a mark turned twice.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.MarkedMovie

/-!
# Deaths seen from two marks

The moves of a cap from a mark give steps between the towers of an annulus on its way, by the
number of segments left.  If the mark is turned twice, the steps of the two marks agree through
the two changes of states backwards, and every annulus dying at the later mark is a multiple of
the shift back, the steps seen from the earlier mark, the changes back and its last step.

## Main results

* `FoamCat.TangleMarking.SoloMoves.exists_deathMoves`: the steps of a cap.
* `FoamCat.TangleMarking.IsMarkTurn.exists_twiceDeath`: **deaths seen from the earlier mark**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- The inverses of isomorphisms that agree up to a unit agree up to a unit. -/
theorem EqUpToUnit.inv_inv {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X Y : C} {f g : X ⟶ Y} [IsIso f] [IsIso g] (h : EqUpToUnit k f g) :
    EqUpToUnit k (inv f) (inv g) := by
  obtain ⟨ε, e⟩ := h.symm
  refine ⟨ε, ?_⟩
  rw [← cancel_epi f, IsIso.hom_inv_id, Linear.comp_smul, ← Linear.smul_comp, ← e,
    IsIso.hom_inv_id]

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T}
  {t : Fin r → ℤ} {m : Fin r → ℕ} {c : Fin r} {a : ℕ} {k : Type} [Field k] {ha : a ≤ m c}
  (S : M.SoloMoves k m c a ha) (τ : Fin r → ℤ)

/-- **The steps of a cap**, `p` of them done: the saddle with the first slide back, the slides back
and the death. -/
theorem SoloMoves.exists_deathMoves {N : ℕ} (hN : (M.path c).length = N + 2) :
    ∃ F : ∀ p, M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - p) ⟶
        M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (p + 1)),
      (∀ p < (M.path c).length, IsStageMove (2 * M.stepLevel c ((M.path c).length - 1 - p)) _ _
        (M.towerAfter_wayTower _ m c a 1 ((M.path c).length - p))
        (M.towerAfter_wayTower _ m c a 1 ((M.path c).length - (p + 1))) (F p)) ∧
      (∀ (e₁ : M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (N + 1)) =
          M.soloObj k ha 1 τ)
        (e₀ : M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2
          (τ + Pi.single c 1) =
            M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (N + 1 + 1))),
        F (N + 1) = eqToHom e₁ ≫ S.run.death τ ≫ eqToHom e₀) ∧
      (∀ p q, p + q = N → 0 < p → ∀ [IsIso (S.run.slide q τ)]
        (e₂ : M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - p) =
          M.soloObj k ha (q + 2) τ)
        (e₁ : M.soloObj k ha (q + 1) τ =
          M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (p + 1))),
        F p = eqToHom e₂ ≫ CategoryTheory.inv (S.run.slide q τ) ≫ eqToHom e₁) ∧
      ∀ [IsIso (S.run.slide N τ)]
        (e₃ : M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - 0) =
          M.colourArrow k (τ + Pi.single c 1) (addTwo m c))
        (e₂ : M.fullObj k ha τ = M.soloObj k ha (N + 2) τ)
        (e₁ : M.soloObj k ha (N + 1) τ =
          M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - 1)),
        F 0 = eqToHom e₃ ≫ ((S.down τ ≫ eqToHom e₂) ≫ CategoryTheory.inv (S.run.slide N τ)) ≫
          eqToHom e₁ := by
  have eτ : τ = (τ + Pi.single c 1) - Pi.single c 1 := by simp
  have mid : ∀ q y, y = q + 1 → y < (M.path c).length →
      M.wayArrow (τ + Pi.single c 1) m c a k 1 y = M.soloObj k ha (q + 1) τ := by
    rintro q _ rfl hq
    exact towerArrow_congr (M.wayTower_middle ha _ q.succ_pos hq eτ) _ _
  have zero : M.turnObj k (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2
      (τ + Pi.single c 1) =
        M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (N + 1 + 1)) :=
    (M.turnObj_soloPairs_zero ha _).trans
      (towerArrow_congr ((M.wayTower_zero _).symm.trans (by rw [hN, Nat.sub_self])) _ _)
  have full : M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - 0) =
      M.colourArrow k (τ + Pi.single c 1) (addTwo m c) :=
    towerArrow_congr (M.wayTower_full _ le_rfl) _ _
  have iso : ∀ q, q ≤ N → IsIso (S.run.slide q τ) := fun q hq =>
    S.isRun.isIso_slide q τ (by omega)
  have := iso N le_rfl
  let F : ∀ p, M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - p) ⟶
      M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (p + 1)) := fun
    | 0 => eqToHom full ≫ ((S.down τ ≫
        eqToHom (towerArrow_congr (fullTower_eq_last (M := M) τ (q := N) hN.symm).symm _ _)) ≫
          CategoryTheory.inv (S.run.slide N τ)) ≫
            eqToHom (mid N _ (by omega) (by omega)).symm
    | p + 1 => if hp : p < N then
        have := iso (N - (p + 1)) (Nat.sub_le _ _)
        eqToHom (mid (N - (p + 1) + 1) _ (by omega) (by omega)) ≫
          CategoryTheory.inv (S.run.slide (N - (p + 1)) τ) ≫
            eqToHom (mid (N - (p + 1)) _ (by omega) (by omega)).symm
      else if hp' : p = N then
        eqToHom (mid 0 _ (by omega) (by omega)) ≫ S.run.death τ ≫
          eqToHom (zero.trans (by rw [hp']))
      else 0
  refine ⟨F, fun p hp => ?_, fun _ _ => ?_, fun p q hpq hp₀ _ _ _ => ?_, fun _ _ _ => rfl⟩
  · have w := M.towerAfter_wayTower (τ + Pi.single c 1) m c a 1
    rcases p with _ | p
    · have k₂ := (S.down_slide_move τ (q := N) hN.symm).conj (M.wayTower_full 1 le_rfl)
        ((M.wayTower_middle (t := τ + Pi.single c 1) ha 1 N.succ_pos (by omega) eτ).symm.trans
          (congrArg (M.wayTower _ m c a 1) (show N + 1 = (M.path c).length - 1 by omega)))
        (w _) (w _)
      rw [show (M.path c).length - 1 - 0 = N + 1 by omega]
      exact k₂
    · by_cases hpN : p < N
      · have := iso (N - (p + 1)) (Nat.sub_le _ _)
        have k₂ := (S.slide_inv_move τ (q := N - (p + 1)) (by omega)).conj
          ((congrArg (M.wayTower _ m c a 1)
            (show (M.path c).length - (p + 1) = N - (p + 1) + 2 by omega)).trans
              (M.wayTower_middle ha 1 (by omega) (by omega) eτ))
          ((M.wayTower_middle ha 1 (by omega) (by omega) eτ).symm.trans
            (congrArg (M.wayTower _ m c a 1)
              (show N - (p + 1) + 1 = (M.path c).length - (p + 1 + 1) by omega))) (w _) (w _)
        rw [show (M.path c).length - 1 - (p + 1) = N - (p + 1) + 1 by omega]
        have e := (id (dif_pos hpN) : F (p + 1) = _)
        exact e ▸ k₂
      · obtain rfl : p = N := by omega
        have k₂ := (S.isRun.death_move τ).conj
          ((congrArg (M.wayTower _ m c a 1)
            (show (M.path c).length - (p + 1) = 1 by omega)).trans
              (M.wayTower_middle ha 1 Nat.one_pos (by omega) eτ))
          ((M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).trans
            ((M.wayTower_zero (a := a) (c := c) (t := τ + Pi.single c 1) (m := m) 1).symm.trans
              (congrArg (M.wayTower _ m c a 1)
                (show 0 = (M.path c).length - (p + 1 + 1) by omega)))) (w _) (w _)
        rw [show (M.path c).length - 1 - (p + 1) = 0 by omega]
        have e := (id ((dif_neg hpN).trans (dif_pos rfl)) : F (p + 1) = _)
        exact e ▸ k₂
  · show (dite _ _ _) = _
    rw [dif_neg (lt_irrefl _), dif_pos rfl]
  · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain rfl : q = N - (p + 1) := by omega
    show (dite _ _ _) = _
    rw [dif_pos (show p < N by omega)]

namespace IsMarkTurn

variable {M' M'' : TangleMarking T}

/-- **Deaths seen from a mark two segments back.**  The changes `B`, `A` take the towers of the
earlier mark back to those of the later one, the steps of the two agree through them, and a death
at the later mark is a multiple of the shift back, the steps seen from the earlier mark, the
changes and the last step. -/
theorem exists_twiceDeath [CharZero k] (h : IsMarkTurn M M' c) (h' : IsMarkTurn M' M'' c)
    (ha : a ≤ m c) (hL : 4 ≤ (M.path c).length) {m₂ : Fin r → ℕ}
    (hm : m₂ = Function.update m c (m c + 2)) {G : M''.colourArrow k t m₂ ⟶ M''.colourArrow k t m}
    (hG : IsDeathMovie M'' t t m₂ m c a (M''.towerAfter_colourTower _ _)
      (M''.towerAfter_colourTower _ _) G) :
    ∃ (F₂ : ∀ p, M''.wayArrow t m c a k 1 ((M''.path c).length - p) ⟶
        M''.wayArrow t m c a k 1 ((M''.path c).length - (p + 1)))
      (F : ∀ p, M.wayArrow t m c a k 1 ((M.path c).length - p) ⟶
        M.wayArrow t m c a k 1 ((M.path c).length - (p + 1)))
      (A : ∀ y, M'.wayArrow t m c a k 1 (y + 1) ⟶ M''.wayArrow t m c a k 1 y)
      (B : ∀ y, M.wayArrow t m c a k 1 (y + 1) ⟶ M'.wayArrow t m c a k 1 y)
      (E' : M''.colourArrow k t m₂ ⟶ M'.colourArrow k t m₂)
      (E : M'.colourArrow k t m₂ ⟶ M.colourArrow k t m₂),
      (∀ p < (M.path c).length,
        IsStageMove (2 * M''.stepLevel c ((M.path c).length - 1 - p)) _ _
          (M''.towerAfter_wayTower t m c a 1 ((M''.path c).length - p))
          (M''.towerAfter_wayTower t m c a 1 ((M''.path c).length - (p + 1))) (F₂ p) ∧
        IsStageMove (2 * M.stepLevel c ((M.path c).length - 1 - p)) _ _
          (M.towerAfter_wayTower t m c a 1 ((M.path c).length - p))
          (M.towerAfter_wayTower t m c a 1 ((M.path c).length - (p + 1))) (F p)) ∧
      (∀ y, 0 < y → y + 1 < (M.path c).length →
        (IsWindowIso (2 * M'.stepLevel c 0) 3 3 (A y) ∧ IsStageMove (2 * M'.stepLevel c 0) _ _
          (M'.towerAfter_wayTower t m c a 1 (y + 1)) (M''.towerAfter_wayTower t m c a 1 y)
            (A y)) ∧
        IsWindowIso (2 * M.stepLevel c 0) 3 3 (B y) ∧ IsStageMove (2 * M.stepLevel c 0) _ _
          (M.towerAfter_wayTower t m c a 1 (y + 1)) (M'.towerAfter_wayTower t m c a 1 y)
            (B y)) ∧
      (∀ p y, p + y + 3 = (M.path c).length → 0 < p → 0 < y →
        ∀ (e₁ : M.wayArrow t m c a k 1 ((M.path c).length - (p + 1)) =
            M.wayArrow t m c a k 1 (y + 1 + 1))
          (e₂ : M.wayArrow t m c a k 1 ((M.path c).length - p) =
            M.wayArrow t m c a k 1 (y + 2 + 1))
          (e₃ : M''.wayArrow t m c a k 1 (y + 1) =
            M''.wayArrow t m c a k 1 ((M''.path c).length - (p + 2)))
          (e₄ : M''.wayArrow t m c a k 1 ((M''.path c).length - (p + 2 + 1)) =
            M''.wayArrow t m c a k 1 y),
        EqUpToUnit k (F p ≫ eqToHom e₁ ≫ B (y + 1) ≫ A y)
          (eqToHom e₂ ≫ B (y + 2) ≫ A (y + 1) ≫ eqToHom e₃ ≫ F₂ (p + 2) ≫ eqToHom e₄)) ∧
      IsWindowIso (2 * M'.stepLevel c 0) 3 3 E' ∧ IsWindowIso (2 * M.stepLevel c 0) 3 3 E ∧
      ∃ (x : k)
        (eL : M.colourArrow k t m₂ = M.wayArrow t m c a k 1 ((M.path c).length - 0))
        (e₁ : M.wayArrow t m c a k 1 ((M.path c).length - ((M.path c).length - 3)) =
          M.wayArrow t m c a k 1 (2 + 1))
        (e₂ : M''.wayArrow t m c a k 1 1 =
          M''.wayArrow t m c a k 1 ((M''.path c).length - ((M.path c).length - 1)))
        (e₀ : M''.wayArrow t m c a k 1 ((M''.path c).length - ((M.path c).length - 1 + 1)) =
          M''.colourArrow k t m),
        G = x • (E' ≫ E ≫ eqToHom eL ≫
          seqComp (X := fun p => M.wayArrow t m c a k 1 ((M.path c).length - p)) F
            ((M.path c).length - 3) ≫ eqToHom e₁ ≫ B 2 ≫ A 1 ≫ eqToHom e₂ ≫
            F₂ ((M.path c).length - 1) ≫ eqToHom e₀) := by
  obtain ⟨τ, rfl⟩ : ∃ τ, t = τ + Pi.single c 1 := ⟨t - Pi.single c 1, by simp⟩
  obtain rfl : m₂ = addTwo m c := hm
  obtain ⟨S⟩ := M.nonempty_soloMoves (k := k) ha
  obtain ⟨S'⟩ := M'.nonempty_soloMoves (k := k) ha
  obtain ⟨S''⟩ := M''.nonempty_soloMoves (k := k) ha
  obtain ⟨N, hN⟩ : ∃ N, (M.path c).length = N + 4 := ⟨(M.path c).length - 4, by omega⟩
  have L' := h.length_path
  have L'' := h'.length_path.trans L'
  obtain ⟨F₂, hF₂, hF₂0, hF₂q, -⟩ :=
    S''.exists_deathMoves τ (N := N + 2) (L''.trans hN)
  obtain ⟨F, hF, -, hFq, hFL⟩ := S.exists_deathMoves τ (N := N + 2) hN
  obtain ⟨V, V', hV⟩ := h.exists_changePair h' (k := k) ha τ
  obtain ⟨_, E, hE, -⟩ := h.exists_shiftIso (k := k) (addTwo m c)
  obtain ⟨_, E', hE', -⟩ := h'.exists_shiftIso (k := k) (addTwo m c)
  have eτ : τ = (τ + Pi.single c 1) - Pi.single c 1 := by simp
  have mid : ∀ (X : TangleMarking T) (q y : ℕ), y = q + 1 → y < (X.path c).length →
      X.wayArrow (τ + Pi.single c 1) m c a k 1 y = X.soloObj k ha (q + 1) τ := by
    rintro X q _ rfl hq
    exact towerArrow_congr (X.wayTower_middle ha _ q.succ_pos hq eτ) _ _
  let A : ∀ y, M'.wayArrow (τ + Pi.single c 1) m c a k 1 (y + 1) ⟶
      M''.wayArrow (τ + Pi.single c 1) m c a k 1 y := fun
    | 0 => 0
    | p + 1 => if hp : p + 2 < (M.path c).length then
        have := (hV p (by omega)).2.1.isIso
        eqToHom (mid M' (p + 1) _ rfl (by omega)) ≫ CategoryTheory.inv (V' p) ≫
          eqToHom (mid M'' p _ rfl (by omega)).symm else 0
  let B : ∀ y, M.wayArrow (τ + Pi.single c 1) m c a k 1 (y + 1) ⟶
      M'.wayArrow (τ + Pi.single c 1) m c a k 1 y := fun
    | 0 => 0
    | p + 1 => if hp : p + 2 < (M.path c).length then
        have := (hV p (by omega)).1.1.isIso
        eqToHom (mid M (p + 1) _ rfl (by omega)) ≫ CategoryTheory.inv (V p) ≫
          eqToHom (mid M' p _ rfl (by omega)).symm else 0
  obtain ⟨Ef, hEf⟩ : ∃ f : M.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M'.colourArrow k (τ + Pi.single c 1) (addTwo m c),
      IsWindowIso (2 * M.stepLevel c 0) 3 3 f := ⟨_, hE _⟩
  obtain ⟨Eg, hEg⟩ : ∃ f : M'.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M''.colourArrow k (τ + Pi.single c 1) (addTwo m c),
      IsWindowIso (2 * M'.stepLevel c 0) 3 3 f := ⟨_, hE' _⟩
  have := hEf.isIso
  have := hEg.isIso
  refine ⟨F₂, F, A, B, CategoryTheory.inv Eg, CategoryTheory.inv Ef,
    fun p hp => ⟨by simpa only [L''] using hF₂ p (by omega), hF p hp⟩, fun y h0 hy => ?_,
    fun p y hpy hp hy e₁ e₂ e₃ e₄ => ?_, hEg.inv, hEf.inv, ?_⟩
  · obtain ⟨p, rfl⟩ : ∃ p, y = p + 1 := ⟨y - 1, by omega⟩
    obtain ⟨⟨v₁, v₂⟩, w₁, w₂⟩ := hV p (by omega)
    have := v₁.isIso
    have := w₁.isIso
    simp only [A, B, dif_pos hy]
    exact ⟨⟨w₁.inv.conj_eqToHom (M'.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ)
        (M''.wayTower_middle ha _ p.succ_pos (by omega) eτ).symm _ _,
      (IsStageMove.inv_windowIso w₁ w₂).conj
        (M'.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ)
        (M''.wayTower_middle ha _ p.succ_pos (by omega) eτ).symm _ _⟩,
      v₁.inv.conj_eqToHom (M.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ)
        (M'.wayTower_middle ha _ p.succ_pos (by omega) eτ).symm _ _,
      (IsStageMove.inv_windowIso v₁ v₂).conj
        (M.wayTower_middle ha _ (p + 1).succ_pos (by omega) eτ)
        (M'.wayTower_middle ha _ p.succ_pos (by omega) eτ).symm _ _⟩
  · -- the squares
    obtain ⟨q, rfl⟩ : ∃ q, y = q + 1 := ⟨y - 1, by omega⟩
    have := S.isRun.isIso_slide (q + 2) τ (by omega)
    have := S''.isRun.isIso_slide q τ (by omega)
    have := (hV q (by omega)).2.1.isIso
    have := (hV (q + 1) (by omega)).1.1.isIso
    have := (hV (q + 1) (by omega)).2.1.isIso
    have := (hV (q + 2) (by omega)).1.1.isIso
    have hsq : EqUpToUnit k ((V' q ≫ V (q + 1)) ≫ S.run.slide (q + 2) τ)
        (S''.run.slide q τ ≫ V' (q + 1) ≫ V (q + 2)) := by
      simpa [seqComp] using h.eqUpToUnit_slides_twice h' ha τ S S' S'' hV q 1 (by omega)
    have hinv := hsq.inv_inv
    simp only [IsIso.inv_comp, Category.assoc] at hinv
    rw [hFq p (q + 2) (by omega) hp (mid M (q + 3) _ (by omega) (by omega))
        (mid M (q + 2) _ (by omega) (by omega)).symm,
      hF₂q (p + 2) q (by omega) (by omega) (mid M'' (q + 1) _ (by omega) (by omega))
        (mid M'' q _ (by omega) (by omega)).symm]
    simp only [A, B, dif_pos (show q + 2 < (M.path c).length by omega),
      dif_pos (show q + 1 + 2 < (M.path c).length by omega),
      dif_pos (show q + 2 + 2 < (M.path c).length by omega),
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
    have key := (hinv.comp_left (eqToHom (mid M (q + 3) _ (by omega) (by omega) :
      M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - p) = _))).comp_right
      (eqToHom (mid M'' q (q + 1) rfl (by omega)).symm)
    simpa only [Category.assoc] using key
  · -- the death
    obtain ⟨ω, hω⟩ := M''.exists_unit_of_isDeathMovie c ha (by simp [addTwo]) rfl
      (fun e he => ⟨rfl, by simp [addTwo, he]⟩) hG (S''.isDeathMovie_capMap τ)
    have : IsIso (seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
        (fun n => S.run.slide (2 + n) τ) (N + 1)) :=
      isIso_seqComp _ fun n hn => S.isRun.isIso_slide (2 + n) τ (by omega)
    have := (hV 0 (by omega)).2.1.isIso
    have := (hV 1 (by omega)).1.1.isIso
    obtain ⟨x, hx⟩ := h.exists_smul_capMap_twice h' ha τ S S' S'' hV (R := N + 1) (by omega)
      hEf hEg (Ei := CategoryTheory.inv Eg ≫ CategoryTheory.inv Ef) (by simp)
      (Y := CategoryTheory.inv ((V' 0 ≫ V 1) ≫ seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
        (fun n => S.run.slide (2 + n) τ) (N + 1))) (IsIso.hom_inv_id _)
    have slide_eq : ∀ {q q' : ℕ} (e : q = q'),
        S.run.slide q τ = eqToHom (congrArg (fun x => M.soloObj k ha (x + 1) τ) e) ≫
          S.run.slide q' τ ≫ eqToHom (congrArg (fun x => M.soloObj k ha (x + 2) τ) e.symm) := by
      rintro q _ rfl
      simp
    have := M.lastStep_eq c
    have hchain : ∀ R q, q + R = N + 2 →
        ∀ (e : M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - (R + 1)) =
            M.soloObj k ha (q + 0 + 1) τ)
          (e' : M.fullObj k ha τ = M.soloObj k ha (q + (R + 1) + 1) τ)
          (e₀ : M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - 0) =
            M.colourArrow k (τ + Pi.single c 1) (addTwo m c)),
        seqComp (X := fun p => M.wayArrow (τ + Pi.single c 1) m c a k 1 ((M.path c).length - p)) F
            (R + 1) ≫ eqToHom e ≫ seqComp (X := fun n => M.soloObj k ha (q + n + 1) τ)
              (fun n => S.run.slide (q + n) τ) (R + 1) =
          eqToHom e₀ ≫ S.down τ ≫ eqToHom e' := by
      intro R
      induction R with
      | zero =>
        intro q hq e e' e₀
        obtain rfl : q = N + 2 := by omega
        have := S.isRun.isIso_slide (N + 2) τ (by omega)
        simp only [seqComp, Category.id_comp, hFL e₀
          (congrArg (M.soloObj k ha · τ) (by omega)) e.symm, Category.assoc, eqToHom_trans_assoc]
        simp
      | succ R ih =>
        intro q hq e e' e₀
        have := S.isRun.isIso_slide q τ (by omega)
        rw [seqComp, seqComp_succ' (X := fun n => M.soloObj k ha (q + n + 1) τ)
          (fun n => S.run.slide (q + n) τ) (R + 1),
          hFq (R + 1) q (by omega) R.succ_pos
            (mid M (q + 1) _ (by omega) (by omega)) e.symm]
        have hs : seqComp (X := fun n => M.soloObj k ha (q + (n + 1) + 1) τ)
            (fun n => S.run.slide (q + (n + 1)) τ) (R + 1) =
            eqToHom (congrArg (M.soloObj k ha · τ)
                (show q + (0 + 1) + 1 = q + 1 + 0 + 1 by omega)) ≫
              seqComp (X := fun n => M.soloObj k ha (q + 1 + n + 1) τ)
                (fun n => S.run.slide (q + 1 + n) τ) (R + 1) ≫
              eqToHom (congrArg (M.soloObj k ha · τ)
                (show q + 1 + (R + 1) + 1 = q + (R + 1 + 1) + 1 by omega)) := by
          refine seqComp_conj_range (X := fun n => M.soloObj k ha (q + (n + 1) + 1) τ)
            (Y := fun n => M.soloObj k ha (q + 1 + n + 1) τ) _ _
            (fun p _ => congrArg (M.soloObj k ha · τ) (by omega)) fun p _ => ?_
          exact slide_eq (by omega)
        have := ih (q + 1) (by omega) (mid M (q + 1) _ (by omega) (by omega))
          (congrArg (M.soloObj k ha · τ) (by omega)) e₀
        simp only [hs, Category.assoc, eqToHom_refl, eqToHom_trans_assoc, Category.id_comp]
        erw [IsIso.inv_hom_id_assoc]
        rw [reassoc_of% this]
        simp
    have hR : (M.path c).length - 3 = N + 1 := by omega
    refine ⟨(ω : k) * x, (towerArrow_congr (M.wayTower_full _ le_rfl) _ _).symm,
      congrArg (M.wayArrow (τ + Pi.single c 1) m c a k 1)
        (show (M.path c).length - ((M.path c).length - 3) = 2 + 1 by omega),
      congrArg (M''.wayArrow (τ + Pi.single c 1) m c a k 1)
        (show 1 = (M''.path c).length - ((M.path c).length - 1) by omega),
      (congrArg (M''.wayArrow (τ + Pi.single c 1) m c a k 1)
        (show (M''.path c).length - ((M.path c).length - 1 + 1) = 0 by omega)).trans
        (towerArrow_congr (M''.wayTower_zero _) _ _), ?_⟩
    rw! [hR, show (M.path c).length - 1 = N + 2 + 1 by omega]
    have key := hchain N 2 (by omega) (mid M 2 _ (by omega) (by omega))
      (congrArg (M.soloObj k ha · τ) (show M.lastStep c = 2 + (N + 1) + 1 by
        rw [M.lastStep_eq c]; omega)) (towerArrow_congr (M.wayTower_full _ le_rfl) _ _)
    rw [← Category.assoc, ← IsIso.eq_comp_inv] at key
    have e₀ : seqComp (X := fun p => M.wayArrow (τ + Pi.single c 1) m c a k 1
        ((M.path c).length - p)) F (N + 1) =
        (eqToHom (towerArrow_congr (M.wayTower_full _ le_rfl) _ _) ≫ S.down τ ≫
          eqToHom (congrArg (M.soloObj k ha · τ) (show M.lastStep c = 2 + (N + 1) + 1 by
            rw [M.lastStep_eq c]; omega))) ≫
          CategoryTheory.inv (seqComp (X := fun n => M.soloObj k ha (2 + n + 1) τ)
            (fun n => S.run.slide (2 + n) τ) (N + 1)) ≫
              eqToHom (mid M 2 _ (by omega) (by omega)).symm := by
      rw [← Category.assoc, ← key]
      simp
    rw [hω, hx]
    refine (smul_smul _ _ _).trans ?_
    congr 1
    have hF0 := hF₂0 (mid M'' 0 _ (by omega) (by omega))
      ((M''.turnObj_soloPairs_zero ha _).trans
        (towerArrow_congr ((M''.wayTower_zero _).symm.trans
          (congrArg (M''.wayTower _ m c a 1) (by omega))) _ _))
    simp only [e₀, hF0, A, B, IsIso.inv_comp,
      dif_pos (show 0 + 2 < (M.path c).length by omega),
      dif_pos (show 1 + 2 < (M.path c).length by omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      eqToHom_trans]

end IsMarkTurn

end TangleMarking

end FoamCat

end
