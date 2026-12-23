/-
Turns alone are maps of annuli.
-/
import Canon.Lemmas.FoamCategories.Kirby.AnnulusUnique
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloFamily
import Canon.Lemmas.FoamCategories.Kirby.Windows.SoloMovie

/-!
# The family of turns alone consists of maps of annuli and of dots

A cup is born, slides around its component, one local move at each segment, and the last slide
with the saddle at the mark is the last move of the movie of an annulus born; a cap is the same
backwards.

## Main results

* `FoamCat.TangleMarking.isBirthMovie_soloCup`, `FoamCat.TangleMarking.isDeathMovie_soloCap`:
  cups and caps.
* `FoamCat.TangleMarking.isGenMap_soloFamily`: the values of the family.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A composite along a sequence to an equal end. -/
theorem seqComp_eqToHom {C : Type*} [Category C] {X : ℕ → C} (f : ∀ q, X q ⟶ X (q + 1)) {A B : ℕ}
    (e : A = B) : seqComp f A ≫ eqToHom (congrArg X e) = seqComp f B := by
  subst e
  simp

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  (M : TangleMarking T) {i : Fin r} {a : ℕ} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}

/-- The levels of the way are those of its list. -/
theorem stepLevel_eq_getD (i : Fin r) (q : ℕ) :
    M.stepLevel i q = (((M.path i)[q]?).getD (0, 0)).1 := by
  simp [stepLevel, List.getD]

/-- The towers of the movie of an annulus are those of a turn alone on its way. -/
theorem turnTower_soloPairs (ha : a ≤ m i) {p : ℕ} (hp : p < (M.path i).length)
    (t : Fin r → ℤ) (δ : ℤ) :
    M.turnTower (M.soloPairs m i a a p).1 (M.soloPairs m i a a p).2 m (t - Pi.single i δ) =
      M.turnbackTower t m i ((M.path i).take p) a δ := by
  have hα := (M.isTurnOn_soloPairs (m := m) ha ha p).1
  have hr : (M.soloPairs m i a a p).1.reach = p := min_eq_left hp.le
  have h := M.turnTower_turnback (β := (M.soloPairs m i a a p).2) hα (by rw [hr]; exact hp) rfl
    rfl t δ
  rw [hr] at h
  refine Eq.trans (congrArg (M.turnTower _ _ m) (funext fun c => ?_)) h
  simp [leftPairs, runTurn, Pi.single_apply]

variable {M} {ha : a ≤ m i} (S : M.SoloMoves k m i a ha) (τ : Fin r → ℤ)

/-- **The cup of a turn alone is an annulus born.** -/
theorem SoloMoves.isBirthMovie_cupMap :
    IsBirthMovie M (τ - Pi.single i 1) (τ - Pi.single i 1) m (addTwo m i) i a
      (M.towerAfter_colourTower _ m) (M.towerAfter_colourTower _ (addTwo m i)) (S.cupMap τ) := by
  obtain ⟨N, hN⟩ : ∃ N, (M.path i).length = N + 2 :=
    ⟨(M.path i).length - 2, by have := M.one_lt_length_path i; omega⟩
  let P : ℕ → List TowerStage := fun q =>
    M.turnTower (M.soloPairs m i a a (q + 1)).1 (M.soloPairs m i a a (q + 1)).2 m τ
  let hP : ∀ q, towerAfter u.length (P q) = v.length := fun q =>
    M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
      (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ
  let tw := M.birthTower (τ - Pi.single i 1) (τ - Pi.single i 1) m (addTwo m i) i a
  have hS : ∀ p, towerAfter u.length (tw p) = v.length := M.towerAfter_birthTower _ _ _ _ i a
  have e₀ : tw 0 = M.colourTower (τ - Pi.single i 1) m := by simp [tw, birthTower]
  have eL : tw (M.path i).length = M.colourTower (τ - Pi.single i 1) (addTwo m i) := by
    simp [tw, birthTower, hN]
  have eX : ∀ q ≤ N, tw (q + 1) = P q := fun q hq => by
    have h := M.turnTower_soloPairs (m := m) ha (p := q + 1) (by omega) (τ - Pi.single i 1)
      (-1 : ℤ)
    rw [Pi.single_neg, sub_neg_eq_add, sub_add_cancel] at h
    simp only [tw, birthTower, P, if_neg (Nat.succ_ne_zero q),
      if_neg (show ¬ (M.path i).length ≤ q + 1 by omega), ← h]
  let f : ∀ q, towerArrow k u.length (P q) (hP q) ⟶
      towerArrow k u.length (P (q + 1)) (hP (q + 1)) := fun q => S.run.slide q τ
  let g : M.colourArrow k (τ - Pi.single i 1) m ⟶ towerArrow k u.length (P 0) (hP 0) :=
    eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single i 1)).symm ≫ S.run.birth τ
  let g' : towerArrow k u.length (P N) (hP N) ⟶
      M.colourArrow k (τ - Pi.single i 1) (addTwo m i) :=
    S.run.slide N τ ≫ eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm) _ _) ≫ S.up τ
  have hpos : ∀ q, junctionPosition (((M.path i)[q]?).getD (0, 0)).1 = 2 * M.stepLevel i q :=
    fun q => by rw [M.stepLevel_eq_getD]
  exact M.isBirthMovie_of_moves i ha rfl rfl <| exists_isMoveSequence_forward (k := k) (f := f) (g := g) (g' := g')
    (pos := fun q => junctionPosition (((M.path i)[q]?).getD (0, 0)).1) hS e₀ hN eL eX
    (by
      rw [hpos]
      exact (S.isRun.birth_move τ).eqToHom_comp
        (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm
        (M.towerAfter_colourTower _ _))
    (fun q hq => by
      rw [hpos]
      exact S.isRun.slide_move q τ (by omega))
    (by
      rw [hpos]
      exact S.slide_up_move τ hN.symm)
    (seqComp_towerObj (hS := hP) f N ▸ show S.cupMap τ =
        g ≫ seqComp (X := fun q => towerArrow k u.length (P q) (hP q)) f N ≫ g' by
      simp only [SoloMoves.cupMap, TurnRun.cupPart, TurnRun.carry, g, g',
        ← seqComp_eqToHom (X := fun q => M.turnObj k (M.isTurnOn_soloPairs ha ha (q + 1)).1
          (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ) (fun q => S.run.slide q τ)
          (show N + 1 = (M.path i).length - 1 by omega), seqComp, Category.assoc]
      rfl)

/-- **The cap of a turn alone is an annulus dying.** -/
theorem SoloMoves.isDeathMovie_capMap :
    IsDeathMovie M (τ + Pi.single i 1) (τ + Pi.single i 1) (addTwo m i) m i a
      (M.towerAfter_colourTower _ (addTwo m i)) (M.towerAfter_colourTower _ m) (S.capMap τ) := by
  obtain ⟨N, hN⟩ : ∃ N, (M.path i).length = N + 2 :=
    ⟨(M.path i).length - 2, by have := M.one_lt_length_path i; omega⟩
  let P : ℕ → List TowerStage := fun q =>
    M.turnTower (M.soloPairs m i a a (q + 1)).1 (M.soloPairs m i a a (q + 1)).2 m τ
  let hP : ∀ q, towerAfter u.length (P q) = v.length := fun q =>
    M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (q + 1)).1
      (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ
  let tw := M.deathTower (τ + Pi.single i 1) (τ + Pi.single i 1) (addTwo m i) m i a
  have hS : ∀ p, towerAfter u.length (tw p) = v.length := M.towerAfter_deathTower _ _ _ _ i a
  have e₀ : tw 0 = M.colourTower (τ + Pi.single i 1) (addTwo m i) := by simp [tw, deathTower]
  have eL : tw (M.path i).length = M.colourTower (τ + Pi.single i 1) m := by
    simp [tw, deathTower, hN]
  have eX : ∀ j q, q + j = N → tw (j + 1) = P q := fun j q hq => by
    have h := M.turnTower_soloPairs (m := m) ha (p := q + 1) (by omega) (τ + Pi.single i 1)
      (1 : ℤ)
    rw [add_sub_cancel_right] at h
    simp only [tw, deathTower, P, if_neg (Nat.succ_ne_zero j),
      if_neg (show ¬ (M.path i).length ≤ j + 1 by omega),
      show (M.path i).length - (j + 1) = q + 1 by omega, ← h]
  let f : ∀ q, towerArrow k u.length (P q) (hP q) ⟶
      towerArrow k u.length (P (q + 1)) (hP (q + 1)) := fun q => S.run.slide q τ
  have hiso : ∀ q, q + 1 < (M.path i).length → IsIso (f q) := fun q => S.isRun.isIso_slide q τ
  have := hiso N (by omega)
  have hseq := isIso_seqComp (f := f) N fun q hq => hiso q (by omega)
  let g : M.colourArrow k (τ + Pi.single i 1) (addTwo m i) ⟶
      towerArrow k u.length (P N) (hP N) :=
    (S.down τ ≫ eqToHom (towerArrow_congr (fullTower_eq_last τ hN.symm).symm _ _)) ≫ inv (f N)
  let g' : towerArrow k u.length (P 0) (hP 0) ⟶ M.colourArrow k (τ + Pi.single i 1) m :=
    S.run.death τ ≫ eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single i 1))
  have hpos : ∀ j q, q + j = N + 1 →
      junctionPosition (((M.path i)[(M.path i).length - 1 - j]?).getD (0, 0)).1 =
        2 * M.stepLevel i q := fun j q hq => by
    rw [M.stepLevel_eq_getD, show (M.path i).length - 1 - j = q by omega]
  let f' : ∀ q, towerArrow k u.length (P (q + 1)) (hP (q + 1)) ⟶
      towerArrow k u.length (P q) (hP q) := fun q =>
    if hq : q + 1 < (M.path i).length then have := hiso q hq; inv (f q) else 0
  have hf' : ∀ q (hq : q + 1 < (M.path i).length), have := hiso q hq; f' q = inv (f q) :=
    fun q hq => dif_pos hq
  let back : towerArrow k u.length (P N) (hP N) ⟶ towerArrow k u.length (P 0) (hP 0) :=
    inv (seqComp (X := fun q => towerArrow k u.length (P q) (hP q)) f N)
  exact M.isDeathMovie_of_moves i ha rfl rfl <| exists_isMoveSequence_backward (k := k) (f := f) (f' := f') (g := g) (g' := g')
    (back := back)
    (pos := fun p => junctionPosition
      (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1) hS e₀ hN eL
    (fun q hq => show f q ≫ f' q = 𝟙 (towerArrow k u.length (P q) (hP q)) by
      rw [hf' q (by omega), IsIso.hom_inv_id])
    (seqComp_towerObj (hS := hP) f N ▸
      IsIso.inv_hom_id (seqComp (X := fun q => towerArrow k u.length (P q) (hP q)) f N)) eX
    (by
      rw [hpos 0 (N + 1) rfl]
      exact S.down_slide_move τ hN.symm)
    (fun j q hq => by
      rw [hpos (j + 1) (q + 1) (by omega), hf' q (by omega)]
      have : IsIso (S.run.slide q τ) := hiso q (by omega)
      exact S.slide_inv_move τ (by omega))
    (by
      rw [hpos (N + 1) 0 (Nat.zero_add _)]
      exact (S.isRun.death_move τ).comp_eqToHom
        (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _) (M.towerAfter_colourTower _ _))
    (show S.capMap τ =
        g ≫ inv (seqComp (X := fun q => towerArrow k u.length (P q) (hP q)) f N) ≫ g' by
      simp only [SoloMoves.capMap, TurnRun.capPart, TurnRun.carry, g, g',
        ← seqComp_eqToHom (X := fun q => M.turnObj k (M.isTurnOn_soloPairs ha ha (q + 1)).1
          (M.isTurnOn_soloPairs ha ha (q + 1)).2 τ) (fun q => S.run.slide q τ)
          (show N + 1 = (M.path i).length - 1 by omega), seqComp, IsIso.inv_comp, inv_eqToHom,
        Category.assoc]
      rfl)

end TangleMarking

/-- The map of an annulus born between equal tuples. -/
theorem IsBirthMovie.congr {k : Type} [CommRing k] {r : ℕ} {u v : List Bool}
    {T : FramedTangle r u v} {M : TangleMarking T} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    {i : Fin r} {a : ℕ} {f : M.cableObj k t' m ⟶ M.cableObj k t' m'}
    (h : IsBirthMovie M t' t' m m' i a (M.towerAfter_colourTower _ _)
      (M.towerAfter_colourTower _ _) f) (e : t = t') {m'' : Fin r → ℕ} (e' : m' = m'') :
    IsBirthMovie M t t m m'' i a (M.towerAfter_colourTower _ _) (M.towerAfter_colourTower _ _)
      (eqToHom (by rw [e]) ≫ f ≫ eqToHom (by rw [e, e'])) := by
  subst e e'
  simpa using h

/-- The map of an annulus dying between equal tuples. -/
theorem IsDeathMovie.congr {k : Type} [CommRing k] {r : ℕ} {u v : List Bool}
    {T : FramedTangle r u v} {M : TangleMarking T} {t t' : Fin r → ℤ} {m m' : Fin r → ℕ}
    {i : Fin r} {a : ℕ} {f : M.cableObj k t' m' ⟶ M.cableObj k t' m}
    (h : IsDeathMovie M t' t' m' m i a (M.towerAfter_colourTower _ _)
      (M.towerAfter_colourTower _ _) f) (e : t = t') {m'' : Fin r → ℕ} (e' : m' = m'') :
    IsDeathMovie M t t m'' m i a (M.towerAfter_colourTower _ _) (M.towerAfter_colourTower _ _)
      (eqToHom (by rw [e, e']) ≫ f ≫ eqToHom (by rw [e])) := by
  subst e e'
  simpa using h

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  (M : TangleMarking T) {i : Fin r} {a : ℕ} {t : Fin r → ℤ} {m m' : Fin r → ℕ}

variable (k)

/-- **A cup of the family is an annulus born.** -/
theorem isBirthMovie_soloCup (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    IsBirthMovie M t t m m' i a (M.towerAfter_colourTower t m) (M.towerAfter_colourTower t m')
      (M.soloCup k t ha hs) :=
  ((M.soloChoice k m i a ha).isBirthMovie_cupMap (t + Pi.single i 1)).congr
    (add_sub_cancel_right t _).symm hs.eq_addTwo.symm

/-- **A cap of the family is an annulus dying.** -/
theorem isDeathMovie_soloCap (ha : a ≤ m i) (hs : IsTurnStep i m m') :
    IsDeathMovie M t t m' m i a (M.towerAfter_colourTower t m') (M.towerAfter_colourTower t m)
      (M.soloCap k t ha hs) :=
  ((M.soloChoice k m i a ha).isDeathMovie_capMap (t - Pi.single i 1)).congr
    (sub_add_cancel t _).symm hs.eq_addTwo.symm

/-- **The values of the family are maps of dots and of annuli.** -/
theorem isGenMap_soloFamily (i : Fin r) (g : DottedTLGen) (a b : ℕ) {t t' : Fin r → ℤ}
    {m m' : Fin r → ℕ} (hn : a + g.dom + b = m i) (hm : a + g.cod + b = m' i)
    (hd : g.degree = t i - t' i) (ho : ∀ j, j ≠ i → t j = t' j ∧ m j = m' j) :
    M.IsGenMap g i a t t' m m' ((M.soloFamily k).gen i g a b hn hm hd ho) := by
  rcases g with ⟨⟩ | _ | _
  · obtain ⟨ha, hstep, rfl⟩ := GenFamily.dot_spec hn hm hd ho
    simpa [IsGenMap] using M.isDotMap_soloDot k ha hstep
  · obtain ⟨ha, hstep, rfl⟩ := GenFamily.cup_spec hn hm hd ho
    simpa [IsGenMap] using M.isBirthMovie_soloCup k ha hstep
  · obtain ⟨ha, hstep, rfl⟩ := GenFamily.cap_spec hn hm hd ho
    simpa [IsGenMap] using M.isDeathMovie_soloCap k ha hstep

end TangleMarking

end FoamCat

end
