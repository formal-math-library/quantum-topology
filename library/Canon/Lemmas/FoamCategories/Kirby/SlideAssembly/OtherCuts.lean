/-
The steps of annuli off a site in the towers with a word at the site.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.RegionStates
import Canon.Lemmas.FoamCategories.Kirby.Planar.TurnbackSquares
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloGenMap
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CutMoves
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.OffSiteTurns

/-!
# Steps off a site

The states of an annulus of a component off two bundles of a level are configurations that are
straight there, with the turnbacks at the ends of the segments it has reached.  Each step is the
lift of a map of three stages on which the classes are free, and it extends to the towers with a
word on the bundles by lifts of the same map, the word on the far side of the junction.

## Main results

* `FoamCat.TangleMarking.isOffSite_grown`: the states are straight at the bundles.
* `FoamCat.TangleMarking.isFreeLift_birthStep`, `FoamCat.TangleMarking.isFreeLift_deathStep`: the
  maps of the steps.
* `FoamCat.IsOffSite.exists_stepFamily`: **the steps with a word at the site**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {k : Type} [Field k]

namespace TangleMarking

variable (M : TangleMarking T) {m : Fin r → ℕ} {a j P₀ : ℕ} {J : List (ℕ × ℕ)}
  {y₁ y₂ : TangleStrand r}

omit [Field k] in
/-- **Pairs off two bundles leave them straight.** -/
theorem isOffSite_grown (hJ : CarriesPairs T.layers m a J) (hpos : 0 < j)
    (hlt : j < T.layers.length) (hy₁ : (levelWord u T.layers j)[P₀]? = some y₁)
    (hy₂ : (levelWord u T.layers j)[P₀ + 1]? = some y₂)
    (hoff : ∀ s ∈ J, ∀ σ, segmentAt T.layers s = some σ →
      σ.strand.1 ≠ y₁.1 ∧ σ.strand.1 ≠ y₂.1) :
    IsOffSite u T.layers (cableBase m) j P₀ (cableBase m y₁.1) (cableBase m y₂.1)
      (grownMultiplicity T.layers m J)
      (turnbackWords u T.layers (cableBase m) (grownMultiplicity T.layers m J) a) := by
  set ν := grownMultiplicity T.layers m J
  have hrow := fun l (hl : l ≤ T.layers.length) => isRow_grownMultiplicity (u := u) T.isPath hJ hl
  have hc := (levelTower_eq_config (q := fun _ => 0) hrow).2
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have width : ∀ {P : ℕ} {y : TangleStrand r}, (levelWord u T.layers (j' + 1))[P]? = some y →
      (∀ s ∈ J, ∀ σ, segmentAt T.layers s = some σ → σ.strand.1 ≠ y.1) →
      (belowMultiplicities u T.layers (cableBase m) ν (j' + 1))[P]? = some (cableBase m y.1) ∧
        turnbackWords u T.layers (cableBase m) ν a (j' + 1, P) = [] := by
    intro P y hy hJy
    obtain ⟨t, t', σ, σ', g, g', c₁, c₂, -, -, -, -, hν⟩ := exists_pointSegments T.isPath hlt hy
    have e : ν (j', t) = cableBase m y.1 := by
      simp only [ν, grownMultiplicity_eq g, c₁, if_neg fun h => hJy _ h σ g c₁, add_zero]
    have e' : ν (j' + 1, t') = cableBase m y.1 := by
      simp only [ν, grownMultiplicity_eq g', c₂, if_neg fun h => hJy _ h σ' g' c₂, add_zero]
    obtain ⟨hA, hB⟩ := hν (cableBase m) ν
    rw [e] at hA
    rw [e'] at hB
    exact ⟨hA, by simp [turnbackWords, hy, hA, hB, turnback]⟩
  obtain ⟨b₁, w₁⟩ := width hy₁ fun s hs σ hσ => (hoff s hs σ hσ).1
  obtain ⟨b₂, w₂⟩ := width hy₂ fun s hs σ hσ => (hoff s hs σ hσ).2
  refine ⟨hc, rfl, hpos, hlt, (List.getElem?_eq_some_iff.1 hy₂).1, w₁, w₂, b₁, b₂, fun p hp => ?_⟩
  obtain ⟨P, hP⟩ := List.mem_iff_getElem?.1 hp
  have hl := hc _ hlt.le
  have hlen := (List.getElem?_eq_some_iff.1 hP).1
  rw [configPieces, hl.length_levelPieces] at hlen
  obtain ⟨x, A, B, hx, hA, hB, e, -⟩ := hl.getElem hlen
  obtain rfl := Option.some_injective _ (e.symm.trans hP)
  have ht : IsTurnback a A B := by
    have key : ∀ {w : List (TangleStrand r)} {L L' : List ℕ}, IsTurnRow a w L L' → ∀ {P : ℕ} {p q},
        L[P]? = some p → L'[P]? = some q → IsTurnback a p q := by
      intro w
      induction w with
      | nil =>
        intro L L' h P p q hp
        rcases L with _ | ⟨p₀, L⟩
        · simp at hp
        · simp [IsTurnRow] at h
      | cons y w ih =>
        intro L L' h P p q hp hq
        rcases L with _ | ⟨p₀, L⟩ <;> rcases L' with _ | ⟨q₀, L'⟩ <;> simp only [IsTurnRow] at h
        cases P with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hq
          exact hp ▸ hq ▸ h.1
        | succ P =>
          simp only [List.getElem?_cons_succ] at hp hq
          exact ih h.2 hp hq
    exact key (hrow _ hlt.le) hA hB
  simp only [turnbackWords, hx, hA, hB, Option.elim_some]
  rw [(pointPiece_turnback (x := x) ht).1]
  exact isCapsCups_slotWord ht x

/-- A map of windows of three stages that are free, with its lift. -/
theorem isFreeLift_of_isStageMove {pos : ℕ} {S S' pre post : List TowerStage}
    {x y z x' y' z' : TowerStage} (e : S = pre ++ x :: y :: z :: post)
    (e' : S' = pre ++ x' :: y' :: z' :: post) (hl : pre.length = pos) {n b : ℕ}
    {hB : towerAfter (towerAfter n pre) [x', y', z'] = towerAfter (towerAfter n pre) [x, y, z]}
    (hfree : HasFreeHom (towerComplex k (towerAfter n pre) [x, y, z])
      (castTop hB (towerComplex k (towerAfter n pre) [x', y', z'])))
    {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (h : IsStageMove pos S S' hS hS' f) :
    IsFreeLift pos 3 f := by
  obtain ⟨a, a₂, a₃, a', a₂', a₃', m, c, hA, hA', g, hg, hlift⟩ := h.exists_isLift
  obtain ⟨pre₁, post₁, hpre, -, eS, eS', hl₁, -⟩ := id hlift
  obtain ⟨rfl, u₁⟩ := List.append_inj (e.symm.trans eS) (hl.trans hl₁.symm)
  have u₂ := List.append_cancel_left (e'.symm.trans eS')
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at u₁ u₂
  obtain ⟨rfl, rfl, rfl, rfl⟩ := u₁
  obtain ⟨rfl, rfl, rfl, -⟩ := u₂
  subst hpre hA
  exact ⟨_, _, _, _, rfl, hA', g, rfl, rfl, hfree, hg, hlift⟩

variable {i : Fin r} {t t' : Fin r → ℤ} {m' : Fin r → ℕ} {p : ℕ}

/-- **A step of a birth is the lift of a free map.** -/
theorem isFreeLift_birthStep (ha : a ≤ m i) (hi : m' i = m i + 2) (hti : t' i = t i)
    (hne : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c) (hp : p < (M.path i).length)
    {h : towerAfter u.length (M.birthTower t t' m m' i a p) = v.length}
    {h' : towerAfter u.length (M.birthTower t t' m m' i a (p + 1)) = v.length}
    {f : towerArrow k u.length _ h ⟶ towerArrow k u.length _ h'}
    (hf : IsStageMove (2 * M.stepLevel i p) _ _ h h' f) :
    IsFreeLift (2 * M.stepLevel i p) 3 f := by
  obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hfree, -⟩ :=
    M.exists_birth_step t m i k ha hi hti hne hp
  exact isFreeLift_of_isStageMove e e' (hpre.trans (by rw [M.stepLevel_eq_getD])) hfree hf

/-- **A step of a death is the lift of a free map.** -/
theorem isFreeLift_deathStep (ha : a ≤ m i) (hi : m' i = m i + 2) (hti : t' i = t i)
    (hne : ∀ c, c ≠ i → t' c = t c ∧ m' c = m c) (hp : p < (M.path i).length)
    {h : towerAfter u.length (M.deathTower t' t m' m i a p) = v.length}
    {h' : towerAfter u.length (M.deathTower t' t m' m i a (p + 1)) = v.length}
    {f : towerArrow k u.length _ h ⟶ towerArrow k u.length _ h'}
    (hf : IsStageMove (2 * M.stepLevel i ((M.path i).length - 1 - p)) _ _ h h' f) :
    IsFreeLift (2 * M.stepLevel i ((M.path i).length - 1 - p)) 3 f := by
  obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB, hpre, hfree, -⟩ :=
    M.exists_death_step t m i k ha hi hti hne hp
  exact isFreeLift_of_isStageMove e e' (hpre.trans (by rw [M.stepLevel_eq_getD])) hfree hf

end TangleMarking

namespace IsOffSite

variable {base base' : Option (Fin r) → ℕ} {j P₀ n₁ n₂ l : ℕ} {ν ν' : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece} {h : IsOffSite u T.layers base j P₀ n₁ n₂ ν W}
  {h' : IsOffSite u T.layers base' j P₀ n₁ n₂ ν' W'} {q q' : ℕ → ℤ}

/-- **A step with a word at the site**: lifts of its map beside the word, the word above the
junction for a step below it and below it for a step above, natural. -/
theorem exists_stepFamily {f : h.stateArrow k q ⟶ h'.stateArrow k q'}
    (hf : IsFreeLift (2 * l) 3 f) (hν : ∀ i t, i ≠ l → ν (i, t) = ν' (i, t)) (g₀ : ℤ) :
    ∃ φ : h.Family k h' (decide (j ≤ l)) (decide (j ≤ l)) q q' g₀ g₀,
      (∀ g β hβ, IsFreeLift (if j ≤ l then 2 * l + 2 else 2 * l) 3 (φ g β hβ)) ∧ IsNatural φ := by
  obtain ⟨m, c, B, B', hB, hB', G, hlB, hlB', hfree, hG, hlift⟩ := hf
  have hlt := h.lt
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := h.pos; omega⟩
  have hmid : offSiteMid u T.layers base' ν' (j' + 1) (decide (j' + 1 ≤ l)) =
      offSiteMid u T.layers base ν (j' + 1) (decide (j' + 1 ≤ l)) := by
    by_cases hl : j' + 1 ≤ l
    · simp only [offSiteMid, hl, decide_true, cond_true, belowMultiplicities,
        List.getElem?_eq_getElem (show j' < T.layers.length by omega), Option.elim_some]
      exact List.map_congr_left fun t _ => (hν j' t (by omega)).symm
    · simp only [offSiteMid, hl, decide_false, cond_false, aboveMultiplicities,
        List.getElem?_eq_getElem hlt, Option.elim_some]
      exact List.map_congr_left fun t _ => (hν (j' + 1) t (by omega)).symm
  have hlo : decide (j' + 1 ≤ l) = false → 2 * l + B.length ≤ 2 * (j' + 1) + 1 := fun e => by
    have := of_decide_eq_false e
    omega
  have hhi : decide (j' + 1 ≤ l) = true → 2 * (j' + 1) ≤ 2 * l := fun e => by
    have := of_decide_eq_true e
    omega
  obtain ⟨φ, hφ, -, hn⟩ := h.exists_liftFamily h' (decide (j' + 1 ≤ l)) hlift
    (hlB.trans hlB'.symm) hlo hhi hmid g₀
  refine ⟨φ, fun g β hβ => ⟨m, c, B, B', hB, hB', G, hlB, hlB', hfree, hG, ?_⟩, hn⟩
  simpa [Bool.cond_decide] using hφ g β hβ

end IsOffSite

end FoamCat

end
