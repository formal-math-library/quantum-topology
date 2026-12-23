/-
Cups and caps of a moved mark.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkMiddle
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkTop
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloGenMap

/-!
# The cup and the cap of a moved mark

A cup seen from the old mark is the one seen from the new mark up to a scalar: the first two
steps and the last one are compared at their ends, and the slides between them commute with the
changes of states.  Backwards this gives the cap.

## Main results

* `FoamCat.TangleMarking.IsMarkTurn.exists_stateChanges`: the changes of states along a turn.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_cupMap`: the cups.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_capMap`: the caps.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

section Windows

variable {k : Type} [CommRing k] {n b pos : ℕ} {S S' U : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- The target may get another name. -/
theorem IsWindowIso.comp_eqToHom (hf : IsWindowIso pos 3 3 f) (e : S' = U)
    (hU : towerAfter n U = b) :
    IsWindowIso pos 3 3 (f ≫ eqToHom (towerArrow_congr e hS' hU)) := by
  subst e
  simpa using hf

end Windows

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M M' : TangleMarking T} {c : Fin r} {m : Fin r → ℕ} {a : ℕ}

namespace IsMarkTurn

variable (h : IsMarkTurn M M' c) (ha : a ≤ m c) (S : M.SoloMoves k m c a ha)
  (S' : M'.SoloMoves k m c a ha) (τ : Fin r → ℤ) {N : ℕ} (hN : (M.path c).length = N + 2)

include h hN

/-- The changes of states at every step of a turn, and how the slides pass them. -/
theorem exists_stateChanges :
    ∃ V : ∀ p, M'.soloObj k ha (p + 1) τ ⟶ M.soloObj k ha (p + 2) τ,
      (∀ p ≤ N, IsWindowIso (2 * M.stepLevel c 0) 3 3 (V p) ∧
        IsStageMove (2 * M.stepLevel c 0) _ _
          (M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha (p + 1)).1
            (M'.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
          (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (p + 2)).1
            (M.isTurnOn_soloPairs ha ha (p + 2)).2 τ) (V p)) ∧
      ∀ q ≤ N, EqUpToUnit k
        (V 0 ≫ seqComp (X := fun n => M.soloObj k ha (n + 2) τ) (fun n => S.run.slide (n + 1) τ) q)
        (seqComp (X := fun n => M'.soloObj k ha (n + 1) τ) (fun n => S'.run.slide n τ) q ≫
          V q) := by
  have hex : ∀ p, ∃ V : M'.soloObj k ha (p + 1) τ ⟶ M.soloObj k ha (p + 2) τ, p ≤ N →
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V ∧ IsStageMove (2 * M.stepLevel c 0) _ _
        (M'.towerAfter_turnTower (M'.isTurnOn_soloPairs ha ha (p + 1)).1
          (M'.isTurnOn_soloPairs ha ha (p + 1)).2 τ)
        (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha (p + 2)).1
          (M.isTurnOn_soloPairs ha ha (p + 2)).2 τ) V := fun p => by
    by_cases hp : p ≤ N
    · obtain ⟨V, hV, hV', -⟩ :=
        h.exists_stateIso (k := k) ha (n := p + 1) (by omega) (by omega) τ
      exact ⟨V, fun _ => ⟨hV, hV'⟩⟩
    · exact ⟨0, fun hp' => absurd hp' hp⟩
  choose V hV using hex
  have chain : ∀ q ≤ N, EqUpToUnit k
      (V 0 ≫ seqComp (X := fun n => M.soloObj k ha (n + 2) τ) (fun n => S.run.slide (n + 1) τ) q)
      (seqComp (X := fun n => M'.soloObj k ha (n + 1) τ) (fun n => S'.run.slide n τ) q ≫ V q) := by
    intro q hq
    induction q with
    | zero => exact .of_eq ((Category.comp_id _).trans (Category.id_comp _).symm)
    | succ q ih =>
      have h₁ := (ih (by omega)).comp_right (S.run.slide (q + 1) τ)
      have h₂ := (h.eqUpToUnit_middle ha S S' (p := q) (by omega) τ (hV q (by omega)).2
        (hV (q + 1) hq).2).comp_left
          (seqComp (X := fun n => M'.soloObj k ha (n + 1) τ) (fun n => S'.run.slide n τ) q)
      simp only [seqComp, Category.assoc] at h₁ h₂ ⊢
      exact h₁.trans h₂
  exact ⟨V, hV, chain⟩

/-- The changes of states along a turn, and how the slides pass them. -/
theorem exists_middle :
    ∃ (V₀ : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ)
      (V₁ : M'.soloObj k ha (N + 1) τ ⟶ M.fullObj k ha τ),
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V₀ ∧ IsWindowIso (2 * M.stepLevel c 0) 3 3 V₁ ∧
      IsStageMove (2 * M.stepLevel c 0) _ _ (M'.towerAfter_turnTower
          (M'.isTurnOn_soloPairs ha ha 1).1 (M'.isTurnOn_soloPairs ha ha 1).2 τ)
        (M.towerAfter_turnTower (M.isTurnOn_soloPairs ha ha 2).1
          (M.isTurnOn_soloPairs ha ha 2).2 τ) V₀ ∧
      EqUpToUnit k
        (V₀ ≫ seqComp (X := fun n => M.soloObj k ha (n + 2) τ)
            (fun n => S.run.slide (n + 1) τ) N ≫
          eqToHom (congrArg (M.soloObj k ha · τ)
            (show N + 2 = M.lastStep c by rw [M.lastStep_eq, hN])))
        (seqComp (X := fun n => M'.soloObj k ha (n + 1) τ) (fun n => S'.run.slide n τ) N ≫
          V₁) := by
  obtain ⟨V, hV, chain⟩ := h.exists_stateChanges ha S S' τ hN
  refine ⟨V 0, V N ≫ eqToHom (congrArg (M.soloObj k ha · τ)
    (show N + 2 = M.lastStep c by rw [M.lastStep_eq, hN])), (hV 0 (Nat.zero_le _)).1, ?_,
    (hV 0 (Nat.zero_le _)).2, ?_⟩
  · exact (hV N le_rfl).1.comp_eqToHom (congrArg
      (fun n => M.turnTower (M.soloPairs m c a a n).1 (M.soloPairs m c a a n).2 m τ)
      (show N + 2 = M.lastStep c by rw [M.lastStep_eq, hN])) _
  · simpa only [Category.assoc] using (chain N le_rfl).comp_right _

omit h in
/-- The slides of the old mark, the first one apart. -/
theorem carry_eq : S.run.carry τ = S.run.slide 0 τ ≫
    seqComp (X := fun n => M.soloObj k ha (n + 2) τ) (fun n => S.run.slide (n + 1) τ) N ≫
      eqToHom (congrArg (M.soloObj k ha · τ)
        (show N + 2 = M.lastStep c by rw [M.lastStep_eq, hN])) := by
  rw [TurnRun.carry, ← seqComp_eqToHom (X := fun n => M.soloObj k ha (n + 1) τ)
    (fun n => S.run.slide n τ) (show N + 1 = (M.path c).length - 1 by omega),
    seqComp_succ' (X := fun n => M.soloObj k ha (n + 1) τ), Category.assoc]

/-- The slides of the new mark, the last one apart. -/
theorem carry_eq' : S'.run.carry τ =
    seqComp (X := fun n => M'.soloObj k ha (n + 1) τ) (fun n => S'.run.slide n τ) N ≫
      S'.run.slide N τ ≫ eqToHom (congrArg (M'.soloObj k ha · τ)
        (show N + 2 = M'.lastStep c by rw [M'.lastStep_eq, h.length_path, hN])) := by
  rw [TurnRun.carry, ← seqComp_eqToHom (X := fun n => M'.soloObj k ha (n + 1) τ)
    (fun n => S'.run.slide n τ)
    (show N + 1 = (M'.path c).length - 1 by rw [h.length_path]; omega), seqComp, Category.assoc]

/-- **The cup from the old mark is a multiple of the cup from the new one.** -/
theorem exists_smul_cupMap
    {E₀ : M.colourArrow k (τ - Pi.single c 1) m ⟶ M'.colourArrow k (τ - Pi.single c 1) m}
    {E₁ : M.colourArrow k (τ - Pi.single c 1) (addTwo m c) ⟶
      M'.colourArrow k (τ - Pi.single c 1) (addTwo m c)}
    (hE₁ : IsWindowIso (2 * M.stepLevel c 0) 3 3 E₁)
    (base : ∀ V : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ,
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V → ∃ x : k,
        eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S.run.birth τ ≫
            S.run.slide 0 τ =
          x • (E₀ ≫ eqToHom (M'.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫
            S'.run.birth τ ≫ V)) :
    ∃ x : k, S.cupMap τ ≫ E₁ = x • (E₀ ≫ S'.cupMap τ) := by
  obtain ⟨V₀, V₁, hV₀, hV₁, -, y, hy⟩ := h.exists_middle ha S S' τ hN
  obtain ⟨x, hx⟩ := base V₀ hV₀
  obtain ⟨z, hz⟩ := h.exists_smul_up (n := N) S S' hN.symm τ hV₁ hE₁
  refine ⟨x * y * z, ?_⟩
  simp only [SoloMoves.cupMap, TurnRun.cupPart, carry_eq ha S τ hN, h.carry_eq' ha S' τ hN,
    Category.assoc]
  rw [reassoc_of% hx]
  simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% hy, hz,
    smul_smul, mul_assoc]

/-- **The cap from the old mark is a multiple of the cap from the new one.** -/
theorem exists_smul_capMap
    {E₀ : M.colourArrow k (τ + Pi.single c 1) m ⟶ M'.colourArrow k (τ + Pi.single c 1) m}
    {E₁ : M.colourArrow k (τ + Pi.single c 1) (addTwo m c) ⟶
      M'.colourArrow k (τ + Pi.single c 1) (addTwo m c)}
    (hE₁ : IsWindowIso (2 * M.stepLevel c 0) 3 3 E₁)
    (base : ∀ V : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ,
      IsWindowIso (2 * M.stepLevel c 0) 3 3 V → ∀ G : M.soloObj k ha 2 τ ⟶ M.soloObj k ha 1 τ,
        S.run.slide 0 τ ≫ G = 𝟙 _ → ∃ x : k,
          V ≫ G ≫ S.run.death τ ≫
              eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫ E₀ =
            x • (S'.run.death τ ≫
              eqToHom (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1)))) :
    ∃ x : k, S.capMap τ ≫ E₀ = x • (E₁ ≫ S'.capMap τ) := by
  obtain ⟨V₀, V₁, hV₀, hV₁, -, y, hy⟩ := h.exists_middle ha S S' τ hN
  have := hE₁.isIso
  have := hV₀.isIso
  have := hV₁.isIso
  have := S.isRun.isIso_slide 0 τ (by omega)
  have := S.isRun.isIso_carry τ
  have := S'.isRun.isIso_carry τ
  have := S'.isRun.isIso_slide N τ (by rw [h.length_path]; omega)
  have := isIso_seqComp (X := fun n => M'.soloObj k ha (n + 1) τ)
    (f := fun n => S'.run.slide n τ) N fun n hn => S'.isRun.isIso_slide n τ
      (by rw [h.length_path]; omega)
  obtain ⟨x, hx⟩ := base V₀ hV₀ (inv (S.run.slide 0 τ)) (IsIso.hom_inv_id _)
  obtain ⟨z, hz⟩ := h.exists_smul_down (n := N) S S' hN.symm τ hV₁.inv hE₁.inv
  rw [IsIso.inv_comp_eq] at hz
  have e : inv (S.run.carry τ) = ((y⁻¹ : kˣ) : k) • (inv V₁ ≫
      inv (seqComp (X := fun n => M'.soloObj k ha (n + 1) τ) (fun n => S'.run.slide n τ) N) ≫
        V₀ ≫ inv (S.run.slide 0 τ)) := by
    refine IsIso.inv_eq_of_hom_inv_id ?_
    rw [carry_eq ha S τ hN, (IsIso.eq_inv_comp V₀).2 hy]
    simp [Linear.smul_comp, Linear.comp_smul, smul_smul]
  refine ⟨((y⁻¹ : kˣ) : k) * z * x, ?_⟩
  simp only [SoloMoves.capMap, TurnRun.capPart, e, Linear.smul_comp, Linear.comp_smul,
    Category.assoc, hx, reassoc_of% hz, smul_smul, h.carry_eq' ha S' τ hN, IsIso.inv_comp,
    inv_eqToHom]

end IsMarkTurn

end TangleMarking

end FoamCat

end
