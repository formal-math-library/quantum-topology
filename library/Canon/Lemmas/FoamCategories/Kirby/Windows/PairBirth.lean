/-
The two orders of the births of two turns.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.PairSplits
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSquares

/-!
# Two births side by side

In windows without a circle of another turn the steps of a run are unique up to units, so a run
beside a turn without segments agrees up to units with the run of the turn alone.  With the grid
of two runs the births of two turns commute up to units.

## Main results

* `FoamCat.TangleMarking.TurnRun.IsRun.eqUpToUnit_solo`: runs beside a turn without segments.
* `FoamCat.TangleMarking.PairMoves.births`: the two orders of births.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A local move between towers is one between equal towers. -/
theorem IsStageMove.of_eq {k : Type} [CommRing k] {n b pos : ℕ} {S S₀ S' S₁ : List TowerStage}
    (e : S₀ = S) (e' : S' = S₁) {h₀ : towerAfter n S₀ = b} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} {h₁ : towerAfter n S₁ = b}
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'} (hf : IsStageMove pos S S' hS hS' f) :
    IsStageMove pos S₀ S₁ h₀ h₁
      (eqToHom (C := (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩) (towerArrow_congr (k := k) e h₀ hS) ≫ f ≫
        eqToHom (C := (⟨n⟩ : TangleBicat k) ⟶ ⟨b⟩) (towerArrow_congr (k := k) e' hS' h₁)) := by
  subst e e'
  exact ((Category.id_comp (f ≫ 𝟙 _)).trans (Category.comp_id f)).symm ▸ hf

/-- A composite along a sequence between equal objects. -/
theorem seqComp_conj {C : Type*} [Category C] {X Y : ℕ → C} (e : ∀ n, X n = Y n)
    (g : ∀ n, Y n ⟶ Y (n + 1)) :
    ∀ N, seqComp (fun n => eqToHom (e n) ≫ g n ≫ eqToHom (e (n + 1)).symm) N =
      eqToHom (e 0) ≫ seqComp g N ≫ eqToHom (e N).symm
  | 0 => by simp [seqComp]
  | N + 1 => by simp [seqComp, seqComp_conj e g N]

/-- Two orders agree when maps that agree with their first steps do, up to equalities. -/
theorem eqUpToUnit_comp_of_eq {k : Type} [CommRing k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X A₁ B₁ A₀ B₀ A₂ B₂ A₀' B₀' Z : C} {f : A₁ ⟶ B₁} {f₀ : A₀ ⟶ B₀}
    {g : A₂ ⟶ B₂} {g₀ : A₀' ⟶ B₀'} {F : B₀ ⟶ Z} {G : B₀' ⟶ Z} {a : A₁ = A₀} {b : B₀ = B₁}
    {a' : A₂ = A₀'} {b' : B₀' = B₂} {d : A₀ = A₀'}
    (hf : EqUpToUnit k f (eqToHom a ≫ f₀ ≫ eqToHom b))
    (hg : EqUpToUnit k g (eqToHom a' ≫ g₀ ≫ eqToHom b'))
    (h : EqUpToUnit k (f₀ ≫ F) (eqToHom d ≫ g₀ ≫ G)) (x : X = A₁) (y : X = A₂) (e : B₁ = B₀)
    (e' : B₂ = B₀') :
    EqUpToUnit k ((eqToHom x ≫ f) ≫ eqToHom e ≫ F) ((eqToHom y ≫ g) ≫ eqToHom e' ≫ G) := by
  subst a b a' b' d x
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at *
  exact ((hf.comp_right F).trans h).trans (hg.comp_right G).symm

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} {M : TangleMarking T} {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {a : ℕ}

/-- **A run beside a turn without segments is the run of the turn alone** up to units. -/
theorem TurnRun.IsRun.eqUpToUnit_solo {ha : a ≤ m i}
    {F : M.TurnRun k m i (M.soloPairs m i a a) (M.isTurnOn_soloPairs ha ha)} (hF : F.IsRun)
    {pr : ℕ → Turn r × Turn r} {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}
    {G : M.TurnRun k m i pr hp} (hG : G.IsRun)
    (e : ∀ n τ, M.turnTower (M.soloPairs m i a a n).1 (M.soloPairs m i a a n).2 m τ =
      M.turnTower (pr n).1 (pr n).2 m τ) (τ : Fin r → ℤ) :
    EqUpToUnit k (F.cupPart τ)
      (eqToHom (towerArrow_congr (e 0 _) _ _) ≫ G.cupPart τ ≫
        eqToHom (towerArrow_congr (e _ _).symm _ _)) := by
  have hL := M.one_lt_length_path i
  have hα := fun n => (M.isTurnOn_soloPairs (m := m) (i := i) ha ha n).1
  have hβ := M.isTurnOn_absentTurn i m
  have unique : ∀ {n : ℕ} (_ : n < (M.path i).length) {σ σ' : Fin r → ℤ},
      (∀ j, M.levelShift (fun c => -σ c) j = M.levelShift (fun c => -σ' c) j +
        if n = 0 ∧ (M.point i).1 = j then 1 else 0) →
      ∀ f g : M.turnObj k (M.isTurnOn_soloPairs (m := m) (i := i) ha ha n).1
            (M.isTurnOn_soloPairs ha ha n).2 σ ⟶
          M.turnObj k (M.isTurnOn_soloPairs (m := m) (i := i) ha ha (n + 1)).1
            (M.isTurnOn_soloPairs ha ha (n + 1)).2 σ',
      IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower (hα n) hβ σ)
        (M.towerAfter_turnTower (hα (n + 1)) hβ σ') f →
      IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower (hα n) hβ σ)
        (M.towerAfter_turnTower (hα (n + 1)) hβ σ') g → EqUpToUnit k f g := by
    intro n hn σ σ' hσ f g hf hg
    have hr : (M.runTurn i a a n).reach = n := min_eq_left hn.le
    have hlev : ((M.path (M.runTurn i a a n).comp)[(M.runTurn i a a n).reach]'
        (by rw [hr]; exact hn)).1 = M.stepLevel i n := by
      simp [runTurn, M.stepLevel_eq hn, min_eq_left hn.le]
    obtain ⟨⟨s, hs⟩, huniq⟩ := M.exists_splitMove_left (k := k) (α := M.runTurn i a a n)
      (β := absentTurn i m) (hα n) hβ (fun _ => ⟨ha, ha⟩) (α' := M.runTurn i a a (n + 1))
      (hα (n + 1)) (τ := σ) (τ' := σ') (by rw [hr]; exact hn) (fun _ => rfl)
      (by simp [runTurn, min_eq_left hn.le, min_eq_left (show n + 1 ≤ (M.path i).length from hn)])
      (by rw [hr]; exact hσ)
    have := huniq fun h => absurd h (Nat.zero_ne_one)
    rw [hlev] at hs this
    exact ((this _ f hs).2 hf).symm.trans ((this _ g hs).2 hg)
  have birth : EqUpToUnit k (F.birth τ) (eqToHom (towerArrow_congr (e 0 _) _ _) ≫ G.birth τ ≫
      eqToHom (towerArrow_congr (e 1 τ).symm _ _)) :=
    unique (n := 0) (by omega) (fun j => by rw [M.levelShift_sub_single]; simp) _ _
      (hF.birth_move τ)
      ((hG.birth_move τ).of_eq (e 0 _) (e 1 τ).symm)
  have carry : EqUpToUnit k (F.carry τ)
      (seqComp (X := fun n => M.turnObj k (M.isTurnOn_soloPairs (m := m) (i := i) ha ha (n + 1)).1
          (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ)
        (fun n => eqToHom (towerArrow_congr (e (n + 1) τ) _ _) ≫ G.slide n τ ≫
          eqToHom (towerArrow_congr (e (n + 2) τ).symm _ _)) ((M.path i).length - 1)) :=
    EqUpToUnit.seqComp _ fun n hn => unique (n := n + 1) (by omega) (fun j => by simp) _ _
      (hF.slide_move n τ (by omega))
      ((hG.slide_move n τ (by omega)).of_eq (e (n + 1) τ) (e (n + 2) τ).symm)
  rw [seqComp_conj (X := fun n => M.turnObj k
    (M.isTurnOn_soloPairs (m := m) (i := i) ha ha (n + 1)).1
      (M.isTurnOn_soloPairs ha ha (n + 1)).2 τ)
    (Y := fun n => M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ)
    (fun n => towerArrow_congr (e (n + 1) τ) _ _)] at carry
  have := birth.comp carry
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at this
  simpa [TurnRun.cupPart, TurnRun.carry] using this

namespace PairMoves

variable {j : Fin r} {c c' : ℕ} {m₁ m₂ m₃ : Fin r → ℕ}
  {P : GenFamily.TurnPair i j a c c' m m₁ m₂ m₃} (S : M.PairMoves k P)

/-- **The two orders of births** agree up to a unit. -/
theorem births {t p q w : Fin r → ℤ} (h₁ : p = t + Pi.single i 1) (h₂ : w = p + Pi.single j 1)
    (h₃ : q = t + Pi.single j 1) (h₄ : w = q + Pi.single i 1) :
    EqUpToUnit k ((M.soloSplit k P.left_le).birth h₁ ≫ S.rightSplit.birth h₂)
      ((M.soloSplit k P.right_le).birth h₃ ≫ S.leftSplit.birth h₄) := by
  obtain rfl : p = w - Pi.single j 1 := by rw [h₂, add_sub_cancel_right]
  obtain rfl : q = w - Pi.single i 1 := by rw [h₄, add_sub_cancel_right]
  obtain rfl : t = w - Pi.single j 1 - Pi.single i 1 := by rw [h₁, add_sub_cancel_right]
  have hi := P.left_le
  have hj := P.right_le
  obtain ⟨F₀, hF₀⟩ := M.exists_isRun_left (k := k) (i := i) (β := M.runTurn j c c 0) hi
    (M.isTurnOn_runTurn hj hj 0) (fun e => ⟨P.order e, P.order e⟩) (Or.inl (by simp [runTurn]))
  obtain ⟨G₀, hG₀⟩ := M.exists_isRun_right (k := k) (i := j) (α := M.runTurn i a a 0) hj
    (M.isTurnOn_runTurn hi hi 0) (fun e => P.order e) (Or.inl (by simp [runTurn]))
  have grid := M.eqUpToUnit_turnGrid hi hj P.order hF₀ S.isRun_left hG₀ S.isRun_right w
  have eF := (M.soloChoice k m i a hi).isRun.eqUpToUnit_solo (ha := hi) hF₀
    (fun n σ => (M.turnTower_swap (α := absentTurn i m) (γ := absentTurn i m) rfl rfl σ).symm.trans
      (M.turnTower_swap (α := absentTurn i m) (γ := M.runTurn j c c 0) rfl (by simp [runTurn]) σ))
    (w - Pi.single j 1)
  have eG := (M.soloChoice k m j c hj).isRun.eqUpToUnit_solo (ha := hj) hG₀
    (fun n σ => (M.turnTower_swap (α := M.runTurn i a a 0) (γ := absentTurn j m)
      (by simp [runTurn]) rfl σ).symm)
    (w - Pi.single i 1)
  show EqUpToUnit k
    (runBirth (M.soloChoice k m i a hi).run (M.colourArrow_eq_solo k hi) h₁ ≫
      runBirth S.right (M.fullObj_eq_rightPairs k hi hj) h₂)
    (runBirth (M.soloChoice k m j c hj).run (M.colourArrow_eq_solo k hj) h₃ ≫
      runBirth S.left (M.fullObj_eq_leftPairs k hi hj) h₄)
  exact eqUpToUnit_comp_of_eq eF eG grid _ _ _ _

end PairMoves

end TangleMarking

end FoamCat

end
