/-
The dot of a parallel at a mark is seen from both sides.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.MarkCircuit
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.StaticDots

/-!
# The two sides of a dot at a mark

A parallel that runs through all the other points of its component has one dot at the mark, seen
from the first segment or from the last.  These lie in different layers, so one of them is outside
the window of a birth, a death or a slide: the dot passes the birth of a run exactly and its
slides up to a unit, whether the component is that of the run or another.

## Main results

* `FoamCat.TangleMarking.exists_isFirstDot_around`: the dot seen from both sides.
* `FoamCat.TangleMarking.comp_move_firstDot`: it passes a move at a window.
* `FoamCat.TangleMarking.TurnRun.IsRun.comp_cupPart_firstDot`,
  `FoamCat.TangleMarking.TurnRun.IsRun.comp_capPart_firstDot`: dots of other components.
* `FoamCat.TangleMarking.TurnRun.IsRun.eqUpToUnit_cupPart_firstDot`,
  `FoamCat.TangleMarking.TurnRun.IsRun.eqUpToUnit_capPart_firstDot`: dots of its component.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {m : Fin r → ℕ} {i c : Fin r} {P P' : Turn r × Turn r}

/-- The first and the last segment of a component lie in different layers. -/
theorem stepLevel_last_ne (i : Fin r) :
    M.stepLevel i ((M.path i).length - 1) ≠ M.stepLevel i 0 := by
  have h := M.one_lt_length_path i
  have h0 : 0 < (M.path i).length := by omega
  have h1 : (M.path i).length - 1 < (M.path i).length := by omega
  obtain ⟨σ, hσ, -, ht, -⟩ := M.exists_pathSegment i h0
  obtain ⟨τ, hτ, -, -, hh⟩ := M.exists_pathSegment i h1
  rw [Nat.sub_add_cancel h.le, pathPoint_length] at hh
  rw [M.stepLevel_eq h0, M.stepLevel_eq h1]
  obtain ⟨-, -, -, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := exists_slots_of_sharedEnd (P := σ.tail)
    (fun e => absurd (((M.isCircuit i).1.2.1.getElem_inj_iff).1 e) (by omega)) hσ hτ
    (Or.inl rfl) (Or.inr (hh.trans ht.symm))
  all_goals omega

/-- The mark is at the bottom or at the top of the layers of its two segments. -/
theorem point_end (i : Fin r) {t : ℕ} (ht : t = 0 ∨ t = (M.path i).length - 1) :
    (M.point i).1 = M.stepLevel i t ∨ (M.point i).1 = M.stepLevel i t + 1 := by
  have h := M.one_lt_length_path i
  rw [M.stepLevel_eq (show t < (M.path i).length by omega)]
  exact (M.path_layer i (show t < (M.path i).length by omega)).2 (by omega)

/-- **The dot seen from both sides**, if the parallel runs through all other points. -/
theorem exists_isFirstDot_around (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2) (A : ℕ → ℕ)
    (hA : ∀ x (hx : x < (M.path i).length), A x < M.turnMultiplicity m P.1 P.2 (M.path i)[x])
    (hthrough : ∀ x, x + 1 < (M.path i).length →
      strandAfter (M.turnWords P.1 P.2 (M.pathPoint i (x + 1))) (A x) = some (A (x + 1)))
    {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ') :
    ∃ f : M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP.1 hP.2 τ', M.IsFirstDot m i P (A 0) f ∧
      IsPointDot (2 * (M.point i).1)
        (junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          (decide ((M.point i).1 = M.stepLevel i ((M.path i).length - 1))) (M.point i)
          (A ((M.path i).length - 1))) f := by
  have hL := M.one_lt_length_path i
  have hl1 : (M.path i).length - 1 < (M.path i).length := by omega
  have hcfg := M.isConfig_turns hP.1 hP.2
  obtain ⟨hj, -, -⟩ := M.exists_point_strand i
  obtain ⟨y, hy⟩ := M.exists_firstPlace (A := A 0) (i := i) hP (by
    rw [List.getD, List.getElem?_eq_getElem (show 0 < (M.path i).length by omega)]
    exact hA 0 (by omega))
  obtain ⟨z, hz⟩ : ∃ z : Fin (sideBottoms (configPieces u T.layers (cableBase m)
      (M.turnMultiplicity m P.1 P.2) (M.turnWords P.1 P.2) (M.point i).1)).sum ⊕
      Fin (sideTops (configPieces u T.layers (cableBase m)
        (M.turnMultiplicity m P.1 P.2) (M.turnWords P.1 P.2) (M.point i).1)).sum,
      Sum.map Fin.val Fin.val z = junctionPlace u T.layers (cableBase m)
        (M.turnMultiplicity m P.1 P.2)
        (decide ((M.point i).1 = M.stepLevel i ((M.path i).length - 1))) (M.point i)
        (A ((M.path i).length - 1)) := by
    obtain ⟨σ, hσ, -, -, hh⟩ := M.exists_pathSegment i hl1
    rw [Nat.sub_add_cancel hL.le, pathPoint_length, M.pathPoint_zero] at hh
    obtain ⟨l, hl, hs⟩ := segmentAt_eq_some.1 hσ
    have hjl := (List.getElem?_eq_some_iff.1 hl).1
    obtain ⟨eA, eB⟩ := exists_junctionPlace (u := u) (base := cableBase m)
      (μ := M.turnMultiplicity m P.1 P.2) hl hs (Q := M.point i) (Or.inr hh) (hA _ hl1)
    have hside := M.point_end i (Or.inr (Eq.refl ((M.path i).length - 1)))
    rw [M.stepLevel_eq hl1] at hside ⊢
    rcases hside with e | e
    · obtain ⟨x, y, hx, rfl, hy⟩ := eA e
      exact ⟨.inr ⟨_, (sum_take_add_lt hy).trans_eq (by
        rw [hcfg.isState.tops_eq _ (by omega), e])⟩, by rw [decide_eq_true e, hx]; rfl⟩
    · obtain ⟨x, y, hx, rfl, hy⟩ := eB e
      exact ⟨.inl ⟨_, (sum_take_add_lt hy).trans_eq (by
          rw [hcfg.isState.bottoms_eq _ (by omega), e])⟩,
        by rw [decide_eq_false (show (M.point i).1 ≠ _ by omega), hx]; rfl⟩
  have key : ∀ (q : ℕ → ℤ) {b : ℕ}, q = bumpShift (M.levelShift fun j => -τ j) (M.point i).1 →
      ∀ (hS : towerAfter u.length (M.turnTower P.1 P.2 m τ) = b)
        (hS' : towerAfter u.length (stateTower T.layers (cableBase m)
          (M.turnMultiplicity m P.1 P.2) (configPieces u T.layers (cableBase m)
            (M.turnMultiplicity m P.1 P.2) (M.turnWords P.1 P.2)) q) = b),
      ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        IsPointDot (2 * (M.point i).1) (Sum.map Fin.val Fin.val y) f ∧
          IsPointDot (2 * (M.point i).1) (Sum.map Fin.val Fin.val z) f := by
    rintro q b rfl hS hS'
    obtain ⟨f, hf⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hcfg.isState rfl hj y
    obtain ⟨g, hg⟩ := exists_isLevelDot (k := k) (hS := hS) (hS' := hS') hcfg.isState rfl hj z
    rw [hy, M.stepLevel_eq (show 0 < (M.path i).length by omega)] at hf
    rw [hz, M.stepLevel_eq hl1] at hg
    have e : f = g := M.levelDot_eq_around i hcfg rfl (A := A) (B := cableBase m)
      (fun s ρ hρ => by
        simp only [turnMultiplicity, turnExtra, segmentBase, hρ, Option.elim_some]
        split_ifs <;> omega)
      hthrough hA (first := (M.path i)[0]) (last := (M.path i)[(M.path i).length - 1])
      (by simp [List.head?_eq_getElem?]) (by simp [List.getLast?_eq_getElem?]) hf hg
    refine ⟨f, ?_, ?_⟩
    · rw [hy, M.stepLevel_eq (show 0 < (M.path i).length by omega)]
      exact hf.isPointDot
    · rw [hz, M.stepLevel_eq hl1, e]
      exact hg.isPointDot
  obtain ⟨f, hf, hf'⟩ := key _ (M.levelShift_bump h) (M.towerAfter_turnTower hP.1 hP.2 τ)
    (M.towerAfter_turnTower hP.1 hP.2 τ')
  exact ⟨f, show IsPointDot _ _ _ from hy ▸ hf, hz ▸ hf'⟩

/-- **A move at the window of the layer `j` passes the dot** by the side outside it. -/
theorem comp_move_firstDot (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hP' : M.IsTurnOn m P'.1 ∧ M.IsTurnOn m P'.2) {j : ℕ}
    (hν : ∀ s : ℕ × ℕ, s.1 ≠ j →
      M.turnMultiplicity m P.1 P.2 s = M.turnMultiplicity m P'.1 P'.2 s)
    (A A' : ℕ → ℕ) (h₀ : M.stepLevel c 0 ≠ j → A 0 = A' 0)
    (h₁ : M.stepLevel c ((M.path c).length - 1) ≠ j →
      A ((M.path c).length - 1) = A' ((M.path c).length - 1))
    (hA : ∀ x (hx : x < (M.path c).length), A x < M.turnMultiplicity m P.1 P.2 (M.path c)[x])
    (hthrough : ∀ x, x + 1 < (M.path c).length →
      strandAfter (M.turnWords P.1 P.2 (M.pathPoint c (x + 1))) (A x) = some (A (x + 1)))
    (hA' : ∀ x (hx : x < (M.path c).length),
      A' x < M.turnMultiplicity m P'.1 P'.2 (M.path c)[x])
    (hthrough' : ∀ x, x + 1 < (M.path c).length →
      strandAfter (M.turnWords P'.1 P'.2 (M.pathPoint c (x + 1))) (A' x) = some (A' (x + 1)))
    {σ σ' τ τ' : Fin r → ℤ} (hσ : IsDotStep c σ σ') (hτ : IsDotStep c τ τ')
    {g : M.turnObj k hP.1 hP.2 σ ⟶ M.turnObj k hP'.1 hP'.2 τ}
    {g' : M.turnObj k hP.1 hP.2 σ' ⟶ M.turnObj k hP'.1 hP'.2 τ'}
    (hdot : ∀ pos Q, IsOutside j pos Q → ∀ D D', IsPointDot pos Q D → IsPointDot pos Q D' →
      D ≫ g' = g ≫ D')
    {f : M.turnObj k hP.1 hP.2 σ ⟶ M.turnObj k hP.1 hP.2 σ'}
    {f' : M.turnObj k hP'.1 hP'.2 τ ⟶ M.turnObj k hP'.1 hP'.2 τ'}
    (hf : M.IsFirstDot m c P (A 0) f) (hf' : M.IsFirstDot m c P' (A' 0) f') :
    f ≫ g' = g ≫ f' := by
  obtain ⟨F, hF, hF₁⟩ := M.exists_isFirstDot_around (k := k) hP A hA hthrough hσ
  obtain ⟨F', hF', hF₁'⟩ := M.exists_isFirstDot_around (k := k) hP' A' hA' hthrough' hτ
  obtain rfl : f = F := IsPointDot.eq hf hF
  obtain rfl : f' = F' := IsPointDot.eq hf' hF'
  have out : ∀ {t : ℕ}, t = 0 ∨ t = (M.path c).length - 1 → M.stepLevel c t ≠ j → ∀ a,
      IsOutside j (2 * (M.point c).1) (junctionPlace u T.layers (cableBase m)
        (M.turnMultiplicity m P.1 P.2) (decide ((M.point c).1 = M.stepLevel c t)) (M.point c) a) ∧
      junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m P'.1 P'.2)
          (decide ((M.point c).1 = M.stepLevel c t)) (M.point c) a =
        junctionPlace u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          (decide ((M.point c).1 = M.stepLevel c t)) (M.point c) a := fun {t} ht hne a => by
    have hside := M.point_end c ht
    refine ⟨⟨by omega, fun e => ?_, fun e => ?_⟩,
      (junctionPlace_congr_layer hside (fun s => hν (M.stepLevel c t, s) hne) a).symm⟩
    · simp [junctionPlace, show (M.point c).1 ≠ M.stepLevel c t by omega]
    · simp [junctionPlace, show (M.point c).1 = M.stepLevel c t by omega]
  by_cases h : M.stepLevel c 0 = j
  · have hne : M.stepLevel c ((M.path c).length - 1) ≠ j := h ▸ M.stepLevel_last_ne c
    obtain ⟨ho, e⟩ := out (Or.inr rfl) hne (A ((M.path c).length - 1))
    exact hdot _ _ ho f f' hF₁ (by rw [← e, h₁ hne]; exact hF₁')
  · obtain ⟨ho, e⟩ := out (Or.inl rfl) h (A 0)
    exact hdot _ _ ho f f' hF (by rw [← e, h₀ h]; exact hF')

/-- A component whose turns are absent or all around is straight between its marks. -/
theorem turnWords_interior (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hfree : ∀ t, t = P.1 ∨ t = P.2 → t.comp = c → t.reach = 0 ∨ t.reach = (M.path c).length)
    {x : ℕ} (hx : x + 1 < (M.path c).length) :
    M.turnWords P.1 P.2 (M.pathPoint c (x + 1)) = [] := by
  rw [M.turnWords_between _ _ hP.1.reach_le hP.2.reach_le c x.succ_pos hx,
    if_neg fun h => ?_, if_neg fun h => ?_, List.nil_append]
  · have := hfree _ (Or.inl rfl) h.1
    omega
  · have := hfree _ (Or.inr rfl) h.1
    omega

namespace TurnRun

variable {M} {pr : ℕ → Turn r × Turn r} {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}
  {F : M.TurnRun k m i pr hp} (hF : F.IsRun)
  (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))

include hstep in
theorem turnMultiplicity_eq_step {n : ℕ} (hn : n < (M.path i).length) {s : ℕ × ℕ}
    (hs : s.1 ≠ M.stepLevel i n) :
    M.turnMultiplicity m (pr n).1 (pr n).2 s =
      M.turnMultiplicity m (pr (n + 1)).1 (pr (n + 1)).2 s := by
  obtain ⟨_, hch, -⟩ := hstep n hn
  rw [M.stepLevel_eq hn] at hs
  exact (hch 0 0 fun _ _ _ => rfl).mult_eq s fun e => hs (congrArg Prod.fst e)

section Other

variable (hfree : ∀ n, n ≤ (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 → t.comp = c →
    t.reach = 0 ∨ t.reach = (M.path c).length)
  {A : ℕ} (hA : ∀ n x (hx : x < (M.path c).length),
    A < M.turnMultiplicity m (pr n).1 (pr n).2 (M.path c)[x])
  {τ τ' : Fin r → ℤ} (h : IsDotStep c τ τ')

include hF hstep hfree hA h

/-- The dots along the slides. -/
theorem exists_firstDots :
    ∃ D : ∀ n, M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ ⟶
        M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ',
      (∀ n, M.IsFirstDot m c (pr (n + 1)) A (D n)) ∧
        ∀ n < (M.path i).length - 1, D n ≫ F.slide n τ' = F.slide n τ ≫ D (n + 1) := by
  choose D hD using fun n => M.exists_isFirstDot (k := k) (hp (n + 1))
    (show A < _ by
      rw [List.getD, List.getElem?_eq_getElem
        (Nat.zero_lt_of_lt (M.one_lt_length_path c))]
      exact hA (n + 1) 0 _) h
  refine ⟨D, hD, fun n hn => ?_⟩
  exact M.comp_move_firstDot (hp (n + 1)) (hp (n + 2))
    (fun s hs => turnMultiplicity_eq_step hstep (n := n + 1) (by omega) hs)
    (fun _ => A) (fun _ => A)
    (fun _ => rfl) (fun _ => rfl) (hA (n + 1))
    (fun x hx => by
      rw [M.turnWords_interior (hp (n + 1)) (hfree (n + 1) (by omega)) hx, strandAfter])
    (hA (n + 2))
    (fun x hx => by
      rw [M.turnWords_interior (hp (n + 2)) (hfree (n + 2) (by omega)) hx, strandAfter])
    h h (fun pos Q => hF.slide_dot n τ τ' pos Q (by omega)) (hD n) (hD (n + 1))

/-- **The dot of another component passes the first half of a cup.** -/
theorem IsRun.comp_cupPart_firstDot
    {D₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ - Pi.single i 1) ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ' - Pi.single i 1)}
    {D₁ : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ'}
    (h₀ : M.IsFirstDot m c (pr 0) A D₀)
    (h₁ : M.IsFirstDot m c (pr ((M.path i).length - 1 + 1)) A D₁) :
    D₀ ≫ F.cupPart τ' = F.cupPart τ ≫ D₁ := by
  obtain ⟨D, hD, hS⟩ := exists_firstDots hF hstep hfree hA h
  rw [IsPointDot.eq h₁ (hD _)]
  have hL := M.one_lt_length_path i
  exact comp_cupPart D hS <| M.comp_move_firstDot (hp 0) (hp 1)
    (fun s hs => turnMultiplicity_eq_step hstep (n := 0) (by omega) hs) (fun _ => A) (fun _ => A)
    (fun _ => rfl) (fun _ => rfl) (hA 0)
    (fun x hx => by rw [M.turnWords_interior (hp 0) (hfree 0 (by omega)) hx, strandAfter]) (hA 1)
    (fun x hx => by rw [M.turnWords_interior (hp 1) (hfree 1 (by omega)) hx, strandAfter])
    (by simpa [sub_eq_add_neg] using h.translate (-Pi.single i 1)) h
    (hF.birth_dot τ τ') h₀ (hD 0)

/-- **The dot of another component passes the last half of a cap.** -/
theorem IsRun.comp_capPart_firstDot
    {D₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ + Pi.single i 1) ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ' + Pi.single i 1)}
    {D₁ : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ'}
    (h₀ : M.IsFirstDot m c (pr 0) A D₀)
    (h₁ : M.IsFirstDot m c (pr ((M.path i).length - 1 + 1)) A D₁) :
    D₁ ≫ F.capPart hF τ' = F.capPart hF τ ≫ D₀ := by
  obtain ⟨D, hD, hS⟩ := exists_firstDots hF hstep hfree hA h
  rw [IsPointDot.eq h₁ (hD _)]
  have hL := M.one_lt_length_path i
  exact comp_capPart hF D hS <| M.comp_move_firstDot (hp 1) (hp 0)
    (fun s hs => (turnMultiplicity_eq_step hstep (n := 0) (by omega) hs).symm) (fun _ => A)
    (fun _ => A) (fun _ => rfl) (fun _ => rfl) (hA 1)
    (fun x hx => by rw [M.turnWords_interior (hp 1) (hfree 1 (by omega)) hx, strandAfter]) (hA 0)
    (fun x hx => by rw [M.turnWords_interior (hp 0) (hfree 0 (by omega)) hx, strandAfter])
    h (h.translate (Pi.single i 1)) (hF.death_dot τ τ') (hD 0) h₀

end Other

section Own

variable (hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
    t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
  {A₀ A₁ : ℕ} (hA₁ : ∀ n, n ≠ 0 →
    A₁ < M.turnMultiplicity m (pr n).1 (pr n).2 ((M.path i).getD 0 (0, 0)))
  (hA₀ : ∀ x (hx : x < (M.path i).length),
    A₀ < M.turnMultiplicity m (pr 0).1 (pr 0).2 (M.path i)[x])
  (hA₀' : ∀ x (hx : x < (M.path i).length), x ≠ 0 →
    A₀ < M.turnMultiplicity m (pr 1).1 (pr 1).2 (M.path i)[x])
  (hcap : strandAfter (M.turnWords (pr 1).1 (pr 1).2 (M.pathPoint i 1)) A₁ = some A₀)
  (hQ : ∀ n, 2 ≤ n → n ≤ (M.path i).length →
    M.turnWords (pr n).1 (pr n).2 (M.pathPoint i 1) = [])
  (hrest : ∀ x, 2 ≤ x → x < (M.path i).length →
    M.turnWords (pr 1).1 (pr 1).2 (M.pathPoint i x) = [])
  {τ τ' : Fin r → ℤ} (h : IsDotStep i τ τ')

include hp hfree hA₁ hA₀ hA₀' hcap hrest

omit [Field k] in
/-- What is known of the states before and after the birth. -/
theorem firstDot_states :
    (∀ x (hx : x < (M.path i).length),
      A₀ < M.turnMultiplicity m (pr 0).1 (pr 0).2 (M.path i)[x]) ∧
    (∀ x (hx : x < (M.path i).length), (if x = 0 then A₁ else A₀) <
      M.turnMultiplicity m (pr 1).1 (pr 1).2 (M.path i)[x]) ∧
    (∀ x, x + 1 < (M.path i).length →
      strandAfter (M.turnWords (pr 0).1 (pr 0).2 (M.pathPoint i (x + 1))) A₀ = some A₀) ∧
    ∀ x, x + 1 < (M.path i).length →
      strandAfter (M.turnWords (pr 1).1 (pr 1).2 (M.pathPoint i (x + 1)))
        (if x = 0 then A₁ else A₀) = some (if x + 1 = 0 then A₁ else A₀) := by
  have hL := M.one_lt_length_path i
  refine ⟨hA₀, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h0 : x = 0
    · subst h0
      simpa [List.getD, List.getElem?_eq_getElem hx] using hA₁ 1 one_ne_zero
    · rw [if_neg h0]
      exact hA₀' x hx h0
  · rw [M.turnWords_interior (hp 0) (fun t ht e => ?_) hx, strandAfter]
    subst e
    rcases hfree 0 (by omega) t ht with ⟨-, h⟩ | h | h <;> simp [h]
  · rcases x with _ | x
    · simpa using hcap
    · simp [hrest (x + 2) (by omega) hx, strandAfter]

include hQ h

/-- **The dot passes the birth exactly and the slides up to a unit.** -/
theorem IsRun.eqUpToUnit_cupPart_firstDot (hF : F.IsRun)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    {D₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ - Pi.single i 1) ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ' - Pi.single i 1)}
    {D₁ : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ'}
    (h₀ : M.IsFirstDot m i (pr 0) A₀ D₀)
    (h₁ : M.IsFirstDot m i (pr ((M.path i).length - 1 + 1)) A₁ D₁) :
    EqUpToUnit k (D₀ ≫ F.cupPart τ') (F.cupPart τ ≫ D₁) := by
  obtain ⟨hx₀, hx₁, hth₀, hth₁⟩ := firstDot_states (hp := hp) hfree hA₁ hA₀ hA₀' hcap hrest
  obtain ⟨d, hd⟩ := M.exists_isFirstDot (k := k) (hp 1) (hA₁ 1 one_ne_zero) h
  have hL := M.one_lt_length_path i
  have eb : D₀ ≫ F.birth τ' = F.birth τ ≫ d := M.comp_move_firstDot (hp 0) (hp 1)
    (fun s hs => turnMultiplicity_eq_step hstep (n := 0) (by omega) hs) (fun _ => A₀)
    (fun x => if x = 0 then A₁ else A₀) (fun hn => absurd rfl hn)
    (fun _ => (if_neg (show (M.path i).length - 1 ≠ 0 by omega)).symm) hx₀ hth₀ hx₁ hth₁
    (by simpa [sub_eq_add_neg] using h.translate (-Pi.single i 1)) h (hF.birth_dot τ τ') h₀ hd
  rw [cupPart, cupPart, reassoc_of% eb, Category.assoc]
  exact (hF.eqUpToUnit_comp_carry hstep hfree hA₁ hQ h hd h₁).comp_left _

/-- **The dot passes the slides back up to a unit and the death exactly.** -/
theorem IsRun.eqUpToUnit_capPart_firstDot (hF : F.IsRun)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    {D₀ : M.turnObj k (hp 0).1 (hp 0).2 (τ + Pi.single i 1) ⟶
      M.turnObj k (hp 0).1 (hp 0).2 (τ' + Pi.single i 1)}
    {D₁ : M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ ⟶
      M.turnObj k (hp ((M.path i).length - 1 + 1)).1 (hp ((M.path i).length - 1 + 1)).2 τ'}
    (h₀ : M.IsFirstDot m i (pr 0) A₀ D₀)
    (h₁ : M.IsFirstDot m i (pr ((M.path i).length - 1 + 1)) A₁ D₁) :
    EqUpToUnit k (D₁ ≫ F.capPart hF τ') (F.capPart hF τ ≫ D₀) := by
  obtain ⟨hx₀, hx₁, hth₀, hth₁⟩ := firstDot_states (hp := hp) hfree hA₁ hA₀ hA₀' hcap hrest
  obtain ⟨d, hd⟩ := M.exists_isFirstDot (k := k) (hp 1) (hA₁ 1 one_ne_zero) h
  have hL := M.one_lt_length_path i
  have ed : d ≫ F.death τ' = F.death τ ≫ D₀ := M.comp_move_firstDot (hp 1) (hp 0)
    (fun s hs => (turnMultiplicity_eq_step hstep (n := 0) (by omega) hs).symm)
    (fun x => if x = 0 then A₁ else A₀) (fun _ => A₀) (fun hn => absurd rfl hn)
    (fun _ => if_neg (show (M.path i).length - 1 ≠ 0 by omega)) hx₁ hth₁ hx₀ hth₀
    h (h.translate (Pi.single i 1)) (hF.death_dot τ τ') hd h₀
  have := hF.isIso_carry τ
  have := hF.isIso_carry τ'
  have e := (((hF.eqUpToUnit_comp_carry hstep hfree hA₁ hQ h hd h₁).comp_left
    (inv (F.carry τ))).comp_right (inv (F.carry τ'))).symm
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.inv_hom_id_assoc] at e
  rw [capPart, capPart, Category.assoc, ← ed]
  simpa only [Category.assoc] using e.comp_right (F.death τ')

end Own

end TurnRun

end TangleMarking

end FoamCat

end
