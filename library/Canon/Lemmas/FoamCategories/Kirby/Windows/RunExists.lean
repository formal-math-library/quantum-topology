/-
The runs of turns exist.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.ConfigMoves
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnRun
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSteps
import Canon.Lemmas.FoamCategories.Kirby.TowerSteps

/-!
# Runs exist

At every step of a turn beside a turn that is absent or goes all around, the maps of the window
are free on one, in the degree of the circle that is born or dies, and the blocks of a slide are
isomorphic.  So local moves exist at one shift, hence at all shifts, commuting exactly with the
dots outside, and those of slides are isomorphisms.

## Main results

* `FoamCat.TangleMarking.exists_turnMoves`: one step at all shifts.
* `FoamCat.TangleMarking.exists_slideMoves`: one slide, the cap and the cup at any places.
* `FoamCat.TangleMarking.exists_isRun_left`, `FoamCat.TangleMarking.exists_isRun_right`: runs.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- Nonzero maps where the maps are free on one. -/
theorem HasFreeHom.exists_ne_zero {k : Type} [CommRing k] [Nontrivial k] {a b : ℕ}
    {X Y : (⟨a⟩ : TangleBicat k) ⟶ ⟨b⟩} (h : HasFreeHom (k := k) X Y) : ∃ g : X ⟶ Y, g ≠ 0 := by
  obtain ⟨D, -, hz⟩ := h
  exact ⟨D, fun e => one_ne_zero (hz 1 ((congrArg (HSMul.hSMul (1 : k)) e).trans (smul_zero _)))⟩

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {n : ℕ}

theorem stepLevel_eq (hn : n < (M.path i).length) : M.stepLevel i n = ((M.path i)[n]).1 := by
  simp [stepLevel, List.getD, List.getElem?_eq_getElem hn]

/-- **One step at all shifts**: a window change of turns with the shifts moved by `c` and `c'` at
the component, which differ only if the mark is at the window, and one nonzero map of the blocks
give moves at every shift that pass the dots outside exactly. -/
theorem exists_turnMoves {α β α' β' : Turn r} (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (hα' : M.IsTurnOn m α') (hβ' : M.IsTurnOn m β') {s : ℕ × ℕ} {σ : Segment r}
    {l : TangleLayer r} (hl : T.layers[s.1]? = some l)
    (hch : ∀ q q' : ℕ → ℤ, (∀ j, j ≠ s.1 → j ≠ s.1 + 1 → q j = q' j) →
      IsWindowChange u T.layers (cableBase m) s σ (M.turnMultiplicity m α β)
        (M.turnMultiplicity m α' β') (M.turnWords α β) (M.turnWords α' β') q q')
    {c c' : ℤ} (hc : c = c' ∨ (M.point i).1 = s.1 ∨ (M.point i).1 = s.1 + 1)
    {φ φ' : (Fin r → ℤ) → Fin r → ℤ} (hφ : ∀ τ, φ τ = τ + Pi.single i c)
    (hφ' : ∀ τ, φ' τ = τ + Pi.single i c')
    (hG : ∀ q q' : ℕ → ℤ, (∀ j, j ≠ s.1 → j ≠ s.1 + 1 → q j = q' j) →
      q s.1 + q (s.1 + 1) - (q' s.1 + q' (s.1 + 1)) = c' - c →
      ∀ (b : ℕ)
        (hb : towerAfter (belowMultiplicities u T.layers (cableBase m)
            (M.turnMultiplicity m α β) s.1).sum
          (configBlock u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β) q l
            s.1) = b)
        (hb' : towerAfter (belowMultiplicities u T.layers (cableBase m)
            (M.turnMultiplicity m α β) s.1).sum
          (configBlock u T.layers (cableBase m) (M.turnMultiplicity m α' β') (M.turnWords α' β')
            q' l s.1) = b),
        ∃ G : towerArrow k _ _ hb ⟶ towerArrow k _ _ hb', G ≠ 0) :
    ∃ g : ∀ τ, M.turnObj k hα hβ (φ τ) ⟶ M.turnObj k hα' hβ' (φ' τ),
      (∀ τ, IsStageMove (2 * s.1) _ _ (M.towerAfter_turnTower hα hβ (φ τ))
        (M.towerAfter_turnTower hα' hβ' (φ' τ)) (g τ)) ∧
      (∀ τ, ∃ (b : ℕ) (hb : towerAfter (belowMultiplicities u T.layers (cableBase m)
            (M.turnMultiplicity m α β) s.1).sum
          (configBlock u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β)
            (M.levelShift fun j => -φ τ j) l s.1) = b)
          (hb' : towerAfter (belowMultiplicities u T.layers (cableBase m)
            (M.turnMultiplicity m α β) s.1).sum
          (configBlock u T.layers (cableBase m) (M.turnMultiplicity m α' β') (M.turnWords α' β')
            (M.levelShift fun j => -φ' τ j) l s.1) = b)
          (G : towerArrow k _ _ hb ⟶ towerArrow k _ _ hb'), G ≠ 0 ∧ IsLift (2 * s.1) G (g τ)) ∧
      ∀ τ τ' pos P, IsOutside s.1 pos P → ∀ D D', IsPointDot pos P D → IsPointDot pos P D' →
        D ≫ g τ' = g τ ≫ D' := by
  let Q : (Fin r → ℤ) → ℕ → ℤ := fun τ => M.levelShift fun j => -φ τ j
  let Q' : (Fin r → ℤ) → ℕ → ℤ := fun τ => M.levelShift fun j => -φ' τ j
  have key : ∀ τ j, Q' τ j = Q τ j + if (M.point i).1 = j then c - c' else 0 := fun τ j => by
    have e : ∀ (d : ℤ), (fun l => -((τ + Pi.single i d : Fin r → ℤ) l)) =
        fun l => -τ l + if l = i then -d else 0 := fun d => by
      funext l
      simp only [Pi.add_apply, Pi.single_apply, neg_add_rev]
      split_ifs <;> ring
    simp only [Q, Q', hφ, hφ', e, M.levelShift_add]
    split_ifs <;> ring
  have hout : ∀ τ j, j ≠ s.1 → j ≠ s.1 + 1 → Q τ j = Q' τ j := fun τ j h₁ h₂ => by
    rw [key τ j]
    rcases hc with rfl | h | h
    · simp
    · rw [if_neg (by omega), add_zero]
    · rw [if_neg (by omega), add_zero]
  have hch' : ∀ τ, IsWindowChange u T.layers (cableBase m) s σ (M.turnMultiplicity m α β)
      (M.turnMultiplicity m α' β') (M.turnWords α β) (M.turnWords α' β') (Q τ) (Q' τ) :=
    fun τ => hch _ _ (hout τ)
  have hbl : ∀ τ, ∃ b : ℕ, towerAfter (belowMultiplicities u T.layers (cableBase m)
        (M.turnMultiplicity m α β) s.1).sum
      (configBlock u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β) (Q τ) l
        s.1) = b ∧ towerAfter (belowMultiplicities u T.layers (cableBase m)
        (M.turnMultiplicity m α β) s.1).sum
      (configBlock u T.layers (cableBase m) (M.turnMultiplicity m α' β') (M.turnWords α' β')
        (Q' τ) l s.1) = b ∧ b = (aboveMultiplicities u T.layers (cableBase m)
          (M.turnMultiplicity m α β) (s.1 + 1)).sum := fun τ => by
    obtain ⟨pre, post, -, -, -, -, h, h'⟩ := (hch' τ).exists_window rfl hl
    exact ⟨_, h, h', rfl⟩
  choose b hb hb' hbeq using hbl
  obtain ⟨G₀, hG₀⟩ := hG (Q 0) (Q' 0) (hout 0) (by
    rw [key 0 s.1, key 0 (s.1 + 1)]
    rcases hc with rfl | h | h
    · simp
    · rw [if_pos h, if_neg (by omega)]
      ring
    · rw [if_neg (by omega), if_pos h]
      ring) _ ((hb 0).trans (hbeq 0)) ((hb' 0).trans (hbeq 0))
  obtain ⟨g, hg, hlift, hdot⟩ := exists_configMoves (k := k) (Q := Q) (Q' := Q')
    (ε := if (M.point i).1 = s.1 then c - c' else 0)
    (ε' := if (M.point i).1 = s.1 + 1 then c - c' else 0) (rfl : cableBase m none = 1) hl hch'
    (fun τ => key τ _) (fun τ => key τ _)
    (fun τ => M.towerAfter_turnTower hα hβ (φ τ))
    (fun τ => M.towerAfter_turnTower hα' hβ' (φ' τ)) rfl
    (fun τ => (hb τ).trans (hbeq τ)) (fun τ => (hb' τ).trans (hbeq τ)) hG₀
  exact ⟨g, hg, fun τ => ⟨_, _, _, hlift τ⟩,
    fun τ τ' pos P hP D D' => hdot τ τ' pos P hP.1 hP.2.1 hP.2.2 D D'⟩

/-- The second segment of a component is in another layer than the first. -/
theorem layer_ne_first (h : 1 < (M.path i).length) :
    ((M.path i)[1]).1 ≠ ((M.path i)[0]).1 := by
  obtain ⟨σ, hσ, -, ht, -⟩ := M.exists_pathSegment i h
  obtain ⟨τ, hτ, -, -, hh⟩ := M.exists_pathSegment i (show 0 < (M.path i).length by omega)
  obtain ⟨-, -, -, -, ⟨-, e, -⟩ | ⟨-, e, -⟩⟩ := exists_slots_of_sharedEnd (P := σ.tail)
    (fun e => absurd (((M.isCircuit i).1.2.1.getElem_inj_iff).1 e) one_ne_zero) hσ hτ
    (Or.inl rfl) (Or.inr (hh.trans ht.symm))
  all_goals omega

variable {α β : Turn r} {a b : ℕ}

/-- The words are free of circles before every step of a run beside a turn that is absent or goes
all around. -/
theorem isCapsCups_step (hα : M.IsTurnOn m α) (hβ : M.IsTurnOn m β)
    (hn : n < (M.path i).length) {l : TangleLayer r}
    (hl : T.layers[((M.path i)[n]).1]? = some l)
    (h : ∀ t, t = α ∨ t = β →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length) :
    ∀ p ∈ layerThrough l
      (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β)
        ((M.path i)[n]).1)
      (configPieces u T.layers (cableBase m) (M.turnMultiplicity m α β) (M.turnWords α β)
        (((M.path i)[n]).1 + 1)), IsCapsCups p.1 p.2 := by
  refine M.isCapsCups_layerThrough hα hβ hl fun t ht h1 s hs e => ?_
  have hL := M.one_lt_length_path t.comp
  rcases h t ht with ⟨rfl, hr⟩ | hr | hr
  · obtain rfl : n = 1 := hr.symm.trans h1
    rw [List.getElem?_eq_getElem (show 0 < (M.path t.comp).length by omega),
      Option.some.injEq] at hs
    exact M.layer_ne_first hn (by rw [hs]; exact e.symm)
  · omega
  · omega

/-- The data of a step: a window change and the word along the segment that changes. -/
def IsTurnStepData (m : Fin r → ℕ) (i : Fin r) (n : ℕ) (hn : n < (M.path i).length)
    (P P' : Turn r × Turn r) : Prop :=
  ∃ σ, (∀ q q' : ℕ → ℤ,
      (∀ j, j ≠ ((M.path i)[n]).1 → j ≠ ((M.path i)[n]).1 + 1 → q j = q' j) →
      IsWindowChange u T.layers (cableBase m) (M.path i)[n] σ (M.turnMultiplicity m P.1 P.2)
        (M.turnMultiplicity m P'.1 P'.2) (M.turnWords P.1 P.2) (M.turnWords P'.1 P'.2) q q') ∧
    ∃ w, WordMove (startMultiplicity ((M.path i)[n]).1
        (belowMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          ((M.path i)[n]).1)
        (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          (((M.path i)[n]).1 + 1)) σ)
        (M.turnWords P'.1 P'.2 σ.tail ++ M.turnWords P'.1 P'.2 σ.head) w ∧
      CirclesIn (startMultiplicity ((M.path i)[n]).1
        (belowMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          ((M.path i)[n]).1)
        (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m P.1 P.2)
          (((M.path i)[n]).1 + 1)) σ)
        (M.turnWords P.1 P.2 σ.tail ++ M.turnWords P.1 P.2 σ.head) w (if n = 0 then 1 else 0)

theorem isTurnStepData_left (ha : a ≤ m i) (hb : b ≤ m i) (hβ : M.IsTurnOn m β)
    (hord : i = β.comp → a ≤ β.capAt ∧ b ≤ β.cupAt) (hn : n < (M.path i).length)
    (hbirth : n = 0 → a = b) :
    M.IsTurnStepData m i n hn (M.leftPairs i a b β n) (M.leftPairs i a b β (n + 1)) := by
  have e : M.runTurn i a b n = ⟨i, a, b, n⟩ := by simp [runTurn, hn.le]
  have e' : M.runTurn i a b (n + 1) = ⟨i, a, b, n + 1⟩ := by simp [runTurn]; omega
  have hα : M.IsTurnOn m ⟨i, a, b, n⟩ := ⟨ha, hb, hn.le⟩
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment i hn
  simp only [IsTurnStepData, leftPairs, e, e']
  exact ⟨σ, fun q q' => M.isWindowChange_left hα hβ hn hσ,
    M.exists_circles_left hα hβ hord hn hbirth hσ⟩

theorem isTurnStepData_right (ha : a ≤ m i) (hb : b ≤ m i) (hα : M.IsTurnOn m α)
    (hord : α.comp = i → α.capAt ≤ a) (hn : n < (M.path i).length) (hbirth : n = 0 → a = b) :
    M.IsTurnStepData m i n hn (M.rightPairs i a b α n) (M.rightPairs i a b α (n + 1)) := by
  have e : M.runTurn i a b n = ⟨i, a, b, n⟩ := by simp [runTurn, hn.le]
  have e' : M.runTurn i a b (n + 1) = ⟨i, a, b, n + 1⟩ := by simp [runTurn]; omega
  have hβ : M.IsTurnOn m ⟨i, a, b, n⟩ := ⟨ha, hb, hn.le⟩
  obtain ⟨σ, hσ, -⟩ := M.exists_pathSegment i hn
  simp only [IsTurnStepData, rightPairs, e, e']
  exact ⟨σ, fun q q' => M.isWindowChange_right hα hβ hn hσ,
    M.exists_circles_right hα hβ hn hord hbirth hσ⟩

/-- **A slide at all shifts**, an isomorphism. -/
theorem exists_slideMoves {P P' : Turn r × Turn r} (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hP' : M.IsTurnOn m P'.1 ∧ M.IsTurnOn m P'.2) (hn : n < (M.path i).length) (hn0 : n ≠ 0)
    (h : M.IsTurnStepData m i n hn P P')
    (hfree : ∀ t, t = P.1 ∨ t = P.2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length) :
    ∃ g : ∀ τ, M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP'.1 hP'.2 τ,
      (∀ τ, IsIso (g τ)) ∧
      (∀ τ, IsStageMove (2 * M.stepLevel i n) _ _ (M.towerAfter_turnTower hP.1 hP.2 τ)
        (M.towerAfter_turnTower hP'.1 hP'.2 τ) (g τ)) ∧
      ∀ τ τ' pos Q, IsOutside (M.stepLevel i n) pos Q → ∀ D D', IsPointDot pos Q D →
        IsPointDot pos Q D' → D ≫ g τ' = g τ ≫ D' := by
  obtain ⟨σ, hch, w, hw, hcirc⟩ := h
  rw [if_neg hn0] at hcirc
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment
  have hword : ∀ N, WordMove N (M.turnWords P'.1 P'.2 σ.tail ++ M.turnWords P'.1 P'.2 σ.head) w →
      CirclesIn N (M.turnWords P.1 P.2 σ.tail ++ M.turnWords P.1 P.2 σ.head) w 0 →
      WordMove N (M.turnWords P.1 P.2 σ.tail ++ M.turnWords P.1 P.2 σ.head)
        (M.turnWords P'.1 P'.2 σ.tail ++ M.turnWords P'.1 P'.2 σ.head) := by
    intro N h₁ h₂
    cases h₂
    exact h₁.symm
  have hf := M.isCapsCups_step hP.1 hP.2 hn hl hfree
  obtain ⟨g, hg, hlift, hdot⟩ := M.exists_turnMoves (k := k) (i := i) hP.1 hP.2 hP'.1 hP'.2 hl hch
    (c := 0) (c' := 0) (Or.inl rfl) (φ := fun τ => τ) (φ' := fun τ => τ) (by simp) (by simp)
    fun q q' ho hq bb hb hb' => (hasFreeHom_slide (k := k) T.isPath (hch q q' ho) hl rfl
      hb hb' (hword _ hw hcirc) (sub_eq_zero.1 (by simpa using hq)) hf).1.exists_ne_zero
  rw [M.stepLevel_eq hn]
  refine ⟨g, fun τ => ?_, hg, hdot⟩
  obtain ⟨bb, hb, hb', G, hG, hl'⟩ := hlift τ
  have hc := hch (M.levelShift fun j => -τ j) (M.levelShift fun j => -τ j) fun _ _ _ => rfl
  obtain ⟨iso⟩ := nonempty_iso_slideBlock (k := k) T.isPath hc hl rfl hb hb' (hword _ hw hcirc) rfl
  have : IsIso G := (hasFreeHom_slide (k := k) T.isPath hc hl rfl hb hb' (hword _ hw hcirc) rfl
    hf).1.isIso_of_ne_zero iso hG
  exact hl'.isIso

/-- **A birth at all shifts, and a death.** -/
theorem exists_birthMoves {P P' : Turn r × Turn r} (hP : M.IsTurnOn m P.1 ∧ M.IsTurnOn m P.2)
    (hP' : M.IsTurnOn m P'.1 ∧ M.IsTurnOn m P'.2) (hn : 0 < (M.path i).length)
    (h : M.IsTurnStepData m i 0 hn P P')
    (hfree : ∀ t, t = P.1 ∨ t = P.2 →
      t.comp = i ∧ t.reach = 0 ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length) :
    (∃ g : ∀ τ, M.turnObj k hP.1 hP.2 (τ - Pi.single i 1) ⟶ M.turnObj k hP'.1 hP'.2 τ,
      (∀ τ, IsStageMove (2 * M.stepLevel i 0) _ _
        (M.towerAfter_turnTower hP.1 hP.2 (τ - Pi.single i 1))
        (M.towerAfter_turnTower hP'.1 hP'.2 τ) (g τ)) ∧
      ∀ τ τ' pos Q, IsOutside (M.stepLevel i 0) pos Q → ∀ D D', IsPointDot pos Q D →
        IsPointDot pos Q D' → D ≫ g τ' = g τ ≫ D') ∧
    ∃ g : ∀ τ, M.turnObj k hP'.1 hP'.2 τ ⟶ M.turnObj k hP.1 hP.2 (τ + Pi.single i 1),
      (∀ τ, IsStageMove (2 * M.stepLevel i 0) _ _
        (M.towerAfter_turnTower hP'.1 hP'.2 τ)
        (M.towerAfter_turnTower hP.1 hP.2 (τ + Pi.single i 1)) (g τ)) ∧
      ∀ τ τ' pos Q, IsOutside (M.stepLevel i 0) pos Q → ∀ D D', IsPointDot pos Q D →
        IsPointDot pos Q D' → D ≫ g τ' = g τ ≫ D' := by
  obtain ⟨σ, hch, w, hw, hcirc⟩ := h
  rw [if_pos rfl] at hcirc
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment
  have hf := M.isCapsCups_step hP.1 hP.2 hn hl hfree
  have hmark := (M.path_layer i hn).2 (Or.inl rfl)
  rw [M.stepLevel_eq hn]
  constructor
  · obtain ⟨g, hg, -, hdot⟩ := M.exists_turnMoves (k := k) (i := i) hP.1 hP.2 hP'.1 hP'.2 hl hch
      (c := -1) (c' := 0) (Or.inr hmark) (φ := fun τ => τ - Pi.single i 1) (φ' := fun τ => τ)
      (fun τ => by rw [Pi.single_neg, sub_eq_add_neg]) (by simp)
      fun q q' ho hq bb hb hb' => ((hasFreeHom_birth (k := k) T.isPath
        (hch q q' ho) hl rfl hb hb' hw hcirc hf).1
          (by simpa using hq)).exists_ne_zero
    exact ⟨g, hg, hdot⟩
  · have hch' : ∀ q q' : ℕ → ℤ,
        (∀ j, j ≠ ((M.path i)[0]).1 → j ≠ ((M.path i)[0]).1 + 1 → q j = q' j) →
        IsWindowChange u T.layers (cableBase m) (M.path i)[0] σ (M.turnMultiplicity m P'.1 P'.2)
          (M.turnMultiplicity m P.1 P.2) (M.turnWords P'.1 P'.2) (M.turnWords P.1 P.2) q q' :=
      fun q q' hq => (hch q' q fun j h₁ h₂ => (hq j h₁ h₂).symm).symm
    have hout := (hch 0 0 fun _ _ _ => rfl).outside_eq.1
    obtain ⟨g, hg, -, hdot⟩ := M.exists_turnMoves (k := k) (i := i) hP'.1 hP'.2 hP.1 hP.2 hl hch'
      (c := 0) (c' := 1) (Or.inr hmark) (φ := fun τ => τ) (φ' := fun τ => τ + Pi.single i 1)
      (by simp) (fun τ => rfl)
      fun q q' ho hq bb hb hb' => ((hasFreeHom_birth (k := k) T.isPath
        (hch q' q fun j h₁ h₂ => (ho j h₁ h₂).symm) hl (congrArg List.sum hout) hb' hb hw
          hcirc hf).2
          (by simpa using hq)).exists_ne_zero
    exact ⟨g, hg, hdot⟩

/-- Runs from their steps. -/
theorem exists_isRun_of_steps {pr : ℕ → Turn r × Turn r}
    (hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2)
    (hstep : ∀ n (hn : n < (M.path i).length), M.IsTurnStepData m i n hn (pr n) (pr (n + 1)))
    (hfree : ∀ n, n < (M.path i).length → ∀ t, t = (pr n).1 ∨ t = (pr n).2 →
      t.comp = i ∧ t.reach = n ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length) :
    ∃ F : M.TurnRun k m i pr hp, F.IsRun := by
  have hL : 0 < (M.path i).length := Nat.zero_lt_of_lt (M.one_lt_length_path i)
  obtain ⟨⟨B, hB, hB'⟩, D, hD, hD'⟩ :=
    M.exists_birthMoves (k := k) (hp 0) (hp 1) hL (hstep 0 hL) (hfree 0 hL)
  have hS : ∀ n, ∃ g : ∀ τ, M.turnObj k (hp (n + 1)).1 (hp (n + 1)).2 τ ⟶
      M.turnObj k (hp (n + 2)).1 (hp (n + 2)).2 τ,
      n + 1 < (M.path i).length → (∀ τ, IsIso (g τ)) ∧
      (∀ τ, IsStageMove (2 * M.stepLevel i (n + 1)) _ _
        (M.towerAfter_turnTower (hp (n + 1)).1 (hp (n + 1)).2 τ)
        (M.towerAfter_turnTower (hp (n + 2)).1 (hp (n + 2)).2 τ) (g τ)) ∧
      ∀ τ τ' pos Q, IsOutside (M.stepLevel i (n + 1)) pos Q → ∀ D D', IsPointDot pos Q D →
        IsPointDot pos Q D' → D ≫ g τ' = g τ ≫ D' := by
    intro n
    by_cases hn : n + 1 < (M.path i).length
    · obtain ⟨g, h₁, h₂, h₃⟩ := M.exists_slideMoves (k := k) (hp (n + 1)) (hp (n + 2)) hn
        n.succ_ne_zero (hstep (n + 1) hn) (hfree (n + 1) hn)
      exact ⟨g, fun _ => ⟨h₁, h₂, h₃⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hn⟩
  choose S hS' using hS
  exact ⟨⟨B, D, S⟩, hB, hD, fun n τ hn => (hS' n hn).2.1 τ, fun n τ hn => (hS' n hn).1 τ, hB', hD',
    fun n τ τ' pos Q hn => (hS' n hn).2.2 τ τ' pos Q⟩

/-- **The runs of a left turn.** -/
theorem exists_isRun_left (ha : a ≤ m i) (hβ : M.IsTurnOn m β)
    (hord : i = β.comp → a ≤ β.capAt ∧ a ≤ β.cupAt)
    (hβ' : β.reach = 0 ∨ β.reach = (M.path β.comp).length) :
    ∃ F : M.TurnRun k m i (M.leftPairs i a a β) (M.isTurnOn_leftPairs ha ha hβ), F.IsRun := by
  refine M.exists_isRun_of_steps _ (fun n hn => M.isTurnStepData_left ha ha hβ hord hn fun _ => rfl)
    fun n hn t ht => ?_
  rcases ht with rfl | rfl
  · exact Or.inl ⟨rfl, min_eq_left hn.le⟩
  · exact Or.inr hβ'

/-- **The runs of a right turn.** -/
theorem exists_isRun_right (ha : a ≤ m i) (hα : M.IsTurnOn m α)
    (hord : α.comp = i → α.capAt ≤ a) (hα' : α.reach = 0 ∨ α.reach = (M.path α.comp).length) :
    ∃ F : M.TurnRun k m i (M.rightPairs i a a α) (M.isTurnOn_rightPairs ha ha hα), F.IsRun := by
  refine M.exists_isRun_of_steps _
    (fun n hn => M.isTurnStepData_right ha ha hα hord hn fun _ => rfl) fun n hn t ht => ?_
  rcases ht with rfl | rfl
  · exact Or.inr hα'
  · exact Or.inl ⟨rfl, min_eq_left hn.le⟩

end TangleMarking

end FoamCat

end
