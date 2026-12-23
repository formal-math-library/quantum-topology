/-
The births and deaths at the two marks.
-/
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkBirth
import Canon.Lemmas.FoamCategories.Kirby.Invariance.MarkCups
import Canon.Lemmas.FoamCategories.Kirby.SatelliteExistence.SoloCircle

/-!
# The start of a turn seen from two marks

The birth at the old mark followed by the first slide is a multiple of the birth at the new mark
followed by the change of states, and backwards so are the deaths.  Both pass the circle at the new
mark, and in each of the two windows the maps in question start or end at a cable, so that they
are multiples of one.

## Main results

* `FoamCat.TangleMarking.exists_smul_start`: the windows next to a mark.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_birth`: the births.
* `FoamCat.TangleMarking.IsMarkTurn.exists_smul_death`: the deaths.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

namespace TangleMarking

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {T : FramedTangle r u v}
  {M M' : TangleMarking T} {c : Fin r} {m : Fin r → ℕ} {a : ℕ}

/-- **The maps between a cable and a state with a small circle in the first segment** are the
multiples of one that is a local move or has a retraction, resp. is one. -/
theorem exists_smul_start (M : TangleMarking T) (ha : a ≤ m c) {t₀ : ℕ} {σ : Segment r}
    (h₀ : (M.path c).getD 0 (0, 0) = (M.stepLevel c 0, t₀))
    {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ}
    (hch : IsWindowChange u T.layers (cableBase m) (M.stepLevel c 0, t₀) σ
      (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2) ν
      (M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2) W q q')
    (hW : W σ.tail ++ W σ.head = [cup a, cap a]) {b : ℕ}
    {hS : towerAfter u.length (stateTower T.layers (cableBase m)
      (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
      (configPieces u T.layers (cableBase m)
        (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
        (M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)) q) = b}
    {hS' : towerAfter u.length (stateTower T.layers (cableBase m) ν
      (configPieces u T.layers (cableBase m) ν W) q') = b} :
    (q (M.stepLevel c 0) + q (M.stepLevel c 0 + 1) =
        q' (M.stepLevel c 0) + q' (M.stepLevel c 0 + 1) + 1 →
      ∀ e φ : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS',
        (IsStageMove (2 * M.stepLevel c 0) _ _ hS hS' e ∨
          ∃ e', IsWindowRetract (2 * M.stepLevel c 0) 3 3 e e') →
        IsWindowMap (2 * M.stepLevel c 0) φ → ∃ x : k, φ = x • e) ∧
    (q' (M.stepLevel c 0) + q' (M.stepLevel c 0 + 1) =
        q (M.stepLevel c 0) + q (M.stepLevel c 0 + 1) + 1 →
      ∀ e φ : towerArrow k u.length _ hS' ⟶ towerArrow k u.length _ hS,
        (IsStageMove (2 * M.stepLevel c 0) _ _ hS' hS e ∨
          ∃ e', IsWindowRetract (2 * M.stepLevel c 0) 3 3 e' e) →
        IsWindowMap (2 * M.stepLevel c 0) φ → ∃ x : k, φ = x • e) := by
  have hL := M.one_lt_length_path c
  have hp₀ : 0 < (M.path c).length := by omega
  have e₀ : (M.path c)[0] = (M.stepLevel c 0, t₀) := by
    rw [← h₀]
    simp [List.getD, List.getElem?_eq_getElem hp₀]
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 hch.segment
  simp only at hl
  have hfree := M.isCapsCups_step (M.isTurnOn_soloPairs (m := m) (i := c) ha ha 0).1
    (M.isTurnOn_soloPairs (m := m) (i := c) ha ha 0).2 hp₀ (l := l) (by rw [e₀]; exact hl)
    fun t ht => by
      rcases ht with rfl | rfl <;> exact Or.inr (Or.inl (by simp [leftPairs, runTurn]))
  simp only [e₀] at hfree
  have hstart := M.startMultiplicity_path (cableBase m)
    (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2) c hp₀
    (w := (M.path c).length - 1) (by omega) (Or.inr ⟨by omega, rfl⟩)
    (by rw [e₀]; exact hch.segment)
  rw [M.turnMultiplicity_solo (Nat.zero_le _)] at hstart
  obtain ⟨ρ, hρ, hρc, -⟩ := M.exists_pathSegment c
    (show (M.path c).length - 1 < (M.path c).length by omega)
  simp only [e₀, List.take_zero, List.not_mem_nil, if_false, Nat.add_zero, segmentBase, hρ,
    Option.elim_some, cableBase, hρc] at hstart
  have hcirc : CirclesIn (m c)
      (M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2 σ.tail ++
        M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2 σ.head)
      [cup a, cap a] 1 := by
    simpa [turnWords_soloStart] using CirclesIn.insert (n := m c) (v := []) (x := []) (j := a)
      CirclesIn.refl (by simpa [wordAfter] using ha)
  exact ⟨fun hq e φ he hφ => hch.exists_smul_forward T.isPath hl rfl
      (hstart ▸ WordMove.of_eq hW) (hstart ▸ hcirc) hfree (by exact_mod_cast hq) he hφ,
    fun hq e φ he hφ => hch.exists_smul_backward T.isPath hl rfl
      (hstart ▸ WordMove.of_eq hW) (hstart ▸ hcirc) hfree (by exact_mod_cast hq) he hφ⟩

/-- The first step of a turn alone puts a small circle in its segment. -/
theorem exists_turnStart (M : TangleMarking T) (ha : a ≤ m c) :
    ∃ (t : ℕ) (σ : Segment r), (M.path c).getD 0 (0, 0) = (M.stepLevel c 0, t) ∧
      σ.tail = M.point c ∧ σ.head = M.pathPoint c 1 ∧
      segmentAt T.layers (M.stepLevel c 0, t) = some σ ∧
      (∀ q q' : ℕ → ℤ, (∀ x, x ≠ M.stepLevel c 0 → x ≠ M.stepLevel c 0 + 1 → q x = q' x) →
        IsWindowChange u T.layers (cableBase m) (M.stepLevel c 0, t) σ
          (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
          (M.turnMultiplicity m (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2)
          (M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
          (M.turnWords (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2) q q') ∧
      M.turnWords (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2 σ.tail ++
        M.turnWords (M.soloPairs m c a a 1).1 (M.soloPairs m c a a 1).2 σ.head =
          [cup a, cap a] := by
  have hL := M.one_lt_length_path c
  have hp₀ : 0 < (M.path c).length := by omega
  obtain ⟨σ, hch, -⟩ := M.isTurnStepData_left (β := absentTurn c m) ha ha
    (M.isTurnOn_absentTurn c m) (fun _ => ⟨ha, ha⟩) hp₀ fun _ => rfl
  obtain ⟨σ₂, hσ₂, -, ht, hh⟩ := M.exists_pathSegment c hp₀
  obtain rfl : σ = σ₂ :=
    Option.some_injective _ ((hch 0 0 fun _ _ _ => rfl).segment.symm.trans hσ₂)
  have e : (M.path c)[0] = (M.stepLevel c 0, ((M.path c)[0]).2) := by
    rw [M.stepLevel_eq hp₀]
  have hne : M.pathPoint c 1 ≠ M.pathPoint c 0 := fun e => by
    have := (M.pathPoint_inj c hL hp₀ e).2
    omega
  refine ⟨_, σ, ?_, ht.trans (M.pathPoint_zero c), hh, e ▸ hσ₂, fun q q' hq => ?_, ?_⟩
  · rw [← e]
    simp [List.getD, List.getElem?_eq_getElem hp₀]
  · rw [M.stepLevel_eq hp₀] at hq ⊢
    exact hch q q' hq
  · rw [ht, hh, M.turnWords_solo le_rfl hL.le, M.turnWords_solo le_rfl hL.le]
    simp [hne, hne.symm]

/-- The shifts of a cable and of the states after it in a window next to the mark. -/
theorem levelShift_start (M : TangleMarking T) (c : Fin r) (τ₀ : Fin r → ℤ) :
    M.levelShift (fun i => -(τ₀ - Pi.single c 1 : Fin r → ℤ) i) (M.stepLevel c 0) +
        M.levelShift (fun i => -(τ₀ - Pi.single c 1 : Fin r → ℤ) i) (M.stepLevel c 0 + 1) =
      M.levelShift (fun i => -τ₀ i) (M.stepLevel c 0) +
        M.levelShift (fun i => -τ₀ i) (M.stepLevel c 0 + 1) + 1 := by
  rw [M.levelShift_sub_single, M.levelShift_sub_single]
  rcases M.point_end c (Or.inl rfl : (0 : ℕ) = 0 ∨ _) with e | e <;> simp [e] <;> ring

/-- Off the level of the mark the shift of a cable is that of the states after it. -/
theorem levelShift_start_off (M : TangleMarking T) (c : Fin r) (τ₀ : Fin r → ℤ) {x : ℕ}
    (hx : x ≠ M.stepLevel c 0) (hx' : x ≠ M.stepLevel c 0 + 1) :
    M.levelShift (fun i => -(τ₀ - Pi.single c 1 : Fin r → ℤ) i) x =
      M.levelShift (fun i => -τ₀ i) x := by
  rw [M.levelShift_sub_single, if_neg, add_zero]
  rcases M.point_end c (Or.inl rfl : (0 : ℕ) = 0 ∨ _) with e | e <;> omega

namespace IsMarkTurn

variable (h : IsMarkTurn M M' c) (ha : a ≤ m c) (S : M.SoloMoves k m c a ha)
  (S' : M'.SoloMoves k m c a ha) (τ : Fin r → ℤ)

include h

/-- The layer of the first segment of the new mark. -/
theorem stepLevel_next : M'.stepLevel c 0 = M.stepLevel c 1 := by
  have hL := M.one_lt_length_path c
  simp only [stepLevel, h.getD_path (show 0 < (M.path c).length by omega), Nat.mod_eq_of_lt hL]

/-- **The birth from the old mark is a multiple of the birth from the new one.** -/
theorem exists_smul_birth
    {E₀ : M.colourArrow k (τ - Pi.single c 1) m ⟶ M'.colourArrow k (τ - Pi.single c 1) m}
    (hE₀ : IsWindowIso (2 * M.stepLevel c 0) 3 3 E₀)
    {V : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ}
    (hV : IsWindowIso (2 * M.stepLevel c 0) 3 3 V) :
    ∃ x : k,
      eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫ S.run.birth τ ≫
          S.run.slide 0 τ =
        x • (E₀ ≫ eqToHom (M'.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm ≫
          S'.run.birth τ ≫ V) := by
  obtain ⟨t, σ, l, hl, hσ, e, -, ht, hh, -, hj'⟩ := h.exists_segment
  obtain ⟨t₁, σ₁, e₁, ht₁, -, hσ₁, hch₁, hW₁⟩ := M'.exists_turnStart ha
  obtain ⟨F, F₂, hF, hF₂, ε, hε⟩ := h.exists_birthSquare S τ hV
  obtain ⟨g, g', hg⟩ := M'.exists_markBirth (k := k) ha (τ := τ)
    (τ₀ := τ - Pi.single c 1) (Or.inl rfl)
  have hE : IsWindowIso (2 * M.stepLevel c 0) 3 3
      (eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single c 1)) ≫ E₀ ≫
        eqToHom (M'.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm) :=
    hE₀.conj_eqToHom (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _)
      (M'.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm _ _
  have := hE.isIso
  have hne : M.point c ≠ M'.point c := fun e' => by
    rw [← M.pathPoint_zero, h.point_eq] at e'
    have := (M.pathPoint_inj c (by have := M.one_lt_length_path c; omega)
      (M.one_lt_length_path c) e').2
    omega
  have hch : IsWindowChange u T.layers (cableBase m) (M.stepLevel c 0, t) σ
      (M.turnMultiplicity m (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2)
      (M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2)
      (M.turnWords (M.soloPairs m c a a 0).1 (M.soloPairs m c a a 0).2) (M'.circleWords c a)
      (M.levelShift fun i => -(τ - Pi.single c 1 : Fin r → ℤ) i)
      (M'.levelShift fun i => -τ i) :=
    { config := M.isConfig_turns (M.isTurnOn_soloPairs ha ha 0).1 (M.isTurnOn_soloPairs ha ha 0).2
      config' := M'.isConfig_circleWords ha
      segment := segmentAt_eq_some.2 ⟨l, hl, hσ⟩
      words_eq := fun Q hQ hQ' => by
        rw [turnWords_soloStart, circleWords, if_neg (hh ▸ hQ')]
      mult_eq := fun s _ => by
        rw [M.turnMultiplicity_solo (Nat.zero_le _), M'.turnMultiplicity_solo (Nat.zero_le _)]
        simp
      shift_eq := fun x hx hx' =>
        (M.levelShift_start_off c τ hx hx').trans ((h.levelShift_window _).1 x hx hx') }
  obtain ⟨x₁, hx₁⟩ := (M.exists_smul_start (k := k) ha e hch
    (by rw [circleWords, circleWords, if_neg (ht ▸ hne), if_pos hh]; rfl)).1
    (by rw [← (h.levelShift_window _).2]; exact M.levelShift_start c τ) _ (S.run.birth τ ≫ F)
    (Or.inr ⟨_, hE.retract.comp (hg _ (List.getElem?_eq_some_iff.1 hl).1 hj')⟩)
    ((S.isRun.birth_move τ).isWindowMap.comp hF.isWindowMap)
  obtain ⟨l₁, hl₁, -⟩ := segmentAt_eq_some.1 hσ₁
  rw [← h.stepLevel_next] at hF₂
  obtain ⟨x₂, hx₂⟩ := (M'.exists_smul_start (k := k) ha e₁
    (hch₁ (M'.levelShift fun i => -(τ - Pi.single c 1 : Fin r → ℤ) i)
      (M'.levelShift fun i => -τ i) fun x => M'.levelShift_start_off c τ) hW₁).1
    (M'.levelShift_start c τ) (S'.run.birth τ) (g ≫ F₂) (Or.inl (S'.isRun.birth_move τ))
    ((hg _ (List.getElem?_eq_some_iff.1 hl₁).1 (M'.point_end c (Or.inl rfl))).isWindowMap.1.comp
      hF₂.isWindowMap)
  have k₁ : S.run.birth τ ≫ F =
      x₁ • ((eqToHom (M.turnObj_soloPairs_zero ha (τ - Pi.single c 1)) ≫ E₀ ≫
        eqToHom (M'.turnObj_soloPairs_zero ha (τ - Pi.single c 1)).symm) ≫ g) := hx₁
  have k₂ : g ≫ F₂ = x₂ • S'.run.birth τ := hx₂
  refine ⟨(ε : k) * x₁ * x₂, ?_⟩
  rw [hε]
  simp only [Linear.comp_smul]
  rw [← Category.assoc (S.run.birth τ), k₁]
  simp only [Linear.comp_smul, Linear.smul_comp, Category.assoc, reassoc_of% k₂, smul_smul,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, mul_assoc]

/-- **The death from the old mark is a multiple of the death from the new one.** -/
theorem exists_smul_death
    {E₀ : M.colourArrow k (τ + Pi.single c 1) m ⟶ M'.colourArrow k (τ + Pi.single c 1) m}
    (hE₀ : IsWindowIso (2 * M.stepLevel c 0) 3 3 E₀)
    {V : M'.soloObj k ha 1 τ ⟶ M.soloObj k ha 2 τ}
    (hV : IsWindowIso (2 * M.stepLevel c 0) 3 3 V)
    {G : M.soloObj k ha 2 τ ⟶ M.soloObj k ha 1 τ} (hG : S.run.slide 0 τ ≫ G = 𝟙 _) :
    ∃ x : k,
      V ≫ G ≫ S.run.death τ ≫
          eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫ E₀ =
        x • (S'.run.death τ ≫
          eqToHom (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1))) := by
  obtain ⟨-, -, l, hl, -, -, -, -, -, -, hj'⟩ := h.exists_segment
  obtain ⟨t₀, σ₀, e₀, -, -, -, hch₀, hW₀⟩ := M.exists_turnStart ha
  obtain ⟨t₁, σ₁, e₁, ht₁, hh₁, hσ₁, -, -⟩ := M'.exists_turnStart (m := m) ha
  obtain ⟨F, F₂, hF, hF₂, ε, hε⟩ := h.exists_birthSquare S τ hV
  obtain ⟨g, g', hg⟩ := M'.exists_markBirth (k := k) ha (τ := τ)
    (τ₀ := τ + Pi.single c 1) (Or.inr rfl)
  have hE : IsWindowIso (2 * M.stepLevel c 0) 3 3
      (eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫ E₀ ≫
        eqToHom (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1)).symm) :=
    hE₀.conj_eqToHom (M.turnTower_colour (by simp [leftPairs, runTurn]) rfl _)
      (M'.turnTower_colour (by simp [leftPairs, runTurn]) rfl _).symm _ _
  set E := eqToHom (M.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) ≫ E₀ ≫
    eqToHom (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1)).symm with hEdef
  have hEi : IsIso E := hE.isIso
  have := hV.isIso
  have := S.isRun.isIso_slide 0 τ (by have := M.one_lt_length_path c; omega)
  obtain ⟨Ei, hEi', eEi⟩ : ∃ Ei, IsWindowMap (2 * M.stepLevel c 0) Ei ∧ inv E = Ei :=
    ⟨inv E, hE.inv.isWindowMap, rfl⟩
  have hne : σ₁.head ≠ M'.point c := by
    rw [hh₁, ← M'.pathPoint_zero]
    intro e'
    have := (M'.pathPoint_inj c (M'.one_lt_length_path c)
      (by have := M'.one_lt_length_path c; omega) e').2
    omega
  have hsub : τ + Pi.single c 1 - Pi.single c 1 = τ := add_sub_cancel_right _ _
  have hch₂ : IsWindowChange u T.layers (cableBase m) (M'.stepLevel c 0, t₁) σ₁
      (M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2)
      (M'.turnMultiplicity m (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2)
      (M'.turnWords (M'.soloPairs m c a a 0).1 (M'.soloPairs m c a a 0).2) (M'.circleWords c a)
      (M'.levelShift fun i => -(τ + Pi.single c 1 : Fin r → ℤ) i)
      (M'.levelShift fun i => -τ i) :=
    { config := M'.isConfig_turns (M'.isTurnOn_soloPairs ha ha 0).1
        (M'.isTurnOn_soloPairs ha ha 0).2
      config' := M'.isConfig_circleWords ha
      segment := hσ₁
      words_eq := fun Q hQ _ => by rw [turnWords_soloStart, circleWords, if_neg (ht₁ ▸ hQ)]
      mult_eq := fun _ _ => rfl
      shift_eq := fun x hx hx' => by
        have := M'.levelShift_start_off c (τ + Pi.single c 1) hx hx'
        rw [hsub] at this
        exact this.symm }
  obtain ⟨l₁, hl₁, -⟩ := segmentAt_eq_some.1 hσ₁
  rw [← h.stepLevel_next] at hF₂
  obtain ⟨y, hy⟩ := (M'.exists_smul_start (k := k) ha e₁ hch₂
    (by rw [circleWords, circleWords, if_pos ht₁, if_neg hne, List.append_nil])).2
    (by have := M'.levelShift_start c (τ + Pi.single c 1); rwa [hsub] at this) _
    (F₂ ≫ S'.run.death τ)
    (Or.inr ⟨_, hg _ (List.getElem?_eq_some_iff.1 hl₁).1 (M'.point_end c (Or.inl rfl))⟩)
    (hF₂.isWindowMap.comp (S'.isRun.death_move τ).isWindowMap)
  obtain ⟨z, hz⟩ := (M.exists_smul_start (k := k) ha e₀
    (hch₀ (M.levelShift fun i => -(τ + Pi.single c 1 : Fin r → ℤ) i)
      (M.levelShift fun i => -τ i) fun x hx hx' => by
        have := M.levelShift_start_off c (τ + Pi.single c 1) hx hx'
        rw [hsub] at this
        exact this.symm) hW₀).2
    (by have := M.levelShift_start c (τ + Pi.single c 1); rwa [hsub] at this)
    (S.run.death τ) (F ≫ g' ≫ Ei) (Or.inl (S.isRun.death_move τ))
    (hF.isWindowMap.comp ((hg _ (List.getElem?_eq_some_iff.1 hl).1 hj').isWindowMap.2.comp
      hEi'))
  have k₁ : F₂ ≫ S'.run.death τ = y • g' := hy
  have k₂ : F ≫ g' ≫ inv E = z • S.run.death τ := by
    rw [eEi]
    exact hz
  have key : inv V ≫ S'.run.death τ ≫ inv E = ((ε : k) * (y * z)) • (G ≫ S.run.death τ) := by
    rw [← cancel_epi (S.run.slide 0 τ), Linear.comp_smul, reassoc_of% hG, hε]
    simp only [Linear.smul_comp, Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% k₁, k₂,
      Linear.comp_smul, smul_smul]
  by_cases hw : (ε : k) * (y * z) = 0
  · -- then the death at the new mark vanishes, and with it the cable
    rw [hw, zero_smul, Preadditive.IsIso.comp_left_eq_zero] at key
    have hd : S'.run.death τ = 0 := (cancel_mono (inv E)).1 (key.trans Limits.zero_comp.symm)
    have h₂ : IsDotStep c (τ + Pi.single c 2 + Pi.single c 2) (τ + Pi.single c 2) :=
      ⟨by simp, fun j hj => by simp [hj]⟩
    have h₁ : IsDotStep c (τ + Pi.single c 2) τ := ⟨by simp, fun j hj => by simp [hj]⟩
    obtain ⟨d, hd₂, -⟩ := M'.exists_fullDot_pair (k := k) ha h₂
    obtain ⟨d', hd', -⟩ := M'.exists_fullDot_pair (k := k) ha h₁
    obtain ⟨θ, θ', hsp⟩ := M'.exists_isSplitting_solo k S' h₂ h₁ hd₂ hd'
    have e := hsp.birth_dot
    rw [TurnRun.capPart, hd] at e
    simp only [Limits.comp_zero, Limits.zero_comp] at e
    have hid : 𝟙 (M'.turnObj k (M'.isTurnOn_soloPairs ha ha 0).1
        (M'.isTurnOn_soloPairs ha ha 0).2 (τ + Pi.single c 1)) = 0 := by
      rw [h₁.add_single]
      exact (smul_eq_zero.1 e.symm).resolve_left θ.ne_zero
    refine ⟨0, ?_⟩
    have : E ≫ eqToHom (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1)) = 0 := by
      rw [← Category.comp_id E, hid, Limits.comp_zero, Limits.zero_comp]
    simp only [hEdef, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at this
    rw [this, Limits.comp_zero, Limits.comp_zero, Limits.comp_zero, zero_smul]
  · refine ⟨((ε : k) * (y * z))⁻¹, ?_⟩
    have e : V ≫ G ≫ S.run.death τ ≫ E = ((ε : k) * (y * z))⁻¹ • S'.run.death τ := by
      rw [eq_inv_smul_iff₀ hw, ← Linear.comp_smul, ← Category.assoc G, ← Linear.smul_comp, ← key]
      simp
    have e' := congrArg (fun f => f ≫ eqToHom
      (M'.turnObj_soloPairs_zero ha (τ + Pi.single c 1))) e
    simpa [hEdef, Linear.smul_comp] using e'

end IsMarkTurn

end TangleMarking

end FoamCat

end
