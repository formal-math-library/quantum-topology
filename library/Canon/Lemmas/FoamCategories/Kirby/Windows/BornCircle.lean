/-
The tower of a turn that has just been born is split.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.BirthSplitting
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircleDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.RunDot
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnSeam

/-!
# The circle of a birth of a turn

A turn born in the first segment of its component is a circle in the window of that layer, which
has no other.  A birth, the dot of the circle at the mark and a death give a multiple of the
identity of the window, and two such composites split the tower with a circle value.

## Main results

* `FoamCat.TangleMarking.exists_firstDot_maps`: two successive dots on the window; they do not
  vanish between births and deaths.
* `FoamCat.TangleMarking.TurnRun.exists_isSplitting_birth`: the splitting at the first step.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

namespace TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T) {k : Type}
  [Field k] {m : Fin r → ℕ} {i : Fin r} {A : ℕ}

/-- A move of the shift of one component changes the levels' shifts at its mark alone. -/
theorem levelShift_of_eq_off {τ τ' : Fin r → ℤ} (h : ∀ j, j ≠ i → τ' j = τ j) (j : ℕ) :
    M.levelShift (fun c => -τ' c) j =
      M.levelShift (fun c => -τ c) j + if (M.point i).1 = j then τ i - τ' i else 0 := by
  have e : (fun c => -τ' c) = fun c => -τ c + if c = i then τ i - τ' i else 0 := by
    funext c
    rcases eq_or_ne c i with rfl | hc
    · rw [if_pos rfl]
      ring
    · rw [if_neg hc, h c hc, add_zero]
  rw [e, M.levelShift_add]

/-- **Two successive dots at the mark on the window of a born circle**: they compose to zero,
and do not vanish between nonzero births and deaths. -/
theorem exists_firstDot_maps {hL : 0 < (M.path i).length} {pr : ℕ → Turn r × Turn r}
    (hP : M.IsTurnOn m (pr 1).1 ∧ M.IsTurnOn m (pr 1).2) (hpar : M.IsRunParallel m i pr A)
    {σ : Segment r} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {q₀ q : ℕ → ℤ}
    (h : IsWindowChange u T.layers (cableBase m) (M.path i)[0] σ ν
      (M.turnMultiplicity m (pr 1).1 (pr 1).2) W (M.turnWords (pr 1).1 (pr 1).2) q₀ q)
    {l : TangleLayer r} (hl : T.layers[((M.path i)[0]).1]? = some l) {b c : ℕ}
    (hm : (belowMultiplicities u T.layers (cableBase m) ν ((M.path i)[0]).1).sum = b)
    {w : List PlanarPiece}
    (hw : WordMove (startMultiplicity ((M.path i)[0]).1
      (belowMultiplicities u T.layers (cableBase m) ν ((M.path i)[0]).1)
      (aboveMultiplicities u T.layers (cableBase m) ν (((M.path i)[0]).1 + 1)) σ)
      (M.turnWords (pr 1).1 (pr 1).2 σ.tail ++ M.turnWords (pr 1).1 (pr 1).2 σ.head) w)
    (hcirc : CirclesIn (startMultiplicity ((M.path i)[0]).1
      (belowMultiplicities u T.layers (cableBase m) ν ((M.path i)[0]).1)
      (aboveMultiplicities u T.layers (cableBase m) ν (((M.path i)[0]).1 + 1)) σ)
      (W σ.tail ++ W σ.head) w 1)
    (hfree : ∀ p ∈ layerThrough l (configPieces u T.layers (cableBase m) ν W ((M.path i)[0]).1)
      (configPieces u T.layers (cableBase m) ν W (((M.path i)[0]).1 + 1)), IsCapsCups p.1 p.2)
    {τ₂ τ τ₁ : Fin r → ℤ} (h₂ : IsDotStep i τ₂ τ) (h₁ : IsDotStep i τ τ₁)
    (hb : ∀ q, towerAfter b (configBlock u T.layers (cableBase m)
      (M.turnMultiplicity m (pr 1).1 (pr 1).2) (M.turnWords (pr 1).1 (pr 1).2) q l
      ((M.path i)[0]).1) = c)
    {f : M.turnObj k hP.1 hP.2 τ₂ ⟶ M.turnObj k hP.1 hP.2 τ}
    {f' : M.turnObj k hP.1 hP.2 τ ⟶ M.turnObj k hP.1 hP.2 τ₁}
    (hf : M.IsFirstDot m i (pr 1) A f) (hf' : M.IsFirstDot m i (pr 1) A f') :
    let j := ((M.path i)[0]).1
    let X := fun q => configBlock u T.layers (cableBase m) ν W q l j
    ∃ (g : towerArrow k b _ (hb (M.levelShift fun j => -τ₂ j)) ⟶
          towerArrow k b _ (hb (M.levelShift fun j => -τ j)))
      (g' : towerArrow k b _ (hb (M.levelShift fun j => -τ j)) ⟶
          towerArrow k b _ (hb (M.levelShift fun j => -τ₁ j))),
      IsLift (2 * j) g f ∧ IsLift (2 * j) g' f' ∧ g ≫ g' = 0 ∧
      (∀ q, q j + q (j + 1) = M.levelShift (fun c => -τ₂ c) j +
          M.levelShift (fun c => -τ₂ c) (j + 1) + 1 →
        ∀ (hX : towerAfter b (X q) = c) (a : towerArrow k b (X q) hX ⟶ towerArrow k b _ (hb _))
          (e : towerArrow k b _ (hb _) ⟶ towerArrow k b (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ g ≫ e ≠ 0) ∧
      (∀ q, q j + q (j + 1) = M.levelShift (fun c => -τ₂ c) j +
          M.levelShift (fun c => -τ₂ c) (j + 1) + 3 →
        ∀ (hX : towerAfter b (X q) = c) (a : towerArrow k b (X q) hX ⟶ towerArrow k b _ (hb _))
          (e : towerArrow k b _ (hb _) ⟶ towerArrow k b (X q) hX),
          a ≠ 0 → e ≠ 0 → a ≫ g' ≫ e ≠ 0) := by
  intro j X
  obtain ⟨σ', hσ', -, ht, -⟩ := M.exists_pathSegment i hL
  obtain rfl : σ = σ' := Option.some_injective _ (h.segment.symm.trans hσ')
  obtain ⟨l', hl', hs⟩ := segmentAt_eq_some.1 hσ'
  obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
  have htail : σ.tail = M.point i := ht.trans (M.pathPoint_zero i)
  have hA := hpar.lt 1 one_ne_zero
  rw [List.getD, List.getElem?_eq_getElem hL, Option.getD_some] at hA
  have hend := fun Q hQ => hpar.slidesPlaces_end (k := k) hP hσ' (Q := Q) hQ
  have hst := (M.isConfig_turns hP.1 hP.2).isState
  have hS := fun q => (M.isConfig_turns hP.1 hP.2).towerAfter_stateTower T.isPath
    (base := cableBase m) rfl q
  obtain ⟨hi, -, -⟩ := M.exists_point_strand i
  obtain ⟨y, hy⟩ := M.exists_firstPlace hP (Nat.lt_of_succ_lt (hpar.lt 1 one_ne_zero))
  rw [M.stepLevel_eq hL] at hy
  have key : ∀ (p q q' : ℕ → ℤ), q = bumpShift p (M.point i).1 → q' = bumpShift q (M.point i).1 →
      ∀ (g : towerArrow k u.length (stateTower T.layers (cableBase m)
            (M.turnMultiplicity m (pr 1).1 (pr 1).2) (configPieces u T.layers (cableBase m)
              (M.turnMultiplicity m (pr 1).1 (pr 1).2) (M.turnWords (pr 1).1 (pr 1).2)) p)
              (hS p) ⟶ towerArrow k u.length _ (hS q))
        (g' : towerArrow k u.length _ (hS q) ⟶ towerArrow k u.length _ (hS q')),
      IsPointDot (2 * (M.point i).1) (Sum.map Fin.val Fin.val y) g →
      IsPointDot (2 * (M.point i).1) (Sum.map Fin.val Fin.val y) g' →
      ∃ (G : towerArrow k b _ (hb p) ⟶ towerArrow k b _ (hb q))
        (G' : towerArrow k b _ (hb q) ⟶ towerArrow k b _ (hb q')),
        IsLift (2 * j) G g ∧ IsLift (2 * j) G' g' ∧ G ≫ G' = 0 ∧
        (∀ q₁, q₁ j + q₁ (j + 1) = p j + p (j + 1) + 1 → ∀ (hX : towerAfter b (X q₁) = c)
          (a : towerArrow k b (X q₁) hX ⟶ towerArrow k b _ (hb _))
          (e : towerArrow k b _ (hb _) ⟶ towerArrow k b (X q₁) hX),
            a ≠ 0 → e ≠ 0 → a ≫ G ≫ e ≠ 0) ∧
        (∀ q₁, q₁ j + q₁ (j + 1) = p j + p (j + 1) + 3 → ∀ (hX : towerAfter b (X q₁) = c)
          (a : towerArrow k b (X q₁) hX ⟶ towerArrow k b _ (hb _))
          (e : towerArrow k b _ (hb _) ⟶ towerArrow k b (X q₁) hX),
            a ≠ 0 → e ≠ 0 → a ≫ G' ≫ e ≠ 0) := by
    rintro p q q' rfl rfl g g' hg hg'
    obtain ⟨g₀, hg₀⟩ := exists_isLevelDot (k := k) (hS := hS p) (hS' := hS _) hst rfl hi y
    obtain ⟨g₁, hg₁⟩ := exists_isLevelDot (k := k) (hS := hS (bumpShift p (M.point i).1))
      (hS' := hS _) hst rfl hi y
    rw [hg.eq hg₀.isPointDot, hg'.eq hg₁.isPointDot]
    clear hg hg' g g'
    rw [hy] at hg₀ hg₁
    revert g₀ g₁
    rw [← htail]
    rcases ((isEnd_layerSegments hs).1 σ.tail).1 (Or.inl rfl) with ⟨eT, -⟩ | ⟨eT, -⟩
    · -- the mark below the layer
      rw [eT, decide_eq_true rfl]
      intro g₀ hg₀ g₁ hg₁
      obtain ⟨S, hmem, hS'⟩ := exists_seam_below (k := k) T.isPath hst hl hs
        (Nat.lt_of_succ_lt hA) hA (Nat.succ_ne_self A).symm hend (Or.inl eT)
      obtain ⟨x, hx, ex⟩ := hmem σ.tail A (Or.inl rfl) eT (Or.inl rfl)
      rw [ex] at hg₀ hg₁
      exact h.exists_blockDots_ne_zero_below T.isPath hl hm hw hcirc hfree rfl S hS' hx
        (hb _) (hb _) (hb _) hg₀ hg₁
    · -- the mark above it
      rw [eT, decide_eq_false (show ¬ j + 1 = j by omega)]
      intro g₀ hg₀ g₁ hg₁
      obtain ⟨x, -, ex, -, -⟩ := (exists_junctionPlace (u := u) (base := cableBase m)
        (μ := M.turnMultiplicity m (pr 1).1 (pr 1).2) hl hs (Or.inl rfl)
        (Nat.lt_of_succ_lt hA)).2 eT
      rw [ex] at hg₀ hg₁
      refine h.exists_blockDots_ne_zero_above hl hm rfl
        (fun z hz q₁ s s' hq hb₁ hA₁ hU hU' h₀ h₁ a e ha he => ?_) (hb _) (hb _) (hb _) hg₀ hg₁
      rcases ((isEnd_layerSegments hs).1 σ.head).1 (Or.inr rfl) with ⟨eH, -⟩ | ⟨eH, -⟩
      · obtain ⟨S, hmem, hS'⟩ := exists_seam_below (k := k) T.isPath hst hl hs
          (Nat.lt_of_succ_lt hA) hA (Nat.succ_ne_self A).symm hend (Or.inr eH)
        obtain ⟨x', hx', ex'⟩ := hmem σ.head A (Or.inr rfl) eH (Or.inl rfl)
        have hd := slidesPlaces_segment (k := k)
          (ν := fun s => M.turnMultiplicity m (pr 1).1 (pr 1).2 (j, s))
          (fun s hs => length_layerParallels (segmentCount_eq l j ▸ hs)) hs
          (Nat.lt_of_succ_lt hA)
        have hwid : ((bottomSlots l).map fun s => M.turnMultiplicity m (pr 1).1 (pr 1).2 (j, s)).sum
            = (sideTops (configPieces u T.layers (cableBase m)
              (M.turnMultiplicity m (pr 1).1 (pr 1).2) (M.turnWords (pr 1).1 (pr 1).2) j)).sum := by
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
          rw [(hst.layerSides hj).tops_eq]
        rw [endPlace_eq (μ := M.turnMultiplicity m (pr 1).1 (pr 1).2) (base := cableBase m)
            T.isPath hl hs (Or.inl rfl),
          endPlace_eq (μ := M.turnMultiplicity m (pr 1).1 (pr 1).2) (base := cableBase m)
            T.isPath hl hs (Or.inr rfl),
          decide_eq_false (show σ.tail.1 ≠ j by omega), decide_eq_true eH, ex, ex', Sum.swap_inl,
          Sum.swap_inr, hwid, ← hz] at hd
        exact h.birth_passedDot_death_ne_zero T.isPath hl hm hw hcirc hfree S hS' hq hx' z hd.symm
          hA₁ hU hU' ha he
      · obtain ⟨S, hmem, hS'⟩ := exists_seam_above (k := k) T.isPath hst hl hs
          (Nat.lt_of_succ_lt hA) hA (Nat.succ_ne_self A).symm hend eT eH
        obtain ⟨x', hx', ex'⟩ := hmem σ.tail A (Or.inl rfl) (Or.inl rfl)
        obtain rfl : x = x' := Sum.inl_injective (ex.symm.trans ex')
        exact h.birth_upperDot_death_ne_zero T.isPath hl hm hw hcirc hfree eT eH S hS' hq z
          (hz ▸ hx') hA₁ hU hU' ha he
  unfold IsFirstDot at hf hf'
  rw [M.stepLevel_eq hL, ← hy] at hf hf'
  exact key _ _ _ (M.levelShift_bump h₂) (M.levelShift_bump h₁) f f' hf hf'

namespace TurnRun

variable {M} {pr : ℕ → Turn r × Turn r} {hp : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2}
  {F : M.TurnRun k m i pr hp}

variable (k) in
/-- Objects at equal shifts. -/
theorem turnObj_congr (hP : ∀ n, M.IsTurnOn m (pr n).1 ∧ M.IsTurnOn m (pr n).2) (n : ℕ)
    {τ τ' : Fin r → ℤ} (e : τ = τ') :
    M.turnObj k (hP n).1 (hP n).2 τ = M.turnObj k (hP n).1 (hP n).2 τ' := by
  rw [e]

theorem IsRun.death_move_congr (hF : F.IsRun) {τ τ' : Fin r → ℤ} (e : τ + Pi.single i 1 = τ') :
    IsStageMove (2 * M.stepLevel i 0) _ _ (M.towerAfter_turnTower (hp 1).1 (hp 1).2 τ)
      (M.towerAfter_turnTower (hp 0).1 (hp 0).2 τ')
      (F.death τ ≫ eqToHom (turnObj_congr k hp 0 e) :
        M.turnObj k (hp 1).1 (hp 1).2 τ ⟶ M.turnObj k (hp 0).1 (hp 0).2 τ') := by
  subst e
  simpa using hF.death_move τ

/-- **The tower after a birth is split** by the births and deaths with the dot of the circle at
the mark. -/
theorem IsRun.exists_isSplitting_birth (hF : F.IsRun) {hL : 0 < (M.path i).length}
    (hstep : M.IsTurnStepData m i 0 hL (pr 0) (pr 1))
    (hfree : ∀ t, t = (pr 0).1 ∨ t = (pr 0).2 →
      t.comp = i ∧ t.reach = 0 ∨ t.reach = 0 ∨ t.reach = (M.path t.comp).length)
    (hpar : M.IsRunParallel m i pr A)
    {τ₂ τ τ₁ : Fin r → ℤ} (h₂ : IsDotStep i τ₂ τ) (h₁ : IsDotStep i τ τ₁)
    (e₁ : τ₁ + Pi.single i 1 = τ - Pi.single i 1) (e₂ : τ + Pi.single i 1 = τ₂ - Pi.single i 1)
    {f : M.turnObj k (hp 1).1 (hp 1).2 τ₂ ⟶ M.turnObj k (hp 1).1 (hp 1).2 τ}
    {f' : M.turnObj k (hp 1).1 (hp 1).2 τ ⟶ M.turnObj k (hp 1).1 (hp 1).2 τ₁}
    (hf : M.IsFirstDot m i (pr 1) A f) (hf' : M.IsFirstDot m i (pr 1) A f') :
    ∃ θ θ' : kˣ, ∀ c c' : kˣ, IsSplitting ((c : k) * θ) (F.birth τ)
      (F.birth τ₂ ≫ ((c' : k) • f))
      (((c : k) • f') ≫ F.death τ₁ ≫ eqToHom (turnObj_congr k hp 0 e₁))
      (((c : k) * θ / ((c' : k) * θ')) • (F.death τ ≫ eqToHom (turnObj_congr k hp 0 e₂))) := by
  have hA := Nat.lt_of_succ_lt (hpar.lt 1 one_ne_zero)
  obtain ⟨σ, hch, w, hw, hcirc⟩ := hstep
  rw [if_pos rfl] at hcirc
  obtain ⟨l, hl, -⟩ := segmentAt_eq_some.1 (hch 0 0 fun _ _ _ => rfl).segment
  have hfr := M.isCapsCups_step (hp 0).1 (hp 0).2 hL hl hfree
  have hs0 := M.stepLevel_eq hL
  have hmark : (M.point i).1 = ((M.path i)[0]).1 ∨ (M.point i).1 = ((M.path i)[0]).1 + 1 :=
    (M.path_layer i hL).2 (Or.inl rfl)
  have hout : ∀ {σ₁ σ₂ : Fin r → ℤ}, (∀ j, j ≠ i → σ₂ j = σ₁ j) →
      ∀ j, j ≠ ((M.path i)[0]).1 → j ≠ ((M.path i)[0]).1 + 1 →
        M.levelShift (fun c => -σ₁ c) j = M.levelShift (fun c => -σ₂ c) j := by
    intro σ₁ σ₂ h j hj hj'
    rw [M.levelShift_of_eq_off h j, if_neg (by omega), add_zero]
  have hblk : ∀ q, towerAfter (belowMultiplicities u T.layers (cableBase m)
        (M.turnMultiplicity m (pr 0).1 (pr 0).2) ((M.path i)[0]).1).sum
      (configBlock u T.layers (cableBase m) (M.turnMultiplicity m (pr 0).1 (pr 0).2)
        (M.turnWords (pr 0).1 (pr 0).2) q l ((M.path i)[0]).1) =
      (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m (pr 0).1 (pr 0).2)
        (((M.path i)[0]).1 + 1)).sum ∧ towerAfter (belowMultiplicities u T.layers (cableBase m)
        (M.turnMultiplicity m (pr 0).1 (pr 0).2) ((M.path i)[0]).1).sum
      (configBlock u T.layers (cableBase m) (M.turnMultiplicity m (pr 1).1 (pr 1).2)
        (M.turnWords (pr 1).1 (pr 1).2) q l ((M.path i)[0]).1) =
      (aboveMultiplicities u T.layers (cableBase m) (M.turnMultiplicity m (pr 0).1 (pr 0).2)
        (((M.path i)[0]).1 + 1)).sum := fun q => by
    obtain ⟨_, _, -, -, -, -, h, h'⟩ := (hch q q fun _ _ _ => rfl).exists_window rfl hl
    exact ⟨h, h'⟩
  have hb := fun q => (hblk q).1
  have hb' := fun q => (hblk q).2
  have hout₀ : ∀ (σ₀ : Fin r → ℤ) (d : ℤ) j, j ≠ i → (σ₀ + Pi.single i d : Fin r → ℤ) j = σ₀ j :=
    fun σ₀ d j hj => by simp [hj]
  have hout₁ : ∀ (σ₀ : Fin r → ℤ) (d : ℤ) j, j ≠ i → (σ₀ - Pi.single i d : Fin r → ℤ) j = σ₀ j :=
    fun σ₀ d j hj => by simp [hj]
  have hsum : ∀ {σ₁ σ₂ : Fin r → ℤ}, (∀ j, j ≠ i → σ₂ j = σ₁ j) →
      M.levelShift (fun c => -σ₂ c) ((M.path i)[0]).1 +
          M.levelShift (fun c => -σ₂ c) (((M.path i)[0]).1 + 1) =
        M.levelShift (fun c => -σ₁ c) ((M.path i)[0]).1 +
          M.levelShift (fun c => -σ₁ c) (((M.path i)[0]).1 + 1) + (σ₁ i - σ₂ i) := by
    intro σ₁ σ₂ h
    rw [M.levelShift_of_eq_off h, M.levelShift_of_eq_off h]
    rcases hmark with e | e
    · rw [if_pos e, if_neg (by omega)]
      ring
    · rw [if_neg (by omega), if_pos e]
      ring
  -- the maps of the window
  have hc := hch (M.levelShift fun c => -((τ - Pi.single i 1 : Fin r → ℤ) c))
    (M.levelShift fun c => -τ c)
    fun j => hout (fun c hc => (hout₁ τ 1 c hc).symm) j
  have hc₂ := hch (M.levelShift fun c => -((τ₂ - Pi.single i 1 : Fin r → ℤ) c))
    (M.levelShift fun c => -τ₂ c)
    fun j => hout (fun c hc => (hout₁ τ₂ 1 c hc).symm) j
  have hc₁ := (hch (M.levelShift fun c => -((τ - Pi.single i 1 : Fin r → ℤ) c))
    (M.levelShift fun c => -τ₁ c)
    fun j => hout (fun c hc => by rw [hout₁ τ 1 c hc, h₁.other c hc]) j).symm
  have hc₀ := (hch (M.levelShift fun c => -((τ₂ - Pi.single i 1 : Fin r → ℤ) c))
    (M.levelShift fun c => -τ c)
    fun j => hout (fun c hc => by rw [hout₁ τ₂ 1 c hc, h₂.other c hc]) j).symm
  have hm' := congrArg List.sum hc.outside_eq.1
  have hbm := hF.birth_move
  have hdm := fun {σ₁ σ₂ : Fin r → ℤ} (e : σ₁ + Pi.single i 1 = σ₂) => hF.death_move_congr e
  rw [hs0] at hbm hdm
  obtain ⟨a, ha, hA'⟩ := (hbm τ).exists_configLift hc rfl hl rfl (hb _) (hb' _)
  obtain ⟨a₂, ha₂, hA₂⟩ := (hbm τ₂).exists_configLift hc₂ rfl hl rfl (hb _) (hb' _)
  obtain ⟨e, he, hE⟩ := (hdm e₁).exists_configLift hc₁ rfl hl hm'.symm
    (hb' _) (hb _)
  obtain ⟨d, hd, hD⟩ := (hdm e₂).exists_configLift hc₀ rfl hl hm'.symm
    (hb' _) (hb _)
  obtain ⟨g, g', hG, hG', hgg, hng, hng'⟩ := M.exists_firstDot_maps (hp 1) hpar hc hl rfl hw
    hcirc hfr h₂ h₁ hb' hf hf'
  obtain ⟨θ, hθ⟩ := exists_eq_smul_id_configBlock T.isPath hc hl rfl (hb _) hfr (a ≫ g' ≫ e)
  obtain ⟨θ', hθ'⟩ := exists_eq_smul_id_configBlock T.isPath hc₂ hl rfl (hb _) hfr (a₂ ≫ g ≫ d)
  have hv : a ≫ g' ≫ e ≠ 0 := by
    refine hng' _ ?_ _ a e ha he
    rw [hsum (hout₁ τ 1), hsum (σ₁ := τ₂) (σ₂ := τ) fun j hj => h₂.other j hj]
    have := h₂.self
    simp
    omega
  have hv' : a₂ ≫ g ≫ d ≠ 0 := by
    refine hng _ ?_ _ a₂ d ha₂ hd
    rw [hsum (hout₁ τ₂ 1)]
    simp
  have hne : θ ≠ 0 := fun h => hv (by rw [hθ, h, zero_smul])
  have hne' : θ' ≠ 0 := fun h => hv' (by rw [hθ', h, zero_smul])
  refine ⟨Units.mk0 θ hne, Units.mk0 θ' hne', fun c c' => ?_⟩
  simp only [Units.val_mk0]
  refine hc.isSplitting_birth T.isPath hl rfl hw hcirc hfr ?_ ?_ (mul_ne_zero c.ne_zero hne)
    hA' hA₂ (hG.smul (c' : k)) (hG'.smul (c : k)) hE (hD.smul _) ?_ ?_ ?_
  · refine (hsum (hout₁ τ 1)).trans ?_
    simp
  · have := hsum (σ₁ := τ) (σ₂ := (τ₂ - Pi.single i 1 : Fin r → ℤ))
      fun j hj => by rw [← e₂]; exact hout₀ τ 1 j hj
    have e : (τ₂ - Pi.single i 1 : Fin r → ℤ) i = τ i + 1 := by rw [← e₂]; simp
    rw [e] at this
    simp only [List.get_eq_getElem]
    omega
  · simp [hgg]
  · rw [Linear.smul_comp, Linear.comp_smul, hθ, smul_smul]
  · rw [Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Linear.comp_smul, hθ', smul_smul,
      smul_smul]
    congr 1
    field_simp

end TurnRun

end TangleMarking

end FoamCat

end
