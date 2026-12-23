/-
The sign of the composite there and back at a square face.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CycleStepMirror
import Canon.Lemmas.LinkPoly.FoamEvaluation.SquareFaceRelation

/-!
# The sign at a square face

For three pigments the foam from two circles to the web with the square face, followed by the foam
back, is minus the identity on the colourings of the circles: relation (7) of Khovanov's
Proposition 9 with its sign.  In the web with the square face two pigments part at the corners of
the middle square, and there only in one order, so the two steps have the same circles and the
sign is that of the monochrome sphere and of the parted pairs.

* `GlFoam.SquareFace.term_eq`: one coloured term.
* `GlFoam.SquareFace.roundTrip_eq_neg_one`: the relation.
-/

namespace GlFoam

namespace SquareFace

open Witness FoamBetween LinkPoly.FoamEvaluation PlaneWeb

/-- The two pairs of corners of the middle square: a split and the merge joined to it by a side
of thickness two. -/
noncomputable def cornerPair : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) :=
  ![(facePoint 2, facePoint 1), (facePoint 4, facePoint 7)]

/-- The pairs of pigments that part in positive order at these corners. -/
def IsCornerOrder (a b s i j : Fin 3) (m : Fin 2) : Prop :=
  j = s ∧ i = ![a, b] m

instance (a b s i j : Fin 3) (m : Fin 2) : Decidable (IsCornerOrder a b s i j m) :=
  inferInstanceAs (Decidable (_ ∧ _))

open Classical in
/-- The references of two pigments at the coloured square face. -/
noncomputable def faceRefs (a b s i j : Fin 3) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Finset.univ.filter fun m => IsCornerOrder a b s i j m).image cornerPair

/-- The two pairs differ in both ends. -/
theorem cornerPair_injective :
    Function.Injective (fun m => (cornerPair m).1) ∧
      Function.Injective fun m => (cornerPair m).2 := by
  have e₁ : ∀ m, (cornerPair m).1 = facePoint (![2, 4] m) := fun m => by fin_cases m <;> rfl
  have e₂ : ∀ m, (cornerPair m).2 = facePoint (![1, 7] m) := fun m => by fin_cases m <;> rfl
  constructor <;> intro m n h
  · exact (by decide : Function.Injective (![2, 4] : Fin 2 → Fin 8))
      (facePoint_injective (by simpa only [e₁] using h))
  · exact (by decide : Function.Injective (![1, 7] : Fin 2 → Fin 8))
      (facePoint_injective (by simpa only [e₂] using h))

/-- They are as many as the orders at the two corners. -/
theorem card_faceRefs (a b s i j : Fin 3) :
    (faceRefs a b s i j).card = (Finset.univ.filter fun m => IsCornerOrder a b s i j m).card := by
  classical
  rw [faceRefs, Finset.card_image_of_injective _ fun m n h =>
    cornerPair_injective.1 (congrArg Prod.fst h)]

/-- The three segments at a corner at which two leave. -/
theorem faceSplit_cases : ∀ x y w : Fin 10, faceHead x = faceTail y → faceTail w = faceTail y →
    y ≠ w → (x = 1 ∧ (y = 2 ∧ w = 8 ∨ y = 8 ∧ w = 2)) ∨
      (x = 7 ∧ (y = 4 ∧ w = 9 ∨ y = 9 ∧ w = 4)) := by
  decide

/-- The three segments at a corner at which two arrive. -/
theorem faceMerge_cases : ∀ x y w : Fin 10, faceTail x = faceHead y → faceHead w = faceHead y →
    y ≠ w → (x = 1 ∧ (y = 0 ∧ w = 9 ∨ y = 9 ∧ w = 0)) ∨
      (x = 7 ∧ (y = 6 ∧ w = 8 ∨ y = 8 ∧ w = 6)) := by
  decide

/-- The orders of turning at the four corners. -/
theorem faceTurns :
    (TurnsLeft (facePoint 1 - facePoint 2) (facePoint 7 - facePoint 2) (facePoint 3 - facePoint 2) ∧
      ¬ TurnsLeft (facePoint 1 - facePoint 2) (facePoint 3 - facePoint 2)
        (facePoint 7 - facePoint 2)) ∧
    (TurnsLeft (facePoint 7 - facePoint 4) (facePoint 1 - facePoint 4) (facePoint 5 - facePoint 4) ∧
      ¬ TurnsLeft (facePoint 7 - facePoint 4) (facePoint 5 - facePoint 4)
        (facePoint 1 - facePoint 4)) ∧
    (TurnsLeft (facePoint 2 - facePoint 1) (facePoint 0 - facePoint 1) (facePoint 4 - facePoint 1) ∧
      ¬ TurnsLeft (facePoint 2 - facePoint 1) (facePoint 4 - facePoint 1)
        (facePoint 0 - facePoint 1)) ∧
    (TurnsLeft (facePoint 4 - facePoint 7) (facePoint 6 - facePoint 7) (facePoint 2 - facePoint 7) ∧
      ¬ TurnsLeft (facePoint 4 - facePoint 7) (facePoint 2 - facePoint 7)
        (facePoint 6 - facePoint 7)) := by
  simp [TurnsLeft, det2, facePoint]
  norm_num

/-- **The crossings of a web on the square face.**  Positive arcs go up at the splits and down at
the merges, for one order of the pigments at each. -/
theorem crossings_squareFace (γ : Fin 10 → Finset (Fin 3)) (i j : Fin 3) (p : ℝ × ℝ) :
    (p ∈ squareFace.upCrossings γ i j ↔
        ∃ m, (i ∈ γ (![2, 4] m) ∧ j ∈ γ (![8, 9] m)) ∧ (cornerPair m).1 = p) ∧
      (p ∈ squareFace.downCrossings γ i j ↔
        ∃ m, (i ∈ γ (![0, 6] m) ∧ j ∈ γ (![9, 8] m)) ∧ (cornerPair m).2 = p) := by
  obtain ⟨⟨u₂, n₂⟩, ⟨u₄, n₄⟩, ⟨u₁, n₁⟩, u₇, n₇⟩ := faceTurns
  constructor
  · constructor
    · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
      change Fin 10 at x y w
      change facePoint (faceHead x) = p at hx
      change facePoint (faceTail y) = p at hy
      change facePoint (faceTail w) = p at hw
      simp only [Bool.false_eq_true, if_false] at ht
      have hyw : y ≠ w := fun e => not_turnsLeft_self _ _ (e ▸ ht)
      rcases faceSplit_cases x y w (facePoint_injective (hx.trans hy.symm))
          (facePoint_injective (hw.trans hy.symm)) hyw with
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      all_goals subst hy
      · exact ⟨0, ⟨hi, hj⟩, rfl⟩
      · exact absurd ht n₂
      · exact ⟨1, ⟨hi, hj⟩, rfl⟩
      · exact absurd ht n₄
    · rintro ⟨m, ⟨hi, hj⟩, rfl⟩
      fin_cases m
      · exact ⟨(1 : Fin 10), (2 : Fin 10), (8 : Fin 10), rfl, rfl, rfl, hi, hj, u₂⟩
      · exact ⟨(7 : Fin 10), (4 : Fin 10), (9 : Fin 10), rfl, rfl, rfl, hi, hj, u₄⟩
  · constructor
    · rintro ⟨x, y, w, hx, hy, hw, hi, hj, ht⟩
      change Fin 10 at x y w
      change facePoint (faceTail x) = p at hx
      change facePoint (faceHead y) = p at hy
      change facePoint (faceHead w) = p at hw
      simp only [if_true] at ht
      have hyw : y ≠ w := fun e => not_turnsLeft_self _ _ (e ▸ ht)
      rcases faceMerge_cases x y w (facePoint_injective (hx.trans hy.symm))
          (facePoint_injective (hw.trans hy.symm)) hyw with
        ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      all_goals subst hy
      · exact ⟨0, ⟨hi, hj⟩, rfl⟩
      · exact absurd ht n₁
      · exact ⟨1, ⟨hi, hj⟩, rfl⟩
      · exact absurd ht n₇
    · rintro ⟨m, ⟨hi, hj⟩, rfl⟩
      fin_cases m
      · exact ⟨(1 : Fin 10), (0 : Fin 10), (9 : Fin 10), rfl, rfl, rfl, hi, hj, u₁⟩
      · exact ⟨(7 : Fin 10), (6 : Fin 10), (8 : Fin 10), rfl, rfl, rfl, hi, hj, u₇⟩

/-- The crossings of the coloured square face. -/
theorem crossings_faceColour (a b s i j : Fin 3) (p : ℝ × ℝ) :
    (p ∈ squareFace.upCrossings (faceColour a b s) i j ↔
        ∃ m, IsCornerOrder a b s i j m ∧ (cornerPair m).1 = p) ∧
      (p ∈ squareFace.downCrossings (faceColour a b s) i j ↔
        ∃ m, IsCornerOrder a b s i j m ∧ (cornerPair m).2 = p) := by
  rw [(crossings_squareFace (faceColour a b s) i j p).1,
    (crossings_squareFace (faceColour a b s) i j p).2]
  constructor <;> refine exists_congr fun m => and_congr_left' ?_ <;> fin_cases m <;>
    simp [IsCornerOrder, faceColour, and_comm]

/-- A pair of `faceRefs`. -/
theorem mem_faceRefs {a b s i j : Fin 3} {r : (ℝ × ℝ) × (ℝ × ℝ)} :
    r ∈ faceRefs a b s i j ↔ ∃ m, IsCornerOrder a b s i j m ∧ cornerPair m = r := by
  classical
  simp [faceRefs]

/-- The references are these crossings. -/
theorem isLevelReference_faceRefs (a b s i j : Fin 3) :
    IsLevelReference (faceRefs a b s i j) (squareFace.upCrossings (faceColour a b s) i j)
      (squareFace.downCrossings (faceColour a b s) i j) := by
  classical
  refine ⟨?_, ?_, fun p => ?_, fun p => ?_⟩
  · simp only [faceRefs, Finset.coe_image]
    rintro _ ⟨m, -, rfl⟩ _ ⟨n, -, rfl⟩ h
    rw [cornerPair_injective.1 h]
  · simp only [faceRefs, Finset.coe_image]
    rintro _ ⟨m, -, rfl⟩ _ ⟨n, -, rfl⟩ h
    rw [cornerPair_injective.2 h]
  · rw [(crossings_faceColour a b s i j p).1]
    exact ⟨fun ⟨m, hm, e⟩ => ⟨_, mem_faceRefs.2 ⟨m, hm, rfl⟩, e⟩, fun ⟨r, hr, e⟩ => by
      obtain ⟨m, hm, rfl⟩ := mem_faceRefs.1 hr
      exact ⟨m, hm, e⟩⟩
  · rw [(crossings_faceColour a b s i j p).2]
    exact ⟨fun ⟨m, hm, e⟩ => ⟨_, mem_faceRefs.2 ⟨m, hm, rfl⟩, e⟩, fun ⟨r, hr, e⟩ => by
      obtain ⟨m, hm, rfl⟩ := mem_faceRefs.1 hr
      exact ⟨m, hm, e⟩⟩

/-- At two circles nothing crosses. -/
theorem crossings_twoSquares {N : ℕ} (γ : Fin twoSquares.numEdges → Finset (Fin N)) (i j : Fin N) :
    twoSquares.upCrossings γ i j = ∅ ∧ twoSquares.downCrossings γ i j = ∅ := by
  have key : ∀ y w : Fin 8,
      (faceTail (Fin.castAdd 2 y) = faceTail (Fin.castAdd 2 w) → y = w) ∧
      (faceHead (Fin.castAdd 2 y) = faceHead (Fin.castAdd 2 w) → y = w) := by
    decide
  constructor <;> refine Set.eq_empty_iff_forall_notMem.2 ?_
  · rintro p ⟨x, y, w, -, hy, hw, -, -, ht⟩
    obtain rfl : y = w := (key y w).1 (facePoint_injective (hy.trans hw.symm))
    simp only [Bool.false_eq_true, if_false] at ht
    exact not_turnsLeft_self _ _ ht
  · rintro p ⟨x, y, w, -, hy, hw, -, -, ht⟩
    obtain rfl : y = w := (key y w).2 (facePoint_injective (hy.trans hw.symm))
    simp only [if_true] at ht
    exact not_turnsLeft_self _ _ ht

/-- Data with the given references and the numbers of circles. -/
noncomputable def webData {N : ℕ} (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N))
    (R : Fin N → Fin N → Finset ((ℝ × ℝ) × (ℝ × ℝ))) : LevelData N where
  refs := R
  mono i := Γ.circlesOf (Finset.univ.filter fun e => i ∈ γ e)
  bi i j := Γ.circlesOf (Finset.univ.filter fun e => ¬ (i ∈ γ e ↔ j ∈ γ e))

/-- These data have the parity of the circles. -/
theorem hasParity_webData {N : ℕ} (Γ : PlaneWeb) (γ : Fin Γ.numEdges → Finset (Fin N))
    (R : Fin N → Fin N → Finset ((ℝ × ℝ) × (ℝ × ℝ))) : (webData Γ γ R).HasParity γ :=
  ⟨fun _ => Even.add_self _, fun _ _ _ => Even.add_self _⟩

/-- The data at the two circles fit. -/
theorem fits_twoSquares {N : ℕ} (γ : Fin twoSquares.numEdges → Finset (Fin N)) :
    (webData twoSquares γ fun _ _ => ∅).Fits γ := by
  refine ⟨fun i j _ => ?_, hasParity_webData _ _ _⟩
  rw [(crossings_twoSquares γ i j).1, (crossings_twoSquares γ i j).2]
  exact SlabFoam.isLevelReference_empty

/-- The data at the square face fit. -/
theorem fits_squareFace (a b s : Fin 3) :
    (webData squareFace (faceColour a b s) (faceRefs a b s)).Fits (Γ := squareFace)
      (faceColour a b s) :=
  ⟨fun i j _ => isLevelReference_faceRefs a b s i j, hasParity_webData _ _ _⟩

variable {left : Bool} (k : IsCycleStep twoSquares squareFace 1 cycle left)

/-- A membrane pigment fixes the colouring of the square face. -/
theorem topPigments_eq_faceColour (c : Colouring 3 k.foam) {a b s : Fin 3}
    (hc : (k.slab 1).bottomPigments c = sideColour a b) (hs : c.1 k.membraneFacet = {s})
    (hsa : s ≠ a) (hsb : s ≠ b) : (k.slab 1).topPigments c = faceColour a b s := by
  obtain ⟨c', hb, ht, hm⟩ := k.exists_colouring 1 (hc ▸ (k.slab 1).isColouring_bottomPigments c)
    (isColouring_faceColour hsa hsb) (Finset.card_singleton s) (isPigmentStep_faceColour hsa hsb)
  rw [k.colouring_eq_of_bottom 1 (hc.trans hb.symm) (hs.trans hm.symm), ht]

/-- The two exits of the step. -/
theorem hasExits_squareFace : HasExits twoSquares squareFace cycle ∧
    HasExits squareFace twoSquares (cycle ∘ Fin.rev) := by
  refine ⟨⟨⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, Or.inl ?_⟩⟩, ⟨1, ?_⟩, ⟨1, ?_⟩, ⟨1, Or.inr ?_⟩⟩
  all_goals
    simp only [PlaneWeb.netFlow, twoSquares, squareFace, cycle, Function.comp_apply,
      facePoint_injective.eq_iff]
    decide +kernel

/-- At the ends of a pair the pigments part in the square face. -/
theorem parted_coloursAt_cornerPair {a b s i j : Fin 3} (hij : i ≠ j) {m : Fin 2}
    (h : IsCornerOrder a b s i j m) :
    Parted (squareFace.coloursAt (faceColour a b s) (cornerPair m).1) i j ∧
      Parted (squareFace.coloursAt (faceColour a b s) (cornerPair m).2) i j := by
  obtain ⟨rfl, rfl⟩ := h
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  all_goals simp only [Matrix.cons_val] at hij ⊢
  · exact ⟨⟨⟨_, ⟨(2 : Fin 10), Or.inl rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij.symm]⟩,
      _, ⟨(8 : Fin 10), Or.inl rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij]⟩,
      ⟨_, ⟨(0 : Fin 10), Or.inr rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij.symm]⟩,
      _, ⟨(9 : Fin 10), Or.inr rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij]⟩
  · exact ⟨⟨⟨_, ⟨(4 : Fin 10), Or.inl rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij.symm]⟩,
      _, ⟨(9 : Fin 10), Or.inl rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij]⟩,
      ⟨_, ⟨(6 : Fin 10), Or.inr rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij.symm]⟩,
      _, ⟨(8 : Fin 10), Or.inr rfl, rfl⟩, by simp [faceColour], by simp [faceColour, hij]⟩

/-- Between the ends of a pair the pigments part along the middle square. -/
theorem parted_rimColours_cornerPair {a b s i j : Fin 3} (hij : i ≠ j) {m : Fin 2}
    (h : IsCornerOrder a b s i j m) :
    Parted (rimColours cycle (Γ := twoSquares) (Γ' := squareFace) (sideColour a b)
      (faceColour a b s) {s} (cornerPair m).1 (cornerPair m).2) i j := by
  obtain ⟨rfl, rfl⟩ := h
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  all_goals simp only [Matrix.cons_val] at hij ⊢
  · exact ⟨⟨{a}, Or.inl ⟨(1 : Fin 8), Sym2.eq_swap, rfl⟩, by simp, by simpa using hij.symm⟩,
      ⟨{j}, Or.inr (Or.inr ⟨⟨(0 : Fin 4), Sym2.eq_swap⟩, rfl⟩), by simp, by simpa using hij⟩⟩
  · exact ⟨⟨{b}, Or.inl ⟨(7 : Fin 8), Sym2.eq_swap, rfl⟩, by simp, by simpa using hij.symm⟩,
      ⟨{j}, Or.inr (Or.inr ⟨⟨(2 : Fin 4), Sym2.eq_swap⟩, rfl⟩), by simp, by simpa using hij⟩⟩

/-- The two steps have as many circles. -/
theorem openCircleCount_eq (c : Colouring 3 k.foam) (c' : Colouring 3 k.symm.foam) {a b s : Fin 3}
    (hb : (k.slab 1).bottomPigments c = sideColour a b)
    (ht : (k.slab 1).topPigments c = faceColour a b s) (hm : c.1 k.membraneFacet = {s})
    (hb' : (k.symm.slab 1).bottomPigments c' = (k.slab 1).topPigments c)
    (ht' : (k.symm.slab 1).topPigments c' = (k.slab 1).bottomPigments c)
    {i j : Fin 3} (hij : i ≠ j) :
    c.openCircleCount i j ∅ (faceRefs a b s i j) =
      c'.openCircleCount i j (faceRefs a b s i j) ∅ := by
  have hγ : twoSquares.IsColouring (sideColour a b) := hb ▸ (k.slab 1).isColouring_bottomPigments c
  have hγ' : squareFace.IsColouring (faceColour a b s) := ht ▸ (k.slab 1).isColouring_topPigments c
  have hf := hasIntegralSplitting_twoSquares.isFillable hγ
  have hf' := hasIntegralSplitting_squareFace.isFillable hγ'
  have href := isLevelReference_faceRefs a b s i j
  obtain ⟨z₁, z₂⟩ := crossings_twoSquares (sideColour a b) i j
  have hz : IsLevelReference (∅ : Finset ((ℝ × ℝ) × (ℝ × ℝ)))
      (twoSquares.upCrossings (sideColour a b) i j)
      (twoSquares.downCrossings (sideColour a b) i j) := by
    rw [z₁, z₂]; exact SlabFoam.isLevelReference_empty
  refine k.openCircleCount_symm 1 1 c c' hb' ht' hasExits_squareFace.1 hasExits_squareFace.2
    (hb ▸ hf) (ht ▸ hf') (hb ▸ hz) (ht ▸ href)
    (sP := fun r : ↥(faceRefs a b s i j) => (r.1.2, (1 : ℝ)))
    (tP := fun r : ↥(faceRefs a b s i j) => (r.1.1, (1 : ℝ)))
    (fun r r' e => Subtype.ext (href.snd_injOn r.2 r'.2 (congrArg Prod.fst e :)))
    (fun r r' e => Subtype.ext (href.fst_injOn r.2 r'.2 (congrArg Prod.fst e :))) ?_ ?_ ?_
  · intro r
    obtain ⟨m, hmo, e⟩ := mem_faceRefs.1 r.2
    obtain ⟨p₁, p₂⟩ := parted_coloursAt_cornerPair hij hmo
    rw [← e]
    refine SlabFoam.eqvGen_stepArc_upper_upper ?_ ?_ ?_
    · rw [ht]; exact p₂
    · rw [ht]; exact p₁
    refine (Relation.EqvGen.rel _ _ ?_).symm _ _
    rw [hb, ht, hm]
    exact parted_rimColours_cornerPair hij hmo
  · intro v
    rw [hb, ht, z₁]
    constructor
    · rintro ⟨r, rfl⟩
      exact Or.inr ⟨rfl, (href.mem_down _).2 ⟨r.1, r.2, rfl⟩⟩
    · rintro (⟨-, h⟩ | ⟨e, h⟩)
      · exact absurd h (Set.notMem_empty _)
      · obtain ⟨r, hr, e'⟩ := (href.mem_down _).1 h
        exact ⟨⟨r, hr⟩, Prod.ext e' e.symm⟩
  · intro v
    rw [hb, ht, z₂]
    constructor
    · rintro ⟨r, rfl⟩
      exact Or.inr ⟨rfl, (href.mem_up _).2 ⟨r.1, r.2, rfl⟩⟩
    · rintro (⟨-, h⟩ | ⟨e, h⟩)
      · exact absurd h (Set.notMem_empty _)
      · obtain ⟨r, hr, e'⟩ := (href.mem_up _).1 h
        exact ⟨⟨r, hr⟩, Prod.ext e' e.symm⟩

/-- The halved surfaces of a pair in both steps. -/
def pairEuler' (a b s i j : Fin 3) : ℤ :=
  if i = s then 1 - (if j = a then 1 else 0) - (if j = b then 1 else 0)
  else if j = s then 1 - (if i = a then 1 else 0) - (if i = b then 1 else 0) else 0

open Classical in
/-- The surfaces of a step there. -/
theorem eulerChar_step (c : Colouring 3 k.foam) {a b s : Fin 3}
    (hc : (k.slab 1).bottomPigments c = sideColour a b) (hs : c.1 k.membraneFacet = {s})
    (hsa : s ≠ a) (hsb : s ≠ b) :
    (∀ i, eulerChar (k.slab 1).vertex (c.monochrome i) = if i = s then 1 else 0) ∧
      ∀ i j, i < j → eulerChar (k.slab 1).vertex (c.bichrome i j) = pairEuler' a b s i j := by
  constructor
  · intro i
    have e := k.two_mul_eulerChar_monochrome 1 c i
    rw [hs, hc] at e
    simp only [turnFlow_sideColour, Finset.mem_singleton] at e
    by_cases h : i = s
    · subst h
      rw [if_pos rfl] at e ⊢
      simp only [if_neg hsa, if_neg hsb] at e
      have hz : ∀ l : Fin 4, (![-0, 0, -0, 0] : Fin 4 → ℤ) l = 0 := by decide
      simp only [hz, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty,
        Nat.cast_zero] at e
      omega
    · rw [if_neg h] at e ⊢
      omega
  · intro i j hij
    unfold pairEuler'
    by_cases h : i = s
    · rw [if_pos h]
      subst h
      exact eulerChar_bichrome k c hc hs hsa hsb hij.ne'
    rw [if_neg h]
    by_cases h' : j = s
    · rw [if_pos h']
      subst h'
      rw [show c.bichrome i j = c.bichrome j i by ext t; simp [c.mem_bichrome, iff_comm]]
      exact eulerChar_bichrome k c hc hs hsa hsb hij.ne
    · rw [if_neg h']
      have e := k.two_mul_eulerChar_bichrome 1 c i j
      have hiff : i ∈ c.1 k.membraneFacet ↔ j ∈ c.1 k.membraneFacet := by
        simp [hs, h, h']
      rw [if_pos hiff] at e
      omega

open Classical in
/-- **One term.** -/
theorem term_eq (c : Colouring 3 k.foam) {a b s : Fin 3}
    (hc : (k.slab 1).bottomPigments c = sideColour a b) (hs : c.1 k.membraneFacet = {s})
    (hsa : s ≠ a) (hsb : s ≠ b) :
    term k c = (-1) ^ ((s : ℤ) + 1 + ∑ p ∈ pigmentPairs 3,
        ((Finset.univ.filter fun m => IsCornerOrder a b s p.1 p.2 m).card : ℤ)) /
      ∏ p ∈ pigmentPairs 3, diagonal ℤ p.1 p.2 ^ pairEuler' a b s p.1 p.2 := by
  have ht := topPigments_eq_faceColour k c hc hs hsa hsb
  obtain ⟨c', hb', ht', -⟩ := k.symm.exists_colouring 1
    ((k.slab 1).isColouring_topPigments c) ((k.slab 1).isColouring_bottomPigments c)
    (k.card_membrane c) (k.isPigmentStep 1 c).rev
  have hm' : c'.1 k.symm.membraneFacet = c.1 k.membraneFacet := k.membrane_symm 1 1 hb' ht'
  have e₁ := k.colourMatrix_eq 1 c
  have e₂ := k.symm.colourMatrix_eq 1 c'
  rw [hb', ht'] at e₂
  rw [term, e₁, e₂]
  simp only [OneMemClass.coe_one, map_one, one_mul]
  have hγ : twoSquares.IsColouring (sideColour a b) := hc ▸ (k.slab 1).isColouring_bottomPigments c
  have hγ' : squareFace.IsColouring (faceColour a b s) := ht ▸ (k.slab 1).isColouring_topPigments c
  have hf := hasIntegralSplitting_twoSquares.isFillable hγ
  have hf' := hasIntegralSplitting_squareFace.isFillable hγ'
  obtain ⟨hmono, hbi⟩ := eulerChar_step k c hc hs hsa hsb
  refine (k.transferWeight_mul_symm_of_fits 1 1 c c' hb' ht' (hc ▸ hf) (ht ▸ hf')
    (L₀ := webData twoSquares (sideColour a b) fun _ _ => ∅)
    (L₁ := webData squareFace (faceColour a b s) (faceRefs a b s))
    (hc ▸ fits_twoSquares _) (ht ▸ fits_squareFace a b s)
    fun p hp => openCircleCount_eq k c c' hc ht hs hb' ht' (Finset.mem_filter.1 hp).2.ne).trans ?_
  refine congrArg₂ (fun (e : ℤ) (d : FractionRing (MvPolynomial (Fin 3) ℤ)) => (-1) ^ e / d) ?_ ?_
  · refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun p _ => ?_)
    · simp only [hmono, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp [webData, card_faceRefs]
  · exact Finset.prod_congr rfl fun p hp => by rw [hbi p.1 p.2 (Finset.mem_filter.1 hp).2]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The diagonal entries are minus one.** -/
theorem diagonal_eq_neg_one (γ : Fin twoSquares.numEdges → Finset (Fin 3))
    (hcol : twoSquares.IsColouring γ) : ∑ c ∈ steps k γ, term k c = -1 := by
  obtain ⟨a, b, hab⟩ := exists_pigments hcol
  have hγ : twoSquares.IsColouring (sideColour a b) := hab ▸ hcol
  let S : Finset (Fin 3) := Finset.univ.filter fun s => s ≠ a ∧ s ≠ b
  have col : ∀ s ∈ S, ∃ c : Colouring 3 k.foam,
      (k.slab 1).bottomPigments c = sideColour a b ∧ c.1 k.membraneFacet = {s} := fun s hs =>
    exists_colouring k (Finset.mem_filter.1 hs).2.1 (Finset.mem_filter.1 hs).2.2 hγ
  choose C hCb hCm using col
  have hsum : ∑ c ∈ steps k γ, term k c = ∑ s ∈ S, ((-1) ^ ((s : ℤ) + 1 + ∑ p ∈ pigmentPairs 3,
        ((Finset.univ.filter fun m => IsCornerOrder a b s p.1 p.2 m).card : ℤ)) /
      ∏ p ∈ pigmentPairs 3, diagonal ℤ p.1 p.2 ^ pairEuler' a b s p.1 p.2) := by
    refine (Finset.sum_bij C (fun s hs => Finset.mem_filter.2
      ⟨Finset.mem_univ _, (hCb s hs).trans hab.symm⟩) (fun s hs t ht e => ?_) (fun c hc => ?_)
      fun s hs => ?_).symm
    · exact Finset.singleton_injective ((hCm s hs).symm.trans
        ((congrArg (fun x : Colouring 3 k.foam => x.1 k.membraneFacet) e).trans (hCm t ht)))
    · have hb := (Finset.mem_filter.1 hc).2.trans hab
      obtain ⟨s, hsa, hsb, hm⟩ := exists_membrane k c hb
      have hs : s ∈ S := by simp [S, hsa, hsb]
      exact ⟨s, hs, k.colouring_eq_of_bottom 1 ((hCb s hs).trans hb.symm)
        ((hCm s hs).trans hm.symm)⟩
    · exact (term_eq k _ (hCb s hs) (hCm s hs) (Finset.mem_filter.1 hs).2.1
        (Finset.mem_filter.1 hs).2.2).symm
  rw [hsum]
  have hP : pigmentPairs 3 = {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} := by decide
  have hswap : ∀ x y : Fin 3, diagonal ℤ x y = -diagonal ℤ y x := fun x y => by
    simp only [diagonal, ← map_neg, neg_sub]
  have hsub : diagonal ℤ (0 : Fin 3) 1 + diagonal ℤ 1 2 = diagonal ℤ 0 2 := by
    simp only [diagonal, ← map_add]
    ring_nf
  have h01 : diagonal ℤ (0 : Fin 3) 1 ≠ 0 := diagonal_ne_zero (by decide)
  have h02 : diagonal ℤ (0 : Fin 3) 2 ≠ 0 := diagonal_ne_zero (by decide)
  have h12 : diagonal ℤ (1 : Fin 3) 2 ≠ 0 := diagonal_ne_zero (by decide)
  have hS : ∀ a b : Fin 3, Finset.univ.filter (fun s => s ≠ a ∧ s ≠ b) =
      if a = b then Finset.univ.erase a else ({a, b} : Finset (Fin 3))ᶜ := by decide
  simp only [S, hP]
  clear hsum hCb hCm C hab hγ
  fin_cases a <;> fin_cases b <;>
    simp +decide only [Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_two, if_true, if_false,
      add_zero, zero_add, Finset.prod_insert, Finset.prod_singleton, Finset.sum_insert,
      Finset.sum_singleton, Finset.card_filter, IsCornerOrder, pairEuler', Fin.isValue,
      Fin.zero_eta, Fin.mk_one, Finset.mem_insert,
      Finset.mem_singleton, not_false_eq_true] <;>
    norm_num [zpow_neg, zpow_ofNat] <;> field_simp <;>
    first | linear_combination hsub | linear_combination -hsub

open Classical in
/-- The product of the blocks, where every diagonal entry is minus one. -/
theorem block_eq_neg_one {N : ℕ}
    (h : ∀ γ, twoSquares.IsColouring γ → ∑ c ∈ steps (N := N) k γ, term k c = -1) :
    colourBlock (SlabFoam.colourMatrix N (k.slab 1)) *
        colourBlock (SlabFoam.colourMatrix N (k.symm.slab 1)) = -1 := by
  rw [block_eq_diagonal k, ← Matrix.diagonal_one, Matrix.diagonal_neg]
  exact congrArg Matrix.diagonal (funext fun γ => h γ.1 (isColouring_of_mem γ.2))

open Classical in
/-- **Relation (7) for three pigments.**  The foam to the square face followed by the foam back is
minus the identity on the colourings of the two circles. -/
theorem roundTrip_eq_neg_one :
    colourBlock (FoamBetween.colourMatrix 3 ((FoamBetween.membrane isSquareStep_squareFace).stack
        (FoamBetween.membrane isSquareStep_squareFace.symm))) = -1 := by
  have hG := fun γ (h : twoSquares.IsColouring γ) =>
    hasIntegralSplitting_twoSquares.isFillable h
  have hr := fun γ (h : squareFace.IsColouring γ) =>
    hasIntegralSplitting_squareFace.isFillable h
  obtain ⟨left, k⟩ := isSquareStep_squareFace.exists_isCycleStep
  rw [← SlabFoam.colourMatrix_toSlab _ hG hG, SlabFoam.toSlab_stack,
    SlabFoam.colourMatrix_stack _ _ hr,
    k.colourMatrix_membrane isSquareStep_squareFace (fun _ _ => rfl) hasExits_squareFace.1,
    k.symm.colourMatrix_membrane isSquareStep_squareFace.symm (fun _ _ => rfl)
      hasExits_squareFace.2,
    colourBlock_mul fun γ γ' _ hγ' => k.colourMatrix_eq_zero 1 fun c _ ht =>
      hγ' (ht ▸ (k.slab 1).isColouring_topPigments c)]
  exact block_eq_neg_one k (diagonal_eq_neg_one k)

end SquareFace

end GlFoam
