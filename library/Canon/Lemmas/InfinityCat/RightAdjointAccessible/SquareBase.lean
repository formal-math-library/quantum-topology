import Canon.Lemmas.InfinityCat.Filtered.CylinderSolvable
import Canon.Lemmas.InfinityCat.GenerationDetects.Boxes
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Left fibrations over a square, and sections over an edge

Let `z` be a left fibration over `T ⊗ Δ[1] ⊗ Δ[1]`.  The end `1` in either direction carries the
whole up to weak equivalence.  So, if on the two sides running in the first direction and on the
side at the start in the second direction the start carries the whole up to weak equivalence,
the same holds on the fourth side.  Over a single edge that condition gives the extension of
sections.

## Main results

* `SSet.Eventual.isWeakEquivalence_side`: the fourth side of a square.
* `InfinityCat.solvesBoxes_of_isWeakEquivalence`: sections over an edge.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet.Eventual

variable {T V W Z : SSet.{u}}

/-- The inclusion of a part of the base of the total space is a weak equivalence exactly when it is
one inside a part whose inclusion is a weak equivalence. -/
theorem isWeakEquivalence_fst_comp_iff {z : Z ⟶ W} {j : T ⟶ W} (i : V ⟶ T)
    (hj : HigherCat.IsWeakEquivalence (pullback.fst z j)) {x : V ⟶ W} (hx : i ≫ j = x) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd z j) i) ↔
      HigherCat.IsWeakEquivalence (pullback.fst z x) := by
  subst hx
  have sq := (IsPullback.of_hasPullback (pullback.snd z j) i).paste_horiz
    (IsPullback.of_hasPullback z j)
  constructor
  · intro h
    rw [← sq.isoPullback_inv_fst]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp (h.comp hj)
  · intro h
    refine hj.of_comp_right ?_
    rw [← sq.isoPullback_hom_fst]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp h

/-- Equal inclusions give equivalent conditions. -/
theorem isWeakEquivalence_fst_congr {z : Z ⟶ W} {x y : V ⟶ W} (h : x = y)
    (hx : HigherCat.IsWeakEquivalence (pullback.fst z x)) :
    HigherCat.IsWeakEquivalence (pullback.fst z y) := by
  subst h
  exact hx

/-- **The fourth side of a square.**  If on both sides in the first direction and on the side at
the start in the second direction the start is weakly equivalent to the whole, then so it is on
the side at the end. -/
theorem isWeakEquivalence_side {z : Z ⟶ (T ⊗ Δ[1]) ⊗ Δ[1]} (hz : leftFibrations z)
    (h₀ : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd z (ι₀ : T ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1])) ι₀))
    (h₁ : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd z (ι₁ : T ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1])) ι₀))
    (hs : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd z ((ι₀ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1])) ι₀)) :
    HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd z ((ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1])) ι₀) := by
  have hend : ∀ {B : SSet.{u}} (j : B ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1]),
      HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd z j) ι₁) := fun j =>
    isWeakEquivalence_end (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback z j) hz) (IsPullback.of_hasPullback _ _)
  have hr := isWeakEquivalence_end hz (IsPullback.of_hasPullback z ι₁)
  have h11 := (isWeakEquivalence_fst_comp_iff _ hr rfl).1 (hend ι₁)
  have h01 := (isWeakEquivalence_fst_comp_iff _ hr rfl).1 h₁
  -- the side at the start, inside the whole
  have hs₀ : HigherCat.IsWeakEquivalence (pullback.fst z ((ι₀ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1])) := by
    have sq := (IsPullback.of_hasPullback (pullback.snd z ((ι₀ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1]))
      (ι₁ : T ⟶ T ⊗ Δ[1])).paste_horiz (IsPullback.of_hasPullback z _)
    refine (hend _).of_comp_left ?_
    rw [← sq.isoPullback_hom_fst]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (isWeakEquivalence_fst_congr (ι₁_comp _).symm h01)
  have h00 := (isWeakEquivalence_fst_comp_iff _ hs₀ (ι₀_comp _)).1 hs
  -- the side in the first direction at the start
  have hi₀ : HigherCat.IsWeakEquivalence
      (pullback.fst z (ι₀ : T ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1])) := by
    have sq := (IsPullback.of_hasPullback (pullback.snd z (ι₀ : T ⊗ Δ[1] ⟶ (T ⊗ Δ[1]) ⊗ Δ[1]))
      (ι₀ : T ⟶ T ⊗ Δ[1])).paste_horiz (IsPullback.of_hasPullback z _)
    refine h₀.of_comp_left ?_
    rw [← sq.isoPullback_hom_fst]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp h00
  have h10 := (isWeakEquivalence_fst_comp_iff _ hi₀ rfl).1 (hend ι₀)
  have hs₁ : HigherCat.IsWeakEquivalence (pullback.fst z ((ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1])) := by
    have sq := (IsPullback.of_hasPullback (pullback.snd z ((ι₁ : T ⟶ T ⊗ Δ[1]) ▷ Δ[1]))
      (ι₁ : T ⟶ T ⊗ Δ[1])).paste_horiz (IsPullback.of_hasPullback z _)
    refine (hend _).of_comp_left ?_
    rw [← sq.isoPullback_hom_fst]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (isWeakEquivalence_fst_congr (ι₁_comp _).symm h11)
  exact (isWeakEquivalence_fst_comp_iff _ hs₁ (ι₀_comp _)).2 h10

end SSet.Eventual

namespace InfinityCat

open SSet
open HomInitial (endMap)

variable {E D : SSet.{u}}

/-- If the fibre at the source of an edge is weakly equivalent to the part of a left fibration over
the edge, partial sections over the edge with given end extend. -/
theorem solvesBoxes_of_isWeakEquivalence {π : E ⟶ D} (hπ : leftFibrations π) {e : Δ[1] ⟶ D}
    (h : HigherCat.IsWeakEquivalence
      (pullback.fst (pullback.snd π (snd (Δ[0] : SSet.{u}) Δ[1] ≫ e)) ι₀)) :
    SolvesBoxes π e := by
  let e' : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ D := snd _ _ ≫ e
  let z := pullback.snd π e'
  have hz : leftFibrations z := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_hasPullback π e') hπ
  have sq := IsPullback.of_hasPullback z (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
  let g := pullback.snd z (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])
  have hg : leftFibrations g := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hz
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  have := hg.fibration_of_kanComplex
  have : KanComplex (pullback z (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1])) :=
    isFibrant_of_fibration g
  let P := Eventual.pathEnd z sq
  have := (Eventual.leftFibrations_pathEnd sq hz).fibration_of_kanComplex
  have hP : HigherCat.IsWeakEquivalence P := by
    refine (Eventual.isWeakEquivalence_end hz sq).of_comp_right ?_
    have h₁ := Eventual.pathEnd_comp sq (𝟙 (Eventual.pathSpace z))
    rw [Category.id_comp] at h₁
    rw [h₁]
    have h₀ := Eventual.pathStart_fst (z := z) (𝟙 (Eventual.pathSpace z))
    rw [Category.id_comp] at h₀
    refine HigherCat.IsWeakEquivalence.of_homotopyClass_eq
      (f := ι₀ ≫ Eventual.pathEval (z := z) (𝟙 _)) ?_ (HigherCat.HomotopyClass.mk_eq_of_homotopy
        (RelativeMorphism.Homotopy.mk (Eventual.pathEval (z := z) (𝟙 _)) rfl rfl ?_))
    · rw [← h₀]
      exact (CobordismLow.isWeakEquivalence_of_rlp
        fun i _ => Eventual.rlp_pathStart hz i ‹_›).comp h
    · exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨⟨x, hx⟩, _⟩ => hx.elim
  have hlift := TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hP
  intro B A a b ha hb hab
  let σ : ∀ W : SSet.{u}, W ⊗ Δ[1] ⟶ Δ[1] ⊗ W := fun W => lift (snd _ _) (fst _ _)
  let t : ∀ W : SSet.{u}, W ⟶ (Δ[0] : SSet.{u}) := fun W => stdSimplex.isTerminalObj₀.from W
  have hσ : ∀ W : SSet.{u}, ι₁ ≫ σ W = endMap 1 W := fun W => by
    rw [comp_lift, ι₁_snd, ι₁_fst]
  let H : (A : SSet.{u}) ⊗ Δ[1] ⟶ pullback π e' :=
    pullback.lift (σ _ ≫ a) (t _ ▷ Δ[1]) (by
      rw [Category.assoc, ha, lift_fst_assoc, whiskerRight_snd_assoc])
  let u₀ : (A : SSet.{u}) ⟶ Eventual.pathSpace z :=
    Eventual.pathMk H (t _) (pullback.lift_snd _ _ _)
  let bE : B ⟶ pullback π e' := pullback.lift b (t _ ≫ ι₁) (by
    rw [hb, lift_fst_assoc, Category.assoc, ι₁_snd_assoc]
    exact (congrArg (· ≫ e) (comp_const _ _).symm).trans (Category.assoc _ _ _))
  let bL : B ⟶ pullback z (ι₁ : (Δ[0] : SSet.{u}) ⟶ Δ[0] ⊗ Δ[1]) :=
    pullback.lift bE (t _) (pullback.lift_snd _ _ _)
  have hsq : u₀ ≫ P = A.ι ≫ bL := by
    refine sq.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, Eventual.pathEnd_comp, Eventual.pathEval_pathMk, Category.assoc,
      pullback.lift_fst]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst, ← hab,
        ← Category.assoc, hσ]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ι₁_comp,
        ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (A.ι ≫ t B) (t _)]
  obtain ⟨⟨⟨L, hLu, hLb⟩⟩⟩ := (hlift A.ι (.infer_property _)).sq_hasLift ⟨hsq⟩
  let τ : ∀ W : SSet.{u}, Δ[1] ⊗ W ⟶ W ⊗ Δ[1] := fun W => lift (snd _ _) (fst _ _)
  have hτ : ∀ W : SSet.{u}, τ W ≫ σ W = 𝟙 _ := fun W => by
    apply CartesianMonoidalCategory.hom_ext <;> simp [τ, σ]
  refine ⟨τ B ≫ Eventual.pathEval L ≫ pullback.fst π e', ?_, ?_, ?_⟩
  · have : Δ[1] ◁ A.ι ≫ τ B = τ _ ≫ A.ι ▷ Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [τ]
    rw [reassoc_of% this, Eventual.pathEval_naturality_assoc, hLu, Eventual.pathEval_pathMk,
      pullback.lift_fst, ← Category.assoc, hτ, Category.id_comp]
  · have : endMap 1 B ≫ τ B = ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [τ]
    rw [reassoc_of% this, ← Eventual.pathEnd_comp_assoc sq, reassoc_of% hLb,
      pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc (Eventual.pathEval L),
      Eventual.pathEval_comp, whiskerRight_snd_assoc, ← Category.assoc (τ B), lift_snd]

end InfinityCat
