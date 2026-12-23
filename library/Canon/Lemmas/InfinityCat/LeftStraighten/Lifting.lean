import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.LeftAnodyne

/-!
# Mapping complexes over the base into a left fibration

For a left fibration `q : X ⟶ T`, restriction of maps over `T` along a monomorphism is a Kan
fibration between Kan complexes.  So lifting problems whose map to the base is constant in the
direction of a parameter have solutions along every anodyne map of parameters, in particular
homotopies over a constant homotopy of the base lift from the end `1`.

## Main results

* `SSet.leftFibrations.kanComplex_mapOver`: maps over the base form a Kan complex.
* `SSet.leftFibrations.fibration_precomp`: restriction along a monomorphism is a Kan fibration.
* `SSet.leftFibrations.exists_lift_of_const`: lifts over a base map constant in the parameter.
* `SSet.leftFibrations.exists_homotopy_lift_one_of_const`: homotopy lifting from the end `1`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty
open HomotopicalAlgebra InfinityCat SSet.modelCategoryQuillen

namespace SSet.leftFibrations

variable {X T : SSet.{u}} {q : X ⟶ T}

/-- Restriction of maps over the base along a monomorphism is a left fibration. -/
theorem leftFibrations_precomp (hq : leftFibrations q) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {g : A ⟶ T} {h : B ⟶ T} (hi : i ≫ h = g) : leftFibrations (mapOver.precomp i hi q) := by
  intro Z W j hj
  refine ⟨fun {top bot} sq ↦ ?_⟩
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_lift_pushoutProduct i j
    (leftAnodyne_pushoutObjObjι _ (leftHornInclusions_le_leftAnodyne _ hj)) (fst B W ≫ h)
    ((A ◁ bot) ≫ mapOver.ev g q)
    ((B ◁ top) ≫ mapOver.ev h q)
    (by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerRight_fst_assoc, hi])
    (by rw [Category.assoc, mapOver.ev_comp, whiskerLeft_fst_assoc, whiskerLeft_fst_assoc])
    (by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← sq.w, MonoidalCategory.whiskerLeft_comp,
        Category.assoc, mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc])
  refine ⟨⟨⟨mapOver.curry h q L hL, ?_, ?_⟩⟩⟩
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev, hLv]
  · apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, hLu]

/-- The maps over the base into a left fibration form a Kan complex. -/
theorem kanComplex_mapOver (hq : leftFibrations q) {B : SSet.{u}} (h : B ⟶ T) :
    KanComplex (mapOver h q) := by
  let i := (⊥ : B.Subcomplex).ι
  let r := mapOver.precomp i (rfl : i ≫ h = _) q
  have hr : leftFibrations r := hq.leftFibrations_precomp i rfl
  let e : ∀ Z : SSet.{u}, (((⊥ : B.Subcomplex) : SSet.{u}) ⊗ Z ⟶ X) := fun Z ↦
    { app := fun n ↦ ↾fun z ↦ z.1.2.elim
      naturality := fun n m f ↦ by ext z; exact z.1.2.elim }
  have hu : ∀ {Z : SSet.{u}} (f g : Z ⟶ mapOver (i ≫ h) q), f = g := fun f g ↦ by
    apply mapOver.hom_ext
    ext n z
    exact z.1.2.elim
  have hpt : leftFibrations (Limits.terminal.from (mapOver h q)) := by
    intro Z W j hj
    refine ⟨fun {top bot} sq ↦ ?_⟩
    have := hr j hj
    have sq' : CommSq top j r (mapOver.curry (i ≫ h) q (e W) (by
      ext n z
      exact z.1.2.elim)) := ⟨hu _ _⟩
    exact ⟨⟨⟨sq'.lift, sq'.fac_left, Limits.terminal.hom_ext _ _⟩⟩⟩
  have : KanComplex (⊤_ SSet.{u}) := by
    refine ⟨((fibration_iff _).2 ?_).mem⟩
    intro _ _ _ _
    exact ⟨fun {f g} sq ↦ ⟨⟨⟨Limits.terminal.from _, Limits.terminal.hom_ext _ _,
      Limits.terminal.hom_ext _ _⟩⟩⟩⟩
  exact ⟨(hpt.fibration_of_kanComplex).mem⟩

/-- Restriction of maps over the base along a monomorphism is a Kan fibration. -/
theorem fibration_precomp (hq : leftFibrations q) {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {g : A ⟶ T} {h : B ⟶ T} (hi : i ≫ h = g) : Fibration (mapOver.precomp i hi q) :=
  have := hq.kanComplex_mapOver g
  (hq.leftFibrations_precomp i hi).fibration_of_kanComplex

/-- A left fibration has lifts along the pushout-product of a monomorphism `i : A ⟶ B` and an
anodyne map `j : Z ⟶ W`, over a map to the base that is constant in the direction of `W`. -/
theorem exists_lift_of_const (hq : leftFibrations q) {A B Z W : SSet.{u}} (i : A ⟶ B) [Mono i]
    (j : Z ⟶ W) (hj : J.{u}.rlp.llp j) (h : B ⟶ T) (u : A ⊗ W ⟶ X) (v : B ⊗ Z ⟶ X)
    (hu : u ≫ q = fst A W ≫ i ≫ h) (hv : v ≫ q = fst B Z ≫ h)
    (huv : (i ▷ Z) ≫ v = (A ◁ j) ≫ u) :
    ∃ L : B ⊗ W ⟶ X, L ≫ q = fst B W ≫ h ∧ (i ▷ W) ≫ L = u ∧ (B ◁ j) ≫ L = v := by
  have hfib : J.{u}.rlp (mapOver.precomp i (rfl : i ≫ h = _) q) :=
    (fibration_iff _).1 (hq.fibration_precomp i rfl)
  have := hj _ hfib
  have sq : CommSq (mapOver.curry h q v hv) j (mapOver.precomp i (rfl : i ≫ h = _) q)
      (mapOver.curry (i ≫ h) q u hu) := ⟨mapOver.hom_ext _ _ (by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev, huv, MonoidalCategory.whiskerLeft_comp,
      Category.assoc, mapOver.whiskerLeft_curry_ev])⟩
  refine ⟨(B ◁ sq.lift) ≫ mapOver.ev h q, by rw [Category.assoc, mapOver.ev_comp,
    whiskerLeft_fst_assoc], ?_, ?_⟩
  · rw [← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev i rfl q,
      ← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_right, mapOver.whiskerLeft_curry_ev]
  · rw [← MonoidalCategory.whiskerLeft_comp_assoc, sq.fac_left, mapOver.whiskerLeft_curry_ev]

/-- Every horn inclusion is anodyne for lifting against Kan fibrations. -/
theorem llp_rlp_J_horn {n : ℕ} (k : Fin (n + 2)) :
    J.{u}.rlp.llp (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι :=
  le_llp_rlp _ _ (horn_ι_mem_J (n + 1) k)

/-- Relative homotopy lifting from the end `1` over a constant homotopy of the base. -/
theorem exists_homotopy_lift_one_of_const (hq : leftFibrations q) {A B : SSet.{u}} (i : A ⟶ B)
    [Mono i] (h : B ⟶ T) (u : A ⊗ Δ[1] ⟶ X) (v : B ⟶ X)
    (hu : u ≫ q = fst A _ ≫ i ≫ h) (hv : v ≫ q = h) (huv : i ≫ v = ι₁ ≫ u) :
    ∃ L : B ⊗ Δ[1] ⟶ X, L ≫ q = fst B _ ≫ h ∧ (i ▷ Δ[1]) ≫ L = u ∧ ι₁ ≫ L = v := by
  have e : ∀ Z : SSet.{u}, Z ◁ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).ι = fst _ _ ≫ ι₁ :=
    fun Z ↦ by rw [horn_one_one_ι, whiskerLeft_const_one]
  obtain ⟨L, h₁, h₂, h₃⟩ := hq.exists_lift_of_const i _ (llp_rlp_J_horn (n := 0) 1) h u
    (fst B _ ≫ v) hu (by rw [Category.assoc, hv])
    (by rw [whiskerRight_fst_assoc, e A, huv, Category.assoc])
  refine ⟨L, h₁, h₂, ?_⟩
  have h₃' := congrArg (lift (𝟙 B) (const hornOneVertex) ≫ ·) h₃
  rw [e B] at h₃'
  simpa using h₃'

end SSet.leftFibrations
