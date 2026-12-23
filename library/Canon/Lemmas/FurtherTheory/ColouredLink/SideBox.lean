/-
The disk of a cabled crossing with a box beside it.
-/
import Canon.Lemmas.FurtherTheory.ColouredLink.PinnedComposite
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BoxChains
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedCrossing

/-!
# Boxes beside a crossing

In a cable with `m` strands a crossing becomes a disk with four sides of `m` points each.  A box
with `m + m` points is put on the band at one of the sides, its bottom facing the end at which the
strand sets out.  It stands behind the crossing, where the strand leaves it, or before it.

## Main definitions

* `FurtherTheory.ColouredLink.boxFill`: the same complex in every box of a diagram.
* `FurtherTheory.ColouredLink.turnedSideBox`: the disk with its box, turned by some quarters.
* `FurtherTheory.ColouredLink.attach`: the complex of the disk with its box.

## Main results

* `FurtherTheory.ColouredLink.nonempty_attach_turn`: turning a disk with its box.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory

noncomputable section

section Fill

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {ι κ : Type} {ks : ι → ℕ} {m : ℕ}

/-- The contents of a diagram with boxes: `K` in the holes and `C` in every box. -/
def boxFill (K : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh)
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) :
    ∀ i : ι ⊕ₗ κ, HomologicalComplex (Mat_ (ShiftedDotted R (cutSizes ks (fun _ => m) i))) sh
  | Sum.inl i => K i
  | Sum.inr _ => C

/-- They are bounded above. -/
theorem boundedAbove_boxFill {K : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh} (hK : ∀ i, boundedAbove (K i))
    (hC : boundedAbove C) : ∀ i : ι ⊕ₗ κ, boundedAbove (boxFill K C i)
  | Sum.inl i => hK i
  | Sum.inr _ => hC

end Fill

/-- The disk of a crossing turned by `ρ` quarters. -/
abbrev quarter (ρ : Fin 4) : ArcDiagram (Fin 1) (fun _ => 4) 4 := turnedRadial (Equiv.addRight ρ)

/-- The end at which the arc of the box is given. -/
abbrev sideArc (ρ : Fin 4) (out : Bool) (p : Fin 4) :
    Fin 1 → Option (Fin 1 → ArcEnd (Fin 1) (fun _ => 4) 4) :=
  fun _ => some fun _ => if out then Sum.inr ⟨0, p + ρ⟩ else Sum.inl p

/-- Only one arc is cut. -/
theorem isCut_sideArc (ρ : Fin 4) (out : Bool) (p : Fin 4) :
    IsCut (n := fun _ : Fin 1 => 1) (quarter ρ) (sideArc ρ out p) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ _ _ _ => by congr 1 <;> exact Subsingleton.elim _ _,
    fun _ _ x h h' => (quarter ρ).pair_ne x
      (Option.some_injective _ (h'.symm.trans h))⟩

/-- A band of one arc is parallel. -/
theorem isParallel_sideArc (ρ : Fin 4) (out : Bool) (p : Fin 4) :
    IsParallel (n := fun _ : Fin 1 => 1) (quarter ρ) (sideArc ρ out p) where
  isCut := isCut_sideArc ρ out p
  next a a' _ h := absurd h (by omega)
  side_ne a a' _ h := absurd h (by omega)

/-- A turned disk is planar. -/
theorem isDrawable_quarter (ρ : Fin 4) : (quarter ρ).IsDrawable :=
  isDrawable_turnedRadial _ fun q => by
    simp only [Equiv.coe_addRight, finRotate_apply]
    exact add_right_comm q 1 ρ

/-- The disk of a crossing turned by `ρ` quarters with a box of one strand. -/
def turnedSideBox (ρ : Fin 4) (out : Bool) (p : Fin 4) :
    ArcDiagram (Fin 1 ⊕ₗ Fin 1) (cutSizes (fun _ => 4) fun _ => 1) 4 :=
  cutBands (quarter ρ) (sideArc ρ out p) (isCut_sideArc ρ out p)

/-- It is planar. -/
theorem isDrawable_turnedSideBox (ρ : Fin 4) (out : Bool) (p : Fin 4) :
    (turnedSideBox ρ out p).IsDrawable :=
  isDrawable_cutBands (isParallel_sideArc ρ out p) (isDrawable_quarter ρ)

/-- The disk of a crossing with a box of one strand. -/
abbrev sideBox := turnedSideBox 0

/-- Where the arcs of the outer points end. -/
def sidePin (ρ : Fin 4) (out : Bool) (p q : Fin 4) :
    Σ j : Fin 1 ⊕ₗ Fin 1, Fin (cutSizes (fun _ : Fin 1 => 4) (fun _ : Fin 1 => 1) j) :=
  if q = p then ⟨toLex (Sum.inr 0), (if out then 1 else 0 : Fin 2)⟩
  else ⟨toLex (Sum.inl 0), (q + ρ : Fin 4)⟩

/-- An outer point is joined to the box on its side or to the hole. -/
theorem turnedSideBox_pair_outer : ∀ (ρ : Fin 4) (out : Bool) (p q : Fin 4),
    (turnedSideBox ρ out p).pair (Sum.inl q) = Sum.inr (sidePin ρ out p q) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The one arc inside the disk joins the hole and the box. -/
theorem sideBox_pair_inner : ∀ (out : Bool) (p : Fin 4) y y',
    (sideBox out p).pair (Sum.inr y) = Sum.inr y' →
      (y = ⟨toLex (Sum.inl 0), (p : Fin 4)⟩ ∧
        y' = ⟨toLex (Sum.inr 0), (if out then 0 else 1 : Fin 2)⟩) ∨
      (y' = ⟨toLex (Sum.inl 0), (p : Fin 4)⟩ ∧
        y = ⟨toLex (Sum.inr 0), (if out then 0 else 1 : Fin 2)⟩) := by
  decide +kernel

/-- The hole and the box when a turned disk is put into the hole. -/
def holeSlots : {i : Fin 1 ⊕ₗ Fin 1 // i ≠ toLex (Sum.inl 0)} ⊕ Fin 1 ≃ Fin 1 ⊕ₗ Fin 1 where
  toFun := Sum.elim (fun _ => toLex (Sum.inr 0)) fun _ => toLex (Sum.inl 0)
  invFun i := match ofLex i with
    | Sum.inl _ => Sum.inr 0
    | Sum.inr _ => Sum.inl ⟨toLex (Sum.inr 0), by decide⟩
  left_inv := by decide
  right_inv := by decide

/-- Their sizes. -/
theorem holeSlots_sizes : ∀ x, Sum.elim
      (fun i : {i : Fin 1 ⊕ₗ Fin 1 // i ≠ toLex (Sum.inl 0)} =>
        cutSizes (fun _ : Fin 1 => 4) (fun _ : Fin 1 => 1) i.1) (fun _ : Fin 1 => 4) x =
      cutSizes (fun _ : Fin 1 => 4) (fun _ : Fin 1 => 1) (holeSlots x) := by
  decide

/-- Where the arcs of the outer points of a turned hole end. -/
def turnPin (ρ q : Fin 4) : Σ _ : Fin 1, Fin 4 := ⟨0, q + ρ⟩

set_option synthInstance.maxSize 4096 in
/-- A turned disk in the hole of a disk with a box. -/
theorem turnedSideBox_pair_refineHole : ∀ (ρ : Fin 4) (out : Bool) (p : Fin 4) x,
    (turnedSideBox ρ out p).pair (refinedEnd holeSlots holeSlots_sizes (turnPin ρ) x) =
      refinedEnd holeSlots holeSlots_sizes (turnPin ρ) ((sideBox out p).pair x) := by
  decide +kernel

/-- The hole and the box when they are put into the hole of a turned disk. -/
def diskSlots : {i : Fin 1 // i ≠ 0} ⊕ (Fin 1 ⊕ₗ Fin 1) ≃ Fin 1 ⊕ₗ Fin 1 where
  toFun := Sum.elim (fun i => absurd (Subsingleton.elim i.1 0) i.2) id
  invFun := Sum.inr
  left_inv := by decide
  right_inv := by decide

/-- Their sizes. -/
theorem diskSlots_sizes : ∀ x, Sum.elim (fun _ : {i : Fin 1 // i ≠ 0} => 4)
      (cutSizes (fun _ : Fin 1 => 4) fun _ : Fin 1 => 1) x =
      cutSizes (fun _ : Fin 1 => 4) (fun _ : Fin 1 => 1) (diskSlots x) := by
  decide

set_option synthInstance.maxSize 4096 in
/-- A disk with a box in the hole of a turned disk: the arcs to the outside. -/
theorem turnedSideBox_pair_refineDisk : ∀ (ρ : Fin 4) (out : Bool) (p : Fin 4) x,
    (turnedSideBox ρ out p).pair (refinedEnd diskSlots diskSlots_sizes
      (sidePin 0 out (p + ρ)) x) =
      refinedEnd diskSlots diskSlots_sizes (sidePin 0 out (p + ρ))
        ((quarter ρ).pair x) := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- A disk with a box in the hole of a turned disk: the arc inside. -/
theorem turnedSideBox_pair_newEnd : ∀ (ρ : Fin 4) (out : Bool) (p : Fin 4) y y',
    (sideBox out (p + ρ)).pair (Sum.inr y) = Sum.inr y' →
      (turnedSideBox ρ out p).pair (newEnd (ks := fun _ => 4) diskSlots diskSlots_sizes y) =
        newEnd (ks := fun _ => 4) diskSlots diskSlots_sizes y' := by
  decide +kernel

/-- The cable of a quarter turn. -/
theorem cable_quarter (m : ℕ) (ρ : Fin 4) :
    (quarter ρ).cable m (fun _ => rfl) = turnedRadial (turnPoints m ρ) := by
  refine ArcDiagram.ext (fun x => ?_) (Nat.mul_zero m)
  obtain ⟨⟨x, t⟩, rfl⟩ := (cableEnd m fun _ => rfl).surjective x
  rw [cable_pair_cableEnd]
  rcases x with q | ⟨i, q⟩
  · rw [cableEnd_inl_val]
    refine Eq.trans ?_ (congrArg Sum.inr (congrArg (Sigma.mk (0 : Fin 1))
      (turnPoints_finProdFinEquiv m ρ q t.rev).symm))
    rfl
  · obtain ⟨q, rfl⟩ := (Equiv.addRight ρ).surjective q
    rw [cableEnd_inr_val]
    refine Eq.trans ?_ (congrArg Sum.inl (((turnPoints m ρ).eq_symm_apply).2
      (turnPoints_finProdFinEquiv m ρ q t)))
    rw [show (quarter ρ).pair (Sum.inr ⟨i, Equiv.addRight ρ q⟩) = Sum.inl q from
      congrArg Sum.inl ((Equiv.addRight ρ).symm_apply_apply q), cableEnd_inl_val, Fin.rev_rev]

section Turn

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} (hc : StepsByOne sh) {m : ℕ}

/-- `K` turned by `ρ` quarters. -/
def turn (ρ : Fin 4) (K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh)
    (hK : boundedAbove K) : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh :=
  (turnedRadial (turnPoints m ρ)).aboveComplexOp (isDrawable_turnedRadial_turnPoints m ρ) hc
    (fun _ => K) fun _ => hK

/-- `K` with `C` on the band at the side `p`, behind the crossing if `out` holds. -/
def attach (out : Bool) (p : Fin 4) (K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh)
    (hK : boundedAbove K) (C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh)
    (hC : boundedAbove C) : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh :=
  (boxedCable (fun _ => rfl) (sideBox out p)).aboveComplexOp
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 out p)) hc (boxFill (fun _ => K) C)
    (boundedAbove_boxFill (fun _ => hK) hC)

/-- It is bounded above. -/
theorem boundedAbove_attach (out : Bool) (p : Fin 4)
    {K : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hK : boundedAbove K) {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    (hC : boundedAbove C) : boundedAbove (attach hc out p K hK C hC) :=
  boundedAbove_aboveComplexOp _ _ hc _

/-- Equivalent complexes with a box. -/
theorem nonempty_attach_congr (out : Bool) (p : Fin 4)
    {K K' : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hK : boundedAbove K) (hK' : boundedAbove K')
    {C C' : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    (hC : boundedAbove C) (hC' : boundedAbove C') (h : Nonempty (HomotopyEquiv K K'))
    (h' : Nonempty (HomotopyEquiv C C')) :
    Nonempty (HomotopyEquiv (attach hc out p K hK C hC) (attach hc out p K' hK' C' hC')) :=
  nonempty_homotopyEquiv_aboveComplexOp _ _ hc _ _ fun
    | Sum.inl _ => h
    | Sum.inr _ => h'

/-- **A box beside a turned complex** is a turned box beside the complex. -/
theorem nonempty_attach_turn (ρ : Fin 4) (out : Bool) (p : Fin 4)
    {K K' : HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hK : boundedAbove K) (hK' : boundedAbove K')
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
    (hC : boundedAbove C) (h : Nonempty (HomotopyEquiv K (turn hc ρ K' hK'))) :
    Nonempty (HomotopyEquiv (attach hc out p K hK C hC)
      (turn hc ρ (attach hc out (p + ρ) K' hK' C hC) (boundedAbove_attach hc out _ hK' hC))) := by
  have hM : (boxedCable (m := m) (ksm := fun _ => 4 * m) (fun _ => rfl)
      (turnedSideBox ρ out p)).IsDrawable := isDrawable_cable _ (isDrawable_turnedSideBox ρ out p)
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_refineCable (R := R) (m := m)
    (boxedCable_sizes (m := m) (ksm := fun _ : Fin 1 => 4 * m) (fun _ => rfl))
    (boxedCable_sizes (m := m) (ksm := fun _ : Fin 1 => 4 * m) (fun _ => rfl))
    (fun _ => rfl) holeSlots holeSlots_sizes (sideBox out p)
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 out p)) (quarter ρ)
    (turnedRadial (turnPoints m ρ)) (heq_of_eq (cable_quarter m ρ).symm)
    (isDrawable_turnedRadial_turnPoints m ρ) (turnPin ρ) (fun _ => rfl) (turnedSideBox ρ out p) hM
    (turnedSideBox_pair_refineHole ρ out p) (fun y y' hy => absurd hy Sum.inl_ne_inr) rfl hc
    (boxFill (fun _ => K) C) (boundedAbove_boxFill (fun _ => hK) hC) (fun _ => K') (fun _ => hK')
    (boxFill (fun _ => K') C) (boundedAbove_boxFill (fun _ => hK') hC)
    (by
      rintro ⟨i | i, hi⟩
      · exact absurd (congrArg (fun i => toLex (Sum.inl i)) (Subsingleton.elim i 0)) hi
      · obtain rfl : i = 0 := Subsingleton.elim _ _
        rfl)
    (fun _ => HEq.rfl) h
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_refineCable (R := R) (m := m) (ks := fun _ => 4)
    (ks' := fun _ => 4 * m) (i₀ := (0 : Fin 1)) (fun _ => rfl)
    (boxedCable_sizes (m := m) (ksm := fun _ : Fin 1 => 4 * m) (fun _ => rfl))
    (boxedCable_sizes (m := m) (ksm := fun _ : Fin 1 => 4 * m) (fun _ => rfl))
    diskSlots diskSlots_sizes (quarter ρ)
    (isDrawable_cable _ (isDrawable_quarter ρ)) (sideBox out (p + ρ)) _ HEq.rfl
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 out (p + ρ))) (sidePin 0 out (p + ρ))
    (turnedSideBox_pair_outer 0 out (p + ρ)) (turnedSideBox ρ out p) hM
    (turnedSideBox_pair_refineDisk ρ out p) (turnedSideBox_pair_newEnd ρ out p) rfl hc
    (fun _ => attach hc out (p + ρ) K' hK' C hC) (fun _ => boundedAbove_attach hc out _ hK' hC)
    (boxFill (fun _ => K') C) (boundedAbove_boxFill (fun _ => hK') hC)
    (boxFill (fun _ => K') C) (boundedAbove_boxFill (fun _ => hK') hC)
    (fun i => absurd (Subsingleton.elim i.1 0) i.2) (fun _ => HEq.rfl) ⟨HomotopyEquiv.refl _⟩
  have key : ∀ (D : ArcDiagram (Fin 1) (fun _ => 4 * m) (4 * m)) (hD : D.IsDrawable),
      D = turnedRadial (turnPoints m ρ) → D.aboveComplexOp hD hc
        (fun _ => attach hc out (p + ρ) K' hK' C hC)
        (fun _ => boundedAbove_attach hc out _ hK' hC) =
      turn hc ρ (attach hc out (p + ρ) K' hK' C hC) (boundedAbove_attach hc out _ hK' hC) := by
    rintro D hD rfl
    rfl
  exact ⟨e₁.symm.trans (e₂.trans (HomotopyEquiv.ofIso (eqToIso (key _ _ (cable_quarter m ρ)))))⟩

end Turn

end

end ColouredLink

end FurtherTheory
