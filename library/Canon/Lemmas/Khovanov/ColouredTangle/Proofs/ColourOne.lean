/-
The coloured complex of a tangle diagram for the colour one.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CrossingCube
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.GridWord
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.IdentityBoxes
import Canon.Lemmas.Khovanov.ColouredTangle.ProjectorModel
import Canon.Lemmas.FurtherNotions.CutCable.PictureComplex
import Canon.Models.FurtherTheory.CobordismDual.ReadAlong

/-!
# The colour one gives the Khovanov complex

A single strand is a categorified projector, and a box that holds it may be removed.  So for the
colour one the coloured complex of a tangle diagram is its Khovanov complex, up to homotopy
equivalence.

## Main results

* `BarNatan.OrientedTangleDiagram.nonempty_colouredTangleComplex_one_homotopyEquiv`: the colour one.
-/

open CategoryTheory

namespace BarNatan

variable {R : Type} [CommRing R]

/-- The cable with one strand is the diagram. -/
theorem ArcDiagram.castOuter_cable_one {ι : Type} {ks : ι → ℕ} {k : ℕ}
    (h : ∀ i, ks i = ks i * 1) (D : ArcDiagram ι ks k) :
    (D.cable 1 h).castOuter (Nat.mul_one k) = D := by
  have he : ∀ (x : ArcEnd ι ks k) (p : Fin 1),
      Sum.map (Fin.cast (Nat.mul_one k)) _root_.id (cableEnd 1 h (x, p)) = x := by
    rintro (q | ⟨i, j⟩) p
    · exact congrArg Sum.inl (Fin.ext (by simp [finProdFinEquiv]))
    · have hj : Fin.cast (h i).symm (finProdFinEquiv (j, p)) = j :=
        Fin.ext (by simp [finProdFinEquiv])
      exact congrArg (fun q => (Sum.inr ⟨i, q⟩ : ArcEnd ι ks k)) hj
  refine ArcDiagram.ext (fun x => ?_) ((castOuter_loops _ _).trans (Nat.one_mul _))
  rw [← he x 0, castOuter_pair, cable_pair_cableEnd, he, he]

/-- A cabled crossing with one strand is the crossing. -/
theorem nonempty_cabledCrossing_one (R : Type) [CommRing R] (oddOver : Bool) :
    Nonempty (cabledCrossing R 1 oddOver ≅ crossingBracket R oddOver) := by
  let e : Fin 1 ≃ Fin 1 ×ₗ Fin 1 := ⟨fun _ => toLex (0, 0), fun _ => 0, by decide, by decide⟩
  have hb := boundedAbove_crossingBracket R oddOver
  obtain ⟨e₁⟩ := ArcDiagram.nonempty_boundedAboveOperation_reindexHoles (R := R) e
    (gridArcs 1) (isDrawable_gridArcs 1) (ArcDiagram.radial 4) (ArcDiagram.isDrawable_radial 4)
    (ArcDiagram.ext (by decide +kernel) rfl) (Or.inl rfl) (fun _ => crossingBracket R oddOver)
    fun _ => hb
  obtain ⟨e₂⟩ := ArcDiagram.nonempty_boundedAboveOperation_radial (R := R)
    (ArcDiagram.isDrawable_radial 4) (Or.inl rfl) (crossingBracket R oddOver) hb
  exact ⟨e₁ ≪≫ e₂⟩

/-- A moved complex, read in the opposite degrees and back, is the moved complex. -/
theorem nonempty_cochainReading_shiftedComplex_iso {k : ℕ} (q a : ℤ)
    (K : CochainComplex (Mat_ (ShiftedDotted R k)) ℤ) :
    Nonempty ((ChainComplex.cochainComplexEquivalence _).functor.obj
      (shiftedComplex (ShiftedDotted.shiftBy R k q) ((ComplexShape.down ℤ).next 0 * a) (Or.inr rfl)
        (readAlong (Or.inr rfl) K)) ≅
      shiftedComplex (ShiftedDotted.shiftBy R k q) a (Or.inl rfl) K) := by
  have e : ∀ p : ℤ, (ComplexShape.down ℤ).next 0 *
      (-p - (ComplexShape.down ℤ).next 0 * a) = p - a := fun p => by
    rw [(ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)]
    ring
  let F := (ShiftedDotted.shiftBy R k q).mapMat_
  exact ⟨HomologicalComplex.Hom.isoOfComponents (fun p => F.mapIso (K.XIsoOfEq (e p)))
    fun p q _ => (F.map_comp _ _).symm.trans
      ((congrArg _ (show (K.XIsoOfEq (e p)).hom ≫ K.d (p - a) (q - a) =
        K.d _ _ ≫ (K.XIsoOfEq (e q)).hom by simp)).trans (F.map_comp _ _))⟩

/-- **Boxes that hold identity tangles may be removed**, here in a complex `K` that comes from the
cut diagram with its boundary renumbered. -/
theorem nonempty_homotopyEquiv_removeBoxes {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]
    [LinearOrder κ] {ks : ι → ℕ} {n : κ → ℕ} {k k' : ℕ} (h : k' = k) {A : ArcDiagram ι ks k}
    (hA : A.IsDrawable) {b : ∀ j, Option (Fin (n j) → ArcEnd ι ks k)} (hb : ArcDiagram.IsCut A b)
    (hl : A.loops = ∑ j, if b j = none then n j else 0)
    {D : ArcDiagram (ι ⊕ₗ κ) (ArcDiagram.cutSizes ks n) k'} {hD : _}
    (e : D.castOuter h = ArcDiagram.cutBands A b hb) (q a : ℤ)
    (Ω : ∀ i, ChainComplex (Mat_ (ShiftedDotted R (ArcDiagram.cutSizes ks n i))) ℤ)
    (hΩ : ∀ i, boundedAbove (Ω i))
    (hbox : ∀ j, Ω (toLex (Sum.inr j)) = diagramComplex R (ComplexShape.down ℤ)
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (n j))))
    {K : CochainComplex (Mat_ (ShiftedDotted R k')) ℤ}
    (φ : HomotopyEquiv ((ChainComplex.cochainComplexEquivalence _).functor.obj
      (shiftedComplex (ShiftedDotted.shiftBy R k' q) a (Or.inr rfl)
        (D.aboveComplexOp hD (Or.inr rfl) Ω hΩ))) K) :
    Nonempty (HomotopyEquiv (h ▸ K) ((ChainComplex.cochainComplexEquivalence _).functor.obj
      (shiftedComplex (ShiftedDotted.shiftBy R k q) a (Or.inr rfl)
        (A.aboveComplexOp hA (Or.inr rfl) (fun c => Ω (toLex (Sum.inl c)))
          fun c => hΩ (toLex (Sum.inl c)))))) := by
  subst h
  obtain rfl : D = ArcDiagram.cutBands A b hb := e
  obtain ⟨i⟩ := nonempty_boundedAboveOperation_cutBands_id (Or.inr rfl) hA hb hD hl Ω hΩ hbox
  exact ⟨φ.symm.trans (.ofIso ((ChainComplex.cochainComplexEquivalence _).functor.mapIso
    (shiftedComplexMapIso _ _ _ i)))⟩

/-- The operation of a diagram does not depend on the way to decide whether two holes are equal. -/
theorem exists_aboveComplexOp_eq {ι : Type} [Fintype ι] [LinearOrder ι] {ks : ι → ℕ} {k : ℕ}
    (A : ArcDiagram ι ks k) (dec : DecidableEq ι) (h : @ArcDiagram.IsDrawable ι ks k _ dec A)
    {sh : ComplexShape ℤ} (hc : StepsByOne sh)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh) (hΩ : ∀ i, boundedAbove (Ω i))
    {h' : _} :
    ∃ hA, boundedAboveOperation (@ArcDiagram.shiftedDotOp R _ k ι _ dec ks A h) h' hc Ω hΩ =
      A.aboveComplexOp hA hc Ω hΩ := by
  obtain rfl : dec = fun a b => LinearOrder.toDecidableEq a b := Subsingleton.elim _ _
  exact ⟨h, rfl⟩

namespace OrientedTangleDiagram

variable {s : List Bool} (T : OrientedTangleDiagram s)

/-- The coloured complex with a model of the projector in the boxes, unfolded. -/
theorem exists_homotopyEquiv_aboveComplexOp (m : ℕ)
    {C : ChainComplex (Mat_ (ShiftedDotted R (m + m))) ℤ}
    (hC : IsCategorifiedProjector (Or.inr rfl) C) :
    ∃ hD hΩ, Nonempty (HomotopyEquiv ((ChainComplex.cochainComplexEquivalence _).functor.obj
      (shiftedComplex
        (ShiftedDotted.shiftBy R (s.length * m) ((m * m : ℤ) * (T.numPositive - 2 * T.numNegative)))
        ((ComplexShape.down ℤ).next 0 * -((m * m : ℤ) * T.numNegative)) (Or.inr rfl)
        ((T.colouredArcs m).aboveComplexOp hD (Or.inr rfl)
          (T.colouredHoles R m (fun ov => readAlong (Or.inr rfl) (cabledCrossing R m ov)) C) hΩ)))
      (T.colouredTangleComplex R m)) :=
  ⟨T.isDrawable_colouredArcs m, T.boundedAbove_colouredHoles R m _ C
    (boundedAbove_readAlong_cabledCrossing R (Or.inr rfl) m) hC.boundedAbove,
    T.nonempty_homotopyEquiv_colouredTangleComplex_of_model m hC.boundedAbove hC (.refl C)⟩

/-- The boxes without bands are those on the closed curves. -/
theorem loops_eq_sum_boxArc : T.arcs.loops = ∑ j, if T.boxArc j = none then 1 else 0 := by
  rw [← (toLex : _ ⊕ Fin T.arcs.loops ≃ T.ArcBox).sum_comp, Fintype.sum_sum_type]
  simp [boxArc]

variable [Nontrivial R]

/-- For the colour one the coloured complex is composed from the complexes of the crossings. -/
theorem nonempty_colouredTangleComplex_one_crossingsComplex :
    Nonempty (HomotopyEquiv (Nat.mul_one s.length ▸ T.colouredTangleComplex R 1)
      (shiftedComplex (ShiftedDotted.shiftBy R s.length (T.numPositive - 2 * T.numNegative))
        (-T.numNegative) (Or.inl rfl) (T.toTangleDiagram.crossingsComplex R))) := by
  let hd : StepsByOne (ComplexShape.down ℤ) := Or.inr rfl
  let X := fun i => crossingBracket R (T.oddOver i)
  have hX : ∀ i, boundedAbove (X i) := fun _ => boundedAbove_crossingBracket R _
  obtain ⟨hD, hΩ, ⟨φ⟩⟩ := T.exists_homotopyEquiv_aboveComplexOp 1
    (FurtherNotions.CutCable.isCategorifiedProjector_strand R hd)
  obtain ⟨hA, hcr⟩ : ∃ hA, T.toTangleDiagram.crossingsComplex R =
      T.arcs.aboveComplexOp hA (Or.inl rfl) X hX :=
    exists_aboveComplexOp_eq T.arcs (instDecidableEqFin _) T.planar _ _ _
  -- the strands in the boxes
  obtain ⟨ψ⟩ := nonempty_homotopyEquiv_removeBoxes (Nat.mul_one s.length) hA
    T.isParallel_boxArc.isCut T.loops_eq_sum_boxArc
    (ArcDiagram.castOuter_cable_one (T.colouredSizes_eq 1) _) _ _ _ _ (fun _ => rfl) φ
  -- the crossings
  have α : ∀ i, readAlong hd (cabledCrossing R 1 (T.oddOver i)) ≅ readAlong hd (X i) := fun i =>
    let α := (nonempty_cabledCrossing_one R (T.oddOver i)).some
    HomologicalComplex.Hom.isoOfComponents (fun p => (HomologicalComplex.eval _ _ _).mapIso α)
      fun p q _ => α.hom.comm _ _
  have hX' : ∀ i, boundedAbove (readAlong hd (X i)) := fun i => by
    obtain ⟨N, hN⟩ := boundedAbove_readAlong_cabledCrossing R hd 1 (T.oddOver i)
    exact ⟨N, fun p hp => (hN p hp).of_iso ((HomologicalComplex.eval _ _ p).mapIso (α i)).symm⟩
  have hF := ArcDiagram.isSlotAdditive_shiftedDotOp R T.arcs hA
  -- the direction of the differentials
  obtain ⟨e⟩ := FurtherTheory.CobordismDual.nonempty_readAlong_boundedAboveOperation_iso hF hd X hX
    hX'
  obtain ⟨f⟩ := nonempty_cochainReading_shiftedComplex_iso (R := R)
    (((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) * (T.numPositive - 2 * T.numNegative))
    (-(((1 : ℕ) : ℤ) * ((1 : ℕ) : ℤ) * T.numNegative)) (T.arcs.aboveComplexOp hA (Or.inl rfl) X hX)
  have g := ψ.trans (.ofIso ((ChainComplex.cochainComplexEquivalence _).functor.mapIso
    (shiftedComplexMapIso _ _ _ (boundedAboveMapIso (hF := hF) (hc := hd)
      (fun c => hΩ (toLex (Sum.inl c))) hX' α ≪≫ e)) ≪≫ f))
  rw [Nat.cast_one, one_mul, one_mul, one_mul] at g
  rw [hcr]
  exact ⟨g⟩

/-- **For the colour one the coloured complex is the Khovanov complex** of the tangle diagram, up to
homotopy equivalence. -/
theorem nonempty_colouredTangleComplex_one_homotopyEquiv (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) :
    Nonempty (HomotopyEquiv (Nat.mul_one s.length ▸ T.colouredTangleComplex R 1)
      (dottedKhovanovComplex R T lo so).obj) := by
  obtain ⟨e⟩ := T.nonempty_colouredTangleComplex_one_crossingsComplex (R := R)
  obtain ⟨i⟩ := nonempty_dottedKhovanovComplex_iso_crossingsComplex R T lo so
  exact ⟨e.trans (.ofIso i.symm)⟩

end OrientedTangleDiagram

end BarNatan
