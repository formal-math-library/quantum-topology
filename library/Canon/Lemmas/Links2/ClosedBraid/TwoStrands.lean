import Canon.Lemmas.Links2.StrandPlacement
import Canon.Published2.ChordClosure
import Canon.Published2.ChordDiagram.CrossedCoefficient
import Canon.Published2.ChordSeries.Unframe
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Series of order two on the strands of a closed braid

The two strands of a braid that exchanges them are joined with two returning strands to one circle.
A series on three strands without a term of degree one is placed on some of these strands, another
one below it, and the coefficient of two crossing chords is read off after closing.
-/

noncomputable section

namespace Published2.ClosedBraid.TwoStrands

open StrandChord ChordSeries CrossedChords
open StrandChord.Diagram (chord)
open GradedCompletion (component)

/-- The strands of a braid that exchanges its two strands, with the returning strands, joined to one
circle. -/
def circle : ClosingPattern (Fin 2 ⊕ Fin 2) 1 :=
  ⟨fun _ => [(.inl 0, false), (.inr 1, true), (.inl 1, false), (.inr 0, true)], by decide⟩

/-- Two strands that are exchanged form one circle. -/
theorem isOneCircle : ∀ i, ∃! c : Fin 1, (Equiv.swap (0 : Fin 2) 1).SameCycle ((fun _ => 0) c) i :=
  fun i => ⟨0, by decide +revert, fun _ _ => Subsingleton.elim _ _⟩

/-- The places of a cycle of length two. -/
theorem minimalPeriod_swap : Function.minimalPeriod ((Equiv.swap 0 1)⁻¹ : Equiv.Perm (Fin 2)) 0 = 2 :=
  Function.minimalPeriod_eq_prime (hp := ⟨Nat.prime_two⟩)
    (by rw [Function.IsPeriodicPt]; decide) (by decide)

/-- A way to join strands into circles is determined by the lists of the strands. -/
theorem pattern_ext {ι : Type*} [DecidableEq ι] {k : ℕ} {P Q : ClosingPattern ι k}
    (h : P.walk = Q.walk) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- Permuting the strands of a placed series. -/
theorem permute_placeSeries {R : Type*} [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    [Fintype ι] [Fintype κ] (σ : Equiv.Perm κ) (e : ι ↪ κ) (x : CompletedChordAlgebra R ι) :
    CompletedChordAlgebra.permute R σ (StrandPlacement.placeSeries R e x) =
      StrandPlacement.placeSeries R (e.trans σ.toEmbedding) x := by
  rw [StrandPlacement.placeSeries_eq_pull R (e := e.trans σ.toEmbedding)
    (f := fun a => (some (σ.symm a)).bind (Function.partialInv e)) fun i a => ?_]
  · exact CompletedChordAlgebra.pull_pull R _ _ x
  · exact (e.injective.isPartialInv i (σ.symm a)).trans (Equiv.eq_symm_apply σ)

/-- The two strands of the braid and the strand that returns to the place `1`. -/
def moved : Fin 3 ↪ Fin 2 ⊕ Fin 2 := ⟨![.inl 0, .inl 1, .inr 1], by decide⟩

/-- The coefficient of two crossing chords in a series of chord diagrams on a circle. -/
def crossing {R : Type*} [CommRing R] (x : ChordDiagram.Space.Completed R 1) : R :=
  coefficient R (unframe R 1 (x.term 2))

/-- A chord between the strands `0` and `1` above a chord between the strands `0` and `2`. -/
def two : Diagram (Fin 3) := chord 0 1 * chord 0 2

/-- The diagram as a series. -/
def quadratic : CompletedChordAlgebra ℚ (Fin 3) := .ofDiagram ℚ two

theorem component_quadratic (d : ℕ) : component (ChordAlgebra.degreePart ℚ (Fin 3)) d quadratic =
    if d = 2 then ChordAlgebra.of ℚ (Fin 3) two else 0 := by
  rw [quadratic, CompletedChordAlgebra.ofDiagram, GradedCompletion.component_ofHomogeneous]
  have h : two.degree = 2 := by decide
  exact if_congr (iff_of_eq (congrArg (d = ·) h)) rfl rfl

/-- An invertible series without a term of degree one. -/
def phi : (CompletedChordAlgebra ℚ (Fin 3))ˣ where
  val := GradedCompletion.exp quadratic
  inv := GradedCompletion.exp (-quadratic)
  val_inv := GradedCompletion.exp_mul_exp_neg (by rw [component_quadratic, if_neg (by decide)])
  inv_val := by
    have h := GradedCompletion.exp_mul_exp_neg (x := -quadratic)
      (by rw [map_neg, component_quadratic, if_neg (by decide), neg_zero])
    rwa [neg_neg] at h

/-- The terms of `phi` and of its inverse up to degree two. -/
theorem component_phi (n : ℤ) (hn : n = 1 ∨ n = -1) :
    component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 (phi ^ n).val = 1 ∧
    component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 (phi ^ n).val = 0 ∧
    component (ChordAlgebra.degreePart ℚ (Fin 3)) 2 (phi ^ n).val =
      n • ChordAlgebra.of ℚ (Fin 3) two := by
  have h : (phi ^ n).val = GradedCompletion.exp (n • quadratic) := by
    rcases hn with rfl | rfl
    · rw [zpow_one, one_smul]
      rfl
    · rw [zpow_neg_one, neg_one_zsmul]
      rfl
  have h0 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 (n • quadratic) = 0 := by
    rw [map_zsmul, component_quadratic, if_neg (by decide), smul_zero]
  have h1 : component (ChordAlgebra.degreePart ℚ (Fin 3)) 1 (n • quadratic) = 0 := by
    rw [map_zsmul, component_quadratic, if_neg (by decide), smul_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [h, GradedCompletion.component_zero_exp]
  · rw [h, GradedCompletion.component_one_exp, h1]
  · rw [h, GradedCompletion.component_two_exp h0, h1, mul_zero, smul_zero, add_zero, map_zsmul,
      component_quadratic, if_pos rfl]

/-- The coefficient of two crossing chords in the closure of the diagram `two` placed along `e`. -/
def weight (e : Fin 3 ↪ Fin 2 ⊕ Fin 2) : ℚ :=
  coefficient ℚ (unframe ℚ 1 (circle.closure ℚ
    (ChordAlgebra.of ℚ _ (StrandPlacement.placeDiagram e two))))

/-- The number of chord ends on the strands that are run through downwards. -/
def downEnds {ι : Type*} [DecidableEq ι] {k : ℕ} (P : ClosingPattern ι k) (D : Diagram ι) : ℕ :=
  ((Raw.points D.chords).filter fun x => ∃ c, (x.1, false) ∈ P.walk c).card

/-- The weight of a placed diagram: a sign for each end on a strand run through downwards, if the
chords cross after closing. -/
theorem weight_eq (e : Fin 3 ↪ Fin 2 ⊕ Fin 2) :
    weight e = (-1) ^ downEnds circle (StrandPlacement.placeDiagram e two) *
      if circle.close (StrandPlacement.placeDiagram e two) = crossed then 1 else 0 := by
  have hc : ∀ D, coefficient ℚ (unframe ℚ 1 (ChordDiagram.Space.of ℚ D)) =
      if D = crossed then 1 else 0 := fun _ => Finsupp.single_apply
  rw [weight, ClosingPattern.closure_of, map_zsmul, map_zsmul, hc, zsmul_eq_mul, downEnds]
  norm_num

/-- The coefficient for a product of `phi` or its inverse with `phi` or its inverse, placed along `e`
and `e'`. -/
theorem crossing_closureSeries (e e' : Fin 3 ↪ Fin 2 ⊕ Fin 2) {n m : ℤ} (hn : n = 1 ∨ n = -1)
    (hm : m = 1 ∨ m = -1) :
    crossing (circle.closureSeries ℚ (StrandPlacement.placeSeries ℚ e (phi ^ n).val *
      StrandPlacement.placeSeries ℚ e' (phi ^ m).val)) = n * weight e + m * weight e' := by
  have hp : ∀ (e : Fin 3 ↪ Fin 2 ⊕ Fin 2) (x) (d), component _ d (StrandPlacement.placeSeries ℚ e x) =
      StrandPlacement.place ℚ e (component _ d x) := fun e x d =>
    CompletedChordAlgebra.component_pull ℚ _ d x
  have hw : ∀ (e : Fin 3 ↪ Fin 2 ⊕ Fin 2) (n : ℤ), coefficient ℚ (unframe ℚ 1 (circle.closure ℚ
      (StrandPlacement.place ℚ e (n • ChordAlgebra.of ℚ (Fin 3) two)))) = n * weight e := fun e n => by
    rw [map_zsmul, StrandPlacement.place_of, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul, weight]
  change coefficient ℚ (unframe ℚ 1 (circle.closure ℚ (component _ 2 (_ * _)))) = _
  obtain ⟨h0, h1, h2⟩ := component_phi n hn
  obtain ⟨k0, k1, k2⟩ := component_phi m hm
  rw [GradedCompletion.component_mul,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [hp, h0, h1, h2, k0, k1, k2, map_one, map_zero, one_mul, mul_one, zero_mul, zero_add]
  rw [map_add, map_add, map_add, hw, hw, add_comm]

end Published2.ClosedBraid.TwoStrands

end
