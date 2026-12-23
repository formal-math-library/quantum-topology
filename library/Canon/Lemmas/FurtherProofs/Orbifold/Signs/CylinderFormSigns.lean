/-
The signs of the limits over a slice belong to a two-form on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.FormSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CylinderForm

/-!
# The signs of a slice and the two-form of its cylinder

The cylinder over a slice is a four-orbifold with two ends.  The signs of the operators over the
cylinder which are in normal form for a one-form on the slice belong to the two-form of the cylinder
which this one-form gives.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.exists_areFormSigns`
-/

open Function Set
open FurtherProofs.InstantonKnot (IsMultiple hull subset_hull)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum.NormalSigns

open FurtherProofs.Orbifold.LongNeck (bothLabels bothSigns)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J} (D : N.NormalSigns)

/-- The signs of the slice at both ends of the cylinder. -/
private def atEnds (k : Fin 1 ⊕ Fin 1) :
    (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).NormalSigns where
  unitForm := D.unitForm.atEnds k
  degree := degreesAtEnds D.degree k
  degree_inr := by rcases k with k | k <;> exact D.degree_inr
  signs := signsAtEnds D.signs k
  areNormalSigns := by rcases k with k | k <;> exact D.areNormalSigns

private theorem atEnds_eq : D.atEnds = bothSigns (fun _ => D) fun _ => D :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

open QuaternionBundle.Ends (labelClass_one labelSign)

/-- With one end on each side the order of the ends does not matter. -/
private theorem labelSign_eq {κ : Type*} [Fintype κ] {ε : κ → ℝ} (hε : Injective ε)
    {K : κ → SliceDatum J} {v : ∀ k, (K k).UnitForm} (r r' : κ → ℕ) (d : ∀ k, Label (v k) → ZMod 2)
    (c : ZMod 2) : labelSign ε r d c = labelSign ε r' d c := by
  have h1 (r : κ → ℕ) (j k) : ¬(ε j = ε k ∧ r k < r j) := fun h => (hε h.1 ▸ h.2).false
  funext x k t
  simp [labelSign, InstantonKnot.endSign, h1]

private theorem exists_atEnds (hN : N.term.IsRegular) (r : Fin 1 ⊕ Fin 1 → ℕ) :
    ∃ σ, N.cylinder.AreFormSigns D.atEnds r D.unitForm.twoForm σ ∧
      ∀ s t : Label D.unitForm, IsMultiple 1 (N.lines 1 s.term t.term) (D.signs t s)
        (σ (s.atEnds t) 1) := by
  obtain ⟨τ, h1, h2, h3⟩ := D.areNormalSigns.exists_areLabelSigns hN
  have h0 : Injective (Sum.elim (fun _ => -1) fun _ => 1 : Fin 1 ⊕ Fin 1 → ℝ) := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (Subsingleton.elim i j)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact congrArg Sum.inr (Subsingleton.elim i j)
  have hw : N.cylinder.IsAtEnds (fun k => (D.atEnds k).unitForm) D.unitForm.twoForm :=
    ⟨0, Sum.rec (fun _ _ _ => rfl) fun _ _ _ => rfl⟩
  have hE := (N.cylinder.hasEnds_isMoving (v := fun k => (D.atEnds k).unitForm)
    (Sum.rec (fun _ => hN) fun _ => hN)).1 1
  refine ⟨fun x => τ (x (.inl 0)) (x (.inr 0)), ⟨fun x G => ?_,
    labelSign_eq h0 r (fun _ => 0) (degreesAtEnds D.degree) 0 ▸ h2, fun C => ?_⟩, h1⟩
  · exact zero_add (∑ k, degreesAtEnds D.degree k (x k)) ▸ h3 x G
  · have h4 := hE.isOperatorClass fun k => .inr (C k)
    obtain ⟨c, hc, h5⟩ := ((h2.orientsMoving fun k => .inr (C k)).orients 1).exists_isMultiple
      (h4.orients_complexSigns D.unitForm.twoForm.jetStructure_comp_self
        D.unitForm.twoForm.lpStructure_comp_self fun L hL =>
          hw.isAlmostComplex (labelClass_one (W := N.cylinder) (fun k => .inr (C k)) ▸ hL)
            fun k => (C k).2.2) h4
    let s : Label D.unitForm := .inr (C (.inl 0))
    let t : Label D.unitForm := .inr (C (.inr 0))
    obtain ⟨p, q, S, hS, i⟩ := (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 s s
      t).whole.exists_isInvertible
    have h6 : N.cylinder.labelClass (fun k => .inr (C k) : ∀ k, Label (D.atEnds k).unitForm) 1 =
        hull (N.lines 1 s.term t.term) :=
      (congrArg (fun x : ∀ k, Label (D.unitForm.atEnds k) => N.cylinder.labelClass x 1)
        (funext (Sum.rec (Fin.forall_fin_one.2 rfl) (Fin.forall_fin_one.2 rfl)))).trans
          (labelClass_atEnds hN s t)
    have h7 := (D.areNormalSigns.isNormalLine (by norm_num)).eq_given (mem_range_self (C (.inr 0)))
      (mem_range_self (C (.inl 0))) S ((lines_neg (N := N) ..).ge hS) i
    have key {x y z : ℤ} (h1 : x = c * y) (h2 : y = 1 * z) (h3 : x = 1 * z) (h4 : y * y = 1) :
        c = 1 := by linear_combination (1 - c) * h4 - y * h1 + y * h3 - y * h2
    have h8 := h6.ge (subset_hull _ hS)
    exact key (h5 S h8 i) (h1 s t S hS i) h7
      (((h2.orientsMoving fun k => .inr (C k)).orients 1).mul_self h8 i) ▸ h5

/-- **The signs of a slice** belong to the two-form of the cylinder over it. -/
theorem exists_areFormSigns (hN : N.term.IsRegular) (r : Fin 1 ⊕ Fin 1 → ℕ) :
    ∃ σ, N.cylinder.AreFormSigns (bothSigns (fun _ => D) fun _ => D) r D.unitForm.twoForm σ ∧
      ∀ s t : Label D.unitForm, IsMultiple 1 (N.lines 1 s.term t.term) (D.signs t s)
        (σ (bothLabels (fun _ => s) fun _ => t) 1) := by
  have h1 (D' : ∀ k : Fin 1 ⊕ Fin 1,
      (Sum.elim (fun _ => N) (fun _ => N) k : SliceDatum J).NormalSigns) (h : D' = D.atEnds) :
      ∃ σ, N.cylinder.AreFormSigns D' r D.unitForm.twoForm σ ∧
        ∀ (s t : Label D.unitForm) (x : ∀ k, Label (D' k).unitForm), HEq (x (.inl 0)) s →
          HEq (x (.inr 0)) t →
            IsMultiple 1 (N.lines 1 s.term t.term) (D.signs t s) (σ x 1) := by
    subst h
    obtain ⟨σ, h1, h2⟩ := D.exists_atEnds hN r
    refine ⟨σ, h1, fun s t x hs ht => ?_⟩
    obtain rfl : x = s.atEnds t := funext (Sum.rec (Fin.forall_fin_one.2 (eq_of_heq hs))
      (Fin.forall_fin_one.2 (eq_of_heq ht)))
    exact h2 s t
  obtain ⟨σ, h2, h3⟩ := h1 _ D.atEnds_eq.symm
  exact ⟨σ, h2, fun s t => h3 s t _ .rfl .rfl⟩

end FurtherProofs.Orbifold.SliceDatum.NormalSigns
