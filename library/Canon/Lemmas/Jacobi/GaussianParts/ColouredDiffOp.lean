import Canon.Jacobi.GluingPairing
import Canon.Lemmas.Jacobi.GaussianParts.Balanced
import Canon.Lemmas.Jacobi.Wheeling.AllColours
import Canon.Lemmas.Jacobi.Wheeling.ContractAdjunction
import Canon.Lemmas.Jacobi.WheelingExp

/-!
# Differential operators of coloured open diagrams

A coloured open diagram acts on coloured open diagrams by gluing all its legs to legs of the
same colours. The operator of a product is the composite of the operators, and the wheeling maps
at the colours of a list are together the operator of the product of the wheels elements at
these colours.

## Main definitions and results

* `Jacobi.GaussianParts.colouredDiffOp`: the operators.
* `Jacobi.GaussianParts.colouredDiffOp_mul`: the operator of a product.
* `Jacobi.GaussianParts.wheelingOver_eq_sum`: the wheeling maps at several colours.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

section operators

variable (k : Type*) [CommRing k] {p : ℕ}

/-- Isomorphic coloured diagrams give the same sum of gluings. -/
theorem glueSum_forgetColours_iso {C C' : TangleDiagram (Colour p)}
    (h : Iso (colourKinds p) C C') (D : TangleDiagram (Colour p)) :
    C'.forgetColours.glueSum k (colourKinds p) C'.site D =
      C.forgetColours.glueSum k (colourKinds p) C.site D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  refine Eq.trans ?_ (glueSum_iso_left k (colourKinds p) (C := C.forgetColours)
    (C' := C'.forgetColours) f g hgraph _ D)
  refine congrArg (fun A => C'.forgetColours.glueSum k (colourKinds p) A D) (funext fun l => ?_)
  have e := site_of_iso g hlegs (g.symm l)
  rwa [g.apply_symm_apply] at e

/-- The operator of the classes of coloured open diagrams: all legs are glued to legs of the
same colours in all possible ways. -/
def colouredDiffOp : TangleSpace k (colourKinds p) →ₗ[k]
    TangleSpace k (colourKinds p) →ₗ[k] TangleSpace k (colourKinds p) :=
  TangleSpace.lift
    (fun C => TangleSpace.lift (fun D => C.forgetColours.glueSum k (colourKinds p) C.site D)
      (fun _ _ h => glueSum_iso_right _ k _ _ h)
      (fun D v _ _ hij => glueSum_swapSlots_right _ D k _ _ v hij)
      (fun D v w hD hvw => glueSum_ihx_right _ D k _ _ v w hD hvw)
      (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp [colourKinds]))
      (fun _ _ _ hs _ => absurd hs (by simp [colourKinds])))
    (fun _ _ h => TangleSpace.hom_ext fun D => by
      rw [TangleSpace.lift_of, TangleSpace.lift_of]
      exact glueSum_forgetColours_iso k h D)
    (fun C v _ _ hij => TangleSpace.hom_ext fun D => by
      rw [TangleSpace.lift_of, LinearMap.neg_apply, TangleSpace.lift_of]
      exact glueSum_swapSlots_left C.forgetColours D k _ _ v hij)
    (fun C v w hC hvw => TangleSpace.hom_ext fun D => by
      rw [TangleSpace.lift_of, LinearMap.add_apply, TangleSpace.lift_of, TangleSpace.lift_of]
      exact glueSum_ihx_left C.forgetColours D k _ _ v w hC hvw)
    (fun _ _ _ _ _ _ _ hs _ => absurd hs (by simp [colourKinds]))
    (fun _ _ _ hs _ => absurd hs (by simp [colourKinds]))

/-- The operator of a diagram on a diagram is the sum of their gluings with equal colours. -/
theorem colouredDiffOp_of_of (C D : TangleDiagram (Colour p)) :
    colouredDiffOp k (of k _ C) (of k _ D) =
      C.forgetColours.glueSum k (colourKinds p) C.site D := by
  rw [colouredDiffOp, TangleSpace.lift_of, TangleSpace.lift_of]

/-- The operator of the disjoint union is the composite of the operators. -/
theorem colouredDiffOp_mul (a b x : TangleSpace k (colourKinds p)) :
    colouredDiffOp k (a * b) x = colouredDiffOp k a (colouredDiffOp k b x) := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof C₁ =>
    induction b using TangleSpace.induction_on with
    | h0 => simp
    | hof C₂ =>
      induction x using TangleSpace.induction_on with
      | h0 => simp
      | hof D =>
        rw [colouredOpenAlgebra.of_mul_of, colouredDiffOp_of_of, colouredDiffOp_of_of]
        have e : (C₁.stack C₂).forgetColours.glueSum k (colourKinds p) (C₁.stack C₂).site D =
            (unionAt () C₁.forgetColours C₂.forgetColours).glueSum k (colourKinds p)
              (Sum.elim C₁.site C₂.site) D := by
          refine Eq.trans ?_ (glueSum_iso_left k (colourKinds p)
            (C := unionAt () C₁.forgetColours C₂.forgetColours)
            (C' := (C₁.stack C₂).forgetColours) (Equiv.refl _) (Equiv.refl _)
            (Diagram.eq_map_sumCongr_refl _) _ D)
          exact congrArg (fun A => (C₁.stack C₂).forgetColours.glueSum k (colourKinds p) A D)
            (funext fun l => match l with
              | Sum.inl l => stack_site_inl C₁ C₂ l
              | Sum.inr l => stack_site_inr C₁ C₂ l)
        refine Eq.trans e ((glueSum_unionAt_left k _ _ _ _ _ D).trans ?_)
        conv_rhs => rw [glueSum, map_sum]
        refine Finset.sum_congr rfl fun φ _ => ?_
        split_ifs
        · rw [colouredDiffOp_of_of]
        · rw [map_zero]
      | hadd y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
      | hsmul c y hy => rw [map_smul, map_smul, map_smul, hy]
    | hadd y y' hy hy' =>
      rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hy, hy']
    | hsmul c y hy =>
      rw [mul_smul_comm, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
        hy]
  | hadd y y' hy hy' =>
    rw [add_mul, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hy, hy']
  | hsmul c y hy =>
    rw [smul_mul_assoc, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hy]

/-- The operator of the unit is the identity. -/
theorem colouredDiffOp_one (x : TangleSpace k (colourKinds p)) :
    colouredDiffOp k 1 x = x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D =>
    have : IsEmpty (TangleDiagram.empty (Colour p)).forgetColours.V :=
      inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty (Colour p)).forgetColours.L :=
      inferInstanceAs (IsEmpty Empty)
    rw [colouredOpenAlgebra.one_def, colouredDiffOp_of_of, glueSum]
    let φ₀ : (TangleDiagram.empty (Colour p)).forgetColours.L ↪ D.L :=
      ⟨fun c => isEmptyElim c, fun c => isEmptyElim c⟩
    rw [Fintype.sum_eq_single φ₀
        (fun φ hφ => absurd (DFunLike.ext _ _ fun c => isEmptyElim c) hφ),
      dif_pos ⟨fun c => isEmptyElim c, glueAdmissible_of_isEmpty _ D φ₀⟩]
    exact TangleSpace.of_iso (iso_glueInto_of_isEmpty _ D φ₀ _ _)
  | hadd y y' hy hy' => rw [map_add, hy, hy']
  | hsmul c y hy => rw [map_smul, hy]

/-- At one colour it is the diagrammatic differential operator. -/
theorem colouredDiffOp_atColour [Invertible (2 : k)] (s : Colour p) (c : OpenSpace k)
    (x : TangleSpace k (colourKinds p)) :
    colouredDiffOp k (atColour k s c) x = diffOp k s (Or.inl rfl) c x := by
  induction c using TangleSpace.induction_on with
  | h0 => simp
  | hof C =>
    induction x using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      rw [atColour, AlgHom.ofLinearMap_apply, recolour_of, openClass_cls,
        openValue_of_linked _ C.linked_leg, colouredDiffOp_of_of, diffOp_of_of, ← glueSum_const]
      let C' := (colouredTangle C.graph (fun _ : C.L => s) C.linked_leg).forgetColours
      refine Eq.trans ?_ (glueSum_iso_left k (colourKinds p) (C := C) (C' := C') (Equiv.refl C.V)
        (Equiv.refl C.L) (Diagram.eq_map_sumCongr_refl C.graph) (fun _ => s) D)
      exact congrArg (fun A => C'.glueSum k (colourKinds p) A D)
        (funext fun l => (colouredTangle C.graph (fun _ : C.L => s) C.linked_leg).site_eq_of_mem
          ((mem_colouredTangle_legs C.graph _ C.linked_leg _ l).mpr rfl))
    | hadd y y' hy hy' => rw [map_add, map_add, hy, hy']
    | hsmul r y hy => rw [map_smul, map_smul, hy]
  | hadd y y' hy hy' => rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      hy, hy']
  | hsmul r y hy => rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      hy]

end operators

variable {k : Type*} [Field k] [CharZero k] {p : ℕ}

omit [CharZero k] in
/-- A balanced diagram of a higher degree than twice that of the argument acts by zero. -/
theorem colouredDiffOp_eq_zero {i d : ℕ} {a x : TangleSpace k (colourKinds p)}
    (ha : a ∈ balancedPart k p i) (hx : x ∈ degreePart k (colourKinds p) d) (h : 2 * d < i) :
    colouredDiffOp k a x = 0 := by
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨C, -, -, hL, rfl⟩ := hy
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨D, hD, rfl⟩ := hz
      rw [colouredDiffOp_of_of, glueSum]
      refine Finset.sum_eq_zero fun φ _ => ?_
      have h1 : Fintype.card C.L ≤ Fintype.card D.L := Fintype.card_le_of_embedding φ
      have h2 := D.two_dvd_card
      have h3 : (Fintype.card D.V + Fintype.card D.L) / 2 = d := hD
      omega
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [map_smul, LinearMap.smul_apply, hy, smul_zero]

omit [CharZero k] in
/-- A diagram of degree `d` has at most `2d` legs of one colour. -/
theorem degreePart_le_legsLE (s : Colour p) (d : ℕ) :
    degreePart k (colourKinds p) d ≤ legsLE k (colourKinds p) s (2 * d) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  refine of_mem_legsLE k _ s D ?_
  have h1 : D.numLegs s ≤ Fintype.card D.L := (D.legs_nodup s).length_le_card
  have h2 := D.two_dvd_card
  have h3 : (Fintype.card D.V + Fintype.card D.L) / 2 = d := hD
  omega

/-- **The wheeling maps at the colours of a list are the operator of the product of the wheels
elements at these colours.** -/
theorem wheelingOver_eq_sum {d : ℕ} (l : List (Colour p))
    (h : ∀ s ∈ l, colourKinds p s = SiteKind.asterisk ∨
      colourKinds p s = SiteKind.circledAsterisk)
    {x : TangleSpace k (colourKinds p)} (hx : x ∈ degreePart k (colourKinds p) d) :
    wheelingOver k (colourKinds p) l h x =
      ∑ i ∈ Finset.range (2 * d + 1),
        colouredDiffOp k (GradedCompletion.component _ i (l.map (wheelsColour k)).prod) x := by
  induction l with
  | nil =>
    rw [wheelingOver_nil, LinearMap.id_apply, List.map_nil, List.prod_nil, Finset.sum_eq_single 0]
    · rw [GradedCompletion.component_zero_one, colouredDiffOp_one]
    · intro i _ hi
      rw [GradedCompletion.component_one, if_neg hi, map_zero, LinearMap.zero_apply]
    · simp
  | cons s l ih =>
    have hy := wheelingOver_mem_degreePart k (colourKinds p) l
      (fun t ht => h t (List.mem_cons_of_mem _ ht)) hx
    rw [wheelingOver_cons, LinearMap.comp_apply,
      wheelingMap_eq_diffOpUpTo k s _ (degreePart_le_legsLE s d hy), diffOpUpTo_apply,
      LinearMap.sum_apply, List.map_cons, List.prod_cons]
    simp only [← colouredDiffOp_atColour, ← union_one_eq_atColour, ← component_wheelsColour,
      ih fun t ht => h t (List.mem_cons_of_mem _ ht), map_sum, ← colouredDiffOp_mul]
    symm
    simp only [GradedCompletion.component_mul, map_sum, LinearMap.sum_apply]
    refine Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun i j => colouredDiffOp k (GradedCompletion.component _ i (wheelsColour k s) *
        GradedCompletion.component _ j (l.map (wheelsColour k)).prod) x) _ fun i j _ hij => ?_
    refine colouredDiffOp_eq_zero (SetLike.mul_mem_graded (A := balancedPart k p)
      (wheelsColour_mem_balancedSeries s i)
      ((Submonoid.list_prod_mem _ fun G hG => ?_ :
        (l.map (wheelsColour k)).prod ∈ balancedSeries k p) j)) hx hij
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hG
    exact wheelsColour_mem_balancedSeries c

end GaussianParts

end Jacobi

end
