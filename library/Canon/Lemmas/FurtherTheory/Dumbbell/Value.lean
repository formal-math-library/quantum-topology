/-
The dumbbell in a disc with a positively coloured stick is zero.
-/
import Canon.Lemmas.FurtherTheory.Dumbbell.States
import Canon.Lemmas.Skein.StripGraph.Final
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum

/-!
# The dumbbell in the plane vanishes

The dumbbell with loops coloured one and stick coloured two lies in the plane, where each loop
bounds a disc, as in a lollipop with a positively coloured stick.  Its two states are one circle,
with the coefficient `1`, and two circles, with the coefficient `-δ⁻¹`, so its skein is
`δ - δ⁻¹ δ² = 0`.

## Main results

* `FurtherTheory.Dumbbell.isColouredSkein_iff`: the skein of the dumbbell is zero.
-/

open scoped Manifold ContDiff
open Set Skein Skein.StripGraph Skein.RingGraph
open Skein.StripGraphExamples (dumbbell)

noncomputable section

namespace FurtherTheory.Dumbbell

/-- Identities on every edge. -/
def straight (e : Fin 3) : TemperleyLiebB.Diagram (colour e) (colour e) :=
  TemperleyLiebB.Diagram.id (colour e)

/-- The turnback on the stick. -/
def turned : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e) :=
  Function.update straight 2 (TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) :
    TemperleyLiebB.Diagram 2 2)

/-- There are just these two choices of diagrams. -/
theorem eq_straight_or_turned (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) :
    D = straight ∨ D = turned := by
  have h1 : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  have h2 : ∀ E : TemperleyLiebB.Diagram 2 2,
      E = TemperleyLiebB.Diagram.id 2 ∨ E = TemperleyLiebB.Diagram.cupCap 0 (by decide) := by
    decide
  rcases h2 (D 2) with h | h
  · left
    funext e
    fin_cases e
    · exact h1.elim _ _
    · exact h1.elim _ _
    · exact h
  · right
    funext e
    fin_cases e
    · exact h1.elim _ _
    · exact h1.elim _ _
    · exact h.trans (Function.update_self (β := fun e => TemperleyLiebB.Diagram (colour e)
        (colour e)) 2 _ straight).symm

/-- The straight choice is not the turned one. -/
theorem straight_ne_turned : straight ≠ turned := fun h => by
  have h2 := (congrFun h 2).trans (Function.update_self (β := fun e =>
    TemperleyLiebB.Diagram (colour e) (colour e)) 2 _ straight)
  exact (show TemperleyLiebB.Diagram.id 2 ≠ TemperleyLiebB.Diagram.cupCap 0 (by decide) by decide)
    h2

/-- The product of the coefficients of a choice is that on the stick. -/
theorem prod_coeff (δ : ℂ) (D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) :
    (∏ e, (TemperleyLiebB.TL.basis ℂ δ (colour e)).repr
        (TemperleyLiebB.jonesWenzl ℂ δ (colour e)) (D e)) =
      (TemperleyLiebB.TL.basis ℂ δ 2).repr (TemperleyLiebB.jonesWenzl ℂ δ 2)
        (D 2 : TemperleyLiebB.Diagram 2 2) := by
  have h1 : ∀ d : TemperleyLiebB.Diagram 1 1,
      (TemperleyLiebB.TL.basis ℂ δ 1).repr (TemperleyLiebB.jonesWenzl ℂ δ 1) d = 1 := fun d => by
    have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
      Fintype.card_le_one_iff_subsingleton.1 (by decide)
    rw [TemperleyLiebB.jonesWenzl_one, ← TemperleyLiebB.TL.basis_id, Module.Basis.repr_self,
      Subsingleton.elim d (TemperleyLiebB.Diagram.id 1), Finsupp.single_eq_same]
  rw [Fin.prod_univ_three]
  exact (congrArg (· * _) ((congrArg₂ (· * ·) (h1 (D 0)) (h1 (D 1))).trans (one_mul 1))).trans
    (one_mul _)

variable (o : Manifold.Orientation (𝓡 2) Plane) (A : ℂˣ)

/-- The band over a curve round one hole exists and has the class of a trivial circle. -/
theorem exists_link_side (b : Bool) :
    ∃ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Plane × ℝ),
      (L : Set (Plane × ℝ)) = side b ×ˢ Icc (-1) 1 ∧
      SkeinModule.mk (thickenedOrientation o) ℂ A L =
        (-(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) •
          (1 : SkeinModule (thickenedOrientation o) ℂ A) := by
  have hlt : (if b then 1 / 2 else -5 : ℝ) < (if b then 5 else -(1 / 2)) := by
    cases b <;> norm_num
  obtain ⟨L, hL⟩ := exists_framedLink_oval hlt factor_spec.2.1 factor_spec.2.2.2
  exact ⟨L, hL, mk_oval o A hlt factor_spec.2.1 factor_spec.2.2.2 hL⟩

/-- **The dumbbell in the plane vanishes.**  Coloured one, one and two it has exactly one skein,
which is zero. -/
theorem isColouredSkein_iff (x : SkeinModule (thickenedOrientation o) ℂ A) :
    dumbbell.IsColouredSkein o A colour x ↔ x = 0 := by
  set δ : ℂ := -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 with hδ
  set u : SkeinModule (thickenedOrientation o) ℂ A := 1
  obtain ⟨L₁, hL₁⟩ := exists_framedLink_oval (a := -5) (b := 5) (by norm_num) factor_spec.1
    factor_spec.2.2.1
  have hv₁ : SkeinModule.mk (thickenedOrientation o) ℂ A L₁ = δ • u :=
    mk_oval o A (by norm_num) factor_spec.1 factor_spec.2.2.1 hL₁
  obtain ⟨Ll, hLl, hvl⟩ := exists_link_side o A false
  obtain ⟨Lr, hLr, hvr⟩ := exists_link_side o A true
  have hd : Disjoint (Prod.fst '' (Ll : Set (Plane × ℝ))) (Prod.fst '' (Lr : Set (Plane × ℝ))) := by
    rw [hLl, hLr]
    refine Disjoint.mono (fst_image_prod_subset _ _) (fst_image_prod_subset _ _) ?_
    rw [disjoint_left]
    intro p h1 h2
    rw [mem_side_iff] at h1 h2
    simp [sign] at h1 h2
    linarith [h1.1.1, h2.1.1]
  have hL₂ : ((Ll.union Lr : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Plane × ℝ)) : Set (Plane × ℝ)) =
      apart ×ˢ Icc (-1) 1 := by
    rw [FramedLink.coe_union (LinkClass.disjoint_of_disjoint_fst hd), hLl, hLr, ← union_prod]
    rfl
  have hv₂ : SkeinModule.mk (thickenedOrientation o) ℂ A (Ll.union Lr) = (δ * δ) • u := by
    rw [← SkeinAlgebra.mk_mul_mk_of_disjoint o ℂ A hd
      (FramedLink.coe_union (LinkClass.disjoint_of_disjoint_fst hd)), hvl, hvr, smul_mul_smul_comm]
    simp [hδ, u]
  let L : (∀ e, TemperleyLiebB.Diagram (colour e) (colour e)) →
      FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Plane × ℝ) :=
    fun D => if D = straight then L₁ else Ll.union Lr
  have hex : dumbbell.IsColouredSkein o A colour 0 := by
    refine ⟨L, fun D => ?_, ?_⟩
    · rcases eq_straight_or_turned D with rfl | rfl
      · exact ⟨around, isState_around _ rfl, by simp only [L, if_true]; exact hL₁⟩
      · exact ⟨apart, isState_apart _ (Function.update_self (β := fun e =>
          TemperleyLiebB.Diagram (colour e) (colour e)) 2 _ straight), by
          simp only [L, if_neg straight_ne_turned.symm]; exact hL₂⟩
    · have hu : (Finset.univ : Finset (∀ e, TemperleyLiebB.Diagram (colour e) (colour e))) =
          {straight, turned} := by
        ext D
        simpa using eq_straight_or_turned D
      rw [hu, Finset.sum_pair straight_ne_turned]
      simp only [L, if_true, if_neg straight_ne_turned.symm, prod_coeff, hv₁, hv₂]
      rw [show (turned 2 : TemperleyLiebB.Diagram 2 2) = TemperleyLiebB.Diagram.cupCap 0
          (Nat.lt_succ_self 1) from Function.update_self (β := fun e =>
            TemperleyLiebB.Diagram (colour e) (colour e)) 2 _ straight,
        show (straight 2 : TemperleyLiebB.Diagram 2 2) = TemperleyLiebB.Diagram.id 2 from rfl,
        smul_smul, smul_smul, ← add_smul]
      have hne : TemperleyLiebB.Diagram.cupCap 0 (Nat.lt_succ_self 1) ≠
          TemperleyLiebB.Diagram.id 2 := by decide
      rw [TemperleyLiebB.jonesWenzl_two, map_sub, map_smul, ← TemperleyLiebB.TL.basis_id,
        TemperleyLiebB.TL.gen, Module.Basis.repr_self, Module.Basis.repr_self]
      simp only [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hne, Finsupp.single_eq_of_ne hne.symm, smul_eq_mul]
      rw [Ring.inverse_eq_inv']
      rcases eq_or_ne δ 0 with h | h
      · simp [h]
      · rw [show (1 - δ⁻¹ * 0) * δ + (0 - δ⁻¹ * 1) * (δ * δ) = 0 by field_simp; ring, zero_smul]
  refine ⟨fun hx => ?_, fun hx => hx ▸ hex⟩
  obtain ⟨L', hL', rfl⟩ := hx
  obtain ⟨L'', hL'', h0⟩ := hex
  rw [h0]
  refine Finset.sum_congr rfl fun D _ => congrArg _ ?_
  obtain ⟨C, hC, hCL⟩ := hL' D
  obtain ⟨C', hC', hCL'⟩ := hL'' D
  exact mk_eq_of_isState o ℂ A hC hC' hCL hCL'

end FurtherTheory.Dumbbell

end
