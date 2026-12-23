/-
The holonomy along a segment is group-like.
-/
import Canon.Lemmas.Jacobi.Strands.Holonomy
import Canon.Lemmas.Jacobi.Strands.StrandSplit
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The holonomy is group-like

Splitting the holonomy and the product of its two copies both multiply over consecutive intervals.
In the first degree where they differ the difference would add over intervals; it is also at most
quadratic in the mass of the interval, as a connected diagram is primitive and the other terms have
two factors.  So there is no such degree.

## Main results

* `Jacobi.Strands.holonomy_mem_groupLikeSeries`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Classical TensorProduct

noncomputable section

namespace Jacobi.Strands

variable {n : ℕ} (p v : Feet n)

/-- The graph of a piece is connected. -/
theorem Piece.graph_connected (P : Piece n) : P.diagram.graph.Connected :=
  ⟨⟨Sum.inr (0 : Fin (P.s + 1))⟩, fun a b => (P.connected a).trans (P.connected b).symm⟩

/-- A piece is primitive. -/
theorem splitHom_value (P : Piece n) :
    splitHom ℝ (Fin n) P.value = P.value ⊗ₜ 1 + 1 ⊗ₜ P.value := by
  rw [Piece.value, map_smul, splitHom_of_connected _ P.graph_connected, smul_add,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- The mass over an interval of the pieces of degree at most `d`. -/
def totalMass (d : ℕ) (a b : ℝ) : ℝ :=
  ∑ P ∈ (finite_piece_degree (n := n) d).toFinset,
    intervalMass (pieceDensity p v) (pieceParameter p v) P a b

theorem totalMass_nonneg (d : ℕ) (a b : ℝ) : 0 ≤ totalMass p v d a b :=
  Finset.sum_nonneg fun P _ => intervalMass_nonneg P a b

theorem continuous_totalMass (d : ℕ) : Continuous fun q : ℝ × ℝ => totalMass p v d q.1 q.2 :=
  continuous_finsetSum _ fun P _ => continuous_intervalMass (isDensityFamily_piece p v) P

theorem totalMass_add (d : ℕ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    totalMass p v d a b = totalMass p v d a c + totalMass p v d c b := by
  rw [totalMass, totalMass, totalMass, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun P _ =>
    (intervalMass_add (isDensityFamily_piece p v) P hac hcb).symm

/-- The total mass over all parameters of the pieces of degree at most `d`. -/
def fullMass (d : ℕ) : ℝ :=
  ∑ P ∈ (finite_piece_degree (n := n) d).toFinset, ∫ u, |pieceDensity p v P u|

/-- A product of at least two masses is quadratically small. -/
theorem prod_intervalMass_le_sq {d : ℕ} {L : List (Piece n)} (hL : ∀ P ∈ L, P.degree ≤ d)
    (h2 : 2 ≤ L.length) (hd : L.length ≤ d) (a b : ℝ) :
    (L.map fun P => intervalMass (pieceDensity p v) (pieceParameter p v) P a b).prod ≤
      totalMass p v d a b ^ 2 * (1 + fullMass p v d) ^ d := by
  have hfull : 0 ≤ fullMass p v d :=
    Finset.sum_nonneg fun P _ => MeasureTheory.integral_nonneg fun u => abs_nonneg _
  have hle : ∀ P ∈ L, intervalMass (pieceDensity p v) (pieceParameter p v) P a b ≤
      totalMass p v d a b := fun P hP =>
    Finset.single_le_sum (f := fun P => intervalMass (pieceDensity p v) (pieceParameter p v) P a b)
      (fun Q _ => intervalMass_nonneg Q a b)
      ((Set.Finite.mem_toFinset _).2 (hL P hP))
  have hbd : totalMass p v d a b ≤ fullMass p v d := Finset.sum_le_sum fun P _ => by
    refine (le_abs_self _).trans ((abs_iterated_le (isDensityFamily_piece p v).abs [P] a b).trans ?_)
    simp
  refine (List.prod_map_le_prod_map₀ _ (fun _ => totalMass p v d a b)
    (fun P _ => intervalMass_nonneg P a b) hle).trans ?_
  rw [List.map_const', List.prod_replicate, ← Nat.add_sub_cancel' h2, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (pow_le_pow_left₀ (totalMass_nonneg p v d a b) (hbd.trans (le_add_of_nonneg_left
    zero_le_one)) _).trans (pow_le_pow_right₀ (le_add_of_nonneg_right hfull) (by omega))

/-- The term of degree zero of the holonomy is one. -/
theorem holonomyTerm_zero (a b : ℝ) : holonomyTerm p v 0 a b = 1 := by
  rw [holonomyTerm, Finset.sum_eq_single ([] : List (Piece n))]
  · simp [iterated_nil]
  · intro L hL hne
    obtain ⟨P, M, rfl⟩ := List.exists_cons_of_ne_nil hne
    have := P.degree_pos
    simp at hL
    omega
  · simp

/-- The coefficients of the product of the two copies of the holonomy. -/
theorem coeff_squareSeries_holonomy (d : ℕ) (a b : ℝ) :
    PowerSeries.coeff d (squareSeries (holonomy p v a b).1) =
      ∑ x ∈ Finset.antidiagonal d, holonomyTerm p v x.1 a b ⊗ₜ holonomyTerm p v x.2 a b := by
  rw [squareSeries, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map, holonomy, PowerSeries.coeff_mk,
    RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]

/-- The coefficients of the splitting of the holonomy. -/
theorem coeff_splitHom_holonomy (d : ℕ) (a b : ℝ) :
    PowerSeries.coeff d (PowerSeries.mapAlgHom (splitHom ℝ (Fin n)) (holonomy p v a b).1) =
      splitHom ℝ (Fin n) (holonomyTerm p v d a b) := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  simp only [holonomy, PowerSeries.coeff_mk, RingHom.coe_coe]

/-- The difference of the splitting and the square in degree `d`. -/
def defect (d : ℕ) (a b : ℝ) :
    StrandSpace ℝ (Fin n) ⊗[ℝ] StrandSpace ℝ (Fin n) :=
  PowerSeries.coeff d (PowerSeries.mapAlgHom (splitHom ℝ (Fin n)) (holonomy p v a b).1) -
    PowerSeries.coeff d (squareSeries (holonomy p v a b).1)

/-- The mass is quadratic on the defect. -/
theorem exists_defect_bound (φ : Module.Dual ℝ (StrandSpace ℝ (Fin n) ⊗[ℝ] StrandSpace ℝ (Fin n)))
    (d : ℕ) : ∃ C : ℝ, ∀ a b, |φ (defect p v d a b)| ≤ C * totalMass p v d a b ^ 2 := by
  set it := iterated (pieceDensity p v) (pieceParameter p v)
  set S : ℕ → Finset (List (Piece n)) := fun e => (finite_pieceLists (n := n) e).toFinset
  have hS : ∀ e L, L ∈ S e ↔ (L.map Piece.degree).sum = e := fun e L => Set.Finite.mem_toFinset _
  have hlen : ∀ e L, L ∈ S e → L.length ≤ e ∧ ∀ P ∈ L, P.degree ≤ e := fun e L hL => by
    rw [hS] at hL
    subst hL
    have := List.card_nsmul_le_sum (L.map Piece.degree) 1 fun x hx => by
      obtain ⟨P, -, rfl⟩ := List.mem_map.1 hx
      exact P.degree_pos
    simp at this
    exact ⟨this, fun P hP => List.le_sum_of_mem (List.mem_map_of_mem hP)⟩
  -- the coefficients
  set α : List (Piece n) → ℝ := fun L =>
    φ (splitHom ℝ (Fin n) (L.map Piece.value).prod - (L.map Piece.value).prod ⊗ₜ 1 -
      1 ⊗ₜ (L.map Piece.value).prod) with hα
  set β : List (Piece n) → List (Piece n) → ℝ := fun L M =>
    φ ((L.map Piece.value).prod ⊗ₜ (M.map Piece.value).prod)
  set c := (1 + fullMass p v d) ^ d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, fun a b => ?_⟩
    simp [defect, coeff_squareSeries_holonomy, coeff_splitHom_holonomy, holonomyTerm_zero,
      Algebra.TensorProduct.one_def]
  refine ⟨c * ∑ L ∈ S d, |α L| + c * ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0),
    ∑ L ∈ S x.1, ∑ M ∈ S x.2, |β L M|, fun a b => ?_⟩
  have hterm : ∀ e, holonomyTerm p v e a b =
      ∑ L ∈ S e, it L a b • (L.map Piece.value).prod := fun e => rfl
  have hbil : ∀ e f, φ (holonomyTerm p v e a b ⊗ₜ holonomyTerm p v f a b) =
      ∑ L ∈ S e, ∑ M ∈ S f, it L a b * it M a b * β L M := fun e f => by
    rw [hterm, hterm, TensorProduct.sum_tmul, map_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, map_smul, smul_eq_mul]
  have hexp : φ (defect p v d a b) = (∑ L ∈ S d, it L a b * α L) -
      ∑ x ∈ (Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0),
        ∑ L ∈ S x.1, ∑ M ∈ S x.2, it L a b * it M a b * β L M := by
    have hsplit : (Finset.antidiagonal d) = insert (0, d) (insert (d, 0)
        ((Finset.antidiagonal d).filter (fun x => x.1 ≠ 0 ∧ x.2 ≠ 0))) := by
      ext ⟨i, j⟩
      simp only [Finset.mem_antidiagonal, Finset.mem_insert, Finset.mem_filter, Prod.mk.injEq]
      omega
    have hd0 : ∑ L ∈ S d, it L a b * α L = φ (splitHom ℝ (Fin n) (holonomyTerm p v d a b)) -
        φ (holonomyTerm p v d a b ⊗ₜ 1) - φ (1 ⊗ₜ holonomyTerm p v d a b) := by
      rw [hterm]
      simp only [map_sum, map_smul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
        ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_eq_mul, hα, map_sub, mul_sub,
        Finset.sum_sub_distrib]
    conv_lhs => rw [defect, coeff_squareSeries_holonomy, coeff_splitHom_holonomy, hsplit]
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), holonomyTerm_zero,
      map_sub, map_add, map_add, map_sum, hd0, Finset.sum_congr rfl fun x _ => hbil x.1 x.2]
    ring
  rw [hexp, add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L hL => ?_)
    rw [abs_mul]
    rcases le_or_gt 2 L.length with h2 | h2
    · calc _ ≤ totalMass p v d a b ^ 2 * c * |α L| := mul_le_mul_of_nonneg_right
            ((abs_iterated_le_intervalMass (isDensityFamily_piece p v) L a b).trans
              (prod_intervalMass_le_sq p v (hlen d L hL).2 h2 (hlen d L hL).1 a b)) (abs_nonneg _)
        _ = _ := by ring
    · match L, h2 with
      | [], _ =>
        have := (hS d []).1 hL
        simp at this
        omega
      | [P], _ =>
        have e : α [P] = 0 := by simp [α, splitHom_value]
        rw [e]
        simp
  · rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L hL => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun M hM => ?_)
    obtain ⟨hl, hl'⟩ := hlen _ L hL
    obtain ⟨hm, hm'⟩ := hlen _ M hM
    have hne : ∀ e (N : List (Piece n)), e ≠ 0 → N ∈ S e → 1 ≤ N.length := fun e N he hN => by
      cases N with
      | nil => rw [hS] at hN; simp at hN; omega
      | cons => simp
    have hLM : |it L a b| * |it M a b| ≤ totalMass p v d a b ^ 2 * c := by
      refine le_trans (mul_le_mul
        (abs_iterated_le_intervalMass (isDensityFamily_piece p v) L a b)
        (abs_iterated_le_intervalMass (isDensityFamily_piece p v) M a b) (abs_nonneg _)
        (List.prod_nonneg fun z hz => by
          obtain ⟨P, -, rfl⟩ := List.mem_map.1 hz
          exact intervalMass_nonneg P a b)) ?_
      rw [← List.prod_append, ← List.map_append]
      refine prod_intervalMass_le_sq p v (fun P hP => ?_) ?_ ?_ a b
      · rcases List.mem_append.1 hP with h | h
        · exact (hl' P h).trans (by omega)
        · exact (hm' P h).trans (by omega)
      · have := hne _ L hx.2.1 hL
        have := hne _ M hx.2.2 hM
        simp only [List.length_append]
        omega
      · simp only [List.length_append]
        omega
    rw [abs_mul, abs_mul]
    calc _ ≤ totalMass p v d a b ^ 2 * c * |β L M| :=
          mul_le_mul_of_nonneg_right hLM (abs_nonneg _)
      _ = _ := by ring

/-- **The holonomy is group-like.** -/
theorem holonomy_mem_groupLikeSeries {a b : ℝ} (hab : a ≤ b) :
    holonomy p v a b ∈ groupLikeSeries ℝ (Fin n) := by
  suffices h : ∀ d a b, a ≤ b → defect p v d a b = 0 from
    PowerSeries.ext fun d => sub_eq_zero.1 (h d a b hab)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a b hab
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ => ?_
    obtain ⟨C, hC⟩ := exists_defect_bound p v φ d
    refine eq_zero_of_additive_of_le_sq (D := fun a b => φ (defect p v d a b))
      (M := totalMass p v d) (fun a c b hac hcb => ?_)
      (fun _ _ _ => totalMass_add p v d) (fun a b _ => totalMass_nonneg p v d a b)
      (fun a => (continuous_totalMass p v d).comp (continuous_const.prodMk continuous_id))
      (fun a b _ => hC a b) hab
    rw [← map_add]
    congr 1
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [defect, coeff_squareSeries_holonomy, coeff_splitHom_holonomy, holonomyTerm_zero,
        Algebra.TensorProduct.one_def]
    have hlow : ∀ e < d, ∀ a b, a ≤ b →
        PowerSeries.coeff e (PowerSeries.mapAlgHom (splitHom ℝ (Fin n)) (holonomy p v a b).1) =
          PowerSeries.coeff e (squareSeries (holonomy p v a b).1) :=
      fun e he a b h => sub_eq_zero.1 (ih e he a b h)
    have hmul : (holonomy p v a b).1 = (holonomy p v a c).1 * (holonomy p v c b).1 :=
      congrArg Subtype.val (holonomy_mul p v hac hcb).symm
    have h1 : ∀ a b, PowerSeries.coeff 0 (squareSeries (holonomy p v a b).1) = 1 := fun a b => by
      simp [coeff_squareSeries_holonomy, holonomyTerm_zero, Algebra.TensorProduct.one_def]
    have h1' : ∀ a b, a ≤ b → PowerSeries.coeff 0
        (PowerSeries.mapAlgHom (splitHom ℝ (Fin n)) (holonomy p v a b).1) = 1 := fun a b h => by
      rw [hlow 0 hd a b h, h1]
    rw [defect, hmul, map_mul, squareSeries_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      ← Finset.sum_sub_distrib, Finset.sum_eq_add (d, 0) (0, d) (by simp; omega) ?_
        (fun h => absurd (Finset.mem_antidiagonal.2 (by simp)) h)
        (fun h => absurd (Finset.mem_antidiagonal.2 (by simp)) h)]
    · rw [h1, h1, h1' a c hac, h1' c b hcb, mul_one, mul_one, one_mul, one_mul]
      rfl
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      have hx1 : x.1 < d := by
        by_contra h
        exact hne.1 (Prod.ext (by simp; omega) (by simp; omega))
      have hx2 : x.2 < d := by
        by_contra h
        exact hne.2 (Prod.ext (by simp; omega) (by simp; omega))
      rw [hlow _ hx1 a c hac, hlow _ hx2 c b hcb, sub_self]

end Jacobi.Strands

end
