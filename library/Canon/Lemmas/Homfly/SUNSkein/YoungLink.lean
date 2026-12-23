/-
The Young idempotents of a braided category as images of Hecke algebra quasi-idempotents.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Homfly.YoungMorphismSum
import Canon.Lemmas.BraidRep.Basic
import Canon.Lemmas.Hecke.Seminormal.YoungScalarHook
import Canon.Lemmas.Homfly.AistonMorton
import Canon.Lemmas.Homfly.SkeinCategory.HeckeEnd

/-!
# The Young idempotents and the Hecke algebra

Let `Y` be an object of a linear braided category with `x⁻¹ c - x c⁻¹ = s - s⁻¹` for its braiding
`c` with itself.  The braids act on `Y^{⊗n}` through the skein algebra, so through the Hecke
algebra with `(T - s²) (T + 1) = 0` by `T i ↦ x⁻¹ s σ_i`.  The combination of braids behind
`Homfly.youngMorphism` is the image of the reverse of the quasi-idempotent `A T_β B T_β⁻¹`, and it
squares to `[hl(μ)] s ^ (∑ contents)` times itself, so the Young morphism is idempotent when the
product of the hook lengths does not vanish.

## Main results

* `Homfly.skeinEnd`, `Homfly.heckeSquareEnd`: the actions of the two algebras.
* `Homfly.exists_youngElt_youngMorphism`: the Young morphism as a normalised image.
* `Homfly.youngMorphism_comp_self`: it is idempotent.
* `Homfly.hookProduct_ne_zero`: the non-vanishing at a root of unity of large order.
-/

open CategoryTheory MonoidalCategory BraidRep YoungDiagram HeckeAlgebraB
  HeckeAlgebraB.ContentRep

universe w v u

noncomputable section

namespace YoungDiagram

/-- The hook lengths less one add up to the sum of the coordinates of the cells. -/
theorem sum_hookLength_sub_one (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, ((μ.hookLength c : ℤ) - 1) = ∑ c ∈ μ.cells, ((c.1 : ℤ) + c.2) := by
  have hmem : ∀ c : ℕ × ℕ, c ∈ μ.cells ↔ c.2 < μ.rowLen c.1 := fun c =>
    (mem_cells c).trans mem_iff_lt_rowLen
  have hmem' : ∀ c : ℕ × ℕ, c ∈ μ.cells ↔ c.1 < μ.colLen c.2 := fun c =>
    (mem_cells c).trans mem_iff_lt_colLen
  have harm : ∑ c ∈ μ.cells, ((μ.rowLen c.1 : ℤ) - c.2 - 1) = ∑ c ∈ μ.cells, (c.2 : ℤ) := by
    refine Finset.sum_nbij' (fun c => (c.1, μ.rowLen c.1 - c.2 - 1))
      (fun c => (c.1, μ.rowLen c.1 - c.2 - 1)) ?_ ?_ ?_ ?_ ?_ <;> intro c hc <;>
      simp only [hmem, Prod.ext_iff, true_and] at hc ⊢ <;> omega
  have hleg : ∑ c ∈ μ.cells, ((μ.colLen c.2 : ℤ) - c.1 - 1) = ∑ c ∈ μ.cells, (c.1 : ℤ) := by
    refine Finset.sum_nbij' (fun c => (μ.colLen c.2 - c.1 - 1, c.2))
      (fun c => (μ.colLen c.2 - c.1 - 1, c.2)) ?_ ?_ ?_ ?_ ?_ <;> intro c hc <;>
      simp only [hmem', Prod.ext_iff, and_true] at hc ⊢ <;> omega
  rw [Finset.sum_add_distrib, ← harm, ← hleg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have h1 := (hmem c).1 hc
  have h2 := (hmem' c).1 hc
  simp only [hookLength]
  omega

end YoungDiagram

namespace Homfly

variable {k : Type w} [Field k] (x s : kˣ)

/-- A quantum integer in terms of `t = s ^ 2`. -/
theorem qnum_sq_eq (h : ℕ) :
    qnum (s * s) (h : ℤ) = ((s ^ ((h : ℤ) - 1) : kˣ) : k) * QuantumGroup.qInt s (h : ℤ) := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [QuantumGroup.qInt, qnum_zero]
  rw [qnum_natCast, QuantumGroup.qInt, Int.natAbs_natCast, Int.sign_natCast_of_ne_zero hh.ne',
    Int.cast_one, one_mul, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_add, ← pow_two, ← pow_mul,
    ← zpow_natCast, show ((2 * (h - 1 - i) : ℕ) : ℤ) = (h : ℤ) - 1 + ((h : ℤ) - 1 - 2 * i) by omega]

/-- The scalar of the quasi-idempotent is the normalisation of the Young morphism. -/
theorem hookScalar_eq (μ : YoungDiagram) :
    (((s * s)⁻¹ : kˣ) : k) ^ (∑ c ∈ μ.cells, c.1) *
        ∏ c ∈ μ.cells, qnum (s * s) (μ.hookLength c : ℤ) =
      hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) := by
  have hprod : ∀ (a : ℕ × ℕ → ℤ) (S : Finset (ℕ × ℕ)),
      ∏ c ∈ S, ((s ^ a c : kˣ) : k) = ((s ^ ∑ c ∈ S, a c : kˣ) : k) := fun a S => by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert c S hc ih =>
      rw [Finset.prod_insert hc, Finset.sum_insert hc, ih, zpow_add, Units.val_mul]
  have hpow : (((s * s)⁻¹ : kˣ) : k) ^ (∑ c ∈ μ.cells, c.1) =
      ((s ^ (-2 * ∑ c ∈ μ.cells, (c.1 : ℤ)) : kˣ) : k) := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, ← pow_two, ← pow_mul, ← zpow_natCast, ← zpow_neg]
    congr 2
    push_cast
    ring
  simp only [qnum_sq_eq]
  rw [Finset.prod_mul_distrib, hprod, hpow, hookProduct, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    μ.sum_hookLength_sub_one, mul_comm (∏ _c ∈ μ.cells, _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  congr 3
  ring

/-- The product of the hook lengths does not vanish when no power of `s ^ 2` up to the largest of
them is `1`. -/
theorem hookProduct_ne_zero (μ : YoungDiagram)
    (hs : ∀ c ∈ μ.cells, ((s : k) ^ 2) ^ μ.hookLength c ≠ 1) : hookProduct s μ ≠ 0 := by
  rw [hookProduct]
  refine Finset.prod_ne_zero_iff.2 fun c hc h0 => hs c hc ?_
  have h := qnum_sq_eq s (μ.hookLength c)
  rw [h0, mul_zero, qnum_natCast] at h
  have h1 := geom_sum_mul ((s * s : kˣ) : k) (μ.hookLength c)
  rw [h, zero_mul, Units.val_mul, ← pow_two] at h1
  exact sub_eq_zero.1 h1.symm

/-- **The quasi-idempotent law with the product of the hook lengths**, in the skein algebra. -/
theorem braidSkeinClass_aistonMortonAt_mul_self {z : k} (hz : z = (s : k) - ((s⁻¹ : kˣ) : k))
    (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    braidSkeinClass ((x⁻¹ : kˣ) : k) z n (aistonMortonAt x s μ h) *
        braidSkeinClass ((x⁻¹ : kˣ) : k) z n (aistonMortonAt x s μ h) =
      (hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k)) •
        braidSkeinClass ((x⁻¹ : kˣ) : k) z n (aistonMortonAt x s μ h) := by
  cases n with
  | zero =>
    have hμ : μ.cells = ∅ := Finset.card_eq_zero.1 h
    rw [aistonMortonAt, braidSkeinClass_aistonMortonAt_zero x s μ h, hookProduct, hμ,
      Finset.prod_empty, Finset.sum_empty, zpow_zero, Units.val_one, one_mul, one_mul, one_smul]
  | succ m =>
    obtain ⟨P, Q, β, Y, hP, hPQ, hPr, hQr, hβ, hY, he⟩ := exists_youngElt x s hz μ h
    rw [aistonMortonAt, ← he, ← map_mul, ← rev_mul,
      youngElt_mul_self_hookLength (s * s) hPr hQr hPQ hβ hY, map_smul, map_smul, hP,
      hookScalar_eq]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] (z : k) (Y : C)
  (hY : (↑x⁻¹ : k) • (β_ Y Y).hom - (x : k) • (β_ Y Y).inv = z • 𝟙 (Y ⊗ Y))

include hY in
/-- The braids on a tensor power satisfy the skein relation. -/
theorem braidEnd_skein (n : ℕ) (i : Fin (n - 1)) :
    (↑x⁻¹ : k) • braidEnd Y n (Braid.BraidGroup.σ i) -
        (↑x⁻¹ : k)⁻¹ • braidEnd Y n (Braid.BraidGroup.σ i)⁻¹ =
      z • (1 : End (tensorPow Y n)) := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have h := crossing_gen x z hY m i
    rw [Units.val_inv_eq_inv_val, inv_inv]
    rw [Units.val_inv_eq_inv_val] at h
    change (x : k)⁻¹ • (rep Y (m + 1) (Braid.BraidGroup.σ i)).hom -
      (x : k) • (rep Y (m + 1) (Braid.BraidGroup.σ i)⁻¹).hom = z • 𝟙 _
    rw [map_inv, rep_σ Y m i]
    exact h

/-- The action of the skein algebra of braids on a tensor power. -/
def skeinEnd (n : ℕ) : SkeinAlgebra k (↑x⁻¹ : k) z n →ₐ[k] End (tensorPow Y n) :=
  SkeinAlgebra.lift _ z (braidEnd Y n) (braidEnd_skein x z Y hY n)

/-- The class of a combination of braids acts as the combination. -/
theorem skeinEnd_braidSkeinClass (n : ℕ) (a : MonoidAlgebra k (Braid.BraidGroup n)) :
    skeinEnd x z Y hY n (braidSkeinClass (↑x⁻¹ : k) z n a) = braidSumEnd k Y n a := by
  refine AlgHom.congr_fun (?_ : (skeinEnd x z Y hY n).comp (braidSkeinClass _ z n) = _) a
  refine MonoidAlgebra.algHom_ext (fun g => ?_) (by ext)
  rw [AlgHom.comp_apply, braidSkeinClass_single, one_smul, braidSumEnd, MonoidAlgebra.lift_single,
    one_smul]
  exact SkeinAlgebra.lift_ofBraid _ z _ _ g

variable (hz : z = (s : k) - ((s⁻¹ : kˣ) : k))

/-- The action of the Hecke algebra with `(T - s²) (T + 1) = 0` on a tensor power. -/
def heckeSquareEnd (n : ℕ) :
    HeckeAlgebraB k (((s * s : kˣ) : k) - 1) ((s * s : kˣ) : k) n →ₐ[k] End (tensorPow Y n) :=
  (skeinEnd x z Y hY n).comp (heckeToSkeinHom x s hz n)

/-- The action of a generator. -/
theorem heckeSquareEnd_T (n : ℕ) (i : Fin (n - 1)) :
    heckeSquareEnd x s z Y hY hz n (T _ _ i) =
      ((x⁻¹ * s : kˣ) : k) • End.of (rep Y n (Braid.BraidGroup.σ i)).hom := by
  rw [heckeSquareEnd, AlgHom.comp_apply, heckeToSkeinHom_T, map_smul]
  exact congrArg _ (SkeinAlgebra.lift_ofBraid _ z _ _ _)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The Young morphism is the combination of Aiston and Morton divided by its scalar. -/
theorem youngMorphism_eq_inv_smul (μ : YoungDiagram) :
    youngMorphism x s Y μ =
      (hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k))⁻¹ •
        braidSumEnd k Y μ.cells.card (aistonMortonSum x s μ) := by
  rw [youngMorphism_eq_braidSum, mul_inv, zpow_neg, Units.val_inv_eq_inv_val]

include hY hz in
/-- The combination of Aiston and Morton squares to its scalar times itself. -/
theorem braidSumEnd_aistonMortonAt_mul_self (μ : YoungDiagram) {n : ℕ} (h : μ.cells.card = n) :
    braidSumEnd k Y n (aistonMortonAt x s μ h) * braidSumEnd k Y n (aistonMortonAt x s μ h) =
      (hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k)) •
        braidSumEnd k Y n (aistonMortonAt x s μ h) := by
  rw [← skeinEnd_braidSkeinClass x z Y hY n, ← map_mul,
    braidSkeinClass_aistonMortonAt_mul_self x s hz, map_smul]

include hY hz in
/-- **The Young morphism is idempotent** where the product of the hook lengths does not
vanish. -/
theorem youngMorphism_comp_self (μ : YoungDiagram) (hμ : hookProduct s μ ≠ 0) :
    youngMorphism x s Y μ ≫ youngMorphism x s Y μ = youngMorphism x s Y μ := by
  have h := braidSumEnd_aistonMortonAt_mul_self x s z Y hY hz μ (rfl : μ.cells.card = μ.cells.card)
  rw [aistonMortonAt_self] at h
  have hc : hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) ≠ 0 :=
    mul_ne_zero hμ (Units.ne_zero _)
  rw [youngMorphism_eq_inv_smul]
  obtain ⟨E, hE⟩ : ∃ E : End (tensorPow Y μ.cells.card),
      E = braidSumEnd k Y μ.cells.card (aistonMortonSum x s μ) := ⟨_, rfl⟩
  rw [← hE] at h ⊢
  generalize hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) = a at h hc ⊢
  have h1 : (a⁻¹ • E) * (a⁻¹ • E) = a⁻¹ • E := by
    rw [smul_mul_smul_comm, h, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  exact h1

/-- **The Young morphism is a normalised image of `A T_β B T_β⁻¹`**, reversed: for a diagram with
`m + 1` cells, with `P` and `Q` its readings along rows and columns, moved to `m + 1` factors. -/
theorem exists_youngElt_youngMorphism (μ : YoungDiagram) {m : ℕ} (h : μ.cells.card = m + 1) :
    ∃ (P Q : Std (m + 1)) (β : Equiv.Perm (Fin (m + 1)))
      (W : HeckeAlgebraB k (((s * s : kˣ) : k) - 1) ((s * s : kˣ) : k) (m + 1)) (c : k),
      P.shape = μ ∧ P.shape = Q.shape ∧
      (∀ i j : Fin (m + 1), i < j →
        (P.box i).1 < (P.box j).1 ∨ ((P.box i).1 = (P.box j).1 ∧ (P.box i).2 < (P.box j).2)) ∧
      (∀ i j : Fin (m + 1), i < j →
        (Q.box i).2 < (Q.box j).2 ∨ ((Q.box i).2 = (Q.box j).2 ∧ (Q.box i).1 < (Q.box j).1)) ∧
      (∀ a, P.box (β a) = Q.box a) ∧ permT (s * s) β * W = 1 ∧
      c = hookProduct s μ * ((s ^ (∑ c ∈ μ.cells, ((c.2 : ℤ) - c.1)) : kˣ) : k) ∧
      youngElt (s * s) P Q β W * youngElt (s * s) P Q β W = c • youngElt (s * s) P Q β W ∧
      eqToHom (congrArg (tensorPow Y) h).symm ≫ youngMorphism x s Y μ ≫
          eqToHom (congrArg (tensorPow Y) h) =
        c⁻¹ • heckeSquareEnd x s z Y hY hz (m + 1) (rev _ _ (youngElt (s * s) P Q β W)) := by
  obtain ⟨P, Q, β, W, hP, hPQ, hPr, hQr, hβ, hW, he⟩ := exists_youngElt x s hz μ h
  refine ⟨P, Q, β, W, _, hP, hPQ, hPr, hQr, hβ, hW, rfl, ?_, ?_⟩
  · rw [youngElt_mul_self_hookLength (s * s) hPr hQr hPQ hβ hW, hP, hookScalar_eq]
  rw [heckeSquareEnd, AlgHom.comp_apply, he, skeinEnd_braidSkeinClass, youngMorphism_eq_inv_smul,
    ← aistonMortonAt_self]
  change _ = _ • braidSumEnd k Y (m + 1) (aistonMortonAt x s μ h)
  have key : ∀ {n : ℕ} (hn : μ.cells.card = n) (a : k),
      eqToHom (congrArg (tensorPow Y) hn).symm ≫
          (show tensorPow Y μ.cells.card ⟶ tensorPow Y μ.cells.card from
            a • braidSumEnd k Y μ.cells.card (aistonMortonAt x s μ rfl)) ≫
          eqToHom (congrArg (tensorPow Y) hn) =
        a • braidSumEnd k Y n (aistonMortonAt x s μ hn) := by
    rintro _ rfl a
    simp
  exact key h _

end Homfly

end
