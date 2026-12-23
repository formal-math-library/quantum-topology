/-
A cup next to a strand, followed by the idempotent of two strands, is not zero.
-/
import Canon.Lemmas.FoamCategories.Rickard.BlockNilHecke

/-!
# A cup next to a strand, followed by the idempotent of two strands

If the cup to the right of a strand `F_i`, followed by the idempotent of the two strands `F_i`,
vanishes modulo the relations, then so does the idempotent (`FoamCat.blockIdem_two_mem_ideal`);
and then so does the identity of two strands `F_i` (`FoamCat.id_Fb_two_eq_zero`).
-/

universe u v w w'

open CategoryTheory PresentedBicategory KacMoody
open KLRAlgebra (nilLong nilStair nilCyc nilDots)

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {Ex : Type w'} {regEx : Ex → X} {domEx codEx : Ex → List (Letter I)}
  {R : X → List (Letter I) → List (Letter I) → Set (PreCell k (Letter I) (Gen I X Ex))}
  (Q : I → I → MvPolynomial (Fin 2) k) (hR : ∀ lam x y, coreRel k α Q lam x y ⊆ R lam x y)
  (i : I) (lam : X)

include hR

/-- If the cup next to a strand, followed by the idempotent of two strands, is `x` times the cup
modulo the relations, then the idempotent is `x` times the identity. -/
theorem blockIdem_two_sub_smul_mem_ideal (x : k) {mu : X}
    (hmu : wordAct (act α) [(-1, i)] lam = mu)
    (h0 : gen k α mu [(-1, i)] (Gen.unit i) [] * blockIdem k α mu (-1) i 2 [] [(1, i)] -
        x • gen k α mu [(-1, i)] (Gen.unit i) [] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R mu
        [(-1, i)] [(-1, i), (-1, i), (1, i)]) :
    (blockIdem k α lam (-1) i 2 [] [] - x • 1 : PreCell k (Letter I) (Gen I X Ex)) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        [(-1, i), (-1, i)] [(-1, i), (-1, i)] := by
  subst hmu
  have h1 := whisk_mem_ideal [] [(-1, i)] h0
  rw [map_sub, map_smul, map_mul, whisk_gen,
    whisk_blockIdem (-1) i 2 [] [(-1, i)] [] [(1, i)] rfl] at h1
  simp only [List.nil_append, List.cons_append] at h1
  have hw : wordAct (act α) [((1 : ℤˣ), i), (-1, i)] lam = lam := by simp [act]
  have hB := blockIdem_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam (-1) i 2 [] []
  have hC := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(-1, i), (-1, i)] i []
  have hC0 := gen_counit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [] i []
  have hU := gen_unit_mem_cells (k := k) (α := α) (regEx := regEx) (domEx := domEx)
    (codEx := codEx) lam [(-1, i)] i [(-1, i)]
  simp only [List.replicate, List.append_nil, List.nil_append, List.cons_append] at hB hC hC0 hU
  -- the idempotent moves past the cap
  have h2 := exchange_mem_ideal (R := R) (a := lam) (p := [((-1 : ℤˣ), i), (-1, i)])
    (q := [((-1 : ℤˣ), i), (-1, i)]) (n := blockIdem k α lam (-1) i 2 [] []) hC0
    (by rw [hw]; exact hB)
  rw [whisk_blockIdem (lam := lam) (mu := lam) (-1) i 2 [] [(1, i), (-1, i)] [] [] hw,
    whisk_blockIdem (lam := lam) (mu := lam) (-1) i 2 [] [] [] [] rfl, whisk_gen_of_eq
      [(-1, i), (-1, i)] [] [] [] (Gen.counit i) (show wordAct (act α) [] lam = lam from rfl)]
    at h2
  simp only [List.append_nil, List.nil_append, List.cons_append] at h2
  -- the zigzag
  have h3 := zigzag_mem_ideal' (regEx := regEx) (domEx := domEx) (codEx := codEx) Q hR i lam
    [(-1, i)] []
  simp only [List.append_nil, List.nil_append, List.cons_append] at h3
  have key := sub_mem (sub_mem (mul_mem_ideal_of_mem_cells h1 hC)
    (mul_mem_ideal_of_mem_cells' hU h2)) (mul_mem_ideal_of_mem_cells h3 hB)
  convert add_mem key (Submodule.smul_mem _ x h3) using 1
  simp only [sub_mul, mul_sub, smul_mul_assoc, smul_sub, mul_assoc, one_mul]
  abel

/-- If the cup next to a strand, followed by the idempotent of two strands, is a relation, then
the idempotent is one. -/
theorem blockIdem_two_mem_ideal {mu : X} (hmu : wordAct (act α) [(-1, i)] lam = mu)
    (h0 : gen k α mu [(-1, i)] (Gen.unit i) [] * blockIdem k α mu (-1) i 2 [] [(1, i)] ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R mu
        [(-1, i)] [(-1, i), (-1, i), (1, i)]) :
    (blockIdem k α lam (-1) i 2 [] [] : PreCell k (Letter I) (Gen I X Ex)) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R lam
        [(-1, i), (-1, i)] [(-1, i), (-1, i)] := by
  simpa using blockIdem_two_sub_smul_mem_ideal Q hR i lam 0 hmu (by simpa using h0)

/-- If the idempotent of two strands `F_i` is a relation, then the identity of the two strands is
zero. -/
theorem id_Fb_two_eq_zero (hQ0 : Q i i = 0)
    (h0 : (blockIdem k α (wtUp α i lam 2) (-1) i 2 [] [] :
        PreCell k (Letter I) (Gen I X Ex)) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R (wtUp α i lam 2)
        [(-1, i), (-1, i)] [(-1, i), (-1, i)]) :
    𝟙 (Fb α regEx domEx codEx R i lam 2) = 0 := by
  set f := Fb α regEx domEx codEx R i lam 2
  have hf : f.1 = [] ++ List.replicate 2 (-1, i) ++ [] := Fb_val' ..
  have hN := isNilHecke_block (R := R) Q hR f (-1) i [] [] 2 hQ0 hf
  set T := blockNilCross f (-1) i [] [] 2
  have hz : nilStair (blockDot f (-1) i [] [] 2) 2 * nilLong T 2 = 0 := by
    rw [← toEnd_blockIdem_eq_nil f (-1) i [] [] 2 hf]
    refine toEnd_eq_zero_of_mem f ?_
    rw [hf]
    exact h0
  have hT : T 0 = 0 := by
    have h1 := hN.mul_nilStair_mul_nilLong le_rfl (T 0) fun a ha => by
      obtain rfl : a = 0 := by omega
      exact hN.cross_sq 0 ha
    rw [mul_assoc, hz, mul_zero] at h1
    exact h1.symm
  have h1 := hN.dot_cross_lo 0 (by omega)
  rw [hT, mul_zero, zero_mul, zero_add] at h1
  exact h1.symm

/-- If the idempotent of two strands `F_i` is the identity modulo the relations, then the identity
of the two strands is zero. -/
theorem id_Fb_two_eq_zero_of_blockIdem_sub_one (hQ0 : Q i i = 0)
    (h0 : (blockIdem k α (wtUp α i lam 2) (-1) i 2 [] [] - 1 :
        PreCell k (Letter I) (Gen I X Ex)) ∈
      ideal k (act α) (Gen.reg regEx) (Gen.dom domEx) (Gen.cod codEx) R (wtUp α i lam 2)
        [(-1, i), (-1, i)] [(-1, i), (-1, i)]) :
    𝟙 (Fb α regEx domEx codEx R i lam 2) = 0 := by
  set f := Fb α regEx domEx codEx R i lam 2
  have hf : f.1 = [] ++ List.replicate 2 (-1, i) ++ [] := Fb_val' ..
  have hN := isNilHecke_block (R := R) Q hR f (-1) i [] [] 2 hQ0 hf
  set T := blockNilCross f (-1) i [] [] 2
  have hone : nilStair (blockDot f (-1) i [] [] 2) 2 * nilLong T 2 = 1 := by
    rw [← toEnd_blockIdem_eq_nil f (-1) i [] [] 2 hf, ← toEnd_one f]
    refine toEnd_eq_of_sub_mem f ?_ ?_
    · rw [hf]
      exact blockIdem_mem_cells _ (-1) i 2 [] []
    · rw [hf]
      exact h0
  have hT : T 0 = 0 := by
    rw [← one_mul (T 0), ← hone, mul_assoc, hN.nilLong_mul_cross (a := 0) (by omega) le_rfl,
      mul_zero]
  have h1 := hN.dot_cross_lo 0 (by omega)
  rw [hT, mul_zero, zero_mul, zero_add] at h1
  exact h1.symm

end FoamCat
