/-
The curl at the corner of two blocks of strands `E_i` and `F_i`.
-/
import Canon.Lemmas.FoamCategories.Invariance.SwapCup
import Canon.Lemmas.FoamCategories.Invariance.SwapInstances
import Canon.Lemmas.FoamCategories.Invariance.UpperStringContraction
import Canon.Lemmas.KacMoody.Spanning.BubbleSlideSame

/-!
# The full sideways crossings of `E_i^(q)` and `F_i^(s)` at `q - s + ⟨h_i, λ⟩ = 0`

The data of `E_i F_i` and of `F_i E_i` are mirror images.  For `q - s + ⟨h_i, λ⟩ = 0` the cup
`η'` followed by the crossing of its legs is `-c(λ, i)` times the unit with `q + s` dots plus
terms with fewer dots, so the full sideways crossings give inverse maps between the idempotents
of `E_i^(q) F_i^(s)` and `F_i^(s) E_i^(q)`, up to signs, and they commute with the cups between
the blocks up to the unit `(-1)^(q + s + 1) c(λ, i)`.

## Main results

* `FoamCat.swapUp_rect_idem_mul_rect_idem`, `FoamCat.swapDown_rect_idem_mul_rect_idem`.
* `FoamCat.swapUp_cup_mul_rect_mul_idem`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} (a : X) (i : I)

/-- The value of the coroot left of a block of equal letters of colour `i`. -/
theorem coroot_replicate_append (hα2 : h i (α i) = 2) (t : ℤˣ) (m : ℕ) (B : List (Letter I)) :
    h i (wordAct (act α) (List.replicate m (t, i) ++ B) a) =
      h i (wordAct (act α) B a) + 2 * (m : ℤ) * ((t : ℤˣ) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, wordAct_cons, act, map_add, map_zsmul, ih, hα2]
    push_cast
    simp only [zsmul_eq_mul, Int.cast_id]
    ring

/-- The data of `F_i E_i` are the mirror image of those of `E_i F_i`. -/
theorem isMirror_swapUp_swapDown :
    (blockSwapUp k α R h c a i).IsMirror (blockSwapDown k α R h c a i) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The data of `E_i F_i` are the mirror image of those of `F_i E_i`. -/
theorem isMirror_swapDown_swapUp :
    (blockSwapDown k α R h c a i).IsMirror (blockSwapUp k α R h c a i) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The unit passes through the sideways crossings and takes dots from either leg. -/
theorem isCupCompat_swapUp_swapDown [HasCoreRel α Q R] :
    (blockSwapUp k α R h c a i).IsCupCompat (blockSwapDown k α R h c a i) where
  pitch ur v := LinearMap.ext fun f => Zunit_Zsigma (Q := Q) a ur i i v f
  slide ur v := LinearMap.ext fun f => (Zunit_ZdotF (Q := Q) a ur i v f).symm

/-- A cup `η'` followed by the crossing of its legs is the unit with bubbles and dots. -/
theorem lunit_mul_sigma [HasLeftRel α h Q c R] (ur v : List (Letter I)) :
    (Zlunit a ur i v * Zsigma a ur i i v : Module.End k (UFam k α R a)) =
      -∑ g ∈ Finset.range (1 - h i (wordAct (act α) v a)).toNat,
        ZcwBub h c a ur i g v * (Zunit a ur i v *
          Zdot a ((-1, i) :: ur) i v ^ ((1 - h i (wordAct (act α) v a)).toNat - 1 - g)) := by
  have hu := (isCellOp_lunit (α := α) (R := R) a i).isSpanOp
  have hη := (isCellOp_unit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) a i).isSpanOp
  ext f : 1
  have e₁ := fun g => hu.exch hη ur [] v g
  have e₂ := fun g' g => hη.exch (isSpanOp_cwBub (α := α) (R := R) h c a i g') ur [] v g
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil] at e₁ e₂
  have e₁' := fun g => hη.exch hu ur [] v g
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_nil] at e₁'
  simp only [Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sum_apply]
  rw [Zsigma_apply, ← e₁', Zlunit_Zcross_Zcounit (h := h) (Q := Q) (c := c), map_neg, map_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun g _ => ?_)
  rw [swU_dots_cwBub_0, e₂]

/-- **The sideways crossings invert each other** between the idempotents, up to a sign, starting
from `E_i^(q) F_i^(s)`. -/
theorem swapUp_rect_idem_mul_rect_idem [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (hα2 : h i (α i) = 2) {q s : ℕ} (hqs : h i a + q ≤ s) :
    (blockSwapUp k α R h c a i).rect [] q s [] * (blockSwapDown k α R h c a i).idem s q *
        ((blockSwapDown k α R h c a i).rect [] s q [] * (blockSwapUp k α R h c a i).idem q s) =
      ((-1 : ℤ) ^ (q * s)) • (blockSwapUp k α R h c a i).idem q s := by
  refine (isSwapData_blockSwapUp (R := R) (h := h) (c := c) a i hQ0).rect_idem_mul_rect_idem
    (isSwapData_blockSwapDown (R := R) (h := h) (c := c) a i hQ0) (isMirror_swapUp_swapDown a i)
    (D := h i a) (fun u r => ?_) hqs
  change (h i (wordAct (act α) (List.replicate u (1, i) ++ List.replicate r (-1, i)) a)).toNat ≤ _
  rw [coroot_replicate_append a i hα2 1 u, coroot_replicate_down a i hα2]
  simp
  omega

/-- **The sideways crossings invert each other** between the idempotents, up to a sign, starting
from `F_i^(s) E_i^(q)`. -/
theorem swapDown_rect_idem_mul_rect_idem [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (hα2 : h i (α i) = 2) {q s : ℕ} (hqs : (s : ℤ) ≤ h i a + q) :
    (blockSwapDown k α R h c a i).rect [] s q [] * (blockSwapUp k α R h c a i).idem q s *
        ((blockSwapUp k α R h c a i).rect [] q s [] * (blockSwapDown k α R h c a i).idem s q) =
      ((-1 : ℤ) ^ (s * q)) • (blockSwapDown k α R h c a i).idem s q := by
  refine (isSwapData_blockSwapDown (R := R) (h := h) (c := c) a i hQ0).rect_idem_mul_rect_idem
    (isSwapData_blockSwapUp (R := R) (h := h) (c := c) a i hQ0) (isMirror_swapDown_swapUp a i)
    (D := -h i a) (fun u r => ?_) (by omega)
  change (-h i (wordAct (act α) (List.replicate u (-1, i) ++ List.replicate r (1, i)) a)).toNat ≤ _
  have e := coroot_replicate_append (α := α) (h := h) a i hα2 1 r []
  rw [List.append_nil, wordAct_nil] at e
  rw [coroot_replicate_append a i hα2 (-1) u, e]
  simp
  omega

/-- **The sideways crossings and the cups**: a cup between `E_i^(q)` and `F_i^(s)` followed by the
sideways crossing is `(-1) ^ (q + s + 1) c(λ, i)` times the sideways crossing followed by the
unit between `F_i^(s)` and `E_i^(q)`, on the idempotent of the larger blocks. -/
theorem swapUp_cup_mul_rect_mul_idem [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) {q s : ℕ} (hqs : h i a + q = s) :
    Zlunit a (List.replicate q (1, i)) i (List.replicate s (-1, i)) *
        ((blockSwapUp k α R h c a i).rect [] (q + 1) (s + 1) [] *
          (blockSwapDown k α R h c a i).idem (s + 1) (q + 1)) =
      (((-1) ^ (q + s + 1) * (c a i : k) : k)) • ((blockSwapUp k α R h c a i).rect [] q s [] *
        (Zunit a (List.replicate s (-1, i)) i (List.replicate q (1, i)) *
          (blockSwapDown k α R h c a i).idem (s + 1) (q + 1))) := by
  set ur : List (Letter I) := List.replicate q (1, i) with hur
  set v : List (Letter I) := List.replicate s (-1, i) with hv
  have hμ : (1 - h i (wordAct (act α) v a)).toNat = q + s + 1 := by
    rw [hv, coroot_replicate_down a i hα2]
    omega
  have hB : (ZcwBub h c a ur i 0 v * Zunit a ur i v : Module.End k (UFam k α R a)) =
      (c a i : k) • Zunit a ur i v := by
    have e := P_mul_span (isCellOp_unit (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a i).isSpanOp ur v
    rw [List.nil_append] at e
    conv_lhs => rw [← e]
    rw [← mul_assoc, ZcwBub_zero_mul_P a ur i v (by rw [hv, coroot_replicate_down a i hα2]; omega),
      hv, scalar_replicate_down a i hc, smul_mul_assoc, ← hv, e]
  have key := (isSwapData_blockSwapUp (R := R) (h := h) (c := c) a i hQ0).cup_mul_rect_mul_idem
    (isSwapData_blockSwapDown (R := R) (h := h) (c := c) a i hQ0) (isMirror_swapUp_swapDown a i)
    (isCupCompat_swapUp_swapDown (α := α) (R := R) (h := h) (c := c) (Q := Q) a i) q s
        (-(c a i : k))
    (fun m => -ZcwBub h c a ur i (q + s - m) v) ?_
  · refine key.trans ?_
    congr 1
    simp [pow_succ, pow_add]
    ring
  · have e := lunit_mul_sigma (α := α) (R := R) (h := h) (c := c) (Q := Q) a i ur v
    rw [hμ, Finset.sum_range_succ', ← mul_assoc, hB] at e
    change Zlunit a ur i v * Zsigma a ur i i v =
      (-(c a i : k)) • (Zunit a ur i v * Zdot a ((-1, i) :: ur) i v ^ (q + s)) +
        ∑ m ∈ Finset.range (q + s), -ZcwBub h c a ur i (q + s - m) v *
          (Zunit a ur i v * Zdot a ((-1, i) :: ur) i v ^ m)
    rw [e, ← Finset.sum_range_reflect _ (q + s), neg_add_rev]
    ext f : 1
    simp only [LinearMap.add_apply, LinearMap.neg_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, neg_smul, add_tsub_cancel_right, tsub_zero, Finset.sum_neg_distrib]
    congr 2
    refine Finset.sum_congr rfl fun g hg => ?_
    have hg' := Finset.mem_range.1 hg
    rw [show q + s - 1 - g + 1 = q + s - g by omega, show q + s - (q + s - g) = g by omega]

end FoamCat
