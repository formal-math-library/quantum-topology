/-
The string of divided powers `E F` next to a Rickard complex contracts.
-/
import Canon.Lemmas.FoamCategories.Invariance.UpperStringCalculus
import Canon.Lemmas.FoamCategories.Invariance.StringCalculus

/-!
# The string `E^(l + q) F^(r + q)` with `⟨h_i, λ⟩ = 1 - l + r` contracts

The 1-morphisms `E_i^(l + q) F_i^(r + q) 1_λ`, `q ≥ 0`, where `l` or `r` is zero, with the cups
`η'` between the two blocks as differentials, form a string.  For `⟨h_i, λ⟩ = 1 - l + r` and
scalars `c` constant along
`α_i` the maps back, times `(-1) ^ (l + q) c(λ, i)⁻¹`, are a contracting homotopy
(`FoamCat.rise_mul_upperFallBack_zero`, `FoamCat.rise_mul_upperFallBack_succ`).

## Main results

* `FoamCat.rise_mul_upperFallBack_zero`, `FoamCat.rise_mul_upperFallBack_succ`.
-/

universe u v w

open PresentedBicategory KacMoody KLRAlgebra

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}

/-- The value of the coroot on the region left of `m` strands `F_i`. -/
theorem coroot_replicate_down (a : X) (i : I) (hα2 : h i (α i) = 2) (m : ℕ) :
    h i (wordAct (act α) (List.replicate m (-1, i)) a) = h i a - 2 * (m : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, wordAct_cons, act, map_add, map_zsmul, ih, hα2]
    push_cast
    simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    ring

/-- Scalars constant along `α_i` have the same value left of `m` strands `F_i`. -/
theorem scalar_replicate_down (a : X) (i : I) (hc : ∀ μ, c (μ + α i) i = c μ i) (m : ℕ) :
    c (wordAct (act α) (List.replicate m (-1, i)) a) i = c a i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, wordAct_cons, act, Units.val_neg, Units.val_one, neg_one_zsmul,
      ← hc (_ + -α i), neg_add_cancel_right, ih]

/-- A clockwise bubble of degree zero in a region with nonpositive coroot is the scalar `c`. -/
theorem ZcwBub_zero_mul_P (a : X) (ur : List (Letter I)) (i : I) (v : List (Letter I))
    (hd : h i (wordAct (act α) v a) ≤ 0) :
    (ZcwBub h c a ur i 0 v * P a ur v : Module.End k (UFam k α R a)) =
      (c (wordAct (act α) v a) i : k) • P a ur v := by
  ext f : 1
  rw [ZcwBub, cwBubble_zero_of_nonpos k α h c _ i hd, AlgHom.commutes, AlgHom.commutes]
  simp only [Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, P_P,
    LinearMap.smul_apply]

variable (a : X) (i : I) (l r : ℕ)

variable (α R c) in
/-- The contracting homotopy: the map back times `(-1) ^ (l + q) c(a, i)⁻¹`. -/
noncomputable def upperFallBack (q : ℕ) : Module.End k (UFam k α R a) :=
  (((-1) ^ (l + q) : ℤ) : k) • (((c a i)⁻¹ : kˣ) : k) •
    (upperStringOps α R a i l r).fall l r q

/-- The loop of the string at the place `q + 1`. -/
theorem upperStringOps_loop [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hα2 : h i (α i) = 2)
    (hn : h i a = 1 - (l : ℤ) + r) (q : ℕ) :
    (upperStringOps α R a i l r).cup (q + 1) *
        ((upperStringOps α R a i l r).T (q + 2) (l + q) *
          (upperStringOps α R a i l r).U (q + 2) 0) *
        (upperStringOps α R a i l r).cap (q + 1) =
      (upperStringOps α R a i l r).cap q * (upperStringOps α R a i l r).cup q -
        ∑ f₁ ∈ Finset.range (l + r + 2 * q + 1),
          ∑ f₂ ∈ Finset.range (l + r + 2 * q + 1 - f₁),
          (upperStringOps α R a i l r).Y (q + 1) 0 ^ f₁ *
            ZcwBub h c a (List.replicate (l + q + 1) (1, i)) i f₂
              (List.replicate (r + q + 1) (-1, i)) *
            (upperStringOps α R a i l r).X (q + 1) (l + q) ^ (l + r + 2 * q - f₁ - f₂) *
            (upperStringOps α R a i l r).P (q + 1) := by
  have hd : (-h i (wordAct (act α) ((-1, i) :: List.replicate (r + q) (-1, i)) a)).toNat =
      l + r + 2 * q + 1 := by
    rw [← List.replicate_succ, coroot_replicate_down a i hα2, hn]
    omega
  have hX : ∀ m, Commute ((upperStringOps α R a i l r).X (q + 1) (l + q) ^ m)
      ((upperStringOps α R a i l r).Y (q + 1) 0) := fun m => by
    refine Commute.pow_left ?_ m
    exact exch_mul a (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a i).isSpanOp (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp []
      (by simp [show r + (q + 1) = r + q + 1 by omega, List.replicate_succ])
      (by simp [List.replicate_succ, show l + (q + 1) = l + q + 1 by omega])
      (by simp [List.replicate_succ, show l + (q + 1) = l + q + 1 by omega])
      (by simp [show r + (q + 1) = r + q + 1 by omega, List.replicate_succ])
  have hB : ∀ g, Commute ((upperStringOps α R a i l r).Y (q + 1) 0)
      (ZcwBub h c a (List.replicate (l + q + 1) (1, i)) i g
        (List.replicate (r + q + 1) (-1, i))) := fun g => by
    have e := exch_mul a (isSpanOp_cwBub (α := α) (R := R) h c a i g)
      (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp []
      (ur := List.replicate (l + q + 1) (1, i)) (r := List.replicate (r + q) (-1, i))
      (ur₁ := List.replicate (l + q + 1) (1, i)) (ur₂ := List.replicate (l + q + 1) (1, i))
      (v₁ := List.replicate (r + q + 1) (-1, i)) (v₂ := List.replicate (r + q + 1) (-1, i))
      (by simp [List.replicate_succ]) (by simp) (by simp) (by simp [List.replicate_succ])
    simp only [upperStringOps, show l + (q + 1) = l + q + 1 by omega,
      show r + (q + 1) = r + q + 1 by omega, List.replicate_zero, List.nil_append,
      show r + q + 1 - 1 - 0 = r + q by omega]
    exact e.symm
  have hBX : ∀ g, Commute (ZcwBub h c a (List.replicate (l + q + 1) (1, i)) i g
        (List.replicate (r + q + 1) (-1, i))) ((upperStringOps α R a i l r).X (q + 1) (l + q)) :=
    fun g => by
    exact (exch_mul a (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a i).isSpanOp (isSpanOp_cwBub (α := α) (R := R) h c a i g) []
      (by simp [show r + (q + 1) = r + q + 1 by omega]) (by simp [List.replicate_succ])
      (by simp [List.replicate_succ]) (by simp [show r + (q + 1) = r + q + 1 by omega])).symm
  have key : (upperStringOps α R a i l r).cup (q + 1) *
        ((upperStringOps α R a i l r).T (q + 2) (l + q) *
          (upperStringOps α R a i l r).U (q + 2) 0) *
        (upperStringOps α R a i l r).cap (q + 1) =
      (upperStringOps α R a i l r).cap q * (upperStringOps α R a i l r).cup q -
        ∑ g₁ ∈ Finset.range (l + r + 2 * q + 1),
          ∑ g₂ ∈ Finset.range (l + r + 2 * q + 1 - g₁),
          (upperStringOps α R a i l r).X (q + 1) (l + q) ^ g₁ *
            ZcwBub h c a (List.replicate (l + q + 1) (1, i)) i g₂
              (List.replicate (r + q + 1) (-1, i)) *
            (upperStringOps α R a i l r).Y (q + 1) 0 ^ (l + r + 2 * q - g₁ - g₂) *
            (upperStringOps α R a i l r).P (q + 1) := by
    ext f : 1
    have key := upper_loop_identity (h := h) (Q := Q) (c := c) a (List.replicate (l + q) (1, i)) i
      (List.replicate (r + q) (-1, i)) f
    rw [hd] at key
    have hF : ((-1 : ℤˣ), i) :: List.replicate (r + q) (-1, i) =
        List.replicate (r + q + 1) (-1, i) := (List.replicate_succ ..).symm
    have hE : ((1 : ℤˣ), i) :: List.replicate (l + q) (1, i) =
        List.replicate (l + q + 1) (1, i) :=
      (List.replicate_succ ..).symm
    simp only [upperStringOps, show l + (q + 1) = l + q + 1 by omega,
      show l + (q + 2) = l + q + 2 by omega, show l + q + 2 - 2 - (l + q) = 0 by omega,
      show l + q + 1 - 1 - (l + q) = 0 by omega, show r + (q + 1) = r + q + 1 by omega,
      show r + (q + 2) = r + q + 2 by omega, show r + q + 2 - 2 - 0 = r + q by omega,
      show r + q + 1 - 1 - 0 = r + q by omega, List.replicate_zero, List.nil_append]
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.neg_apply, map_neg,
      LinearMap.sum_apply]
    have hE2 : List.replicate (l + q + 2) ((1 : ℤˣ), i) =
        (1, i) :: (1, i) :: List.replicate (l + q) (1, i) := by
      rw [List.replicate_succ, List.replicate_succ]
    have hF2 : List.replicate (r + q + 2) ((-1 : ℤˣ), i) =
        (-1, i) :: (-1, i) :: List.replicate (r + q) (-1, i) := by
      rw [List.replicate_succ, List.replicate_succ]
    rw [hE2, hF2, ← hE, ← hF, key, neg_add, neg_neg, sub_eq_add_neg]
    congr 2
    refine Finset.sum_congr rfl fun f₁ _ => Finset.sum_congr rfl fun f₂ _ => ?_
    rw [show l + r + 2 * q + 1 - 1 - f₁ - f₂ = l + r + 2 * q - f₁ - f₂ by omega]
    congr 4
    simp only [P, List.reverse_replicate, List.reverse_nil, List.nil_append, List.cons_append]
    rw [replicate_cons, List.replicate_succ, List.cons_append]
  rw [key]
  congr 1
  -- the sum is symmetric in the two numbers of dots
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun g => ⟨l + r + 2 * q - g.1 - g.2, g.2⟩)
    (fun g => ⟨l + r + 2 * q - g.1 - g.2, g.2⟩) ?_ ?_ ?_ ?_ ?_
  iterate 2
    intro g hg
    simp only [Finset.mem_sigma, Finset.mem_range] at hg ⊢
    omega
  iterate 2
    intro g hg
    obtain ⟨g₁, g₂⟩ := g
    simp only [Finset.mem_sigma, Finset.mem_range] at hg
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  intro g hg
  obtain ⟨g₁, g₂⟩ := g
  simp only [Finset.mem_sigma, Finset.mem_range] at hg
  dsimp only
  rw [show l + r + 2 * q - (l + r + 2 * q - g₁ - g₂) - g₂ = g₁ by omega]
  simp only [mul_assoc]
  conv_lhs =>
    rw [((hBX g₂).pow_right g₁).symm.left_comm, ((hX g₁).pow_right _).left_comm,
      ((hB g₂).pow_left _).symm.left_comm]

/-- **The step**: the differential after the homotopy plus the homotopy after the differential is
the idempotent of the divided powers. -/
theorem rise_mul_upperFallBack_succ [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (hα2 : h i (α i) = 2)
    (hc : ∀ μ, c (μ + α i) i = c μ i) (hn : h i a = 1 - (l : ℤ) + r) (q : ℕ) :
    (upperStringOps α R a i l r).rise l r (q + 1) * upperFallBack α R c a i l r (q + 1) +
        upperFallBack α R c a i l r q * (upperStringOps α R a i l r).rise l r q =
      (upperStringOps α R a i l r).idem l r (q + 1) := by
  have hS := isStringData_upperStringOps R (α := α) a i l r hQ0
  have hB := fun f => isSpanOp_cwBub (α := α) (R := R) h c a i f
  have key := hS.rise_mul_fall_succ q
    (fun f => ZcwBub h c a (List.replicate (l + q + 1) (1, i)) i f
      (List.replicate (r + q + 1) (-1, i))) (c a i : k)
    (upperStringOps_loop (Q := Q) a i l r hα2 hn q)
    (fun f => (exch_mul a (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) a i).isSpanOp (hB f) []
      (by simp [show r + (q + 1) = r + q + 1 by omega]) (by simp [List.replicate_succ])
      (by simp [List.replicate_succ]) (by simp [show r + (q + 1) = r + q + 1 by omega])).symm)
    (fun f x hr => by
      have e := exch_mul a (isCellOp_cross (α := α) (R := R) (regEx := leftReg)
        (domEx := leftDom) (codEx := leftCod) a i i).isSpanOp (hB f)
        (List.replicate (l + q + 1 - 2 - x) (1, i))
        (ur := List.replicate x (1, i)) (r := List.replicate (r + q + 1) (-1, i))
        (ur₁ := List.replicate (l + q + 1) (1, i)) (ur₂ := List.replicate (l + q + 1) (1, i))
        (v₁ := List.replicate (l + q + 1 - 2 - x) (1, i) ++ List.replicate (r + q + 1) (-1, i))
        (v₂ := List.replicate (l + q + 1 - 2 - x) (1, i) ++ List.replicate (r + q + 1) (-1, i))
        (by simp) (by simp [← List.replicate_succ]; omega)
        (by simp [← List.replicate_succ]; omega) (by simp)
      simp only [upperStringOps, show l + (q + 1) = l + q + 1 by omega,
        show r + (q + 1) = r + q + 1 by omega]
      exact e.symm)
    (fun f x hr => by
      have e := exch_mul a (hB f) (isCellOp_crossF (α := α) (R := R) (regEx := leftReg)
        (domEx := leftDom) (codEx := leftCod) a i i).isSpanOp (List.replicate x (-1, i))
        (ur := List.replicate (l + q + 1) (1, i))
        (r := List.replicate (r + q + 1 - 2 - x) (-1, i))
        (ur₁ := List.replicate x (-1, i) ++ List.replicate (l + q + 1) (1, i))
        (ur₂ := List.replicate x (-1, i) ++ List.replicate (l + q + 1) (1, i))
        (v₁ := List.replicate (r + q + 1) (-1, i)) (v₂ := List.replicate (r + q + 1) (-1, i))
        (by simp [← List.replicate_succ]; omega) (by simp) (by simp)
        (by simp [← List.replicate_succ]; omega)
      exact Commute.neg_right (R := Module.End k (UFam k α R a)) e)
    (by
      have hd : h i (wordAct (act α) (List.replicate (r + q + 1) (-1, i)) a) ≤ 0 := by
        rw [coroot_replicate_down a i hα2, hn]; omega
      have e := ZcwBub_zero_mul_P (k := k) (R := R) (c := c) a
        (List.replicate (l + q + 1) (1, i)) i (List.replicate (r + q + 1) (-1, i)) hd
      rw [scalar_replicate_down a i hc] at e
      simpa [upperStringOps, P, show l + (q + 1) = l + q + 1 by omega,
        show r + (q + 1) = r + q + 1 by omega] using e)
  simp only [upperFallBack, mul_smul_comm, smul_mul_assoc, key, ← add_assoc l q 1]
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rcases neg_one_pow_eq_or k (l + q) with e | e <;> rw [pow_succ, e] <;>
    simp [smul_sub, smul_smul]

/-- **The first term**, with the left or the right block empty: the differential followed by the
homotopy is the idempotent of the divided powers. -/
theorem rise_mul_upperFallBack_zero [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : Q i i = 0)
    (hα2 : h i (α i) = 2) (hc : ∀ μ, c (μ + α i) i = c μ i) (hlr : l = 0 ∨ r = 0)
    (hn : h i a = 1 - (l : ℤ) + r) :
    (upperStringOps α R a i l r).rise l r 0 * upperFallBack α R c a i l r 0 =
      (upperStringOps α R a i l r).idem l r 0 := by
  have hS := isStringData_upperStringOps R (α := α) a i l r hQ0
  have key : (upperStringOps α R a i l r).rise l r 0 * (upperStringOps α R a i l r).fall l r 0 =
      ((-1 : ℤ) ^ l) • (c a i : k) • (upperStringOps α R a i l r).idem l r 0 := by
    rcases l with _ | m
    · rw [pow_zero, one_zsmul]
      rcases r with _ | m
      · refine hS.rise_mul_fall_of_eq rfl rfl _ ?_
        ext f : 1
        have e := ZbubCW_of_eq (h := h) (c := c) a [] i [] (m := 0) (by
          show (0 : ℤ) = h i a - 1
          rw [hn]; rfl) f
        simpa [ZbubCW_apply, upperStringOps] using e
      · refine hS.rise_mul_fall_zero_left rfl rfl
          (fun g => ZcwBub h c a [] i g (List.replicate (m + 1) (-1, i))) _ ?_ ?_ ?_ ?_
        · ext f : 1
          have hd : (1 - h i (wordAct (act α) ((-1, i) :: List.replicate m (-1, i)) a)).toNat =
              m + 1 := by
            rw [← List.replicate_succ, coroot_replicate_down a i hα2, hn]
            omega
          have e := upper_loop_curl (h := h) (c := c) (Q := Q) a [] i (List.replicate m (-1, i)) f
          rw [hd] at e
          simp only [← List.replicate_succ, add_tsub_cancel_right] at e
          simp only [upperStringOps, show m + 1 + 1 - 2 - 0 = m by omega, add_zero,
            show m + 1 - 1 - 0 = m by omega, List.replicate_zero, List.nil_append, zero_add,
            Module.End.mul_apply, LinearMap.neg_apply, map_neg, LinearMap.sum_apply,
            List.replicate_one]
          rw [e, neg_neg]
        · intro g
          exact exch_mul a (isSpanOp_cwBub h c a i g)
            (Spanning.isCellOp_dotF (α := α) (R := R) a i).isSpanOp []
            (by simp [List.replicate_succ]) (by simp) (by simp) (by simp [List.replicate_succ])
        · intro g x hr
          have e := exch_mul a (isSpanOp_cwBub h c a i g) (isCellOp_crossF (α := α) (R := R)
            (regEx := leftReg) (domEx := leftDom) (codEx := leftCod) a i i).isSpanOp
            (List.replicate x (-1, i))
            (ur := []) (r := List.replicate (m + 1 - 2 - x) (-1, i))
            (ur₁ := List.replicate x (-1, i)) (ur₂ := List.replicate x (-1, i))
            (v₁ := List.replicate (m + 1) (-1, i)) (v₂ := List.replicate (m + 1) (-1, i))
            (by simp [← List.replicate_succ]; omega) (by simp) (by simp)
            (by simp [← List.replicate_succ]; omega)
          simp only [upperStringOps, add_zero, zero_add, List.replicate_zero, List.append_nil]
          exact Commute.neg_right (R := Module.End k (UFam k α R a)) e
        · have e := ZcwBub_zero_mul_P (k := k) (α := α) (R := R) (c := c) a [] i
            (List.replicate (m + 1) (-1, i))
            (by rw [coroot_replicate_down a i hα2, hn]; omega)
          rw [scalar_replicate_down a i hc] at e
          simpa [upperStringOps, P] using e
    · obtain rfl : r = 0 := by omega
      refine hS.rise_mul_fall_zero rfl rfl
        (fun g => ZcwBub h c a (List.replicate (m + 1) (1, i)) i g [])
        _ ?_ ?_ ?_ ?_
      · ext f : 1
        have hd : (1 - h i a).toNat = m + 1 := by omega
        have hv : (1, i) :: List.replicate m ((1 : ℤˣ), i) = List.replicate (m + 1) (1, i) :=
          (List.replicate_succ ..).symm
        have e := Zlunit_Zcross_Zcounit (h := h) (c := c) a (List.replicate m (1, i)) i []
          (P a [] (List.replicate (m + 1) (1, i)) f)
        simp only [wordAct_nil, hd, hv, add_tsub_cancel_right,
          Zcounit_P a _ _ _ _ _ (show ([] : List (Letter I)).reverse ++
            List.replicate (m + 1) ((1 : ℤˣ), i) =
              (List.replicate (m + 1) (1, i)).reverse ++ [] by simp)] at e
        simp only [upperStringOps, show m + 1 + 1 - 2 - m = 0 by omega, add_zero, zero_add,
          show m + 1 - 1 - m = 0 by omega, List.replicate_zero, List.nil_append,
          Module.End.mul_apply, LinearMap.neg_apply, LinearMap.sum_apply,
          List.replicate_one]
        rw [e, neg_inj]
        refine Finset.sum_congr rfl fun g _ => ?_
        have hc' : Commute (Zdot a (List.replicate m (1, i)) i [] : Module.End k (UFam k α R a))
            (ZcwBub h c a (List.replicate (m + 1) (1, i)) i g []) :=
          exch_mul a (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
            (codEx := leftCod) a i).isSpanOp (isSpanOp_cwBub h c a i g) []
            (by simp) (by simp [List.replicate_succ]) (by simp [List.replicate_succ]) (by simp)
        simpa using LinearMap.congr_fun (hc'.pow_left (m - g)).eq _
      · intro g
        exact (exch_mul a (isCellOp_dot (α := α) (R := R) (regEx := leftReg) (domEx := leftDom)
          (codEx := leftCod) a i).isSpanOp (isSpanOp_cwBub h c a i g) [] (by simp)
          (by simp [List.replicate_succ]) (by simp [List.replicate_succ]) (by simp)).symm
      · intro g x hr
        have e := exch_mul a (isCellOp_cross (α := α) (R := R) (regEx := leftReg)
          (domEx := leftDom) (codEx := leftCod) a i i).isSpanOp (isSpanOp_cwBub h c a i g)
          (List.replicate (m + 1 - 2 - x) (1, i))
          (ur := List.replicate x (1, i)) (r := [])
          (ur₁ := List.replicate (m + 1) (1, i)) (ur₂ := List.replicate (m + 1) (1, i))
          (v₁ := List.replicate (m + 1 - 2 - x) (1, i))
          (v₂ := List.replicate (m + 1 - 2 - x) (1, i))
          (by simp) (by simp [← List.replicate_succ]; omega)
          (by simp [← List.replicate_succ]; omega) (by simp)
        simp only [upperStringOps, List.replicate_zero, List.append_nil, add_zero]
        exact e.symm
      · have e := ZcwBub_zero_mul_P (k := k) (α := α) (R := R) (c := c) a
          (List.replicate (m + 1) (1, i)) i [] (by rw [wordAct_nil, hn]; omega)
        simpa [upperStringOps, P] using e
  simp only [upperFallBack, mul_smul_comm, key]
  rw [← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rcases neg_one_pow_eq_or k l with e | e <;> rw [add_zero, e] <;> simp [smul_smul]

end FoamCat
