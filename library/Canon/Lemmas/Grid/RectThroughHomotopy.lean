/-
The homotopy between the variables of two columns of one component of a grid diagram, for the
count of all empty rectangles.
-/
import Canon.Lemmas.Grid.CommutationSignedMaps
import Canon.Lemmas.Grid.FilteredMonomial

/-!
# Rectangles through an `X` and the variables of one component

On the free module on the generators `U^m x` of a grid diagram `G`, let `∂` be the signed count
of all empty rectangles (`Grid.Diagram.rectOp k S ∅`) and `H_c` the signed count of all the
empty rectangles that contain the `X` of the column `c` (`Grid.Diagram.rectOpThrough`).

## Main results

* `Grid.Diagram.rectOp_comp_rectOpThrough_add`: `∂ H_c + H_c ∂ = U_{c'} - U_c`, where `c'` is
  the column whose `O` lies in the row of the `X` of `c`.  A domain that is the juxtaposition of
  two rectangles and contains that `X` with multiplicity `μ` is counted `μ` times in each of its
  two decompositions, with opposite signs; the row and the column of the `X` remain.
* `Grid.Diagram.rectOpThrough_single_mem_supported`: `H_c` lowers the Maslov grading by one, and
  lowers the Alexander multi-grading at least by one in the component of `c`.
* `Grid.Diagram.exists_homotopy_rectOp_sub`: the variables of two columns of one component are
  homotopic for `∂`, by a homotopy that commutes with all the variables and has these degrees.
* `Grid.Diagram.exists_differential_homotopy_of_isSignFunction`: the same on the grid complex
  over the polynomial ring, by a homotopy that is linear over the polynomial ring, lowers the
  Maslov grading by one and lowers the levels of the Alexander filtration by one in the
  component of the two columns.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- The signed count of all the empty rectangles that contain the `X` of the column `c`, on the
free module on the generators `U^m x`: it sends `U^m x` to the sum of `S r • U^(m + O(r)) y` over
the empty rectangles `r` from `x` to `y` containing that `X`. -/
noncomputable def rectOpThrough (S : EmptyRectB n → ℤˣ) (c : Fin n) :
    ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k] ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :=
  G.weightedChainOp k ∅ (fun r => (((S r : ℤˣ) : ℤ) : k)) (fun q => q.chain (c, G.X c) = 1)
    RectB.chain

variable {k}

/-- The value of `rectOpThrough` on a generator. -/
theorem rectOpThrough_single (S : EmptyRectB n → ℤˣ) (c : Fin n) (x : Equiv.Perm (Fin n))
    (m : Fin n → ℕ) :
    G.rectOpThrough k S c (Finsupp.single (x, m) 1) =
      ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB n => r.src = x),
        if r.rect.chain (c, G.X c) = 1 then
          Finsupp.single (r.tgt, m + G.chainExponent r.rect.chain) (((S r : ℤˣ) : ℤ) : k)
        else 0 := by
  unfold rectOpThrough
  rw [weightedChainOp_single]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold chainTermOn
  rw [if_pos fun c hc => absurd hc (Finset.notMem_empty c), Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- The count of the rectangles through an `X` commutes with the variables. -/
theorem mulVar_comp_rectOpThrough (S : EmptyRectB n → ℤˣ) (c l : Fin n) :
    mulVar k (Equiv.Perm (Fin n)) l ∘ₗ G.rectOpThrough k S c =
      G.rectOpThrough k S c ∘ₗ mulVar k (Equiv.Perm (Fin n)) l :=
  G.mulVar_comp_weightedChainOp _ _ _ _ l

/-- **The homotopy through an `X`.**  For signs that can serve over `k`, the signed count of all
the empty rectangles containing the `X` of the column `c` is a homotopy, for the signed count of
all empty rectangles, between the variable of the column whose `O` lies in the row of that `X`
and the variable of the column `c`. -/
theorem rectOp_comp_rectOpThrough_add {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (c : Fin n) :
    G.rectOp k S ∅ ∘ₗ G.rectOpThrough k S c + G.rectOpThrough k S c ∘ₗ G.rectOp k S ∅ =
      mulVar k (Equiv.Perm (Fin n)) (G.O.symm (G.X c)) - mulVar k (Equiv.Perm (Fin n)) c := by
  have hn := G.two_le_of_column c
  refine lhom_ext_single_one fun x m => ?_
  unfold rectOpThrough rectOp
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => r.chain_nonneg p) (fun r _ p => r.chain_nonneg p),
    G.weightedChainOp_weightedChainOp_single _ _ _ _ _ _ _
      (fun r _ p => r.chain_nonneg p) (fun r _ p => r.chain_nonneg p),
    ← Finset.sum_add_distrib, LinearMap.sub_apply, mulVar_single, mulVar_single]
  have key := sum_juxt_of_add_self_or_signAssignment S
    (add_self_or_signAssignment_of_isSignFunction hS)
    (fun C z => C (c, G.X c) • G.chainTermOn k ∅ m C z) x
  refine Eq.trans (Finset.sum_congr rfl fun r₁ _ => ?_) (key.trans ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    change _ = ((S r₁ * S r₂ : ℤˣ) : ℤ) • ((r₁.rect.chain (c, G.X c) + r₂.rect.chain (c, G.X c)) •
      G.chainTermOn k ∅ m (r₁.rect.chain + r₂.rect.chain) r₂.tgt)
    rw [Units.val_mul, ← Int.cast_mul, Int.cast_smul_eq_zsmul]
    rcases r₁.rect.chain_eq_zero_or_eq_one (c, G.X c) with h1 | h1 <;>
      rcases r₂.rect.chain_eq_zero_or_eq_one (c, G.X c) with h2 | h2 <;>
      simp [h1, h2, two_smul]
  · rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_eq_single (G.X c)]
      · rw [hAnnulus_finRotate_apply hn, if_pos rfl, one_smul, chainTermOn,
          if_pos fun c hc => absurd hc (Finset.notMem_empty c), chainExponent_hAnnulus G hn]
      · intro i hi
        rw [hAnnulus_finRotate_apply hn, if_neg fun h => hi h.symm, zero_smul]
    · rw [Fintype.sum_eq_single c]
      · rw [vAnnulus_finRotate_apply hn, if_pos rfl, one_smul, chainTermOn,
          if_pos fun c hc => absurd hc (Finset.notMem_empty c), chainExponent_vAnnulus G hn]
      · intro i hi
        rw [vAnnulus_finRotate_apply hn, if_neg fun h => hi h.symm, zero_smul]

/-- The homotopies through the `X`s along a stretch of a component add up: the variable of the
first column is homotopic to the variable of the last one. -/
theorem rectOp_comp_sum_rectOpThrough_add {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    (j : Fin n) (t : ℕ) :
    G.rectOp k S ∅ ∘ₗ (∑ s ∈ Finset.range t, G.rectOpThrough k S ((G.next ^ (s + 1)) j)) +
        (∑ s ∈ Finset.range t, G.rectOpThrough k S ((G.next ^ (s + 1)) j)) ∘ₗ G.rectOp k S ∅ =
      mulVar k (Equiv.Perm (Fin n)) j - mulVar k (Equiv.Perm (Fin n)) ((G.next ^ t) j) := by
  induction t with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, LinearMap.comp_zero, LinearMap.zero_comp, add_zero,
      pow_zero, Equiv.Perm.one_apply]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.zero_apply, LinearMap.sub_apply, sub_self]
  | succ t ih =>
    have hnext : G.O.symm (G.X ((G.next ^ (t + 1)) j)) = (G.next ^ t) j := by
      rw [pow_succ', Equiv.Perm.mul_apply, G.next_apply, Equiv.apply_symm_apply,
        Equiv.symm_apply_apply]
    rw [Finset.sum_range_succ, LinearMap.comp_add, LinearMap.add_comp, add_add_add_comm, ih,
      G.rectOp_comp_rectOpThrough_add hS, hnext]
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      sub_add_sub_cancel]

/-- **The degrees of the rectangles through an `X`.**  The count of the empty rectangles
containing the `X` of the column `c` carries a generator into generators whose Maslov grading is
one less and whose Alexander multi-grading is at most that of the generator lowered by one in the
component of `c`. -/
theorem rectOpThrough_single_mem_supported (S : EmptyRectB n → ℤˣ) (c : Fin n)
    (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) :
    G.rectOpThrough k S c (Finsupp.single g 1) ∈
      Finsupp.supported k k {g₁ | (G.generatorDegree g₁).1 = (G.generatorDegree g).1 - 1 ∧
        (G.generatorDegree g₁).2 ≤ (G.generatorDegree g).2 - Pi.single (G.comp c) 1} := by
  obtain ⟨x, m⟩ := g
  rw [rectOpThrough_single]
  refine Submodule.sum_mem _ fun r hr => ?_
  have hsrc : r.src = x := (Finset.mem_filter.1 hr).2
  split_ifs with hc
  swap
  · exact zero_mem _
  refine Finsupp.single_mem_supported k _ ?_
  have h := G.generatorDegree_tgt_sub r m
  rw [hsrc] at h
  refine ⟨congrArg Prod.fst h, fun comp => ?_⟩
  rw [congrFun (congrArg Prod.snd h) comp, Pi.sub_apply]
  refine sub_le_sub_left ?_ _
  by_cases hcomp : comp = G.comp c
  · rw [hcomp, Pi.single_eq_same]
    have h1 : ((r.rect.chain (c, G.X c) : ℤ) : ℚ) ≤
        ∑ i ∈ G.columns (G.comp c), ((r.rect.chain (i, G.X i) : ℤ) : ℚ) :=
      Finset.single_le_sum (f := fun i => ((r.rect.chain (i, G.X i) : ℤ) : ℚ))
        (fun i _ => Int.cast_nonneg (r.rect.chain_nonneg _)) (G.mem_columns.2 rfl)
    rw [hc, Int.cast_one] at h1
    exact h1
  · rw [Pi.single_eq_of_ne hcomp]
    exact Finset.sum_nonneg fun i _ => Int.cast_nonneg (r.rect.chain_nonneg _)

/-- **The variables of two columns of one component are homotopic**, for the signed count of all
empty rectangles and signs that can serve: the homotopy commutes with all the variables, lowers
the Maslov grading by one and lowers the Alexander multi-grading at least by one in the
component of the two columns. -/
theorem exists_homotopy_rectOp_sub {S : EmptyRectB n → ℤˣ} (hS : IsSignFunction k S)
    {a b : Fin n} (hcomp : G.comp a = G.comp b) :
    ∃ H : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
        ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k),
      G.rectOp k S ∅ ∘ₗ H + H ∘ₗ G.rectOp k S ∅ =
          mulVar k (Equiv.Perm (Fin n)) a - mulVar k (Equiv.Perm (Fin n)) b ∧
        (∀ j, H ∘ₗ mulVar k (Equiv.Perm (Fin n)) j = mulVar k (Equiv.Perm (Fin n)) j ∘ₗ H) ∧
        ∀ g : Equiv.Perm (Fin n) × (Fin n → ℕ), H (Finsupp.single g 1) ∈
          Finsupp.supported k k {g' | (G.generatorDegree g').1 = (G.generatorDegree g).1 - 1 ∧
            (G.generatorDegree g').2 ≤ (G.generatorDegree g).2 - Pi.single (G.comp a) 1} := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 hcomp).exists_nat_pow_eq
  refine ⟨∑ s ∈ Finset.range t, G.rectOpThrough k S ((G.next ^ (s + 1)) a), ?_, fun j => ?_,
    fun g => ?_⟩
  · rw [G.rectOp_comp_sum_rectOpThrough_add hS, ht]
  · refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ =>
      (LinearMap.congr_fun (G.mulVar_comp_rectOpThrough S _ j) v).symm
  · rw [LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun s _ => ?_
    have h := G.rectOpThrough_single_mem_supported (k := k) S ((G.next ^ (s + 1)) a) g
    rwa [G.comp_pow_next] at h

/-! ### The grid complex over the polynomial ring -/

omit G in
/-- A linear map of the free module on the generators `U^m x` that commutes with the variables
is a map of modules over the polynomial ring, on the free module over the polynomial ring on
the grid states. -/
theorem exists_linearMap_monomialEquiv
    (H₀ : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) →ₗ[k]
      ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k))
    (hH₀ : ∀ l, mulVar k (Equiv.Perm (Fin n)) l ∘ₗ H₀ = H₀ ∘ₗ mulVar k (Equiv.Perm (Fin n)) l) :
    ∃ H : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ∀ v, H (monomialEquiv n k v) = monomialEquiv n k (H₀ v) := by
  have hX : ∀ (l : Fin n) (c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (monomialEquiv n k).symm ((MvPolynomial.X l : MvPolynomial (Fin n) k) • c) =
        mulVar k (Equiv.Perm (Fin n)) l ((monomialEquiv n k).symm c) := fun l c => by
    apply (monomialEquiv n k).injective
    rw [LinearEquiv.apply_symm_apply, monomialEquiv_mulVar, LinearEquiv.apply_symm_apply]
  refine ⟨{ toFun := fun c => monomialEquiv n k (H₀ ((monomialEquiv n k).symm c))
            map_add' := fun a b => by rw [map_add, map_add, map_add]
            map_smul' := fun p c => ?_ }, fun v => ?_⟩
  · rw [RingHom.id_apply]
    induction p using MvPolynomial.induction_on generalizing c with
    | C a =>
      have h1 : ∀ c' : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k,
          (MvPolynomial.C a : MvPolynomial (Fin n) k) • c' = a • c' := fun c' => by
        rw [← MvPolynomial.algebraMap_eq, algebraMap_smul]
      rw [h1, h1, map_smul, map_smul, map_smul]
    | add p q hp hq => rw [add_smul, add_smul, map_add, map_add, map_add, hp, hq]
    | mul_X p l hp =>
      have h2 := LinearMap.congr_fun (hH₀ l) ((monomialEquiv n k).symm c)
      simp only [LinearMap.comp_apply] at h2
      rw [mul_smul, mul_smul, hp, hX, ← h2, monomialEquiv_mulVar]
  · change monomialEquiv n k (H₀ ((monomialEquiv n k).symm (monomialEquiv n k v))) = _
    rw [LinearEquiv.symm_apply_apply]

/-- **The variables of two columns of one component are homotopic on the grid complex.**  For
signs that can serve over `k` and two columns `a`, `b` of one component, there is a map `H` of
modules over the polynomial ring with `∂ H + H ∂ = U_b - U_a` for the differential `∂` of the
grid complex, which lowers the Maslov grading by one and carries the level `s` of the Alexander
filtration into the level `s` lowered by one in the component of the two columns. -/
theorem exists_differential_homotopy_of_isSignFunction {S : EmptyRectB n → ℤˣ}
    (hS : IsSignFunction k S) {a b : Fin n} (hab : G.comp a = G.comp b) :
    ∃ H : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[MvPolynomial (Fin n) k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      (∀ c, G.differential k S (H c) + H (G.differential k S c) =
        (MvPolynomial.X b : MvPolynomial (Fin n) k) • c -
          (MvPolynomial.X a : MvPolynomial (Fin n) k) • c) ∧
      (∀ (d : ℤ) c, c ∈ G.maslovPiece k d → H c ∈ G.maslovPiece k (d - 1)) ∧
      ∀ (s : G.Component → ℚ) c, c ∈ G.alexanderFiltration k s →
        H c ∈ G.alexanderFiltration k (s - Pi.single (G.comp a) 1) := by
  obtain ⟨H₀, hH₀, hU, hdeg⟩ := G.exists_homotopy_rectOp_sub hS hab.symm
  rw [← hab] at hdeg
  obtain ⟨H, hH⟩ := exists_linearMap_monomialEquiv H₀ fun l => (hU l).symm
  refine ⟨H, fun c => ?_, fun d c hc => ?_, fun s c hc => ?_⟩
  · obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective c
    rw [hH, ← G.monomialEquiv_rectOp, ← G.monomialEquiv_rectOp, hH, ← map_add,
      ← monomialEquiv_mulVar, ← monomialEquiv_mulVar, ← map_sub]
    exact congrArg _ (LinearMap.congr_fun hH₀ v)
  · obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective c
    rw [hH, G.monomialEquiv_mem_maslovPiece_iff]
    rw [G.monomialEquiv_mem_maslovPiece_iff] at hc
    refine map_mem_supported_of_forall_single H₀ (fun g hg => ?_) hc
    refine Finsupp.supported_mono (fun g₁ hg₁ => ?_) (hdeg g)
    exact hg₁.1.trans (by rw [show (G.generatorDegree g).1 = d from hg])
  · obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective c
    rw [hH, G.monomialEquiv_mem_alexanderFiltration_iff]
    rw [G.monomialEquiv_mem_alexanderFiltration_iff] at hc
    refine map_mem_supported_of_forall_single H₀ (fun g hg => ?_) hc
    refine Finsupp.supported_mono (fun g₁ hg₁ => ?_) (hdeg g)
    exact hg₁.2.trans (sub_le_sub_right (show (G.generatorDegree g).2 ≤ s from hg) _)

end Diagram

end Grid
