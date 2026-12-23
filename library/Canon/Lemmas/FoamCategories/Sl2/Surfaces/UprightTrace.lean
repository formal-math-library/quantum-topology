/-
The trace of the functions on the colourings of closed uprights.
-/
import Canon.FoamCategories.Sl2.Foam

/-!
# The trace of the functions on the colourings of closed uprights

When the uprights of a ladder are closed up to circles, a function on their colourings is summed
with the factor of each circle. The sum of a polynomial in the dots on the uprights labelled `1` is
in the ring of its coefficients.

* `FoamCat.Sl2.uprightTrace`: the sum.
* `FoamCat.Sl2.dotAlgebra`: the polynomials in the dots.
* `FoamCat.Sl2.uprightTrace_mem_of_mem_dotAlgebra`: the sum of a polynomial in the dots.
-/

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {ℓ : Labels m}

/-- The sum over the colourings of closed uprights: each upright labelled `1` is divided by the
difference of the two variables. -/
def uprightTrace (x : Bool → K) (ℓ : Labels m) (f : Colouring m → K) : K :=
  ∑ c with Colouring.labels c = ℓ,
    (∏ j with ℓ j = 1, (x (c true j) - x (!c true j))⁻¹) * f c

/-- The label of an upright is the number of its pigments. -/
theorem labels_eq_iff_toNat {c : Colouring m} : Colouring.labels c = ℓ ↔
    ∀ j, (c false j).toNat + (c true j).toNat = (ℓ j : ℕ) :=
  funext_iff.trans (forall_congr' fun _ => Fin.ext_iff)

/-- Dots on some of the uprights labelled `1`. -/
theorem uprightTrace_dots {x : Bool → K} (hx : x false ≠ x true) {S : Finset (Fin m)}
    (hS : ∀ j ∈ S, ℓ j = 1) :
    uprightTrace x ℓ (fun c => ∏ j ∈ S, x (c true j)) = if ∀ j, ℓ j = 1 → j ∈ S then 1 else 0 := by
  classical
  let T : Fin m → Finset Bool := fun j => if ℓ j = 1 then Finset.univ else {decide (ℓ j = 2)}
  let g : Fin m → Bool → K := fun j b => if ℓ j = 1 then
    (x b - x (!b))⁻¹ * (if j ∈ S then x b else 1) else 1
  have e : uprightTrace x ℓ (fun c => ∏ j ∈ S, x (c true j)) =
      ∑ t ∈ Fintype.piFinset T, ∏ j, g j (t j) := by
    refine Finset.sum_bij' (fun c _ => c true)
      (fun t _ p j => if p then t j else if ℓ j = 1 then !t j else t j) (fun c hc => ?_)
      (fun t ht => ?_) (fun c hc => ?_) (fun t ht => ?_) fun c hc => ?_
    · rw [Finset.mem_filter_univ, labels_eq_iff_toNat] at hc
      refine Fintype.mem_piFinset.2 fun j => ?_
      have := hc j
      unfold T
      revert this
      generalize c false j = p, c true j = q, ℓ j = k
      revert p q k
      decide
    · rw [Finset.mem_filter_univ, labels_eq_iff_toNat]
      intro j
      have := Fintype.mem_piFinset.1 ht j
      unfold T at this
      revert this
      generalize t j = q, ℓ j = k
      revert q k
      decide
    · rw [Finset.mem_filter_univ, labels_eq_iff_toNat] at hc
      funext p j
      have := hc j
      revert this
      cases p
      · generalize c false j = p, c true j = q, ℓ j = k
        revert p q k
        decide
      · simp
    · rfl
    · unfold g
      rw [← Finset.prod_filter, Finset.prod_mul_distrib, Finset.prod_ite_mem,
        Finset.inter_eq_right.2 fun j hj => Finset.mem_filter.2 ⟨Finset.mem_univ _, hS j hj⟩]
  have hg : ∀ j, ∑ b ∈ T j, g j b = if ℓ j = 1 → j ∈ S then 1 else 0 := fun j => by
    unfold T g
    by_cases hj : ℓ j = 1
    · have h₁ : x false - x true ≠ 0 := sub_ne_zero.2 hx
      have h₂ : x true - x false ≠ 0 := sub_ne_zero.2 hx.symm
      by_cases hjS : j ∈ S
      · simp only [hj, hjS, if_true, Fintype.sum_bool, Bool.not_true, Bool.not_false, imp_self]
        field_simp
        ring
      · simp only [hj, hjS, if_true, if_false, Fintype.sum_bool, Bool.not_true, Bool.not_false,
          mul_one, forall_const]
        field_simp
        ring
    · simp [hj]
  rw [e, ← Finset.prod_univ_sum, Finset.prod_congr rfl fun j _ => hg j]
  split_ifs with h
  · exact Finset.prod_eq_one fun j _ => if_pos (h j)
  · push Not at h
    obtain ⟨j, hj, hjS⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun h => hjS (h hj))

/-- A module that the generators of an algebra preserve is preserved by the algebra. -/
theorem mul_mem_of_mem_adjoin {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
    {G : Set B} {V : Submodule A B} (h : ∀ g ∈ G, ∀ v ∈ V, g * v ∈ V) {a : B}
    (ha : a ∈ Algebra.adjoin A G) {v : B} (hv : v ∈ V) : a * v ∈ V := by
  induction ha using Algebra.adjoin_induction generalizing v with
  | mem g hg => exact h g hg v hv
  | algebraMap r => rw [← Algebra.smul_def]; exact V.smul_mem r hv
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem (ha hv) (hb hv)
  | mul a b _ _ ha hb => rw [mul_assoc]; exact ha (hb hv)

/-- The polynomials in the dots on the uprights labelled `1`. -/
def dotAlgebra (R : Subring K) (x : Bool → K) (ℓ : Labels m) : Subalgebra R (Colouring m → K) :=
  Algebra.adjoin R {f | ∃ j, ℓ j = 1 ∧ f = fun c => x (c true j)}

/-- **The trace of a polynomial in the dots.** -/
theorem uprightTrace_mem_of_mem_dotAlgebra {R : Subring K} {x : Bool → K} (hx : x false ≠ x true)
    (h0 : x false + x true = 0) (hR : x true ^ 2 ∈ R) {f : Colouring m → K}
    (hf : f ∈ dotAlgebra R x ℓ) : uprightTrace x ℓ f ∈ R := by
  classical
  let V : Submodule R (Colouring m → K) := Submodule.span R
    {f | ∃ S : Finset (Fin m), (∀ j ∈ S, ℓ j = 1) ∧ f = fun c => ∏ j ∈ S, x (c true j)}
  have h1 : (1 : Colouring m → K) ∈ V := Submodule.subset_span ⟨∅, by simp, by ext; simp⟩
  have hmul : ∀ g ∈ {f | ∃ j, ℓ j = 1 ∧ f = fun c => x (c true j)}, ∀ v ∈ V, g * v ∈ V := by
    rintro _ ⟨j, hj, rfl⟩ v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨S, hS, rfl⟩ := hv
      by_cases hjS : j ∈ S
      · convert V.smul_mem (⟨_, hR⟩ : R) (Submodule.subset_span ⟨S.erase j,
          fun i hi => hS i (Finset.mem_of_mem_erase hi), rfl⟩) using 1
        funext c
        have hc : x (c true j) * x (c true j) = x true ^ 2 := by
          cases c true j
          · rw [eq_neg_of_add_eq_zero_left h0]
            ring
          · ring
        show x (c true j) * ∏ i ∈ S, x (c true i) = x true ^ 2 * ∏ i ∈ S.erase j, x (c true i)
        rw [← Finset.mul_prod_erase S (fun i => x (c true i)) hjS, ← mul_assoc, hc]
      · refine Submodule.subset_span ⟨insert j S, ?_, ?_⟩
        · simpa [hj] using hS
        · funext c
          exact (Finset.prod_insert (f := fun i => x (c true i)) hjS).symm
    | zero => rw [mul_zero]; exact zero_mem _
    | add v w _ _ hv hw => rw [mul_add]; exact add_mem hv hw
    | smul r v _ hv => rw [mul_smul_comm]; exact V.smul_mem r hv
  have hV := mul_mem_of_mem_adjoin hmul hf h1
  rw [mul_one] at hV
  clear hmul h1 hf
  induction hV using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hS, rfl⟩ := hf
    rw [uprightTrace_dots hx hS]
    split_ifs
    exacts [one_mem R, zero_mem R]
  | zero => simp [uprightTrace, zero_mem]
  | add f g _ _ hf hg =>
    unfold uprightTrace at *
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    exact add_mem hf hg
  | smul r f _ hf =>
    unfold uprightTrace at *
    convert mul_mem r.2 hf using 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => mul_left_comm _ _ _

end FoamCat.Sl2
