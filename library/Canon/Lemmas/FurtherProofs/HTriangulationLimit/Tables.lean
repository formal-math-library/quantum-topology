import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.SplitConstraint
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Tables
import Canon.Lemmas.FurtherProofs.HTriangulationLimit.NoLimit

/-!
# Pinched triangulations given by tables

For a triangulation whose faces are numbered, the conditions of a pinched triangulation are
conditions on functions of the numbers, and the weights of angles are finite sums.

## Main definitions

* `FurtherProofs.HTriangulationLimit.formValue`: the form of a tetrahedron in numbers.

## Main results

* `FurtherProofs.HTriangulationLimit.isPinched_of_table`
* `FurtherProofs.HTriangulationLimit.angleWeight_of_table`
-/

noncomputable section

open QuantisationTheory.FiveTwo QuantumTeichmuller TuraevViro
open scoped Real

namespace FurtherProofs.HTriangulationLimit

variable {m n : ℕ}

/-- The form `x₀ - x₁ + x₂` of a tetrahedron whose sides have the numbers `lab`. -/
def formValue {R : Type*} [Ring R] (lab : Fin 4 → Fin n) (y : Fin n → R) : R :=
  y (lab 0) - y (lab 1) + y (lab 2)

/-- The forms are independent if each tetrahedron has a face on which the other tetrahedra with
this face have smaller rank. -/
theorem surjective_formValue {lab : Fin m → Fin 4 → Fin n} (pivot : Fin m → Fin n)
    (rank : Fin m → ℕ)
    (h : ∀ k, formValue (R := ℤ) (lab k) (Pi.single (pivot k) 1) ≠ 0 ∧
      ∀ k', k' ≠ k → formValue (R := ℤ) (lab k') (Pi.single (pivot k) 1) ≠ 0 → rank k' < rank k)
    (z : Fin m → ℝ) : ∃ y : Fin n → ℝ, ∀ k, formValue (lab k) y = z k := by
  let F : (Fin n → ℝ) →ₗ[ℝ] Fin m → ℝ :=
    { toFun := fun y k => formValue (lab k) y
      map_add' := fun y y' => funext fun k => by simp only [formValue, Pi.add_apply]; ring
      map_smul' := fun r y => funext fun k => by
        simp only [formValue, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  suffices hF : ∀ k, Pi.single k (1 : ℝ) ∈ LinearMap.range F by
    have : z ∈ LinearMap.range F := by
      rw [show z = ∑ k, z k • Pi.single k (1 : ℝ) by
        funext j
        simp [Finset.sum_apply, Pi.single_apply]]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
    obtain ⟨y, hy⟩ := this
    exact ⟨y, congrFun hy⟩
  intro k
  induction hr : rank k using Nat.strong_induction_on generalizing k with
  | _ r ih =>
    obtain ⟨h1, h2⟩ := h k
    have hcast : ∀ k', F (Pi.single (pivot k) 1) k' =
        (formValue (R := ℤ) (lab k') (Pi.single (pivot k) 1) : ℤ) := fun k' => by
      simp [F, formValue, Pi.single_apply]
    have hsum : F (Pi.single (pivot k) 1) = F (Pi.single (pivot k) 1) k • Pi.single k (1 : ℝ) +
        ∑ k' ∈ Finset.univ.erase k, F (Pi.single (pivot k) 1) k' • Pi.single k' (1 : ℝ) := by
      rw [Finset.add_sum_erase Finset.univ
        (fun k' => F (Pi.single (pivot k) 1) k' • Pi.single k' (1 : ℝ)) (Finset.mem_univ k)]
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hrest : ∑ k' ∈ Finset.univ.erase k, F (Pi.single (pivot k) 1) k' • Pi.single k' (1 : ℝ) ∈
        LinearMap.range F := by
      refine Submodule.sum_mem _ fun k' hk' => ?_
      by_cases h3 : formValue (R := ℤ) (lab k') (Pi.single (pivot k) 1) = 0
      · rw [hcast, h3, Int.cast_zero, zero_smul]
        exact Submodule.zero_mem _
      · exact Submodule.smul_mem _ _ (ih _ (hr ▸ h2 k' (Finset.ne_of_mem_erase hk') h3) k' rfl)
    have h4 := (Submodule.add_mem_iff_left _ hrest).1 (hsum ▸ LinearMap.mem_range_self F _)
    have h5 : F (Pi.single (pivot k) 1) k ≠ 0 := by
      rw [hcast]
      exact_mod_cast h1
    simpa [smul_smul, inv_mul_cancel₀ h5] using
      Submodule.smul_mem (LinearMap.range F) (F (Pi.single (pivot k) 1) k)⁻¹ h4

variable {X : OrderedTriangulation} {τ : Fin m ≃ X.Tet} {e : Fin n ≃ X.Face}
  {lab : Fin m → Fin 4 → Fin n}

/-- **Pinched triangulations given by tables.**  The faces are numbered, `v` is the common zero of
the differences, and `p` and `q` are two points on which the pairing with `v` and the difference of
the pinched tetrahedra are independent. -/
theorem isPinched_of_table (he : ∀ k i, X.face (τ k) i = e (lab k i)) (hX : X.IsClosed)
    {c c' : Fin m} (hc : c ≠ c') (hs : X.sign (τ c') = -X.sign (τ c))
    (hsurj : ∀ z : Fin m → ℝ, ∃ y : Fin n → ℝ, ∀ k, formValue (lab k) y = z k)
    {v p q : Fin n → ℤ} (hv₀ : v ≠ 0)
    (hv : ∀ k, formValue (lab k) v = 0 ∧ v (lab k 3) = v (lab k 2))
    (hker : ∀ y : Fin n → ℝ, (∀ k, formValue (lab k) y = 0) → (∀ k, y (lab k 3) = y (lab k 2)) →
      ∃ r : ℝ, ∀ f, y f = r * v f)
    (hpinch : ∀ y : Fin n → ℝ, (∀ k, formValue (lab k) y = 0) →
      y (lab c' 3) - y (lab c' 2) = y (lab c 3) - y (lab c 2))
    (hp : ∀ k, formValue (lab k) p = 0) (hq : ∀ k, formValue (lab k) q = 0)
    (hp₀ : p (lab c 3) = p (lab c 2)) (hq₀ : q (lab c 3) ≠ q (lab c 2))
    (hpv : ∑ k, X.sign (τ k) * v (lab k 0) * (p (lab k 3) - p (lab k 2)) ≠ 0)
    (hqv : ∑ k, X.sign (τ k) * v (lab k 0) * (q (lab k 3) - q (lab k 2)) = 0) :
    IsPinched X (τ c) (τ c') fun f => v (e.symm f) := by
  have hform : ∀ (x : X.Face → ℝ) k, X.faceForms x (τ k) = formValue (lab k) (x ∘ e) :=
    fun x k => by simp [OrderedTriangulation.faceForms, formValue, he]
  have hdiff : ∀ (x : X.Face → ℝ) k, difference X (τ k) x = (x ∘ e) (lab k 3) - (x ∘ e) (lab k 2) :=
    fun x k => by simp [difference, he]
  have hzero : ∀ x : X.Face → ℝ,
      X.faceForms x = 0 ↔ ∀ k, formValue (lab k) (x ∘ e) = 0 := fun x => by
    rw [funext_iff, ← τ.forall_congr_right]
    simp [hform]
  have hcast : ∀ (u : Fin n → ℤ) k, formValue (lab k) (fun f => (u f : ℝ)) =
      ((formValue (lab k) u : ℤ) : ℝ) := fun u k => by simp [formValue]
  have hcomp : ∀ u : Fin n → ℤ, (fun f => ((u (e.symm f) : ℤ) : ℝ)) ∘ e = fun f => (u f : ℝ) :=
    fun u => funext fun f => by simp
  have hmom : ∀ u : Fin n → ℤ, momentum X (fun f => v (e.symm f)) (fun f => (u (e.symm f) : ℝ)) =
      ((∑ k, X.sign (τ k) * v (lab k 0) * (u (lab k 3) - u (lab k 2)) : ℤ) : ℝ) := fun u => by
    rw [momentum, LinearMap.sum_apply, ← τ.sum_comp]
    simp only [LinearMap.smul_apply, hdiff, hcomp, he, Equiv.symm_apply_apply, smul_eq_mul]
    push_cast
    rfl
  refine
    { isClosed := hX
      surjective := fun z => ?_
      ne := τ.injective.ne hc
      sign_eq := hs
      ne_zero := fun h => hv₀ (funext fun f => ?_)
      faceForms_eq := (hzero _).2 fun k => ?_
      difference_eq := fun t => ?_
      exists_smul := fun x hx hd => ?_
      pinch := fun x hx => ?_
      exists_point := fun r s => ?_ }
  · obtain ⟨y, hy⟩ := hsurj (z ∘ τ)
    refine ⟨y ∘ e.symm, funext fun t => ?_⟩
    obtain ⟨k, rfl⟩ := τ.surjective t
    rw [hform, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hy]
    rfl
  · have := congrFun h (e f)
    simpa using this
  · rw [hcomp, hcast, (hv k).1, Int.cast_zero]
  · obtain ⟨k, rfl⟩ := τ.surjective t
    simp [hdiff, (hv k).2]
  · obtain ⟨r, hr⟩ := hker (x ∘ e) ((hzero x).1 hx) fun k => sub_eq_zero.1 ((hdiff x k).symm.trans
      (hd (τ k)))
    exact ⟨r, funext fun f => by simpa using hr (e.symm f)⟩
  · rw [hdiff, hdiff]
    exact hpinch _ ((hzero x).1 hx)
  · set a : ℤ := ∑ k, X.sign (τ k) * v (lab k 0) * (p (lab k 3) - p (lab k 2))
    set d : ℤ := q (lab c 3) - q (lab c 2)
    have ha : (a : ℝ) ≠ 0 := Int.cast_ne_zero.2 hpv
    have hd : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 (sub_ne_zero.2 hq₀)
    refine ⟨(r / a) • (fun f => (p (e.symm f) : ℝ)) + (s / d) • fun f => (q (e.symm f) : ℝ),
      ?_, ?_, ?_⟩
    · rw [map_add, map_smul, map_smul,
        (hzero _).2 fun k => by rw [hcomp, hcast, hp, Int.cast_zero],
        (hzero _).2 fun k => by rw [hcomp, hcast, hq, Int.cast_zero], smul_zero, smul_zero,
        add_zero]
    · rw [map_add, map_smul, map_smul, hmom, hmom, hqv, Int.cast_zero, smul_zero, add_zero,
        smul_eq_mul, div_mul_cancel₀ _ ha]
    · rw [map_add, map_smul, map_smul, hdiff, hdiff, hcomp, hcomp]
      beta_reduce
      rw [hp₀, sub_self, smul_zero, zero_add, smul_eq_mul, ← Int.cast_sub, div_mul_cancel₀ _ hd]

open Classical in
/-- **Limit angles given by tables.**  The angles are multiples of `π / 2`, given by natural
numbers; the edge with the number `c₀` has the weight `0` and the others have the weight `2π`. -/
theorem angleWeight_of_table {l : ℕ} {E : Fin l ≃ X.Edge} {lab : Fin m → Fin 6 → Fin l}
    (hE : ∀ k q, X.edge (τ k) (tetEdge q) = E (lab k q)) (N : Fin m → Fin 3 → ℕ) (c₀ : Fin l)
    (hN : ∀ c, (∑ k, ∑ q, if lab k q = c then N k (pairNumber q) else 0) =
      if c = c₀ then 0 else 4) :
    angleWeight (fun t j => N (τ.symm t) j * (π / 2)) =
      Function.update (fun _ : X.Edge => 2 * π) (E c₀) 0 := by
  funext d
  obtain ⟨c, rfl⟩ := E.surjective d
  have h : angleWeight (fun t j => N (τ.symm t) j * (π / 2)) (E c) =
      ((∑ k, ∑ q, if lab k q = c then N k (pairNumber q) else 0 : ℕ) : ℝ) * (π / 2) := by
    rw [angleWeight, Fintype.sum_prod_type, ← τ.sum_comp]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← (Equiv.ofBijective tetEdge tetEdge_bijective).sum_comp, Finset.sum_mul]
    simp [hE, E.injective.eq_iff, parameterIndex_tetEdge]
  rw [h, hN]
  by_cases hc : c = c₀
  · simp [hc]
  · rw [if_neg hc, Function.update_of_ne (E.injective.ne hc)]
    push_cast
    ring

end FurtherProofs.HTriangulationLimit

end
