/-
The quartic trace form of a Lie algebra with non-degenerate Killing form, and its reduction to the
fourth moments of the roots.
-/
import Canon.Lemmas.LieAlgebra.Classification.ChevalleyRestriction
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.TraceForm

/-!
# The quartic trace identity from the moments of the roots

For a finite-dimensional Lie algebra `L` with non-degenerate Killing form `κ` over a field of
characteristic zero, with a splitting Cartan subalgebra `H`, the identity
`tr ((ad x) ^ 4) = c * κ (x, x) ^ 2` for all `x` follows from the corresponding identity between
the fourth and second moments of the roots on `H`.

The difference of the two sides is the diagonal of a symmetric invariant form of degree four (the
symmetrisation of `tr (ad x₀ ∘ ad x₁ ∘ ad x₂ ∘ ad x₃) - c * κ (x₀, x₁) * κ (x₂, x₃)`), which
vanishes as soon as it vanishes on `H`
(`LieAlgebra.IsKilling.multilinearMap_eq_zero_of_forall_mem_cartan`).

## Main results

* `MultilinearMap.symmetrize`: the sum of a multilinear form over the permutations of its
  arguments.
* `LieAlgebra.IsKilling.trace_prod_ad_eq_sum_root`: the trace of a product of adjoint actions of
  elements of `H` as a sum over the roots.
* `LieAlgebra.IsKilling.trace_ad_pow_four_eq_of_sum_root`: the reduction.
-/

open LieModule Module Function

namespace MultilinearMap

variable {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L] {n : ℕ}

/-- The sum of a multilinear form over all permutations of its arguments. -/
noncomputable def symmetrize (F : MultilinearMap K (fun _ : Fin n => L) K) :
    MultilinearMap K (fun _ : Fin n => L) K :=
  ∑ σ : Equiv.Perm (Fin n), F.domDomCongr σ

/-- The value of the symmetrisation. -/
theorem symmetrize_apply (F : MultilinearMap K (fun _ : Fin n => L) K) (x : Fin n → L) :
    F.symmetrize x = ∑ σ : Equiv.Perm (Fin n), F (x ∘ σ) := by
  simp [symmetrize, Function.comp_def]

/-- The symmetrisation is symmetric. -/
theorem symmetrize_comp_perm (F : MultilinearMap K (fun _ : Fin n => L) K)
    (τ : Equiv.Perm (Fin n)) (x : Fin n → L) : F.symmetrize (x ∘ τ) = F.symmetrize x := by
  rw [symmetrize_apply, symmetrize_apply]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => rfl

/-- On the diagonal the symmetrisation is `n !` times the form. -/
theorem symmetrize_const (F : MultilinearMap K (fun _ : Fin n => L) K) (x : L) :
    F.symmetrize (fun _ => x) = (n.factorial : K) * F fun _ => x := by
  rw [symmetrize_apply]
  simp [Function.comp_def, Fintype.card_perm]

/-- The symmetrisation of a form invariant under a family of infinitesimal transformations is
invariant. -/
theorem sum_symmetrize_update (F : MultilinearMap K (fun _ : Fin n => L) K) (D : L → L)
    (hF : ∀ x : Fin n → L, ∑ i, F (update x i (D (x i))) = 0) (x : Fin n → L) :
    ∑ i, F.symmetrize (update x i (D (x i))) = 0 := by
  simp only [symmetrize_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [← hF (x ∘ σ)]
  refine Fintype.sum_equiv σ.symm _ _ fun i => ?_
  rw [update_comp_equiv]
  simp

end MultilinearMap

namespace LieAlgebra

section forms

variable (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]

/-- The form `(x₀, x₁, x₂, x₃) ↦ tr (ad x₀ ∘ ad x₁ ∘ ad x₂ ∘ ad x₃)`. -/
noncomputable def adTraceForm : MultilinearMap K (fun _ : Fin 4 => L) K :=
  (LinearMap.trace K L).compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin K 4 (Module.End K L)).compLinearMap
      fun _ => (ad K L : L →ₗ[K] Module.End K L))

/-- The value of the quartic trace form. -/
theorem adTraceForm_apply (x : Fin 4 → L) :
    adTraceForm K L x =
      LinearMap.trace K L (ad K L (x 0) * ad K L (x 1) * ad K L (x 2) * ad K L (x 3)) := by
  simp [adTraceForm, List.ofFn_succ, mul_assoc]

/-- The quartic trace form is invariant under the adjoint action. -/
theorem sum_adTraceForm_update (z : L) (x : Fin 4 → L) :
    ∑ i, adTraceForm K L (update x i ⁅z, x i⁆) = 0 := by
  simp only [Fin.sum_univ_four, adTraceForm_apply]
  simp only [update_self, ne_eq, not_false_eq_true, update_of_ne, Fin.reduceEq, LieHom.map_lie,
    Ring.lie_def, ← map_add]
  have h : (ad K L z * ad K L (x 0) - ad K L (x 0) * ad K L z) * ad K L (x 1) * ad K L (x 2) *
      ad K L (x 3) + ad K L (x 0) * (ad K L z * ad K L (x 1) - ad K L (x 1) * ad K L z) *
      ad K L (x 2) * ad K L (x 3) + ad K L (x 0) * ad K L (x 1) *
      (ad K L z * ad K L (x 2) - ad K L (x 2) * ad K L z) * ad K L (x 3) +
      ad K L (x 0) * ad K L (x 1) * ad K L (x 2) *
      (ad K L z * ad K L (x 3) - ad K L (x 3) * ad K L z) =
      ad K L z * (ad K L (x 0) * ad K L (x 1) * ad K L (x 2) * ad K L (x 3)) -
      (ad K L (x 0) * ad K L (x 1) * ad K L (x 2) * ad K L (x 3)) * ad K L z := by
    noncomm_ring
  rw [h, map_sub, LinearMap.trace_mul_comm, sub_self]

/-- The form `(x₀, x₁, x₂, x₃) ↦ κ (x₀, x₁) κ (x₂, x₃)` for the Killing form `κ`. -/
noncomputable def killingSqForm : MultilinearMap K (fun _ : Fin 4 => L) K where
  toFun x := killingForm K L (x 0) (x 1) * killingForm K L (x 2) (x 3)
  map_update_add' := by
    intro inst x i a b
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp [update_of_ne] <;> ring
  map_update_smul' := by
    intro inst x i c a
    obtain rfl : inst = instDecidableEqFin 4 := Subsingleton.elim _ _
    fin_cases i <;> simp [update_of_ne] <;> ring

/-- The value of the product of two Killing forms. -/
theorem killingSqForm_apply (x : Fin 4 → L) :
    killingSqForm K L x = killingForm K L (x 0) (x 1) * killingForm K L (x 2) (x 3) :=
  rfl

/-- The product of two Killing forms is invariant under the adjoint action. -/
theorem sum_killingSqForm_update (z : L) (x : Fin 4 → L) :
    ∑ i, killingSqForm K L (update x i ⁅z, x i⁆) = 0 := by
  have h : ∀ a b : L, killingForm K L ⁅z, a⁆ b + killingForm K L a ⁅z, b⁆ = 0 := by
    intro a b
    rw [killingForm, LieModule.traceForm_apply_lie_apply,
      LieModule.traceForm_comm K L L a, LieModule.traceForm_apply_lie_apply, ← lie_skew b a,
      map_neg, add_neg_cancel]
  simp only [Fin.sum_univ_four, killingSqForm_apply]
  simp only [update_self, ne_eq, not_false_eq_true, update_of_ne, Fin.reduceEq]
  linear_combination killingForm K L (x 2) (x 3) * h (x 0) (x 1) +
    killingForm K L (x 0) (x 1) * h (x 2) (x 3)

end forms

namespace IsKilling

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- A product of adjoint actions of elements of the Cartan subalgebra acts on a root space by the
product of the values of the root. -/
theorem prod_ad_apply_of_mem_rootSpace {n : ℕ} (h : Fin n → H) {χ : H → K} {m : L}
    (hm : m ∈ rootSpace H χ) :
    (List.ofFn fun i => ad K L (h i : L)).prod m = (∏ i, χ (h i)) • m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, ih (fun i => h i.succ), map_smul,
      ad_apply, Fin.prod_univ_succ]
    have := lie_eq_smul_of_mem_rootSpace hm (h 0)
    rw [show ⁅((h 0 : H) : L), m⁆ = ⁅h 0, m⁆ from rfl, this, smul_smul, mul_comm]

/-- The trace of a nonempty product of adjoint actions of elements of the Cartan subalgebra is
the sum over the roots of the products of the values of the root. -/
theorem trace_prod_ad_eq_sum_root {n : ℕ} (hn : n ≠ 0) (h : Fin n → H) :
    LinearMap.trace K L (List.ofFn fun i => ad K L (h i : L)).prod =
      ∑ α ∈ H.root, ∏ i, α (h i) := by
  classical
  have hf : ∀ χ : Weight K H L, Set.MapsTo (List.ofFn fun i => ad K L (h i : L)).prod
      (genWeightSpace L χ) (genWeightSpace L χ) := by
    intro χ m hm
    rw [SetLike.mem_coe] at hm ⊢
    rw [prod_ad_apply_of_mem_rootSpace h hm]
    exact (genWeightSpace L χ).smul_mem _ hm
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' K H L)
    (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' K H L)
  rw [LinearMap.trace_eq_sum_trace_restrict hds hf]
  have hres : ∀ χ : Weight K H L,
      LinearMap.trace K _ ((List.ofFn fun i => ad K L (h i : L)).prod.restrict (hf χ)) =
        if χ.IsNonZero then ∏ i, χ (h i) else 0 := by
    intro χ
    have hsmul : (List.ofFn fun i => ad K L (h i : L)).prod.restrict (hf χ) =
        (∏ i, χ (h i)) • LinearMap.id := by
      ext ⟨m, hm⟩
      exact prod_ad_apply_of_mem_rootSpace h hm
    rw [hsmul, map_smul, LinearMap.trace_id, smul_eq_mul]
    split_ifs with hχ
    · have h1 : finrank K (genWeightSpace L χ).toSubmodule = 1 := finrank_rootSpace_eq_one χ hχ
      rw [h1]
      simp
    · have h0 : (χ : H → K) = 0 := not_not.mp hχ
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [Fin.prod_univ_succ, h0]
      simp
  rw [Finset.sum_congr rfl fun χ _ => hres χ, ← Finset.sum_filter]

/-- The quartic trace identity from the fourth moment identity of the roots: if the fourth
moment of the roots is `c / 3` times the sum of the three products of second moments, then
`tr ((ad x) ^ 4) = c * κ (x, x) ^ 2` for the Killing form `κ`. -/
theorem trace_ad_pow_four_eq_of_sum_root (c : K)
    (hmom : ∀ h : Fin 4 → H, ∑ α ∈ H.root, ∏ i, α (h i) =
      c / 3 * ((∑ α ∈ H.root, α (h 0) * α (h 1)) * (∑ α ∈ H.root, α (h 2) * α (h 3)) +
        (∑ α ∈ H.root, α (h 0) * α (h 2)) * (∑ α ∈ H.root, α (h 1) * α (h 3)) +
        (∑ α ∈ H.root, α (h 0) * α (h 3)) * (∑ α ∈ H.root, α (h 2) * α (h 1))))
    (x : L) : LinearMap.trace K L (ad K L x ^ 4) = c * killingForm K L x x ^ 2 := by
  set F₀ : MultilinearMap K (fun _ : Fin 4 => L) K := adTraceForm K L - c • killingSqForm K L
    with hF₀
  have hinv₀ : ∀ (z : L) (y : Fin 4 → L), ∑ i, F₀ (update y i ⁅z, y i⁆) = 0 := by
    intro z y
    simp only [hF₀, sub_apply, smul_apply, Finset.sum_sub_distrib,
      ← Finset.smul_sum, sum_adTraceForm_update, sum_killingSqForm_update, smul_zero, sub_zero]
  have hzero : F₀.symmetrize = 0 := by
    refine multilinearMap_eq_zero_of_forall_mem_cartan (H := H) _
      (fun σ y => F₀.symmetrize_comp_perm σ y)
      (fun z y => F₀.sum_symmetrize_update (fun v => ⁅z, v⁆) (hinv₀ z) y) ?_
    intro y hy
    -- the arguments as elements of the Cartan subalgebra
    obtain ⟨h, rfl⟩ : ∃ h : Fin 4 → H, y = fun i => (h i : L) :=
      ⟨fun i => ⟨y i, hy i⟩, rfl⟩
    have hκ : ∀ a b : H, killingForm K L (a : L) (b : L) = ∑ α ∈ H.root, α a * α b := by
      intro a b
      have := LinearMap.congr_fun₂ (restrict_killingForm_eq_sum (K := K) (L := L) (H := H)) a b
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.coe_sum, Finset.sum_apply,
        LinearMap.smulRight_apply] at this
      exact this
    let kk : (Fin 4 → H) → K := fun h =>
      (∑ α ∈ H.root, α (h 0) * α (h 1)) * (∑ α ∈ H.root, α (h 2) * α (h 3))
    have hterm : ∀ σ : Equiv.Perm (Fin 4), F₀ ((fun i => (h i : L)) ∘ σ) =
        c / 3 * (kk (fun i => h (σ i)) + kk (fun i => h ((σ * Equiv.swap (1 : Fin 4) 2) i)) +
          kk (fun i => h ((σ * Equiv.swap (1 : Fin 4) 3) i))) - c * kk (fun i => h (σ i)) := by
      intro σ
      have h4 : adTraceForm K L ((fun i => (h i : L)) ∘ σ) =
          ∑ α ∈ H.root, ∏ i, α (h (σ i)) := by
        rw [← trace_prod_ad_eq_sum_root (by norm_num) (fun i => h (σ i)), adTraceForm_apply]
        simp [List.ofFn_succ, mul_assoc]
      rw [hF₀, sub_apply, smul_apply, h4, hmom (fun i => h (σ i)),
        killingSqForm_apply, smul_eq_mul]
      have e12 : Equiv.swap (1 : Fin 4) 2 0 = 0 := by decide
      have e12' : Equiv.swap (1 : Fin 4) 2 3 = 3 := by decide
      have e13 : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
      have e13' : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
      simp only [comp_apply, hκ, kk, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, e12, e12', e13, e13']
    rw [MultilinearMap.symmetrize_apply, Finset.sum_congr rfl fun σ _ => hterm σ,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_add_distrib,
      Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (1 : Fin 4) 2))
        (fun σ => kk (fun i => h ((σ * Equiv.swap (1 : Fin 4) 2) i)))
        (fun σ => kk (fun i => h (σ i))) (fun σ => rfl),
      Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (1 : Fin 4) 3))
        (fun σ => kk (fun i => h ((σ * Equiv.swap (1 : Fin 4) 3) i)))
        (fun σ => kk (fun i => h (σ i))) (fun σ => rfl)]
    field_simp
    ring
  have hx := congrArg (fun G : MultilinearMap K (fun _ : Fin 4 => L) K => G fun _ => x) hzero
  simp only [MultilinearMap.symmetrize_const, zero_apply, hF₀,
    sub_apply, smul_apply, adTraceForm_apply, killingSqForm_apply,
    smul_eq_mul] at hx
  have h24 : ((Nat.factorial 4 : ℕ) : K) ≠ 0 := by
    norm_num [Nat.factorial]
  have := (mul_eq_zero.mp hx).resolve_left h24
  rw [pow_succ, pow_succ, pow_succ, pow_one, sq]
  linear_combination this

end IsKilling

end LieAlgebra
