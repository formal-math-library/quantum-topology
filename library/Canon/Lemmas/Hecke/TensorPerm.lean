/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Hecke.TensorRep

/-!
# The tensor-space representation on words with distinct letters

The words of length `m` in the letters `0, …, m - 1` in which every letter occurs once are the
permutations of `Fin m`.  Their span in the tensor-space representation of the Hecke algebra is
the free module on the permutations, on which the generator `T i` acts by the *place operator*
that exchanges the letters at the places `i`, `i + 1` (`HeckeAlgebraB.TensorRep.placeOp`).  This
is the left regular representation: the orbit map of the identity word is bijective
(`permOrbit_bijective`).

The *letter operators* `HeckeAlgebraB.TensorRep.letterOp`, which exchange two consecutive
letters wherever they stand, commute with the place operators
(`letterOp_placeOp_comm`), and they describe right multiplication by the generators under the
orbit map (`permRep_mul_T_one`).
-/

namespace HeckeAlgebraB

namespace TensorRep

open Equiv

section Coefficient

variable {R : Type*} [CommRing R] {m : ℕ}

/-- Exchanging two consecutive elements of `Fin m` does not change the diagonal coefficient of
the exchange operator at a pair of elements, except at the pair of the two elements
themselves. -/
theorem alpha_swap_swap (q : R) {a b : Fin m} (hab : b.val = a.val + 1) {x y : Fin m}
    (h1 : ¬ (x = a ∧ y = b)) (h2 : ¬ (x = b ∧ y = a)) :
    alpha q (fun _ => q) (swap a b x) (swap a b y) = alpha q (fun _ => q) x y := by
  by_cases hxy : x = y
  · subst hxy
    rw [alpha_self, alpha_self]
  have hne : swap a b x ≠ swap a b y := fun h => hxy ((swap a b).injective h)
  have hiff : swap a b x < swap a b y ↔ x < y := by
    by_cases hxa : x = a
    · subst hxa
      have hyb : y ≠ b := fun h => h1 ⟨rfl, h⟩
      rw [swap_apply_left, swap_apply_of_ne_of_ne (Ne.symm hxy) hyb, Fin.lt_def, Fin.lt_def]
      have h3 : y.val ≠ b.val := fun h => hyb (Fin.ext h)
      have h4 : y.val ≠ x.val := fun h => hxy (Fin.ext h.symm)
      omega
    by_cases hxb : x = b
    · subst hxb
      have hya : y ≠ a := fun h => h2 ⟨rfl, h⟩
      rw [swap_apply_right, swap_apply_of_ne_of_ne hya (Ne.symm hxy), Fin.lt_def, Fin.lt_def]
      have h3 : y.val ≠ a.val := fun h => hya (Fin.ext h)
      have h4 : y.val ≠ x.val := fun h => hxy (Fin.ext h.symm)
      omega
    rw [swap_apply_of_ne_of_ne hxa hxb]
    have h5 : x.val ≠ a.val := fun h => hxa (Fin.ext h)
    have h6 : x.val ≠ b.val := fun h => hxb (Fin.ext h)
    by_cases hya : y = a
    · subst hya
      rw [swap_apply_left, Fin.lt_def, Fin.lt_def]
      omega
    by_cases hyb : y = b
    · subst hyb
      rw [swap_apply_right, Fin.lt_def, Fin.lt_def]
      omega
    rw [swap_apply_of_ne_of_ne hya hyb]
  unfold alpha
  rw [if_neg hne, if_neg hxy]
  by_cases hlt : x < y
  · rw [if_pos hlt, if_pos (hiff.2 hlt)]
  · rw [if_neg hlt, if_neg (fun h => hlt (hiff.1 h))]

end Coefficient

section PermModule

variable {K : Type*} [CommRing K] {m : ℕ}

/-- Two linear maps on the free module on the permutations agree when they agree on the basis
vectors. -/
theorem hom_ext_perm {M : Type*} [AddCommMonoid M] [Module K M]
    {F G : (Perm (Fin m) →₀ K) →ₗ[K] M}
    (h : ∀ π, F (Finsupp.single π 1) = G (Finsupp.single π 1)) : F = G :=
  Finsupp.lhom_ext' fun π => LinearMap.ext_ring (h π)

variable (K m) in
/-- The inclusion of the free module on the permutations of `Fin m` into the free module on the
words of length `m` in the letters `Fin m`: a permutation is the word of its values. -/
noncomputable def permEmb : (Perm (Fin m) →₀ K) →ₗ[K] ((Fin m → Fin m) →₀ K) :=
  Finsupp.lmapDomain K K fun π : Perm (Fin m) => (⇑π : Fin m → Fin m)

/-- The inclusion sends a permutation to the basis vector of its word. -/
theorem permEmb_single (π : Perm (Fin m)) :
    permEmb K m (Finsupp.single π 1) = bas (⇑π : Fin m → Fin m) := by
  simp [permEmb, bas]

/-- The inclusion of the permutations into the words is injective. -/
theorem permEmb_injective : Function.Injective (permEmb K m) :=
  Finsupp.mapDomain_injective DFunLike.coe_injective

/-- The place operator on the free module on the permutations: the exchange operator at the
places `u`, `v` of the words with distinct letters. -/
noncomputable def placeOp (q s : K) (u v : Fin m) :
    (Perm (Fin m) →₀ K) →ₗ[K] (Perm (Fin m) →₀ K) :=
  Finsupp.linearCombination K fun π : Perm (Fin m) =>
    alpha q (fun _ => q) (π u) (π v) • Finsupp.single π (1 : K) +
      beta s (π u) (π v) • Finsupp.single (π * swap u v) (1 : K)

/-- The value of a place operator on a permutation. -/
theorem placeOp_single (q s : K) (u v : Fin m) (π : Perm (Fin m)) :
    placeOp q s u v (Finsupp.single π 1) =
      alpha q (fun _ => q) (π u) (π v) • Finsupp.single π (1 : K) +
        beta s (π u) (π v) • Finsupp.single (π * swap u v) (1 : K) := by
  simp [placeOp]

/-- The place operators are the exchange operators of the tensor-space representation on the
words with distinct letters. -/
theorem permEmb_placeOp (q s : K) (u v : Fin m) (z : Perm (Fin m) →₀ K) :
    permEmb K m (placeOp q s u v z) = op q s (fun _ => q) u v (permEmb K m z) := by
  have h : permEmb K m ∘ₗ placeOp q s u v = op q s (fun _ => q) u v ∘ₗ permEmb K m := by
    apply hom_ext_perm
    intro π
    simp only [LinearMap.comp_apply, placeOp_single, map_add, map_smul, permEmb_single, op_bas,
      Perm.coe_mul]
  exact congrArg (fun F => F z) h

/-- The letter operator on the free module on the permutations: it exchanges the letters `a` and
`b` of a word with distinct letters, with the coefficients of the exchange operator at the pair
of the places of `a` and of `b`. -/
noncomputable def letterOp (q s : K) (a b : Fin m) :
    (Perm (Fin m) →₀ K) →ₗ[K] (Perm (Fin m) →₀ K) :=
  Finsupp.linearCombination K fun π : Perm (Fin m) =>
    alpha q (fun _ => q) (π.symm a) (π.symm b) • Finsupp.single π (1 : K) +
      beta s (π.symm a) (π.symm b) • Finsupp.single (swap a b * π) (1 : K)

/-- The value of a letter operator on a permutation. -/
theorem letterOp_single (q s : K) (a b : Fin m) (π : Perm (Fin m)) :
    letterOp q s a b (Finsupp.single π 1) =
      alpha q (fun _ => q) (π.symm a) (π.symm b) • Finsupp.single π (1 : K) +
        beta s (π.symm a) (π.symm b) • Finsupp.single (swap a b * π) (1 : K) := by
  simp [letterOp]

/-- **Left and right commute.**  A letter operator at two consecutive letters commutes with a
place operator at two consecutive places. -/
theorem letterOp_placeOp_comm (q s : K) {u v a b : Fin m} (huv : v.val = u.val + 1)
    (hab : b.val = a.val + 1) (z : Perm (Fin m) →₀ K) :
    letterOp q s a b (placeOp q s u v z) = placeOp q s u v (letterOp q s a b z) := by
  have huv' : u ≠ v := fun h => by rw [h] at huv; omega
  have hab' : a ≠ b := fun h => by rw [h] at hab; omega
  have huvlt : u < v := by rw [Fin.lt_def]; omega
  have hablt : a < b := by rw [Fin.lt_def]; omega
  have h : letterOp q s a b ∘ₗ placeOp q s u v = placeOp q s u v ∘ₗ letterOp q s a b := by
    apply hom_ext_perm
    intro π
    have hπ : π u ≠ π v := fun h => huv' (π.injective h)
    have hπ' : π.symm a ≠ π.symm b := fun h => hab' (π.symm.injective h)
    have hτ : ∀ x, (π * swap u v).symm x = swap u v (π.symm x) := fun x => by
      rw [Equiv.symm_apply_eq, Perm.mul_apply, swap_apply_self, Equiv.apply_symm_apply]
    have hτ' : swap u v (π.symm a) ≠ swap u v (π.symm b) := fun h =>
      hπ' ((swap u v).injective h)
    have hσ : swap a b (π u) ≠ swap a b (π v) := fun h => hπ ((swap a b).injective h)
    simp only [LinearMap.comp_apply, placeOp_single, letterOp_single, map_add, map_smul,
      beta_of_ne s hπ, beta_of_ne s hπ', hτ, Perm.mul_apply, beta_of_ne s hτ', beta_of_ne s hσ,
      ← mul_assoc]
    by_cases h1 : π u = a ∧ π v = b
    · obtain ⟨hu, hv⟩ := h1
      have hu' : π.symm a = u := by rw [← hu, Equiv.symm_apply_apply]
      have hv' : π.symm b = v := by rw [← hv, Equiv.symm_apply_apply]
      have hcomm : swap a b * π = π * swap u v := by
        rw [Equiv.mul_swap_eq_swap_mul, hu, hv]
      rw [hu, hv, hu', hv', hcomm, swap_apply_left, swap_apply_right, swap_apply_left,
        swap_apply_right, alpha_of_lt _ _ hablt, alpha_of_lt _ _ huvlt, alpha_of_gt _ _ hablt,
        alpha_of_gt _ _ huvlt]
    by_cases h2 : π u = b ∧ π v = a
    · obtain ⟨hu, hv⟩ := h2
      have hu' : π.symm b = u := by rw [← hu, Equiv.symm_apply_apply]
      have hv' : π.symm a = v := by rw [← hv, Equiv.symm_apply_apply]
      have hcomm : swap a b * π = π * swap u v := by
        rw [Equiv.mul_swap_eq_swap_mul, hu, hv, swap_comm]
      rw [hu, hv, hu', hv', hcomm, swap_apply_left, swap_apply_right, swap_apply_left,
        swap_apply_right, alpha_of_lt _ _ hablt, alpha_of_lt _ _ huvlt, alpha_of_gt _ _ hablt,
        alpha_of_gt _ _ huvlt]
    have h3 : ¬ (π.symm a = u ∧ π.symm b = v) := fun ⟨h, h'⟩ =>
      h1 ⟨by rw [← h, Equiv.apply_symm_apply], by rw [← h', Equiv.apply_symm_apply]⟩
    have h4 : ¬ (π.symm a = v ∧ π.symm b = u) := fun ⟨h, h'⟩ =>
      h2 ⟨by rw [← h', Equiv.apply_symm_apply], by rw [← h, Equiv.apply_symm_apply]⟩
    rw [alpha_swap_swap q hab h1 h2, alpha_swap_swap q huv h3 h4]
    module
  exact congrArg (fun F => F z) h

end PermModule

section Representation

variable {K : Type*} [CommRing K] {m : ℕ}

/-- The quadratic relation of the place operators attached to the generators. -/
theorem placeOp_quadratic (q s : K) (hs : s * s = q) (i : Fin (m - 1)) :
    (placeOp q s (posL i) (posR i) : Module.End K (Perm (Fin m) →₀ K)) *
        placeOp q s (posL i) (posR i) =
      (q - 1) • placeOp q s (posL i) (posR i) + algebraMap K _ q := by
  refine LinearMap.ext fun z => permEmb_injective ?_
  have h := congrArg (fun F : Module.End K ((Fin m → Fin m) →₀ K) => F (permEmb K m z))
    (gen_quadratic q s (fun _ => q) hs (fun _ => Or.inl rfl) i)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    Module.algebraMap_end_apply] at h ⊢
  rw [permEmb_placeOp, permEmb_placeOp, map_add, map_smul, map_smul, permEmb_placeOp]
  exact h

/-- The braid relation of the place operators attached to two neighbouring generators. -/
theorem placeOp_braid (q s : K) (hs : s * s = q) (i j : Fin (m - 1))
    (hij : j.val = Nat.succ i.val) :
    (placeOp q s (posL i) (posR i) : Module.End K (Perm (Fin m) →₀ K)) *
        placeOp q s (posL j) (posR j) * placeOp q s (posL i) (posR i) =
      placeOp q s (posL j) (posR j) * placeOp q s (posL i) (posR i) *
        placeOp q s (posL j) (posR j) := by
  refine LinearMap.ext fun z => permEmb_injective ?_
  have h := congrArg (fun F : Module.End K ((Fin m → Fin m) →₀ K) => F (permEmb K m z))
    (gen_braid q s (fun _ => q) hs (fun _ => Or.inl rfl) i j hij)
  simp only [Module.End.mul_apply] at h ⊢
  rw [permEmb_placeOp, permEmb_placeOp, permEmb_placeOp, permEmb_placeOp, permEmb_placeOp,
    permEmb_placeOp]
  exact h

/-- The place operators attached to two distant generators commute. -/
theorem placeOp_comm (q s : K) (i j : Fin (m - 1)) (hij : i.val + 2 ≤ j.val) :
    (placeOp q s (posL i) (posR i) : Module.End K (Perm (Fin m) →₀ K)) *
        placeOp q s (posL j) (posR j) =
      placeOp q s (posL j) (posR j) * placeOp q s (posL i) (posR i) := by
  refine LinearMap.ext fun z => permEmb_injective ?_
  have h := congrArg (fun F : Module.End K ((Fin m → Fin m) →₀ K) => F (permEmb K m z))
    (gen_comm q s (fun _ => q) i j hij)
  simp only [Module.End.mul_apply] at h ⊢
  rw [permEmb_placeOp, permEmb_placeOp, permEmb_placeOp, permEmb_placeOp]
  exact h

/-- The representation of the Hecke algebra with parameter `q = s * s` on the free module on the
permutations of `Fin m`: the generator `T i` acts by the place operator at the places `i`,
`i + 1`.  It is the tensor-space representation on the words with distinct letters. -/
noncomputable def permRep (q s : K) (hs : s * s = q) (m : ℕ) :
    HeckeAlgebraB K (q - 1) q m →ₐ[K] Module.End K (Perm (Fin m) →₀ K) :=
  lift (q - 1) q (fun i => placeOp q s (posL i) (posR i)) (placeOp_quadratic q s hs)
    (placeOp_braid q s hs) (placeOp_comm q s)

/-- The representation on the permutations sends a generator to its place operator. -/
theorem permRep_T (q s : K) (hs : s * s = q) (i : Fin (m - 1)) :
    permRep q s hs m (T (q - 1) q i) = placeOp q s (posL i) (posR i) :=
  lift_T _ _ _ _ _ _ i

/-- The inclusion of the permutations into the words intertwines the representation on the
permutations with the tensor-space representation. -/
theorem permEmb_permRep (q s : K) (hs : s * s = q) (x : HeckeAlgebraB K (q - 1) q m)
    (z : Perm (Fin m) →₀ K) :
    permEmb K m (permRep q s hs m x z) =
      rep q s (fun _ => q) hs (fun _ => Or.inl rfl) m x (permEmb K m z) := by
  induction x using Induced.induction_left generalizing z with
  | h1 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hmul j x hx =>
    rw [map_mul, map_mul, permRep_T, rep_T, Module.End.mul_apply, Module.End.mul_apply,
      permEmb_placeOp, hx]

/-- The letter operators at two consecutive letters commute with the representation on the
permutations. -/
theorem letterOp_permRep (q s : K) (hs : s * s = q) (a : Fin (m - 1))
    (x : HeckeAlgebraB K (q - 1) q m) (z : Perm (Fin m) →₀ K) :
    letterOp q s (posL a) (posR a) (permRep q s hs m x z) =
      permRep q s hs m x (letterOp q s (posL a) (posR a) z) := by
  induction x using Induced.induction_left generalizing z with
  | h1 => simp
  | hadd x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | hmul j x hx =>
    rw [map_mul, permRep_T, Module.End.mul_apply, Module.End.mul_apply,
      letterOp_placeOp_comm q s rfl rfl, hx]

/-- On the identity permutation the place operator and the letter operator of a generator
agree. -/
theorem placeOp_single_one (q s : K) (a : Fin (m - 1)) :
    placeOp q s (posL a) (posR a) (Finsupp.single (1 : Perm (Fin m)) (1 : K)) =
      letterOp q s (posL a) (posR a) (Finsupp.single (1 : Perm (Fin m)) (1 : K)) := by
  have h1 : ∀ x : Fin m, (Equiv.symm (1 : Perm (Fin m))) x = x := fun _ => rfl
  rw [placeOp_single, letterOp_single, h1, h1, Perm.one_apply, Perm.one_apply, one_mul, mul_one]

/-- **Right multiplication.**  Under the orbit map of the identity permutation, right
multiplication by a generator is the letter operator of the generator. -/
theorem permRep_mul_T_one (q s : K) (hs : s * s = q) (a : Fin (m - 1))
    (x : HeckeAlgebraB K (q - 1) q m) :
    permRep q s hs m (x * T (q - 1) q a) (Finsupp.single (1 : Perm (Fin m)) (1 : K)) =
      letterOp q s (posL a) (posR a)
        (permRep q s hs m x (Finsupp.single (1 : Perm (Fin m)) (1 : K))) := by
  rw [map_mul, Module.End.mul_apply, permRep_T, placeOp_single_one, letterOp_permRep]

/-- The orbit map of the identity permutation under the representation on the permutations. -/
noncomputable def permOrbit (q s : K) (hs : s * s = q) (m : ℕ) :
    HeckeAlgebraB K (q - 1) q m →ₗ[K] (Perm (Fin m) →₀ K) :=
  (LinearMap.applyₗ (Finsupp.single (1 : Perm (Fin m)) (1 : K))).comp
    (permRep q s hs m).toLinearMap

/-- The value of the orbit map. -/
theorem permOrbit_apply (q s : K) (hs : s * s = q) (x : HeckeAlgebraB K (q - 1) q m) :
    permOrbit q s hs m x = permRep q s hs m x (Finsupp.single (1 : Perm (Fin m)) (1 : K)) :=
  rfl

/-- The orbit map is a map of modules over the Hecke algebra. -/
theorem permOrbit_mul (q s : K) (hs : s * s = q) (x y : HeckeAlgebraB K (q - 1) q m) :
    permOrbit q s hs m (x * y) = permRep q s hs m x (permOrbit q s hs m y) := by
  rw [permOrbit_apply, permOrbit_apply, map_mul, Module.End.mul_apply]

/-- The orbit map turns right multiplication by a generator into its letter operator. -/
theorem permOrbit_mul_T (q s : K) (hs : s * s = q) (a : Fin (m - 1))
    (x : HeckeAlgebraB K (q - 1) q m) :
    permOrbit q s hs m (x * T (q - 1) q a) =
      letterOp q s (posL a) (posR a) (permOrbit q s hs m x) :=
  permRep_mul_T_one q s hs a x

end Representation

section Faithful

variable {K : Type*} [Field K] {m : ℕ}

/-- The orbit map of the identity permutation corresponds to the orbit map of the identity word
in the tensor-space representation. -/
theorem permEmb_permOrbit (q s : K) (hs : s * s = q) (x : HeckeAlgebraB K (q - 1) q m) :
    permEmb K m (permOrbit q s hs m x) =
      orbit q s (fun _ => q) hs (fun _ => Or.inl rfl) (id : Fin m → Fin m) x := by
  rw [permOrbit_apply, permEmb_permRep, permEmb_single, orbit_apply]
  rfl

/-- The orbit map of the identity permutation is injective. -/
theorem permOrbit_injective (q s : K) (hs : s * s = q) (hs0 : s ≠ 0) :
    Function.Injective (permOrbit q s hs m) := by
  intro x y hxy
  apply orbit_injective q s (fun _ => q) hs (fun _ => Or.inl rfl) hs0 (id : Fin m → Fin m)
    Function.injective_id
  rw [← permEmb_permOrbit, ← permEmb_permOrbit, hxy]

/-- The orbit map of the identity permutation is surjective. -/
theorem permOrbit_surjective (q s : K) (hs : s * s = q) (hs0 : s ≠ 0) :
    Function.Surjective (permOrbit q s hs m) := by
  intro z
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add z z' hz hz' =>
    obtain ⟨x, rfl⟩ := hz
    obtain ⟨x', rfl⟩ := hz'
    exact ⟨x + x', map_add _ _ _⟩
  | single π c =>
    obtain ⟨x, hx⟩ := bas_comp_mem_range_orbit q s (fun _ => q) hs (fun _ => Or.inl rfl) hs0
      (id : Fin m → Fin m) Function.injective_id π
    refine ⟨c • x, permEmb_injective ?_⟩
    rw [map_smul, map_smul, permEmb_permOrbit, hx]
    have : (Finsupp.single π c : Perm (Fin m) →₀ K) = c • Finsupp.single π 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, permEmb_single]
    rfl

/-- **The regular representation.**  The orbit map of the identity permutation is a bijection
from the Hecke algebra onto the free module on the permutations. -/
theorem permOrbit_bijective (q s : K) (hs : s * s = q) (hs0 : s ≠ 0) :
    Function.Bijective (permOrbit q s hs m) :=
  ⟨permOrbit_injective q s hs hs0, permOrbit_surjective q s hs hs0⟩

end Faithful

end TensorRep

end HeckeAlgebraB
