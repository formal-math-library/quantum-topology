/-
Dot migration and the exchange of the facets of a blister, for all symmetric functions.
-/
import Canon.Lemmas.FoamCategories.FoamCalculus.Blister
import Canon.Lemmas.FoamCategories.FoamCalculus.Decorations
import Canon.Lemmas.FoamCategories.Foamation.NestedBlisters
import Mathlib.LinearAlgebra.SModEq.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Decorations by arbitrary symmetric functions

Dot migration is imposed on elementary symmetric functions and the exchange of the two facets of a
blister on monomials. As decorations multiply and are linear, both hold for all symmetric functions:
an identity that writes a symmetric function of `a + b` variables by products of a symmetric
function of the first `a` variables and one of the last `b` variables is an identity of decorations
at a split.

* `FurtherTheory.esymm_sum`: an elementary symmetric function of a union of variables.
* `FurtherTheory.dot_migration_symmetric`: dot migration of a symmetric function, a consequence of
  dot migration alone.
* `FurtherTheory.blister_exchange`: the facets of a blister trade places.
-/

universe u

open PresentedBicategory MvPolynomial TensorProduct

namespace FurtherTheory

open FoamCat

section Esymm

/-- The elementary symmetric functions are the coefficients of a product of linear factors. -/
theorem rename_esymm_eq_coeff (R : Type*) [CommRing R] {σ ρ : Type*} [Fintype σ] (g : σ → ρ)
    (m : ℕ) :
    rename g (esymm σ R m) =
      (∏ i, (1 + Polynomial.C (X (R := R) (g i)) * Polynomial.X)).coeff m := by
  rw [Finset.prod_one_add, Polynomial.finsetSum_coeff, ← Finset.sum_filter_of_ne (p := fun t =>
    t.card = m), esymm, Finset.powersetCard_eq_filter, map_sum]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_pos (Finset.mem_filter.1 ht).2.symm, mul_one, map_prod]
    simp only [rename_X]
  · intro t _ h
    by_contra hm
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, if_neg (Ne.symm hm), mul_zero] at h
    exact h rfl

/-- An elementary symmetric function of a union of variables. -/
theorem esymm_sum (R : Type*) [CommRing R] {σ τ : Type*} [Fintype σ] [Fintype τ] (m : ℕ) :
    esymm (σ ⊕ τ) R m = ∑ i ∈ Finset.range (m + 1),
      rename Sum.inl (esymm σ R i) * rename Sum.inr (esymm τ R (m - i)) := by
  have h := rename_esymm_eq_coeff R (id : σ ⊕ τ → σ ⊕ τ) m
  rw [rename_id_apply, Fintype.prod_sum_type, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simpa only [rename_esymm_eq_coeff, id] using h

end Esymm

variable {k : Type u} [CommRing k]

/-- The polynomial `e_z` is the elementary symmetric function. -/
theorem aeval_elemSymm (a : ℕ) (z : ℕ) :
    aeval (fun i : Fin a => esymm (Fin a) k ((i : ℕ) + 1)) (elemSymm k a z) =
      esymm (Fin a) k z := by
  unfold elemSymm
  split_ifs with h h'
  · simp_all
  · rw [aeval_X]
    congr 1
    simp only [Int.toNat_natCast]
    omega
  · rw [map_zero, esymm, Finset.powersetCard_eq_empty.2, Finset.sum_empty]
    simp
    omega

variable (L R : List ℕ) (a b : ℕ)

/-- A decoration is linear in the symmetric function. -/
theorem facetDecor_smul (c : k) (P : MvPolynomial (Fin a) k) :
    facetDecor k L a R (c • P) = c • facetDecor k L a R P := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c' => rw [smul_monomial, facetDecor_monomial, facetDecor_monomial, smul_smul]; rfl
  | add P Q hP hQ => rw [smul_add, facetDecor_add, facetDecor_add, smul_add, hP, hQ]

/-- The decorations of two neighbouring facets, as a linear map of the tensor product. -/
noncomputable def pairDecor :
    MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k →ₗ[k] FoamCell k :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun f g => facetDecor k L a (b :: R) f * facetDecor k (L ++ [a]) b R g)
    (fun f f' g => by rw [facetDecor_add, add_mul])
    (fun c f g => by rw [facetDecor_smul, smul_mul_assoc])
    (fun f g g' => by rw [facetDecor_add, mul_add])
    (fun c f g => by rw [facetDecor_smul, mul_smul_comm]))

variable {n : ℕ}

theorem pairDecor_mem (s : MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k) :
    pairDecor L R a b s ∈ foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [] := by
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul f g =>
    refine mul_mem_cells (y := []) ?_ ?_
    · simpa using facetDecor_mem (k := k) (n := n) L a (b :: R) f
    · simpa using facetDecor_mem (k := k) (n := n) (L ++ [a]) b R g
  | add s t hs ht => rw [map_add]; exact add_mem hs ht

section Ideal

variable (k n) in
/-- The consequences of dot migration between two webs out of a sequence of labels. -/
abbrev migrationIdeal (o : Option (List ℕ)) (x y : List WebStep) : Submodule k (FoamCell k) :=
  ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (fun o x y => facetRel k o x y 0) o x y

variable {o o' : Option (List ℕ)} {x y z X Y : List WebStep} {m m' p : FoamCell k}

theorem mul_left_smodEq (hp : p ∈ foamCells k n o x y) (h : m ≡ m' [SMOD migrationIdeal k n o y z]) :
    p * m ≡ p * m' [SMOD migrationIdeal k n o x z] := by
  have e := mul_mem_ideal_of_mem_cells' hp (SModEq.sub_mem.1 h)
  exact SModEq.sub_mem.2 (by rwa [mul_sub] at e)

theorem mul_right_smodEq (h : m ≡ m' [SMOD migrationIdeal k n o x y])
    (hp : p ∈ foamCells k n o y z) : m * p ≡ m' * p [SMOD migrationIdeal k n o x z] := by
  have e := mul_mem_ideal_of_mem_cells (SModEq.sub_mem.1 h) hp
  exact SModEq.sub_mem.2 (by rwa [sub_mul] at e)

theorem whisk_smodEq (u v : List WebStep) (h : m ≡ m' [SMOD migrationIdeal k n o' x y])
    (ho : wordAct (webAct n) v o = o') (hX : u ++ x ++ v = X) (hY : u ++ y ++ v = Y) :
    whisk k u v m ≡ whisk k u v m' [SMOD migrationIdeal k n o X Y] := by
  subst ho hX hY
  have e := whisk_mem_ideal u v (SModEq.sub_mem.1 h)
  exact SModEq.sub_mem.2 (by rwa [map_sub] at e)

/-- Foams on identity webs commute by the interchange law. -/
theorem comm_smodEq (hp : p ∈ foamCells k n o [] []) (hm : m ∈ foamCells k n o [] []) :
    p * m ≡ m * p [SMOD migrationIdeal k n o [] []] :=
  SModEq.sub_mem.2 (by
    simpa [whisk_nil] using exchange_mem_ideal (R := fun o x y => facetRel k o x y 0) hm hp)

theorem dotStack_mul_smodEq (l : List (Fin a)) (d e : Fin a → ℕ) :
    (l.map fun j => pieceCell k L (.dot a j) R ^ (d j + e j)).prod ≡
      (l.map fun j => pieceCell k L (.dot a j) R ^ d j).prod *
        (l.map fun j => pieceCell k L (.dot a j) R ^ e j).prod
      [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a] ++ R))) [] []] := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [pow_add]
    refine (mul_left_smodEq (mul_mem_cells (dotPower_mem L a R j (d j))
      (dotPower_mem L a R j (e j))) ih).trans ?_
    simp only [mul_assoc]
    refine mul_left_smodEq (dotPower_mem L a R j (d j)) ?_
    simp only [← mul_assoc]
    exact mul_right_smodEq (comm_smodEq (dotPower_mem L a R j (e j)) (dotStack_mem L a R l d))
      (dotStack_mem L a R l e)

/-- The decoration by a product is the composite of the decorations. -/
theorem facetDecor_mul_smodEq (P Q : MvPolynomial (Fin a) k) :
    facetDecor k L a R (P * Q) ≡ facetDecor k L a R P * facetDecor k L a R Q
      [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a] ++ R))) [] []] := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction Q using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [monomial_mul, facetDecor_monomial, facetDecor_monomial, facetDecor_monomial,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      exact (dotStack_mul_smodEq L R a (List.finRange a) d e).smul (c * c')
    | add Q Q' hQ hQ' =>
      rw [mul_add, facetDecor_add, facetDecor_add, mul_add]
      exact hQ.add hQ'
  | add P P' hP hP' =>
    rw [add_mul, facetDecor_add, facetDecor_add, add_mul]
    exact hP.add hP'

/-- The decorations of two neighbouring facets multiply. -/
theorem pairDecor_mul_smodEq (s t : MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k) :
    pairDecor L R a b (s * t) ≡ pairDecor L R a b s * pairDecor L R a b t
      [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a, b] ++ R))) [] []] := by
  induction s using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add s s' hs hs' => rw [add_mul, map_add, map_add, add_mul]; exact hs.add hs'
  | tmul f g =>
    induction t using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add t t' ht ht' => rw [mul_add, map_add, map_add, mul_add]; exact ht.add ht'
    | tmul f' g' =>
      have hA : ∀ f, facetDecor k L a (b :: R) f ∈
          foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [] := fun f => by
        simpa using facetDecor_mem (k := k) (n := n) L a (b :: R) f
      have hB : ∀ g, facetDecor k (L ++ [a]) b R g ∈
          foamCells k n (some (eraseZeros (L ++ [a, b] ++ R))) [] [] := fun g => by
        simpa using facetDecor_mem (k := k) (n := n) (L ++ [a]) b R g
      have e₁ : facetDecor k L a (b :: R) (f * f') ≡
          facetDecor k L a (b :: R) f * facetDecor k L a (b :: R) f'
          [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a, b] ++ R))) [] []] := by
        simpa using facetDecor_mul_smodEq (k := k) (n := n) L (b :: R) a f f'
      have e₂ : facetDecor k (L ++ [a]) b R (g * g') ≡
          facetDecor k (L ++ [a]) b R g * facetDecor k (L ++ [a]) b R g'
          [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a, b] ++ R))) [] []] := by
        simpa using facetDecor_mul_smodEq (k := k) (n := n) (L ++ [a]) R b g g'
      have e := (mul_right_smodEq e₁ (hB (g * g'))).trans
        (mul_left_smodEq (mul_mem_cells (hA f) (hA f')) e₂)
      have e₃ := mul_right_smodEq (mul_left_smodEq (hA f)
        (comm_smodEq (n := n) (hA f') (hB g))) (hB g')
      simp only [mul_assoc] at e e₃
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simpa [pairDecor, mul_assoc] using e.trans e₃

end Ideal

variable (k) in
/-- The symmetric functions of `a + b` variables as sums of products of symmetric functions of the
first `a` and of the last `b` variables. -/
noncomputable def splitSymmetric :
    MvPolynomial (Fin (a + b)) k →ₐ[k] MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k :=
  aeval fun j => ∑ i ∈ Finset.range ((j : ℕ) + 2),
    elemSymm k a i ⊗ₜ elemSymm k b ((j : ℕ) + 1 - (i : ℤ))

/-- Dot migration of `e_{j+1}`. -/
theorem dot_migration_X (j : Fin (a + b)) :
    whisk k (splitWord L a b) [] (facetDecor k L (a + b) R (X j)) ≡
      whisk k [] (splitWord L a b) (pairDecor L R a b (splitSymmetric k a b (X j)))
      [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b)
        (splitWord L a b)] := by
  refine SModEq.sub_mem.2 (mem_ideal_of_mem ⟨L, a, b, R, j, rfl, rfl, rfl, ?_⟩ (sub_mem ?_ ?_))
  · simp [splitSymmetric, pairDecor]
  · exact whisk_mem _ _ (facetDecor_mem L (a + b) R _) rfl (by simp) (by simp)
  · exact whisk_mem _ _ (pairDecor_mem L R a b _) (wordAct_splitWord L a b R) (by simp) (by simp)

/-- By dot migration of elementary symmetric functions every symmetric function migrates. -/
theorem dot_migration_split (P : MvPolynomial (Fin (a + b)) k) :
    whisk k (splitWord L a b) [] (facetDecor k L (a + b) R P) ≡
      whisk k [] (splitWord L a b) (pairDecor L R a b (splitSymmetric k a b P))
      [SMOD migrationIdeal k n (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b)
        (splitWord L a b)] := by
  set W := splitWord L a b
  have hW : wordAct (webAct n) W (some (eraseZeros (L ++ [a + b] ++ R))) =
      some (eraseZeros (L ++ [a, b] ++ R)) := wordAct_splitWord L a b R
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h₁ : facetDecor k L (a + b) R (C c) = c • 1 := by
      rw [C_apply, facetDecor_monomial]; simp
    have h₂ : pairDecor L R a b (splitSymmetric k a b (C c)) = c • 1 := by
      rw [← algebraMap_eq, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul]
      simp [pairDecor, Algebra.TensorProduct.one_def, facetDecor_one]
    rw [h₁, h₂, map_smul, map_smul, map_one, map_one]
  | add P Q hP hQ =>
    rw [facetDecor_add, map_add, map_add, map_add, map_add]
    exact hP.add hQ
  | mul_X P j hP =>
    have e₁ := whisk_smodEq W [] (facetDecor_mul_smodEq (k := k) (n := n) L R (a + b) P (X j)) rfl
      (X := W) (Y := W) (by simp) (by simp)
    have e₂ := whisk_smodEq [] W (pairDecor_mul_smodEq (k := k) (n := n) L R a b
      (splitSymmetric k a b P) (splitSymmetric k a b (X j))) hW (X := W) (Y := W) (by simp) (by simp)
    rw [map_mul] at e₁
    rw [map_mul (whisk k [] W)] at e₂
    rw [map_mul (splitSymmetric k a b)]
    refine (e₁.trans ((mul_right_smodEq hP ?_).trans (mul_left_smodEq ?_
      (dot_migration_X L R a b j)))).trans e₂.symm
    · exact whisk_mem _ _ (facetDecor_mem L (a + b) R _) rfl (by simp) (by simp)
    · exact whisk_mem _ _ (pairDecor_mem L R a b _) hW (by simp [W]) (by simp [W])

/-- A sum of products of symmetric functions of two sets of variables, as a polynomial in all the
variables. -/
noncomputable def joinSymmetric (k : Type u) [CommRing k] (a b : ℕ) :
    MvPolynomial (Fin a) k ⊗[k] MvPolynomial (Fin b) k →ₐ[k] MvPolynomial (Fin a ⊕ Fin b) k :=
  (tensorEquivSum k (Fin a) (Fin b) k).toAlgHom.comp (Algebra.TensorProduct.map
    (aeval fun j : Fin a => esymm (Fin a) k ((j : ℕ) + 1))
    (aeval fun j : Fin b => esymm (Fin b) k ((j : ℕ) + 1)))

theorem joinSymmetric_tmul (f : MvPolynomial (Fin a) k) (g : MvPolynomial (Fin b) k) :
    joinSymmetric k a b (f ⊗ₜ g) =
      rename Sum.inl (aeval (fun j : Fin a => esymm (Fin a) k ((j : ℕ) + 1)) f) *
        rename Sum.inr (aeval (fun j : Fin b => esymm (Fin b) k ((j : ℕ) + 1)) g) := by
  have h₁ : (tensorEquivSum k (Fin a) (Fin b) k).toAlgHom.comp
      Algebra.TensorProduct.includeLeft = rename Sum.inl := by ext i; simp
  have h₂ : (tensorEquivSum k (Fin a) (Fin b) k).toAlgHom.comp
      Algebra.TensorProduct.includeRight = rename Sum.inr := by ext i; simp
  rw [← h₁, ← h₂]
  simp [joinSymmetric, ← map_mul]

theorem joinSymmetric_injective : Function.Injective (joinSymmetric k a b) := by
  have hE : ∀ a : ℕ, Function.Injective
      (aeval (R := k) fun j : Fin a => esymm (Fin a) k ((j : ℕ) + 1)) := fun a f f' h =>
    esymmAlgHom_fin_injective k le_rfl (Subtype.ext (by simpa [esymmAlgHom_apply] using h))
  exact (tensorEquivSum k (Fin a) (Fin b) k).injective.comp
    (TensorProduct.map_injective_of_flat_flat (AlgHom.toLinearMap _) (AlgHom.toLinearMap _)
      (hE a) (hE b))

theorem joinSymmetric_splitSymmetric (P : MvPolynomial (Fin (a + b)) k) :
    joinSymmetric k a b (splitSymmetric k a b P) =
      aeval (fun j : Fin (a + b) => esymm (Fin a ⊕ Fin b) k ((j : ℕ) + 1)) P := by
  refine DFunLike.congr_fun (f := (joinSymmetric k a b).comp (splitSymmetric k a b)) ?_ P
  ext1 j
  rw [AlgHom.comp_apply, splitSymmetric, aeval_X, aeval_X, map_sum, esymm_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [joinSymmetric_tmul, aeval_elemSymm, show ((j : ℕ) : ℤ) + 1 - (i : ℤ) =
    (((j : ℕ) + 1 - i : ℕ) : ℤ) by omega, aeval_elemSymm]

/-- An identity between symmetric functions of `a + b` variables is an identity between the
decorations of a split, by dot migration of elementary symmetric functions alone. -/
theorem dot_migration_symmetric {ι : Type*} (s : Finset ι) (P : MvPolynomial (Fin (a + b)) k)
    (f : ι → MvPolynomial (Fin a) k) (g : ι → MvPolynomial (Fin b) k)
    (h : aeval (fun j : Fin (a + b) => esymm (Fin a ⊕ Fin b) k ((j : ℕ) + 1)) P =
      ∑ i ∈ s, rename Sum.inl (aeval (fun j : Fin a => esymm (Fin a) k ((j : ℕ) + 1)) (f i)) *
        rename Sum.inr (aeval (fun j : Fin b => esymm (Fin b) k ((j : ℕ) + 1)) (g i))) :
    whisk k (splitWord L a b) [] (facetDecor k L (a + b) R P) -
        ∑ i ∈ s, whisk k [] (splitWord L a b)
          (facetDecor k L a (b :: R) (f i) * facetDecor k (L ++ [a]) b R (g i)) ∈
      ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (fun o x y => facetRel k o x y 0)
        (some (eraseZeros (L ++ [a + b] ++ R))) (splitWord L a b) (splitWord L a b) := by
  have key : splitSymmetric k a b P = ∑ i ∈ s, f i ⊗ₜ g i :=
    joinSymmetric_injective a b (by
      simpa only [joinSymmetric_splitSymmetric, map_sum, joinSymmetric_tmul] using h)
  have e := SModEq.sub_mem.1 (dot_migration_split (k := k) (n := n) L R a b P)
  rw [key, map_sum, map_sum] at e
  simpa [pairDecor] using e

/-- The two facets of a blister, with any decorations, trade places up to the sign. -/
theorem blister_exchange (h : a + b ≤ n) (f : MvPolynomial (Fin a) k)
    (g : MvPolynomial (Fin b) k) :
    FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
      (blisterFoam L b a R (facetDecor k L b (a :: R) g * facetDecor k (L ++ [b]) a R f))
      (((-1 : k) ^ (a * b)) •
        blisterFoam L a b R (facetDecor k L a (b :: R) f * facetDecor k (L ++ [a]) b R g)) := by
  have hadd : ∀ a b (X Y : FoamCell k), blisterFoam L a b R (X + Y) =
      blisterFoam L a b R X + blisterFoam L a b R Y := fun a b X Y => by
    simp [blisterFoam, mul_add, add_mul]
  induction f using MvPolynomial.induction_on' with
  | add f f' hf hf' =>
    simp only [facetDecor_add, mul_add, add_mul, hadd, smul_add]
    exact hf.add hf'
  | monomial d c =>
    induction g using MvPolynomial.induction_on' with
    | add g g' hg hg' =>
      simp only [facetDecor_add, mul_add, add_mul, hadd, smul_add]
      exact hg.add hg'
    | monomial e c' =>
      have hm : ∀ (L : List ℕ) (a : ℕ) (R : List ℕ) (d : Fin a →₀ ℕ) (c : k),
          facetDecor k L a R (monomial d c) = c • facetDecor k L a R (monomial d 1) :=
        fun L a R d c => by rw [facetDecor_monomial, facetDecor_monomial, one_smul]
      have hmem : ∀ (a b : ℕ) (f : MvPolynomial (Fin a) k) (g : MvPolynomial (Fin b) k),
          a + b ≤ n → blisterFoam L a b R
            (facetDecor k L a (b :: R) f * facetDecor k (L ++ [a]) b R g) ∈
              foamCells k n (some (eraseZeros (L ++ [a + b] ++ R))) [] [] := fun a b f g hab =>
        blisterFoam_mem hab (mul_mem_cells (y := [])
          (by simpa using facetDecor_mem (k := k) (n := n) L a (b :: R) f)
          (by simpa using facetDecor_mem (k := k) (n := n) (L ++ [a]) b R g))
      have e₀ : FoamEq k n (some (eraseZeros (L ++ [a + b] ++ R))) [] []
          (blisterFoam L b a R (facetDecor k L b (a :: R) (monomial e 1) *
            facetDecor k (L ++ [b]) a R (monomial d 1)))
          (((-1 : k) ^ (a * b)) • blisterFoam L a b R (facetDecor k L a (b :: R) (monomial d 1) *
            facetDecor k (L ++ [a]) b R (monomial e 1))) := by
        refine FoamEq.of_rel_sub ?_ ?_ (Submodule.smul_mem _ _ (hmem a b _ _ h))
        · refine .inl (.inl (.inr (.inl (.inr (.inr ⟨L, a, b, R, monomial d 1, monomial e 1,
            ⟨d, rfl⟩, ⟨e, rfl⟩, rfl, rfl, rfl, ?_⟩)))))
          simp [blisterFoam, placed]
        · have := hmem b a (monomial e 1) (monomial d 1) (by omega)
          rwa [Nat.add_comm b a] at this
      rw [hm L b (a :: R) e c', hm (L ++ [b]) a R d c, hm L a (b :: R) d c, hm (L ++ [a]) b R e c']
      simp only [smul_mul_assoc, mul_smul_comm, blisterFoam_smul]
      have e₁ := e₀.smul (c * c')
      simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc] using e₁

end FurtherTheory
