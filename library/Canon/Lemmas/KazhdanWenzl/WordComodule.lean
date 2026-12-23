/-
Word comodules of the quantized coordinate ring `O_q(SL_n)`.
-/
import Canon.Comodule.Monoidal
import Canon.QuantumGroup.OqSL.VectorComodule
import Canon.Lemmas.QuantumMatrix.FRT
import Canon.Lemmas.Hecke.Basic
import Canon.Lemmas.Hecke.Generators
import Canon.Lemmas.Hecke.TensorRep
import Canon.Lemmas.KazhdanWenzl.TensorPower

/-!
# Word comodules of `O_q(SL_n)`

Let `k` be a field, `q` a unit of `k` and `W_m` the free `k`-module on the words
`Fin m → Fin n` of length `m` in `n` letters. The quantized coordinate ring `O_q(SL_n)` coacts on
`W_m` from the right by the monomials `x_{IJ} = x (I 0) (J 0) * ⋯ * x (I (m - 1)) (J (m - 1))`:
the basis vector of the word `J` goes to `∑ I, e_I ⊗ x_{IJ}`. This comodule is the `m`-th tensor
power of the vector comodule, written on a basis.

## Main definitions and results

* `QuantumGroup.OqSL.mono`: the monomial `x_{IJ}` in `O_q(SL_n)`, the image of the monomial
  `QuantumGroup.OqM.mono` of the quantum matrix algebra.
* `QuantumGroup.OqSL.wordComodule`: the comodule `W_m`.
* `QuantumGroup.OqSL.mem_homSubmodule_wordComodule_iff`: a linear map `φ : W_a → W_b` is a map of
  comodules if and only if `∑ I, φ_{KI} x_{IJ} = ∑ L, φ_{LJ} x_{KL}` for all words `K`, `J`, where
  `φ_{KI}` is the coefficient of the word `K` in the image of the word `I`.
* `QuantumGroup.OqSL.op_mem_homSubmodule`, `QuantumGroup.OqSL.wordRep_mem_homSubmodule`: the
  exchange operators at neighbouring positions, and with them the whole action of the Hecke
  algebra with parameter `q ^ 2` on words, are maps of comodules.
* `QuantumGroup.OqSL.heckeEnd`: the resulting algebra homomorphism from the Hecke algebra to the
  endomorphisms of the comodule `W_m`.
* `QuantumGroup.OqSL.wordZeroIso`, `QuantumGroup.OqSL.wordOneIso`, `QuantumGroup.OqSL.wordSuccIso`,
  `QuantumGroup.OqSL.wordAddIso`: `W_0` is the unit comodule, `W_1` the vector comodule `V`,
  `W_{m+1} ≅ W_m ⊗ V` and `W_{a+b} ≅ W_a ⊗ W_b`, by splitting words.
* `QuantumGroup.OqSL.wordLpowIso`: `W_m` is the `m`-th left-normed tensor power of `V`.
* `QuantumGroup.OqSL.heckeEnd_incl`: the Hecke algebra on `m` strands acts on `W_{m+1} ≅ W_m ⊗ V`
  through the first factor.
-/

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-! ### Monomials -/

/-- The monomial `x (I 0) (J 0) * ⋯ * x (I (m - 1)) (J (m - 1))` of `O_q(SL_n)` attached to two
words `I`, `J` of length `m`: the image of the monomial of the quantum matrix algebra. -/
noncomputable def mono {m : ℕ} (I J : Fin m → Fin n) : (OqSL k q n).1 :=
  OqM.toOqSL (OqM.mono I J : OqM k q n)

/-- The monomial of two words is the ordered product of the generators at their letters. -/
theorem mono_eq_prod {m : ℕ} (I J : Fin m → Fin n) :
    mono q n I J = (List.ofFn fun a => (x (I a) (J a) : (OqSL k q n).1)).prod := by
  rw [mono, OqM.mono, map_list_prod, List.map_ofFn]
  congr 2
  funext a
  exact OqM.toOqSL_x _ _

/-- The monomial of two empty words is `1`. -/
@[simp]
theorem mono_zero (I J : Fin 0 → Fin n) : mono q n I J = (1 : (OqSL k q n).1) := by
  simp [mono]

/-- The monomial of two words with a letter put in front. -/
theorem mono_cons {m : ℕ} (i j : Fin n) (I J : Fin m → Fin n) :
    mono q n (Fin.cons i I) (Fin.cons j J) = (x i j : (OqSL k q n).1) * mono q n I J := by
  rw [mono, OqM.mono_cons, map_mul, OqM.toOqSL_x]
  rfl

/-- The monomial of two words with a letter put at the end. -/
theorem mono_snoc {m : ℕ} (I J : Fin m → Fin n) (i j : Fin n) :
    mono q n (Fin.snoc I i) (Fin.snoc J j) = mono q n I J * (x i j : (OqSL k q n).1) := by
  rw [mono_eq_prod, mono_eq_prod, List.ofFn_succ', List.concat_eq_append, List.prod_append]
  simp

/-- The monomial of two concatenated pairs of words is the product of the monomials. -/
theorem mono_append {a b : ℕ} (I J : Fin a → Fin n) (I' J' : Fin b → Fin n) :
    mono q n (Fin.append I I') (Fin.append J J') =
      (mono q n I J * mono q n I' J' : (OqSL k q n).1) := by
  rw [mono_eq_prod, mono_eq_prod, mono_eq_prod, ← List.prod_append, ← List.ofFn_fin_append]
  congr 2
  funext c
  induction c using Fin.addCases with
  | left c => simp
  | right c => simp

/-- The comultiplication of a monomial: `Δ (x_{IJ}) = ∑ K, x_{IK} ⊗ₜ x_{KJ}`, the sum over all
words `K` of the same length. -/
theorem comul_mono {m : ℕ} (I J : Fin m → Fin n) :
    Coalgebra.comul (R := k) (mono q n I J) =
      ∑ K : Fin m → Fin n, mono q n I K ⊗ₜ[k] mono q n K J := by
  have h : Coalgebra.comul (R := k) (OqM.mono I J : OqM k q n) =
      ∑ K : Fin m → Fin n, OqM.mono I K ⊗ₜ[k] OqM.mono K J := by
    rw [← OqM.comul_mono, ← OqM.comulAlgHom_eq]
    rfl
  rw [mono, OqM.comul_toOqSL, h, map_sum]
  rfl

/-- The counit of a monomial: `ε (x_{IJ}) = δ_{IJ}`. -/
theorem counit_mono {m : ℕ} (I J : Fin m → Fin n) :
    Coalgebra.counit (R := k) (mono q n I J) = if I = J then (1 : k) else 0 := by
  have h : Coalgebra.counit (R := k) (OqM.mono I J : OqM k q n) = if I = J then (1 : k) else 0 := by
    rw [← OqM.counit_mono, ← OqM.counitAlgHom_eq]
    rfl
  rw [mono, OqM.counit_toOqSL, h]

/-! ### The comodule of words -/

/-- The coaction of `O_q(SL_n)` on the free module on the words of length `m`: the linear map
that sends the basis vector of the word `J` to `∑ I, e_I ⊗ₜ x_{IJ}`. -/
noncomputable def wordCoact (m : ℕ) :
    ((Fin m → Fin n) →₀ k) →ₗ[k] ((Fin m → Fin n) →₀ k) ⊗[k] (OqSL k q n).1 :=
  Finsupp.linearCombination k fun J : Fin m → Fin n =>
    ∑ I : Fin m → Fin n, Finsupp.single I (1 : k) ⊗ₜ[k] mono q n I J

/-- The coaction on the basis vector of a word. -/
@[simp]
theorem wordCoact_single (m : ℕ) (J : Fin m → Fin n) :
    wordCoact q n m (Finsupp.single J 1) =
      ∑ I : Fin m → Fin n, Finsupp.single I (1 : k) ⊗ₜ[k] mono q n I J := by
  simp [wordCoact]

theorem wordCoact_coassoc (m : ℕ) :
    (TensorProduct.assoc k ((Fin m → Fin n) →₀ k) (OqSL k q n).1 (OqSL k q n).1).toLinearMap ∘ₗ
        (wordCoact q n m).rTensor (OqSL k q n).1 ∘ₗ wordCoact q n m =
      (Coalgebra.comul (R := k) (A := (OqSL k q n).1)).lTensor ((Fin m → Fin n) →₀ k) ∘ₗ
        wordCoact q n m := by
  refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, wordCoact_single, map_sum,
    LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
    LinearEquiv.coe_coe, TensorProduct.assoc_tmul, comul_mono]
  exact Finset.sum_comm

theorem wordCoact_counit (m : ℕ) :
    (Coalgebra.counit (R := k) (A := (OqSL k q n).1)).lTensor ((Fin m → Fin n) →₀ k) ∘ₗ
        wordCoact q n m =
      (TensorProduct.mk k ((Fin m → Fin n) →₀ k) k).flip 1 := by
  refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
  simp [counit_mono, TensorProduct.tmul_ite]

/-- The comodule of words of length `m` in `n` letters over `O_q(SL_n)`: the free module on the
words, where the basis vector of the word `J` coacts to `∑ I, e_I ⊗ₜ x_{IJ}`, so that the
monomials `x_{IJ}` are its matrix coefficients. It is the `m`-th tensor power of the vector
comodule, written on the basis of words. -/
@[reducible]
noncomputable def wordComodule (m : ℕ) : FDComod k (OqSL k q n).1 where
  carrier := (Fin m → Fin n) →₀ k
  coact := wordCoact q n m
  coassoc := wordCoact_coassoc q n m
  counit := wordCoact_counit q n m

@[simp]
theorem wordComodule_coact (m : ℕ) : (wordComodule q n m).coact = wordCoact q n m := rfl

/-! ### Maps of word comodules -/

section Coeff

variable {W : Type*} {A : Type*} [AddCommGroup A] [Module k A]

/-- The coefficient of a basis vector in a tensor with coefficients in `A`: the linear map
`(W →₀ k) ⊗ A → A` that sends `e_K ⊗ a` to `a` and `e_L ⊗ a` to `0` for `L ≠ K`. -/
noncomputable def tensorCoeff (K : W) : (W →₀ k) ⊗[k] A →ₗ[k] A :=
  (TensorProduct.lid k A).toLinearMap ∘ₗ (Finsupp.lapply K).rTensor A

theorem tensorCoeff_tmul (K : W) (v : W →₀ k) (a : A) :
    tensorCoeff K (v ⊗ₜ[k] a) = v K • a := by
  simp [tensorCoeff]

variable [Fintype W]

/-- Two combinations `∑ K, e_K ⊗ a K` are equal only if they have the same coefficients. -/
theorem sum_single_tmul_injective {a b : W → A}
    (h : ∑ K, Finsupp.single K (1 : k) ⊗ₜ[k] a K = ∑ K, Finsupp.single K (1 : k) ⊗ₜ[k] b K) :
    a = b := by
  classical
  funext K
  have h' := congrArg (tensorCoeff K) h
  simpa [tensorCoeff_tmul, Finsupp.single_apply] using h'

/-- A vector tensored with `a`, expanded on the basis. -/
theorem tmul_eq_sum_single (v : W →₀ k) (a : A) :
    v ⊗ₜ[k] a = ∑ K, Finsupp.single K (1 : k) ⊗ₜ[k] (v K • a) := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single v]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Finsupp.smul_single, smul_eq_mul,
    mul_one]

end Coeff

/-- A linear map `φ` from words of length `a` to words of length `b` is a map of comodules if and
only if `∑ I, φ_{KI} x_{IJ} = ∑ L, φ_{LJ} x_{KL}` for all words `K` of length `b` and `J` of
length `a`, where `φ_{KI}` is the coefficient of the word `K` in the image of the word `I`. -/
theorem mem_homSubmodule_wordComodule_iff {a b : ℕ}
    (φ : ((Fin a → Fin n) →₀ k) →ₗ[k] ((Fin b → Fin n) →₀ k)) :
    φ ∈ FDComod.homSubmodule (wordComodule q n a) (wordComodule q n b) ↔
      ∀ (K : Fin b → Fin n) (J : Fin a → Fin n),
        ∑ I : Fin a → Fin n, φ (Finsupp.single I 1) K • mono q n I J =
          ∑ L : Fin b → Fin n, φ (Finsupp.single J 1) L • mono q n K L := by
  have hl : ∀ J : Fin a → Fin n, (wordComodule q n b).coact (φ (Finsupp.single J 1)) =
      ∑ K : Fin b → Fin n, Finsupp.single K (1 : k) ⊗ₜ[k]
        ∑ L : Fin b → Fin n, φ (Finsupp.single J 1) L • mono q n K L := by
    intro J
    conv_lhs => rw [← Finsupp.univ_sum_single (φ (Finsupp.single J 1))]
    simp only [map_sum]
    have e : ∀ L : Fin b → Fin n, wordCoact q n b (Finsupp.single L (φ (Finsupp.single J 1) L)) =
        ∑ K : Fin b → Fin n, Finsupp.single K (1 : k) ⊗ₜ[k]
          (φ (Finsupp.single J 1) L • mono q n K L) := by
      intro L
      have : (Finsupp.single L (φ (Finsupp.single J 1) L) : (Fin b → Fin n) →₀ k) =
          φ (Finsupp.single J 1) L • Finsupp.single L 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul, wordCoact_single, Finset.smul_sum]
      simp only [TensorProduct.tmul_smul]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [TensorProduct.tmul_sum]
  have hr : ∀ J : Fin a → Fin n,
      φ.rTensor (OqSL k q n).1 ((wordComodule q n a).coact (Finsupp.single J 1)) =
        ∑ K : Fin b → Fin n, Finsupp.single K (1 : k) ⊗ₜ[k]
          ∑ I : Fin a → Fin n, φ (Finsupp.single I 1) K • mono q n I J := by
    intro J
    simp only [wordCoact_single, map_sum, LinearMap.rTensor_tmul]
    simp only [tmul_eq_sum_single (φ (Finsupp.single _ 1))]
    rw [Finset.sum_comm]
    simp only [TensorProduct.tmul_sum]
  rw [FDComod.mem_homSubmodule]
  constructor
  · intro h K J
    have h' := LinearMap.congr_fun h (Finsupp.single J 1)
    simp only [LinearMap.comp_apply] at h'
    rw [hl, hr] at h'
    exact (congrFun (sum_single_tmul_injective h') K).symm
  · intro h
    refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [hl, hr]
    exact Finset.sum_congr rfl fun K _ => by rw [h K J]

/-! ### The exchange operators and the Hecke algebra -/

/-- The exchange operator at two neighbouring positions, with Hecke parameter `q ^ 2`, is a map
of word comodules: this is the commutation of the monomials with the exchange operators. -/
theorem op_mem_homSubmodule {m : ℕ} (u v : Fin m) (huv : v.val = u.val + 1) :
    HeckeAlgebraB.TensorRep.op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) u v ∈
      FDComod.homSubmodule (wordComodule q n m) (wordComodule q n m) := by
  classical
  rw [mem_homSubmodule_wordComodule_iff]
  intro K J
  have h := congrArg (OqM.toOqSL (R := k) (q := q) (n := n)) (FRT.mono_commAt q u v huv K J)
  simp only [map_add, map_smul] at h
  have e1 : ∀ I : Fin m → Fin n,
      HeckeAlgebraB.TensorRep.op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) u v
          (Finsupp.single I 1) K =
        FRT.al q (K u) (K v) * (if I = K then 1 else 0) +
          FRT.be q (K u) (K v) * (if I = K ∘ Equiv.swap u v then 1 else 0) := by
    intro I
    rw [HeckeAlgebraB.TensorRep.op_apply, Finsupp.single_apply, Finsupp.single_apply]
  have e2 : ∀ L : Fin m → Fin n,
      HeckeAlgebraB.TensorRep.op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) u v
          (Finsupp.single J 1) L =
        FRT.al q (J u) (J v) * (if J = L then 1 else 0) +
          FRT.be q (J u) (J v) * (if J ∘ Equiv.swap u v = L then 1 else 0) := by
    intro L
    have := HeckeAlgebraB.TensorRep.op_bas ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
      u v J
    rw [HeckeAlgebraB.TensorRep.bas] at this
    rw [this]
    simp [HeckeAlgebraB.TensorRep.bas, Finsupp.single_apply]
  simp only [e1, e2, add_smul, mul_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
    smul_ite, smul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact h

/-- The action of the Hecke algebra with parameter `q ^ 2` on the free module on the words of
length `m` in `n` letters, all letters of symmetric type: the generator `T i` acts by the exchange
operator at the positions `i`, `i + 1`, which sends a word with equal letters there to `q ^ 2`
times itself, a word with increasing letters to `q` times the exchanged word, and a word with
decreasing letters to `q` times the exchanged word plus `q ^ 2 - 1` times itself. -/
noncomputable abbrev wordRep (m : ℕ) :
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m →ₐ[k]
      Module.End k ((Fin m → Fin n) →₀ k) :=
  HeckeAlgebraB.TensorRep.rep ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2)
    (sq (q : k)).symm (fun _ => Or.inl rfl) m

/-- Every element of the Hecke algebra acts on words by a map of comodules. -/
theorem wordRep_mem_homSubmodule (m : ℕ) (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    wordRep q n m h ∈ FDComod.homSubmodule (wordComodule q n m) (wordComodule q n m) := by
  induction h using HeckeAlgebraB.Induced.induction_left with
  | h1 =>
    rw [map_one]
    exact FDComod.id_mem _
  | hadd x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  | hsmul r x hx =>
    rw [map_smul]
    exact Submodule.smul_mem _ r hx
  | hmul i x hx =>
    rw [map_mul, HeckeAlgebraB.TensorRep.rep_T]
    exact FDComod.comp_mem hx (op_mem_homSubmodule q n _ _ rfl)

/-- The action of the Hecke algebra with parameter `q ^ 2` on the comodule of words, as an
algebra homomorphism to its endomorphisms in the category of comodules. -/
noncomputable def heckeEnd (m : ℕ) :
    HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m →ₐ[k] End (wordComodule q n m) :=
  AlgHom.ofLinearMap
    ((wordRep q n m).toLinearMap.codRestrict
      (FDComod.homSubmodule (wordComodule q n m) (wordComodule q n m))
      (wordRep_mem_homSubmodule q n m))
    (Subtype.ext (map_one (wordRep q n m)))
    (fun x y => Subtype.ext (map_mul (wordRep q n m) x y))

/-- The linear map underlying the action of an element of the Hecke algebra on the comodule of
words. -/
@[simp]
theorem toLinearMap_heckeEnd (m : ℕ) (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    FDComod.Hom.toLinearMap (heckeEnd q n m h) = wordRep q n m h :=
  rfl

/-- The action of the Hecke algebra on the comodule of words is faithful on its underlying linear
maps: two elements act by the same endomorphism exactly when they act by the same linear map. -/
theorem heckeEnd_eq_iff (m : ℕ) (h h' : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    heckeEnd q n m h = heckeEnd q n m h' ↔ wordRep q n m h = wordRep q n m h' :=
  FDComod.hom_ext_iff

/-! ### Words of length zero and one -/

/-- The comodule of words of length `0` is the unit comodule: the empty word spans it and coacts
trivially. -/
noncomputable def wordZeroIso : wordComodule q n 0 ≅ 𝟙_ (FDComod k (OqSL k q n).1) :=
  FDComod.isoOfLinearEquiv (M := wordComodule q n 0) (N := FDComod.unitObj k (OqSL k q n).1)
    (Finsupp.uniqueLinearEquiv k k (default : Fin 0 → Fin n)) (by
      refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
      have hJ : J = default := Subsingleton.elim _ _
      subst hJ
      simp)

/-- The isomorphism of the comodule of empty words with the unit comodule sends a vector to its
coefficient at the empty word. -/
theorem toLinearMap_wordZeroIso_hom (v : (Fin 0 → Fin n) →₀ k) :
    FDComod.Hom.toLinearMap (wordZeroIso q n).hom v = v default :=
  rfl

/-- The linear isomorphism between the free module on the words of length `1` and `kⁿ`: the
word with the single letter `i` goes to the `i`-th standard basis vector. -/
noncomputable def wordOneEquiv : ((Fin 1 → Fin n) →₀ k) ≃ₗ[k] (Fin n → k) :=
  (Finsupp.domLCongr (Equiv.funUnique (Fin 1) (Fin n))).trans
    (Finsupp.linearEquivFunOnFinite k k (Fin n))

theorem wordOneEquiv_single (L : Fin 1 → Fin n) :
    wordOneEquiv n (Finsupp.single L (1 : k)) = Pi.single (L 0) 1 := by
  classical
  simp [wordOneEquiv]

/-- The comodule of words of length `1` is the vector comodule. -/
noncomputable def wordOneIso : wordComodule q n 1 ≅ vectorComodule q n :=
  FDComod.isoOfLinearEquiv (M := wordComodule q n 1) (N := vectorComodule q n) (wordOneEquiv n) (by
    classical
    refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      wordCoact_single, wordOneEquiv_single, vectorCoact_single, map_sum, LinearMap.rTensor_tmul]
    rw [← (Equiv.funUnique (Fin 1) (Fin n)).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : mono q n ((Equiv.funUnique (Fin 1) (Fin n)).symm i) J =
        (x i (J 0) : (OqSL k q n).1) := by
      rw [mono_eq_prod]
      simp
    rw [h]
    rfl)

/-! ### Splitting words -/

/-- The linear isomorphism between the free module on the words of length `a + b` and the tensor
product of the free modules on the words of lengths `a` and `b`: a word goes to the tensor product
of its first `a` letters and its last `b` letters. -/
noncomputable def wordAddEquiv (a b : ℕ) :
    ((Fin (a + b) → Fin n) →₀ k) ≃ₗ[k]
      ((Fin a → Fin n) →₀ k) ⊗[k] ((Fin b → Fin n) →₀ k) :=
  (Finsupp.domLCongr (Fin.appendEquiv a b).symm).trans
    (finsuppTensorFinsupp' k (Fin a → Fin n) (Fin b → Fin n)).symm

theorem wordAddEquiv_single (a b : ℕ) (L : Fin (a + b) → Fin n) :
    wordAddEquiv n a b (Finsupp.single L (1 : k)) =
      Finsupp.single (fun i => L (Fin.castAdd b i)) 1 ⊗ₜ[k]
        Finsupp.single (fun j => L (Fin.natAdd a j)) 1 := by
  simp [wordAddEquiv, Fin.appendEquiv, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

theorem wordAddEquiv_single_append (a b : ℕ) (I : Fin a → Fin n) (J : Fin b → Fin n) :
    wordAddEquiv n a b (Finsupp.single (Fin.append I J) (1 : k)) =
      Finsupp.single I 1 ⊗ₜ[k] Finsupp.single J 1 := by
  rw [wordAddEquiv_single]
  simp

/-- The comodule of words of length `a + b` is the tensor product of the comodules of words of
lengths `a` and `b`: a word goes to the tensor product of its first `a` letters and its last `b`
letters. -/
noncomputable def wordAddIso (a b : ℕ) :
    wordComodule q n (a + b) ≅ wordComodule q n a ⊗ wordComodule q n b :=
  FDComod.isoOfLinearEquiv (M := wordComodule q n (a + b))
    (N := FDComod.tensorObj (wordComodule q n a) (wordComodule q n b)) (wordAddEquiv n a b) (by
    refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
    obtain ⟨⟨L₁, L₂⟩, rfl⟩ := (Fin.appendEquiv a b).surjective L
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      wordCoact_single, map_sum, LinearMap.rTensor_tmul, Fin.appendEquiv, Equiv.coe_fn_mk,
      wordAddEquiv_single_append]
    have h := FDComod.tensorCoact_tmul (wordComodule q n a) (wordComodule q n b)
      (Finsupp.single L₁ 1) (Finsupp.single L₂ 1)
    rw [h, wordComodule_coact, wordComodule_coact, wordCoact_single, wordCoact_single,
      TensorProduct.sum_tmul, map_sum]
    simp only [TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
    rw [← (Fin.appendEquiv a b).sum_comp
      (fun x => wordAddEquiv n a b (Finsupp.single x 1) ⊗ₜ[k] mono q n x (Fin.append L₁ L₂)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun K₁ _ => Finset.sum_congr rfl fun K₂ _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, wordAddEquiv_single_append, mono_append])

/-- The linear isomorphism between the free module on the words of length `m + 1` and the tensor
product of the free module on the words of length `m` with `kⁿ`: a word goes to the tensor
product of its first `m` letters and the basis vector of its last letter. -/
noncomputable def wordSuccEquiv (m : ℕ) :
    ((Fin (m + 1) → Fin n) →₀ k) ≃ₗ[k] ((Fin m → Fin n) →₀ k) ⊗[k] (Fin n → k) :=
  (Finsupp.domLCongr ((Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).symm.trans
      (Equiv.prodComm (Fin n) (Fin m → Fin n)))).trans
    ((finsuppTensorFinsupp' k (Fin m → Fin n) (Fin n)).symm.trans
      (TensorProduct.congr (LinearEquiv.refl k ((Fin m → Fin n) →₀ k))
        (Finsupp.linearEquivFunOnFinite k k (Fin n))))

theorem wordSuccEquiv_single (m : ℕ) (L : Fin (m + 1) → Fin n) :
    wordSuccEquiv n m (Finsupp.single L (1 : k)) =
      Finsupp.single (Fin.init L) 1 ⊗ₜ[k] Pi.single (L (Fin.last m)) 1 := by
  classical
  simp [wordSuccEquiv, Fin.snocEquiv, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

theorem wordSuccEquiv_single_snoc (m : ℕ) (I : Fin m → Fin n) (i : Fin n) :
    wordSuccEquiv n m (Finsupp.single (Fin.snoc I i : Fin (m + 1) → Fin n) (1 : k)) =
      Finsupp.single I 1 ⊗ₜ[k] Pi.single i 1 := by
  rw [wordSuccEquiv_single, Fin.init_snoc, Fin.snoc_last]

/-- The comodule of words of length `m + 1` is the tensor product of the comodule of words of
length `m` with the vector comodule: a word goes to the tensor product of its first `m` letters
and the basis vector of its last letter. -/
noncomputable def wordSuccIso (m : ℕ) :
    wordComodule q n (m + 1) ≅ wordComodule q n m ⊗ vectorComodule q n :=
  FDComod.isoOfLinearEquiv (M := wordComodule q n (m + 1))
    (N := FDComod.tensorObj (wordComodule q n m) (vectorComodule q n)) (wordSuccEquiv n m) (by
    refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
    obtain ⟨⟨l, L⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective L
    have hL : (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n) (l, L) = Fin.snoc L l := rfl
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      wordCoact_single, map_sum, LinearMap.rTensor_tmul, hL, wordSuccEquiv_single_snoc]
    have h := FDComod.tensorCoact_tmul (wordComodule q n m) (vectorComodule q n)
      (Finsupp.single L 1) (Pi.single l 1)
    rw [h, wordComodule_coact, vectorComodule_coact, wordCoact_single, vectorCoact_single,
      TensorProduct.sum_tmul, map_sum]
    simp only [TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
    rw [← (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).sum_comp
      (fun x => wordSuccEquiv n m (Finsupp.single x 1) ⊗ₜ[k] mono q n x (Fin.snoc L l)),
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K _ => ?_
    have hK : (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n) (i, K) = Fin.snoc K i := rfl
    rw [hK, wordSuccEquiv_single_snoc, mono_snoc])

/-! ### Tensor powers of the vector comodule and the tower of Hecke algebras -/

/-- The comodule of words of length `m` is the `m`-th left-normed tensor power of the vector
comodule. -/
noncomputable def wordLpowIso :
    ∀ m : ℕ, wordComodule q n m ≅ KazhdanWenzl.lpow (vectorComodule q n) m
  | 0 => wordZeroIso q n
  | m + 1 => wordSuccIso q n m ≪≫ whiskerRightIso (wordLpowIso m) (vectorComodule q n)

theorem wordLpowIso_succ (m : ℕ) :
    wordLpowIso q n (m + 1) =
      wordSuccIso q n m ≪≫ whiskerRightIso (wordLpowIso q n m) (vectorComodule q n) :=
  rfl

/-- Splitting off the last letter carries the vector obtained by appending the letter `i` to
every word of `y` to `y ⊗ₜ e_i`. -/
theorem wordSuccEquiv_app (m : ℕ) (i : Fin n) (y : (Fin m → Fin n) →₀ k) :
    wordSuccEquiv n m (HeckeAlgebraB.TensorRep.app m i y) = y ⊗ₜ[k] Pi.single i 1 := by
  have h : (wordSuccEquiv n m).toLinearMap ∘ₗ HeckeAlgebraB.TensorRep.app m i =
      (TensorProduct.mk k ((Fin m → Fin n) →₀ k) (Fin n → k)).flip (Pi.single i 1) := by
    apply HeckeAlgebraB.TensorRep.hom_ext_bas
    intro I
    rw [LinearMap.comp_apply, HeckeAlgebraB.TensorRep.app_bas, HeckeAlgebraB.TensorRep.bas,
      HeckeAlgebraB.TensorRep.bas, LinearEquiv.coe_coe, wordSuccEquiv_single_snoc]
    rfl
  exact LinearMap.congr_fun h y

/-- The tower of Hecke algebras acts compatibly on words: an element of the Hecke algebra on `m`
strands, included in the Hecke algebra on `m + 1` strands, acts on the words of length `m + 1`
through its action on their first `m` letters. -/
theorem heckeEnd_incl (m : ℕ) (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    heckeEnd q n (m + 1) (HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m) h) =
      (wordSuccIso q n m).hom ≫ (heckeEnd q n m h ▷ vectorComodule q n) ≫
        (wordSuccIso q n m).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  apply FDComod.hom_ext
  refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
  obtain ⟨⟨l, L⟩, rfl⟩ := (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n).surjective L
  have hL : (Fin.snocEquiv fun _ : Fin (m + 1) => Fin n) (l, L) = Fin.snoc L l := rfl
  rw [hL]
  have e1 : (Finsupp.single (Fin.snoc L l : Fin (m + 1) → Fin n) (1 : k)) =
      HeckeAlgebraB.TensorRep.app m l (Finsupp.single L 1) :=
    (HeckeAlgebraB.TensorRep.app_bas l L).symm
  have lhs : FDComod.Hom.toLinearMap
      (heckeEnd q n (m + 1) (HeckeAlgebraB.incl ((q : k) ^ 2 - 1) ((q : k) ^ 2) (Nat.le_succ m) h) ≫
        (wordSuccIso q n m).hom) (Finsupp.single (Fin.snoc L l : Fin (m + 1) → Fin n) (1 : k)) =
      wordRep q n m h (Finsupp.single L 1) ⊗ₜ[k] Pi.single l 1 := by
    change wordSuccEquiv n m (wordRep q n (m + 1) _ (Finsupp.single (Fin.snoc L l) 1)) = _
    rw [e1, HeckeAlgebraB.TensorRep.rep_incl_app, wordSuccEquiv_app]
  have rhs : FDComod.Hom.toLinearMap
      ((wordSuccIso q n m).hom ≫ (heckeEnd q n m h ▷ vectorComodule q n))
        (Finsupp.single (Fin.snoc L l : Fin (m + 1) → Fin n) (1 : k)) =
      wordRep q n m h (Finsupp.single L 1) ⊗ₜ[k] Pi.single l 1 := by
    change TensorProduct.map (wordRep q n m h) LinearMap.id
      (wordSuccEquiv n m (Finsupp.single (Fin.snoc L l) 1)) = _
    rw [wordSuccEquiv_single_snoc, TensorProduct.map_tmul, LinearMap.id_apply]
  exact lhs.trans rhs.symm

end OqSL

end QuantumGroup
