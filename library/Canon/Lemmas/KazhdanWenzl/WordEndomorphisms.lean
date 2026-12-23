/-
Endomorphisms of the word comodules of `O_q(SL_n)`.
-/
import Canon.Lemmas.KazhdanWenzl.WordComoduleTower
import Canon.Lemmas.Comodule.ActSemisimple
import Canon.Lemmas.QuantumMatrix.HeckeCommutant
import Canon.Lemmas.QuantumMatrix.Compression
import Canon.Lemmas.Comodule.FunctionalAction
import Canon.QuantumGroup.OqSL.CenterGrading

/-!
# Endomorphisms of the word comodules of `O_q(SL_n)`

Let `k` be a field, `q` a unit of `k` and `W_m` the comodule of words of length `m` in `n`
letters over `O_q(SL_n)` (`QuantumGroup.OqSL.wordComodule`), the `m`-th tensor power of the vector
comodule. A linear functional `φ` on `O_q(SL_n)` acts on every comodule (`FDComod.act`), and maps
of comodules commute with these actions.

## Main results

* `QuantumGroup.OqSL.act_wordComodule_single`: on `W_m` the functional `φ` acts by the matrix of
  its values `φ (x_{IJ})` on the monomials.
* `QuantumGroup.OqSL.act_wordComodule_mem_centralizer`: this operator commutes with the action of
  the Hecke algebra with parameter `q ^ 2`.
* `QuantumGroup.OqSL.exists_act_wordComodule_eq`: if `q ^ 2` is admissible (no quantum integer
  at `q ^ 2` vanishes), then in degrees pairwise incongruent modulo `n` every family of operators
  commuting with the Hecke algebras is the action of one functional.
* `QuantumGroup.OqSL.heckeEnd_surjective`: for admissible `q ^ 2`, every endomorphism of the
  comodule `W_m` is the action of an element of the Hecke algebra.
* `QuantumGroup.OqSL.isActSemisimple_wordComodule`: for admissible `q ^ 2`, every subspace of
  `W_m` stable under the functionals has a stable complement, so `W_m` is a semisimple comodule.
* `QuantumGroup.OqSL.centerAlgHom_mono`, `QuantumGroup.OqSL.hom_wordComodule_eq_zero`: the
  monomials of degree `m` restrict to the centre of `SL_n` by the character `m mod n`; hence
  there is no non-zero map of comodules `W_a → W_b` unless `a ≡ b [MOD n]`.
-/

universe u

open scoped TensorProduct

open CategoryTheory MonoidalCategory

open HeckeAlgebraB.TensorRep (bas op posL posR)

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k] (q : kˣ) (n : ℕ)

/-! ### Functionals acting on words -/

/-- A linear functional `φ` on `O_q(SL_n)` acts on the comodule of words by the matrix of its
values on the monomials: the word `J` goes to `∑ I, φ (x_{IJ}) e_I`. -/
theorem act_wordComodule_single (φ : (OqSL k q n).1 →ₗ[k] k) (m : ℕ) (J : Fin m → Fin n) :
    FDComod.act φ (wordComodule q n m) (Finsupp.single J 1) =
      ∑ I : Fin m → Fin n, φ (mono q n I J) • Finsupp.single I (1 : k) := by
  rw [FDComod.act_apply, wordComodule_coact, wordCoact_single, map_sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The coefficient of the word `I` in the image of the word `J` under the action of a linear
functional `φ` is the value of `φ` on the monomial `x_{IJ}`. -/
theorem act_wordComodule_single_apply (φ : (OqSL k q n).1 →ₗ[k] k) (m : ℕ)
    (I J : Fin m → Fin n) :
    FDComod.act φ (wordComodule q n m) (Finsupp.single J 1) I = φ (mono q n I J) := by
  classical
  rw [act_wordComodule_single, Finsupp.finsetSum_apply, Finset.sum_eq_single I]
  · simp
  · intro I' _ hI'
    simp [hI']
  · intro h
    exact absurd (Finset.mem_univ I) h

variable {q n} in
/-- A linear functional whose values on the monomials of degree `m` are the matrix coefficients
of an operator `ψ` on words of length `m` acts on the comodule of words by `ψ`. -/
theorem act_wordComodule_eq {φ : (OqSL k q n).1 →ₗ[k] k} {m : ℕ}
    {ψ : Module.End k ((Fin m → Fin n) →₀ k)}
    (hφ : ∀ I J : Fin m → Fin n, φ (mono q n I J) = ψ (bas J) I) :
    FDComod.act φ (wordComodule q n m) = ψ := by
  refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
  ext I
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [act_wordComodule_single_apply, hφ]
  rfl

/-- The action of a linear functional on the comodule of words commutes with the action of every
element of the Hecke algebra. -/
theorem commute_wordRep_act (φ : (OqSL k q n).1 →ₗ[k] k) (m : ℕ)
    (h : HeckeAlgebraB k ((q : k) ^ 2 - 1) ((q : k) ^ 2) m) :
    Commute (wordRep q n m h) (FDComod.act φ (wordComodule q n m)) :=
  FDComod.act_comm φ (heckeEnd q n m h)

/-- The action of a linear functional on the comodule of words lies in the commutant of the
Hecke algebra. -/
theorem act_wordComodule_mem_centralizer (φ : (OqSL k q n).1 →ₗ[k] k) (m : ℕ) :
    FDComod.act φ (wordComodule q n m) ∈ Subalgebra.centralizer k
      (FRT.heckeRange q n m : Set (Module.End k ((Fin m → Fin n) →₀ k))) := by
  rw [Subalgebra.mem_centralizer_iff]
  rintro _ ⟨h, rfl⟩
  exact (commute_wordRep_act q n φ m h).eq

/-! ### Functionals realise the commutant of the Hecke algebra -/

/-- **Functionals realise the commutants in incongruent degrees.** Let `q ^ 2` be admissible, so
that the quantum determinant is not a zero divisor in the quantum matrix algebra, and let `F` be a
finite set of lengths that are pairwise incongruent modulo `n`. For every choice of operators
`ψ m` on the words of length `m ∈ F` that commute with the Hecke algebra, one linear functional on
`O_q(SL_n)` acts on the comodule of words of length `m` by `ψ m`, for all `m ∈ F` at once. -/
theorem exists_act_wordComodule_eq
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) {F : Finset ℕ}
    (hF : ∀ i ∈ F, ∀ j ∈ F, i ≡ j [MOD n] → i = j)
    (ψ : ∀ m : ℕ, Module.End k ((Fin m → Fin n) →₀ k))
    (hψ : ∀ m ∈ F, ψ m ∈ Subalgebra.centralizer k
      (FRT.heckeRange q n m : Set (Module.End k ((Fin m → Fin n) →₀ k)))) :
    ∃ φ : (OqSL k q n).1 →ₗ[k] k, ∀ m ∈ F, FDComod.act φ (wordComodule q n m) = ψ m := by
  obtain ⟨φ, hφ⟩ := FRT.exists_linearMap_toOqSL_mono_eq q
    (OqM.eq_zero_of_det_mul_eq_zero_of_admissible q ht) hF ψ
    fun m hm => (FRT.mem_centralizer_heckeRange_iff q (ψ m)).1 (hψ m hm)
  exact ⟨φ, fun m hm => act_wordComodule_eq (hφ m hm)⟩

/-- For an admissible parameter `q ^ 2`, every operator on the words of length `m` that commutes
with the Hecke algebra is the action of a linear functional on `O_q(SL_n)`. -/
theorem exists_act_wordComodule_eq_of_mem_centralizer
    (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) {m : ℕ}
    {ψ : Module.End k ((Fin m → Fin n) →₀ k)}
    (hψ : ψ ∈ Subalgebra.centralizer k
      (FRT.heckeRange q n m : Set (Module.End k ((Fin m → Fin n) →₀ k)))) :
    ∃ φ : (OqSL k q n).1 →ₗ[k] k, FDComod.act φ (wordComodule q n m) = ψ := by
  obtain ⟨φ, hφ⟩ := exists_act_wordComodule_eq q n ht (F := {m})
    (fun i hi j hj _ => (Finset.mem_singleton.1 hi).trans (Finset.mem_singleton.1 hj).symm)
    (fun m' => if h : m' = m then h ▸ ψ else 0)
    (fun m' hm' => by
      obtain rfl := Finset.mem_singleton.1 hm'
      rw [dif_pos rfl]
      exact hψ)
  refine ⟨φ, ?_⟩
  rw [hφ m (Finset.mem_singleton_self m), dif_pos rfl]

/-! ### Endomorphisms of the word comodules -/

/-- **Endomorphisms of the comodule of words.** Let `q ^ 2` be admissible. Then every
endomorphism of the comodule of words of length `m` over `O_q(SL_n)` is the action of an element
of the Hecke algebra with parameter `q ^ 2`: it commutes with the actions of all linear
functionals, which fill the commutant of the Hecke algebra, and the Hecke algebra is its own
double commutant. -/
theorem heckeEnd_surjective (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) (m : ℕ) :
    Function.Surjective (heckeEnd q n m) := by
  intro f
  have hf : FDComod.Hom.toLinearMap f ∈ FRT.heckeRange q n m := by
    rw [← FRT.centralizer_centralizer_heckeRange q ht n m, Subalgebra.mem_centralizer_iff]
    intro ψ hψ
    obtain ⟨φ, rfl⟩ := exists_act_wordComodule_eq_of_mem_centralizer q n ht hψ
    exact (FDComod.act_comm φ f).symm
  obtain ⟨h, hh⟩ := hf
  exact ⟨h, FDComod.hom_ext hh⟩

/-- For an admissible parameter `q ^ 2`, every endomorphism of the tensor power `V^{⊗m}` of the
vector comodule of `O_q(SL_n)` is the action of an element of the Hecke algebra with parameter
`q ^ 2`. -/
theorem lpowHecke_surjective (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) (m : ℕ) :
    Function.Surjective (lpowHecke q n m) := by
  intro f
  obtain ⟨h, hh⟩ := heckeEnd_surjective q n ht m
    ((wordLpowIso q n m).hom ≫ f ≫ (wordLpowIso q n m).inv)
  refine ⟨h, ?_⟩
  rw [lpowHecke_apply, hh]
  simp

/-! ### Semisimplicity of the word comodules -/

/-- **The word comodules are semisimple for the action of the functionals.** Let `q ^ 2` be
admissible. Then every subspace of the words of length `m` that is stable under the action of all
linear functionals on `O_q(SL_n)` has a stable complement: the functionals act by the commutant
of the Hecke algebra, so the subspace is the range of an idempotent of the Hecke algebra. -/
theorem isActSemisimple_wordComodule (ht : HeckeAlgebraB.ContentRep.Admissible (q ^ 2)) (m : ℕ) :
    FDComod.IsActSemisimple (wordComodule q n m) := by
  obtain ⟨E, h, hE⟩ := FRT.exists_isBlockUnitFamily_heckeRange q ht n m
  have hcent : ∀ g : Module.End k ((Fin m → Fin n) →₀ k), (∀ b b', Commute g (E b b')) →
      g ∈ Subalgebra.centralizer k
        (FRT.heckeRange q n m : Set (Module.End k ((Fin m → Fin n) →₀ k))) := by
    intro g hg
    rw [Subalgebra.mem_centralizer_iff]
    intro x hx
    rw [SetLike.mem_coe, ← hE] at hx
    exact (h.commute_of_mem_span hg hx).eq.symm
  refine FDComod.isActSemisimple_of_forall_exists_idempotent _ fun W hW => ?_
  obtain ⟨p, hp, hpp, hrange⟩ := h.exists_idempotent_range_eq W fun g hg w hw => by
    obtain ⟨φ, rfl⟩ := exists_act_wordComodule_eq_of_mem_centralizer q n ht (hcent g hg)
    exact hW φ w hw
  rw [hE] at hp
  exact ⟨p, hpp, fun φ => (Subalgebra.mem_centralizer_iff k).1
    (act_wordComodule_mem_centralizer q n φ m) p hp, hrange⟩

/-! ### The central character of the word comodules -/

/-- The monomials of degree `m` restrict to the centre of `SL_n` by the character `m`: the
restriction map `O_q(SL_n) → k[ℤ/n]` sends `x_{IJ}` to the group element `m` when `I = J`, and
to `0` otherwise. -/
theorem centerAlgHom_mono {m : ℕ} (I J : Fin m → Fin n) :
    centerAlgHom q n (mono q n I J) =
      if I = J then MonoidAlgebra.single (Multiplicative.ofAdd ((m : ℕ) : ZMod n)) (1 : k)
      else 0 := by
  induction m with
  | zero =>
    rw [mono_zero, map_one, if_pos (Subsingleton.elim I J)]
    simp [MonoidAlgebra.one_def]
  | succ m ih =>
    have hIJ : I = J ↔ I 0 = J 0 ∧ Fin.tail I = Fin.tail J := by
      constructor
      · rintro rfl
        exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩
        rw [← Fin.cons_self_tail I, ← Fin.cons_self_tail J, h0, h1]
    have hm : mono q n I J =
        (x (I 0) (J 0) : (OqSL k q n).1) * mono q n (Fin.tail I) (Fin.tail J) := by
      rw [← mono_cons, Fin.cons_self_tail, Fin.cons_self_tail]
    rw [hm, map_mul, centerAlgHom_x, ih]
    by_cases h0 : I 0 = J 0
    · by_cases h1 : Fin.tail I = Fin.tail J
      · rw [if_pos h0, if_pos h1, if_pos (hIJ.2 ⟨h0, h1⟩), MonoidAlgebra.single_mul_single,
          mul_one, ← ofAdd_add, Nat.cast_succ, add_comm]
      · rw [if_neg h1, mul_zero, if_neg fun h => h1 (hIJ.1 h).2]
    · rw [if_neg h0, zero_mul, if_neg fun h => h0 (hIJ.1 h).1]

/-- **Maps between word comodules of incongruent lengths vanish.** The comodules of words of
lengths `a` and `b` in `n` letters over `O_q(SL_n)` have different central characters unless
`a ≡ b [MOD n]`, so every map of comodules between them is zero. -/
theorem hom_wordComodule_eq_zero {a b : ℕ} (hab : ¬ a ≡ b [MOD n])
    (f : wordComodule q n a ⟶ wordComodule q n b) : f = 0 := by
  classical
  apply FDComod.hom_ext
  rw [FDComod.toLinearMap_zero]
  have hf := (mem_homSubmodule_wordComodule_iff q n (FDComod.Hom.toLinearMap f)).1 f.2
  refine Finsupp.lhom_ext' fun J => LinearMap.ext_ring ?_
  ext K
  have h := congrArg (centerAlgHom q n) (hf K J)
  simp only [map_sum, map_smul, centerAlgHom_mono, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  have h' := congrArg (fun x : MonoidAlgebra k (Multiplicative (ZMod n)) =>
    x.coeff (Multiplicative.ofAdd ((a : ℕ) : ZMod n))) h
  have hne : Multiplicative.ofAdd ((b : ℕ) : ZMod n) ≠ Multiplicative.ofAdd ((a : ℕ) : ZMod n) :=
    fun e => hab ((ZMod.natCast_eq_natCast_iff a b n).1 (Multiplicative.ofAdd.injective e).symm)
  simpa [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.single_apply, hne]
    using h'

/-- There is no non-zero map between the tensor powers `V^{⊗a}` and `V^{⊗b}` of the vector
comodule of `O_q(SL_n)` unless `a ≡ b [MOD n]`. -/
theorem hom_lpow_vectorComodule_eq_zero {a b : ℕ} (hab : ¬ a ≡ b [MOD n])
    (f : KazhdanWenzl.lpow (vectorComodule q n) a ⟶ KazhdanWenzl.lpow (vectorComodule q n) b) :
    f = 0 := by
  have h := hom_wordComodule_eq_zero q n hab
    ((wordLpowIso q n a).hom ≫ f ≫ (wordLpowIso q n b).inv)
  have hf : f = (wordLpowIso q n a).inv ≫
      ((wordLpowIso q n a).hom ≫ f ≫ (wordLpowIso q n b).inv) ≫ (wordLpowIso q n b).hom := by
    simp
  rw [hf, h, Limits.zero_comp, Limits.comp_zero]

end OqSL

end QuantumGroup
