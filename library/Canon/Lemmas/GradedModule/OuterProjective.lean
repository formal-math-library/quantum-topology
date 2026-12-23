/-
Outer tensor products of finitely generated projective graded modules, and of direct sums.
-/
import Canon.Lemmas.GradedModule.OuterProduct
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Outer tensor products of finitely generated projective graded modules

For graded algebras `A` and `B` over a commutative ring `k`, the outer tensor product `M ⊠ N`
of a finitely generated graded `A`-module and a finitely generated graded `B`-module is
finitely generated over `A ⊗ B`, and it is projective when `M` and `N` are. The outer tensor
product is additive in each variable: `(⨁ M i) ⊠ (⨁ N j)` is the direct sum of the
`M i ⊠ N j`.
-/

universe u v

open CategoryTheory CategoryTheory.Limits

open scoped TensorProduct

namespace TensorProduct

variable {k A B : Type*} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

/-- On `A ⊗ B` itself, the action of `A ⊗ B` on the tensor product of an `A`-module and a
`B`-module is multiplication on the left. -/
theorem outerAction_self (t y : A ⊗[k] B) : outerAction k A B A B t y = t * y := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, zero_mul]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]
    | tmul a' b' =>
      rw [outerAction_tmul_tmul, Algebra.TensorProduct.tmul_mul_tmul, smul_eq_mul, smul_eq_mul]
    | add y z hy hz => rw [map_add, hy, hz, mul_add]
  | add t t' ht ht' => rw [map_add, LinearMap.add_apply, ht, ht', add_mul]

end TensorProduct

namespace GradedModuleCatB

variable {k : Type v} {A B : Type u} [CommRing k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

section Finite

/-- The outer tensor product of two finitely generated graded modules is finitely generated:
the tensors of the generators generate it. -/
theorem finite_outer (M : GradedModuleCatB 𝒜) (N : GradedModuleCatB ℬ) [Module.Finite A M]
    [Module.Finite B N] : Module.Finite (A ⊗[k] B) (outer M N) := by
  classical
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule A M).FG)
  obtain ⟨s', hs'⟩ := (Module.Finite.fg_top : (⊤ : Submodule B N).FG)
  refine ⟨⟨Finset.image₂ (fun m n => outerMk M N m n) s s', ?_⟩⟩
  set S : Submodule (A ⊗[k] B) (outer M N) :=
    Submodule.span (A ⊗[k] B) (Finset.image₂ (fun m n => outerMk M N m n) s s' : Set (outer M N))
    with hS
  have h1 : ∀ m ∈ s, ∀ n : N, outerMk M N m n ∈ S := fun m hm n => by
    have hn : n ∈ Submodule.span B (s' : Set N) := hs' ▸ Submodule.mem_top
    induction hn using Submodule.span_induction with
    | mem n hn' =>
      exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image₂_of_mem hm hn'))
    | zero => rw [map_zero]; exact S.zero_mem
    | add n n' _ _ hn hn' => rw [map_add]; exact S.add_mem hn hn'
    | smul b n _ hn =>
      have h2 := outerMk_smul (k := k) (1 : A) b m n
      rw [one_smul] at h2
      rw [← h2]
      exact S.smul_mem _ hn
  have h3 : ∀ (m : M) (n : N), outerMk M N m n ∈ S := fun m n => by
    have hm : m ∈ Submodule.span A (s : Set M) := hs ▸ Submodule.mem_top
    induction hm using Submodule.span_induction generalizing n with
    | mem m hm' => exact h1 m hm' n
    | zero => rw [map_zero, AddMonoidHom.zero_apply]; exact S.zero_mem
    | add m m' _ _ hm hm' =>
      rw [map_add, AddMonoidHom.add_apply]; exact S.add_mem (hm n) (hm' n)
    | smul a m _ hm =>
      have h2 := outerMk_smul (k := k) a (1 : B) m n
      rw [one_smul] at h2
      rw [← h2]
      exact S.smul_mem _ (hm n)
  exact top_unique fun x _ => outer_induction_mk (motive := fun x => x ∈ S) S.zero_mem h3
    (fun _ _ hx hy => S.add_mem hx hy) x

end Finite

section Projective

variable {M : GradedModuleCatB 𝒜} {N : GradedModuleCatB ℬ}

/-- An `A`-linear functional on a graded `A`-module, as a `k`-linear map. -/
def Base.functional (φ : M →ₗ[A] A) : Base M →ₗ[k] A where
  toFun := φ
  map_add' := map_add φ
  map_smul' r x := by
    change φ (algebraMap k A r • (show M from x)) = r • φ x
    rw [map_smul, smul_eq_mul, Algebra.smul_def]

/-- The tensor product of an `A`-linear functional on `M` and a `B`-linear functional on `N`,
as an `A ⊗ B`-linear functional on `M ⊠ N`: it sends `m ⊗ n` to `φ m ⊗ ψ n`. -/
noncomputable def outerFunctional (φ : M →ₗ[A] A) (ψ : N →ₗ[B] B) :
    outer M N →ₗ[A ⊗[k] B] A ⊗[k] B where
  toFun := TensorProduct.map (Base.functional φ) (Base.functional ψ)
  map_add' := map_add _
  map_smul' t y := by
    have h := TensorProduct.map_outerAction (Base.functional φ) (Base.functional ψ)
      (fun a m => map_smul φ a m) (fun b n => map_smul ψ b n) t y
    rw [TensorProduct.outerAction_self] at h
    exact h

/-- The functional `φ ⊗ ψ` sends `m ⊗ n` to `φ m ⊗ ψ n`. -/
theorem outerFunctional_outerMk (φ : M →ₗ[A] A) (ψ : N →ₗ[B] B) (m : M) (n : N) :
    outerFunctional φ ψ (outerMk M N m n) = φ m ⊗ₜ[k] ψ n :=
  rfl

/-- The outer tensor product of two finitely generated projective graded modules is finitely
generated projective: dual bases of the two factors give a dual basis of the tensor
product. -/
theorem isFGProjective_outer (hM : isFGProjective 𝒜 M) (hN : isFGProjective ℬ N) :
    isFGProjective (Submodule.tensorGrading 𝒜 ℬ) (outer M N) := by
  classical
  have := hM.1
  have := hM.2
  have := hN.1
  have := hN.2
  refine ⟨finite_outer M N, ?_⟩
  obtain ⟨r, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  obtain ⟨r', f', g', -, -, hfg'⟩ := Module.Finite.exists_comp_eq_id_of_projective B N
  let e : Fin r → M := fun i => f fun j => if i = j then 1 else 0
  let e' : Fin r' → N := fun i => f' fun j => if i = j then 1 else 0
  let φ : Fin r → M →ₗ[A] A := fun i => (LinearMap.proj i).comp g
  let ψ : Fin r' → N →ₗ[B] B := fun i => (LinearMap.proj i).comp g'
  have hM' : ∀ m : M, ∑ i, φ i m • e i = m := fun m => by
    have h := LinearMap.pi_apply_eq_sum_univ f (g m)
    rw [← LinearMap.comp_apply, hfg, LinearMap.id_apply] at h
    exact h.symm
  have hN' : ∀ n : N, ∑ i, ψ i n • e' i = n := fun n => by
    have h := LinearMap.pi_apply_eq_sum_univ f' (g' n)
    rw [← LinearMap.comp_apply, hfg', LinearMap.id_apply] at h
    exact h.symm
  let s : outer M N →ₗ[A ⊗[k] B] (outer M N →₀ A ⊗[k] B) :=
    ∑ p : Fin r × Fin r', (Finsupp.lsingle (outerMk M N (e p.1) (e' p.2))).comp
      (outerFunctional (φ p.1) (ψ p.2))
  have hs : ∀ x, Finsupp.linearCombination (A ⊗[k] B) id (s x) =
      ∑ p : Fin r × Fin r', outerFunctional (φ p.1) (ψ p.2) x • outerMk M N (e p.1) (e' p.2) :=
    fun x => by
      simp only [s, LinearMap.sum_apply, LinearMap.comp_apply, map_sum, Finsupp.lsingle_apply,
        Finsupp.linearCombination_single, id]
  refine ⟨s, fun x => ?_⟩
  rw [hs]
  induction x using outer_induction_mk with
  | zero => simp only [map_zero, zero_smul, Finset.sum_const_zero]
  | mk m n =>
    have h1 : ∀ p : Fin r × Fin r', outerFunctional (φ p.1) (ψ p.2) (outerMk M N m n) •
        outerMk M N (e p.1) (e' p.2) = outerMk M N (φ p.1 m • e p.1) (ψ p.2 n • e' p.2) :=
      fun p => by rw [outerFunctional_outerMk, outerMk_smul]
    rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
    have h2 : ∀ i : Fin r, ∑ j, outerMk M N (φ i m • e i) (ψ j n • e' j) =
        outerMk M N (φ i m • e i) n := fun i => by rw [← map_sum, hN']
    rw [Finset.sum_congr rfl fun i _ => h2 i, ← AddMonoidHom.finsetSum_apply, ← map_sum, hM']
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]

end Projective

section Biproducts

variable {M M' : GradedModuleCatB 𝒜} {N N' : GradedModuleCatB ℬ}

/-- The outer tensor product of the zero morphism and a morphism is zero. -/
theorem outerMap_zero_left (g : N ⟶ N') : outerMap (0 : M ⟶ M') g = 0 :=
  outer_hom_ext fun m n => by
    change outerMk M' N' 0 (g.1 n) = 0
    rw [map_zero, AddMonoidHom.zero_apply]

/-- The outer tensor product of a morphism and the zero morphism is zero. -/
theorem outerMap_zero_right (f : M ⟶ M') : outerMap f (0 : N ⟶ N') = 0 :=
  outer_hom_ext fun m n => by
    change outerMk M' N' (f.1 m) 0 = 0
    rw [map_zero]

/-- The outer tensor product of morphisms commutes with finite sums in the first morphism. -/
theorem outerMap_sum_left {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ M')) (g : N ⟶ N') :
    outerMap (∑ i ∈ s, f i) g = ∑ i ∈ s, outerMap (f i) g :=
  map_sum (AddMonoidHom.mk' (fun f => outerMap f g) fun f f' => outerMap_add_left f f' g) f s

/-- The outer tensor product of morphisms commutes with finite sums in the second
morphism. -/
theorem outerMap_sum_right {ι : Type*} (s : Finset ι) (f : M ⟶ M') (g : ι → (N ⟶ N')) :
    outerMap f (∑ i ∈ s, g i) = ∑ i ∈ s, outerMap f (g i) :=
  map_sum (AddMonoidHom.mk' (fun g => outerMap f g) fun g g' => outerMap_add_right f g g') g s

/-- The outer tensor product is additive in both variables: the outer tensor product of two
finite direct sums is the direct sum of the outer tensor products of the summands. -/
noncomputable def outerBiproductIso {ι ι' : Type} [Fintype ι] [Fintype ι']
    (M : ι → GradedModuleCatB 𝒜) (N : ι' → GradedModuleCatB ℬ) :
    outer (⨁ M) (⨁ N) ≅ ⨁ fun p : ι × ι' => outer (M p.1) (N p.2) where
  hom := biproduct.lift fun p => outerMap (biproduct.π M p.1) (biproduct.π N p.2)
  inv := biproduct.desc fun p => outerMap (biproduct.ι M p.1) (biproduct.ι N p.2)
  hom_inv_id := by
    classical
    rw [biproduct.lift_desc, Fintype.sum_prod_type]
    simp_rw [← outerMap_comp, ← outerMap_sum_right, ← outerMap_sum_left, biproduct.total,
      outerMap_id]
  inv_hom_id := by
    classical
    refine biproduct.hom_ext' _ _ fun p => biproduct.hom_ext _ _ fun q => ?_
    rw [Category.assoc, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc,
      ← outerMap_comp, Category.comp_id, biproduct.ι_π, biproduct.ι_π, biproduct.ι_π]
    by_cases h : p = q
    · subst h
      rw [dif_pos rfl, dif_pos rfl, dif_pos rfl, eqToHom_refl, eqToHom_refl, eqToHom_refl,
        outerMap_id]
    · rw [dif_neg h]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 => h (Prod.ext h1 h2)
        rw [dif_neg h2, outerMap_zero_right]
      · rw [dif_neg h1, outerMap_zero_left]

/-- Additivity of the outer tensor product in both variables, for finite direct sums. -/
theorem nonempty_outer_biproduct_iso {m n : ℕ} (M : Fin m → GradedModuleCatB 𝒜)
    (N : Fin n → GradedModuleCatB ℬ) :
    Nonempty (outer (⨁ M) (⨁ N) ≅ ⨁ fun p : Fin m × Fin n => outer (M p.1) (N p.2)) :=
  ⟨outerBiproductIso M N⟩

end Biproducts

end GradedModuleCatB
