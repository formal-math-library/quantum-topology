/-
The adic completion of an algebra: components, extension of maps, completeness.
-/
import Canon.Hopf.AdicAlgebra
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The adic completion of an algebra

For an ideal `I` of a commutative ring `k` and a `k`-algebra `S`, this file computes with the
components of the elements of `AdicAlgebra.completion I S`, proves that the maps
`AdicAlgebra.extend I g` and `AdicAlgebra.map I f` are the only ones with their values on `S`
among the maps that respect the `I`-adic filtration, and shows that the canonical map from `S`
is injective when `S` is separated, surjective when `S` is precomplete, and so bijective for a
complete algebra, in particular for `I = ⊥`.
-/

namespace AdicAlgebra

variable {k : Type*} [CommRing k] (I : Ideal k)

section Basic

variable (S : Type*) [Ring S] [Algebra k S]

/-- Two elements of the completion with the same components are equal. -/
theorem completion_ext {x y : completion I S} (h : ∀ n : ℕ, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

/-- The `n`-th component of the image of `s` in the completion is the class of `s`. -/
theorem of_apply (s : S) (n : ℕ) :
    (of I S s).1 n = Ideal.Quotient.mk (powIdeal I S n) s :=
  rfl

/-- The components of an element of the completion are compatible. -/
theorem completion_factor (x : completion I S) {m n : ℕ} (h : m ≤ n) :
    Ideal.Quotient.factor (powIdeal_le I S h) (x.1 n) = x.1 m :=
  x.2 m n h

/-- Every component of an element of the completion is the class of an element of `S`. -/
theorem exists_apply_eq_mk (x : completion I S) (n : ℕ) :
    ∃ s : S, x.1 n = Ideal.Quotient.mk (powIdeal I S n) s :=
  (Ideal.Quotient.mk_surjective (x.1 n)).imp fun _ h => h.symm

/-- The kernel of the canonical map to the completion is the intersection of the ideals
`Iⁿ S`. -/
theorem of_eq_zero_iff (s : S) : of I S s = 0 ↔ ∀ n : ℕ, s ∈ powIdeal I S n := by
  constructor
  · intro h n
    have e : (of I S s).1 n = Ideal.Quotient.mk (powIdeal I S n) s := rfl
    rw [h] at e
    exact Ideal.Quotient.eq_zero_iff_mem.1 e.symm
  · intro h
    exact completion_ext I S fun n => Ideal.Quotient.eq_zero_iff_mem.2 (h n)

/-- The ideal `Iⁿ S` of the ring `S` and the submodule `Iⁿ • ⊤` of the `k`-module `S` have the
same elements. -/
theorem restrictScalars_powIdeal (n : ℕ) :
    (powIdeal I S n).restrictScalars k = (I ^ n • ⊤ : Submodule k S) := by
  ext x
  rw [Submodule.restrictScalars_mem]
  constructor
  · intro hx
    have hmul : ∀ (c : S) (y : S), y ∈ (I ^ n • ⊤ : Submodule k S) →
        c * y ∈ (I ^ n • ⊤ : Submodule k S) := fun c y hy =>
      Submodule.smul_induction_on hy
        (fun r hr m _ => by
          rw [mul_smul_comm]
          exact Submodule.smul_mem_smul hr Submodule.mem_top)
        (fun a b ha hb => by
          rw [mul_add]
          exact add_mem ha hb)
    refine Submodule.span_induction (p := fun y _ => y ∈ (I ^ n • ⊤ : Submodule k S))
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨r, hr, rfl⟩
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · exact zero_mem _
    · intro a b _ _ ha hb
      exact add_mem ha hb
    · intro c y _ hy
      exact hmul c y hy
  · intro hx
    refine Submodule.smul_induction_on hx (fun r hr m _ => ?_) (fun a b ha hb => add_mem ha hb)
    rw [Algebra.smul_def, Algebra.commutes]
    exact Ideal.mul_mem_left _ m (Ideal.mem_map_of_mem _ hr)

/-- The canonical map to the completion is injective when `S` is separated. -/
theorem of_injective [IsHausdorff I S] : Function.Injective (of I S) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine IsHausdorff.haus ‹_› s fun n => ?_
  rw [SModEq.zero, ← restrictScalars_powIdeal, Submodule.restrictScalars_mem]
  exact (of_eq_zero_iff I S s).1 hs n

/-- The canonical map to the completion is surjective when `S` is precomplete. -/
theorem of_surjective [IsPrecomplete I S] : Function.Surjective (of I S) := by
  intro x
  choose s hs using exists_apply_eq_mk I S x
  have hc : ∀ {m n : ℕ}, m ≤ n → s m ≡ s n [SMOD (I ^ m • ⊤ : Submodule k S)] := by
    intro m n hmn
    rw [SModEq.sub_mem, ← restrictScalars_powIdeal, Submodule.restrictScalars_mem,
      ← Ideal.Quotient.eq, ← hs m, ← completion_factor I S x hmn, hs n]
    rfl
  obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹_› hc
  refine ⟨L, completion_ext I S fun n => ?_⟩
  have h := hL n
  rw [SModEq.sub_mem, ← restrictScalars_powIdeal, Submodule.restrictScalars_mem,
    ← Ideal.Quotient.eq] at h
  rw [of_apply, hs n, h]

/-- The canonical map from a separated and complete algebra to its completion is bijective. -/
theorem of_bijective [IsAdicComplete I S] : Function.Bijective (of I S) :=
  ⟨of_injective I S, of_surjective I S⟩

/-- A separated and complete algebra is isomorphic to its completion by the canonical map. In
particular every algebra is its own completion for `I = ⊥`. -/
noncomputable def ofEquiv [IsAdicComplete I S] : S ≃ₐ[k] completion I S :=
  AlgEquiv.ofBijective (of I S) (of_bijective I S)

/-- The isomorphism of a complete algebra with its completion is the canonical map. -/
theorem ofEquiv_apply [IsAdicComplete I S] (s : S) : ofEquiv I S s = of I S s :=
  rfl

end Basic

section Extend

variable {S T : Type*} [Ring S] [Algebra k S] [Ring T] [Algebra k T]

/-- The extension of `g` acts on the component of index `n` through `g`. -/
theorem extend_apply_mk (g : S →ₐ[k] completion I T) (x : completion I S) (n : ℕ) (s : S)
    (h : x.1 n = Ideal.Quotient.mk (powIdeal I S n) s) :
    (extend I g x).1 n = (g s).1 n := by
  change Ideal.Quotient.liftₐ (powIdeal I S n)
    ((Pi.evalAlgHom k (fun n => T ⧸ powIdeal I T n) n).comp ((completion I T).val.comp g))
    (apply_eq_zero_of_mem_powIdeal I g n) (x.1 n) = _
  rw [h]
  rfl

/-- The extension of `g` to the completion restricts to `g` on `S`. -/
theorem extend_of (g : S →ₐ[k] completion I T) (s : S) : extend I g (of I S s) = g s :=
  completion_ext I T fun n => extend_apply_mk I g _ n s rfl

/-- The extension of `g` respects the filtration: it sends an element whose component of index
`n` vanishes to an element whose component of index `n` vanishes. -/
theorem extend_apply_eq_zero (g : S →ₐ[k] completion I T) (x : completion I S) (n : ℕ)
    (h : x.1 n = 0) : (extend I g x).1 n = 0 := by
  rw [extend_apply_mk I g x n 0 (by rw [h, map_zero]), map_zero]
  rfl

/-- Two linear maps between completions that respect the filtration are equal when they agree
on the image of `S`. -/
theorem linearMap_ext_of_filtered {F G : completion I S →ₗ[k] completion I T}
    (hF : ∀ (x : completion I S) (n : ℕ), x.1 n = 0 → (F x).1 n = 0)
    (hG : ∀ (x : completion I S) (n : ℕ), x.1 n = 0 → (G x).1 n = 0)
    (h : ∀ s : S, F (of I S s) = G (of I S s)) : F = G := by
  ext x : 1
  refine completion_ext I T fun n => ?_
  obtain ⟨s, hs⟩ := exists_apply_eq_mk I S x n
  have e : (x - of I S s).1 n = 0 := by
    change x.1 n - (of I S s).1 n = 0
    rw [hs, of_apply, sub_self]
  have eF := hF _ n e
  have eG := hG _ n e
  rw [map_sub] at eF eG
  have eF' : (F x).1 n = (F (of I S s)).1 n := sub_eq_zero.1 eF
  have eG' : (G x).1 n = (G (of I S s)).1 n := sub_eq_zero.1 eG
  rw [eF', eG', h s]

/-- An algebra map between completions that respects the filtration is the extension of its
restriction to `S`. -/
theorem eq_extend (g : S →ₐ[k] completion I T) (F : completion I S →ₐ[k] completion I T)
    (hF : ∀ (x : completion I S) (n : ℕ), x.1 n = 0 → (F x).1 n = 0)
    (h : ∀ s : S, F (of I S s) = g s) : F = extend I g := by
  have e : F.toLinearMap = (extend I g).toLinearMap :=
    linearMap_ext_of_filtered I hF (extend_apply_eq_zero I g) fun s => by
      rw [AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, h, extend_of]
  exact AlgHom.ext fun x => LinearMap.congr_fun e x

/-- The map of completions induced by `f` acts on each component through `f`. -/
theorem map_apply_mk (f : S →ₐ[k] T) (x : completion I S) (n : ℕ) (s : S)
    (h : x.1 n = Ideal.Quotient.mk (powIdeal I S n) s) :
    (map I f x).1 n = Ideal.Quotient.mk (powIdeal I T n) (f s) :=
  extend_apply_mk I _ x n s h

/-- The map of completions induced by `f` extends `f`. -/
theorem map_of (f : S →ₐ[k] T) (s : S) : map I f (of I S s) = of I T (f s) :=
  extend_of I _ s

/-- The map of completions induced by `f` respects the filtration. -/
theorem map_apply_eq_zero (f : S →ₐ[k] T) (x : completion I S) (n : ℕ) (h : x.1 n = 0) :
    (map I f x).1 n = 0 :=
  extend_apply_eq_zero I _ x n h

/-- The map of completions induced by the identity is the identity. -/
theorem map_id : map I (AlgHom.id k S) = AlgHom.id k (completion I S) :=
  (eq_extend I ((of I S).comp (AlgHom.id k S)) (AlgHom.id k (completion I S))
    (fun _ _ h => h) fun _ => rfl).symm

/-- The map of completions induced by a composite is the composite of the induced maps. -/
theorem map_comp {U : Type*} [Ring U] [Algebra k U] (g : T →ₐ[k] U) (f : S →ₐ[k] T) :
    map I (g.comp f) = (map I g).comp (map I f) :=
  (eq_extend I ((of I U).comp (g.comp f)) ((map I g).comp (map I f))
    (fun x n h => map_apply_eq_zero I g _ n (map_apply_eq_zero I f x n h))
    fun s => by rw [AlgHom.comp_apply, map_of, map_of]; rfl).symm

/-- Extending after an induced map is extending the composite. -/
theorem extend_comp_map {R : Type*} [Ring R] [Algebra k R] (g : S →ₐ[k] completion I T)
    (f : R →ₐ[k] S) : (extend I g).comp (map I f) = extend I (g.comp f) :=
  eq_extend I (g.comp f) ((extend I g).comp (map I f))
    (fun x n h => extend_apply_eq_zero I g _ n (map_apply_eq_zero I f x n h))
    fun s => by rw [AlgHom.comp_apply, map_of, extend_of]; rfl

/-- An induced map after an extension is the extension of the composite. -/
theorem map_comp_extend {U : Type*} [Ring U] [Algebra k U] (f : T →ₐ[k] U)
    (g : S →ₐ[k] completion I T) : (map I f).comp (extend I g) = extend I ((map I f).comp g) :=
  eq_extend I ((map I f).comp g) ((map I f).comp (extend I g))
    (fun x n h => map_apply_eq_zero I f _ n (extend_apply_eq_zero I g x n h))
    fun s => by rw [AlgHom.comp_apply, extend_of]; rfl

end Extend

section Tensor

open TensorProduct

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- In the completion of `A ⊗ B`, the image of the completion of `A` under `a ↦ a ⊗ 1` commutes
with the image of the completion of `B` under `b ↦ 1 ⊗ b`. -/
theorem commute_map_includeLeft_map_includeRight (x : completion I A) (y : completion I B) :
    Commute (map I (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) x)
      (map I (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) y) := by
  refine completion_ext I _ fun n => ?_
  obtain ⟨s, hs⟩ := exists_apply_eq_mk I A x n
  obtain ⟨t, ht⟩ := exists_apply_eq_mk I B y n
  change (map I (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) x).1 n *
      (map I (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) y).1 n =
    (map I (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) y).1 n *
      (map I (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) x).1 n
  rw [map_apply_mk I _ x n s hs, map_apply_mk I _ y n t ht, ← map_mul, ← map_mul,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    one_mul, mul_one]

/-- The form of `commute_map_includeLeft_map_includeRight` for the values of two algebra maps
with values in the completions of `A` and `B`. -/
theorem commute_comp_map_includeLeft_comp_map_includeRight {C D : Type*} [Ring C] [Algebra k C]
    [Ring D] [Algebra k D] (f : C →ₐ[k] completion I A) (g : D →ₐ[k] completion I B) (c : C)
    (d : D) :
    Commute (((map I (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)).comp f) c)
      (((map I (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)).comp g) d) :=
  commute_map_includeLeft_map_includeRight I (f c) (g d)

end Tensor

end AdicAlgebra
