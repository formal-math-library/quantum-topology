import Canon.Lemmas.FurtherNotions.PrimitiveClass.FiniteDual
import Canon.Lemmas.FurtherNotions.PrimitiveClass.Slices
import Mathlib.Algebra.DirectSum.Algebra

/-!
# Graded algebras of functionals

Let the parts of a graded algebra be the functionals of their degree for the sum of the positive
coroots whose slices commute with the principal nilpotent, each part of finite dimension.  The slice
of such a functional by a homogeneous function vanishes unless the degree of the function lies
between zero and that of the functional, so the slices of an element lie in finitely many parts.

## Main results

* `FurtherNotions.PrimitiveClass.isFiniteDual`: the algebra is a finite dual.
-/

noncomputable section

open Coalgebra HopfAlgebra WithConv RootPairing
open scoped TensorProduct DirectSum

universe u v w

namespace FurtherNotions.PrimitiveClass

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {O : Type u} [CommRing O]
  [HopfAlgebra k O] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ι : Type v} [Fintype ι] {Y : Type u} [AddCommGroup Y] {R : RootDatum ι X Y}
  {P : Pinning k O X} {b : R.Base}

namespace IsCentralising

variable {j p : ℤ} {f g : WithConv (O →ₗ[k] k)}

omit [CharZero k] in
/-- Differences. -/
theorem sub (hf : IsCentralising P b j f) (hg : IsCentralising P b j g) :
    IsCentralising P b j (f - g) := by
  refine ⟨?_, fun c => ?_⟩
  · rw [mul_sub, sub_mul, smul_sub, ← hf.degree, ← hg.degree]; abel
  · have h : PrimitiveClass.slice (f - g) c = PrimitiveClass.slice f c - PrimitiveClass.slice g c :=
      rfl
    rw [h]
    exact (hf.commute c).sub_right (hg.commute c)

/-- A functional vanishes on the functions of another degree. -/
theorem apply_eq_zero (hf : IsCentralising P b j f) {c : O}
    (hc : c ∈ degreeSpace P.torus (SatakeTheory.twoRhoCheckInt b) p) (hp : p ≠ j) : f c = 0 := by
  have h1 := hc f
  have h2 := LinearMap.congr_fun (congrArg ofConv hf.degree) c
  have h3 : (p - j : k) * f c = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact h1.symm.trans h2
  refine (mul_eq_zero.1 h3).resolve_left fun h => hp ?_
  exact_mod_cast sub_eq_zero.1 h

/-- A functional vanishes on the products with a function of degree outside of the interval from
zero to its degree. -/
theorem slice_eq_zero [ConnectedSpace (PrimeSpectrum O)] [Algebra.FiniteType k O]
    (hO : IsReductive k O) (hR : P.HasBasedRootDatum R b) (hf : IsCentralising P b j f) {c : O}
    (hc : c ∈ degreeSpace P.torus (SatakeTheory.twoRhoCheckInt b) p) (hp : p < 0 ∨ j < p) :
    PrimitiveClass.slice f c = 0 := by
  obtain hp | hp := hp
  · refine ofConv_injective (LinearMap.ext fun x => ?_)
    have hx : x ∈ ⨆ q, degreeSpace P.torus (SatakeTheory.twoRhoCheckInt b) q := by
      rw [iSup_degreeSpace]; trivial
    refine Submodule.iSup_induction _ (motive := fun x => PrimitiveClass.slice f c x = 0) hx
      (fun q x hx => ?_) (map_zero _) fun x y hx hy => by rw [map_add, hx, hy, add_zero]
    have h : PrimitiveClass.slice f c x = PrimitiveClass.slice f x c := congrArg f (mul_comm x c)
    rw [h]
    by_cases hq : p = j - q
    · rw [(hf.slice hx).eq_zero_of_neg hO hR (by omega)]
      rfl
    · exact (hf.slice hx).apply_eq_zero hc hq
  · exact (hf.slice hc).eq_zero_of_neg hO hR (by omega)

end IsCentralising

variable {A : ℕ → Type w} [∀ a, AddCommGroup (A a)] [∀ a, Module k (A a)] [DirectSum.GRing A]
  [DirectSum.GAlgebra k A] {φ : (⨁ a, A a) →ₐ[k] WithConv (O →ₗ[k] k)}

/-- A graded algebra of functionals is one of functionals when each part is. -/
theorem injective_of_degree (hφ : ∀ a x, IsCentralising P b (a : ℕ) (φ (DirectSum.lof k ℕ A a x)))
    (hinj : ∀ a x, φ (DirectSum.lof k ℕ A a x) = 0 → x = 0) : Function.Injective φ := by
  classical
  refine (injective_iff_map_eq_zero φ).2 fun y hy => ?_
  let D : Module.End k (WithConv (O →ₗ[k] k)) := LinearMap.mulLeft k (SatakeTheory.rhoConv P b) -
    LinearMap.mulRight k (SatakeTheory.rhoConv P b)
  have h := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
    ((Module.End.eigenspaces_iSupIndep D).comp (f := fun a : ℕ => (a : k)) Nat.cast_injective)
    (DFinsupp.support y) (fun a => φ (DirectSum.lof k ℕ A a (y a)))
    (fun a _ => Module.End.mem_eigenspace_iff.2 ((hφ a (y a)).degree.trans
      (congrArg (· • _) (Int.cast_natCast a)))) (by
      rw [← map_sum]
      refine (congrArg φ ?_).trans hy
      exact DirectSum.sum_support_of y)
  refine DFinsupp.ext fun a => ?_
  by_cases ha : a ∈ DFinsupp.support y
  · exact hinj a _ (h a ha)
  · exact DFinsupp.notMem_support_iff.1 ha

/-- **The functionals whose slices commute with the principal nilpotent are a finite dual.** -/
theorem isFiniteDual [ConnectedSpace (PrimeSpectrum O)] [Algebra.FiniteType k O]
    (hO : IsReductive k O) (hR : P.HasBasedRootDatum R b) [∀ a, Module.Finite k (A a)]
    (hφ : ∀ a f, IsCentralising P b (a : ℕ) f ↔ ∃ x, φ (DirectSum.lof k ℕ A a x) = f)
    (hinj : ∀ a x, φ (DirectSum.lof k ℕ A a x) = 0 → x = 0) : IsFiniteDual φ := by
  classical
  let L (N : ℕ) : Submodule k (⨁ a, A a) :=
    ⨆ a ∈ Finset.range (N + 1), LinearMap.range (DirectSum.lof k ℕ A a)
  have hL (N : ℕ) : Module.Finite k (L N) := Module.Finite.iff_fg.2 (Submodule.fg_biSup _ _
    fun a _ => (Module.Finite.iff_fg (N := LinearMap.range _)).1 inferInstance)
  have hmem {a N : ℕ} (h : a ≤ N) (x : A a) : DirectSum.lof k ℕ A a x ∈ L N :=
    Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem
      (Finset.mem_range.2 (Nat.lt_succ_of_le h)) ⟨x, rfl⟩)
  have hmono {M N : ℕ} (h : M ≤ N) : L M ≤ L N :=
    biSup_mono fun a ha => Finset.mem_range.2 ((Finset.mem_range.1 ha).trans_le (by omega))
  refine ⟨injective_of_degree (fun a x => (hφ a _).2 ⟨x, rfl⟩) hinj, fun y => ?_, fun y => ?_⟩
  · suffices h : ∃ N, ∀ c, ∃ z ∈ L N, ∀ c', valueAt φ c' z = valueAt φ (c' * c) y by
      obtain ⟨N, h⟩ := h
      exact ⟨L N, hL N, h⟩
    induction y using DirectSum.induction_on with
    | zero => exact ⟨0, fun c => ⟨0, zero_mem _, fun c' => by simp⟩⟩
    | add y z hy hz =>
      obtain ⟨N, hN⟩ := hy
      obtain ⟨M, hM⟩ := hz
      refine ⟨max N M, fun c => ?_⟩
      obtain ⟨y', hy, hy'⟩ := hN c
      obtain ⟨z', hz, hz'⟩ := hM c
      exact ⟨y' + z', add_mem (hmono (le_max_left _ _) hy) (hmono (le_max_right _ _) hz),
        fun c' => by rw [map_add, map_add, hy', hz']⟩
    | of a x =>
      refine ⟨a, fun c => ?_⟩
      have hc : c ∈ ⨆ p, degreeSpace P.torus (SatakeTheory.twoRhoCheckInt b) p := by
        rw [iSup_degreeSpace]; trivial
      have hf := (hφ a _).2 ⟨x, rfl⟩
      refine Submodule.iSup_induction _ (motive := fun c => ∃ z ∈ L a, ∀ c', valueAt φ c' z =
        valueAt φ (c' * c) (DirectSum.lof k ℕ A a x)) hc (fun p c hc => ?_)
        ⟨0, zero_mem _, fun c' => by rw [map_zero, mul_zero]; exact (map_zero (φ _).ofConv).symm⟩
        fun c d hc hd => ?_
      · by_cases hp : p < 0 ∨ a < p
        · refine ⟨0, zero_mem _, fun c' => ?_⟩
          have h := LinearMap.congr_fun (congrArg ofConv (hf.slice_eq_zero hO hR hc hp)) c'
          exact (map_zero _).trans h.symm
        · obtain ⟨q, hq⟩ : ∃ q : ℕ, (a : ℤ) - p = q := ⟨(a - p).toNat, by omega⟩
          obtain ⟨z, hz⟩ := (hφ q _).1 (hq ▸ hf.slice hc)
          exact ⟨_, hmem (by omega) z, fun c' => LinearMap.congr_fun (congrArg ofConv hz) c'⟩
      · obtain ⟨y, hy, hy'⟩ := hc
        obtain ⟨z, hz, hz'⟩ := hd
        refine ⟨y + z, add_mem hy hz, fun c' => ?_⟩
        rw [map_add, hy', hz', mul_add]
        exact (map_add (φ _).ofConv _ _).symm
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, fun c => by simp⟩
    | add y z hy hz => 
      obtain ⟨y', hy⟩ := hy
      obtain ⟨z', hz⟩ := hz
      exact ⟨y' + z', fun c => by rw [map_add, map_add, hy, hz]⟩
    | of a x =>
      obtain ⟨z, hz⟩ := (hφ a _).1 ((hφ a _).2 ⟨x, rfl⟩).dual
      exact ⟨_, fun c => LinearMap.congr_fun (congrArg ofConv hz) c⟩

end FurtherNotions.PrimitiveClass
