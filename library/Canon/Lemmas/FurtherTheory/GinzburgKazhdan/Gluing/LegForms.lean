/-
Regular functions on a power of a group times a slice as multilinear forms on representations.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gluing.Coefficients
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Stage
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Multilinear forms

A regular function on `G^α × S` is a multilinear form of the translates `(g a)⁻¹ (v a)` of vectors
`v a` of representations, with values in the functions on `S`.  Finitely many functions are of this
form for the same vectors, whose translates span the representations.

## Main definitions

* `FurtherTheory.GinzburgKazhdan.CyclicFamily G α`: representations with cyclic vectors.
* `FurtherTheory.GinzburgKazhdan.CyclicFamily.translate`: the translates.

## Main results

* `FurtherTheory.GinzburgKazhdan.exists_multilinearForm`: regular functions as forms.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup} {S : Set (Module.Dual ℂ G.LieAlg)} {α : Type}

/-- An element of the Lie algebra as a function on `S`. -/
def sliceLinear (ξ : G.LieAlg) : SliceRing S :=
  ⟨fun s ↦ s.1 ξ, Algebra.subset_adjoin ⟨ξ, rfl⟩⟩

/-- The values of an element of the Lie algebra. -/
@[simp]
theorem sliceEval_sliceLinear (s : S) (ξ : G.LieAlg) : sliceEval s (sliceLinear ξ) = s.1 ξ :=
  rfl

/-- A regular function is a sum of products of a function on `S` and functions on the factors. -/
theorem mem_span_prod [Fintype α] {F : (α → PointGroup G) → S → ℂ}
    (hF : F ∈ regularFunctions S α) :
    F ∈ Submodule.span ℂ {P : (α → PointGroup G) → S → ℂ | ∃ (r : SliceRing S)
      (f : α → G.functions), ∀ g s, P g s = sliceEval s r * ∏ a, (g a).ofConv (f a)} := by
  classical
  have h := hF
  rw [regularFunctions, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at h
  refine Submodule.span_mono (fun P hP ↦ ?_) h
  induction hP using Submonoid.closure_induction with
  | mem P hP =>
    obtain ⟨⟨a, f⟩, rfl⟩ | ⟨ξ, rfl⟩ := hP
    · refine ⟨1, Function.update 1 a f, fun g s ↦ ?_⟩
      rw [map_one, one_mul, Finset.prod_eq_single a (fun b _ hb ↦ by
        rw [Function.update_of_ne hb, Pi.one_apply, map_one]) fun h ↦ absurd (Finset.mem_univ a) h,
        Function.update_self]
    · exact ⟨sliceLinear ξ, 1, fun g s ↦ by simp⟩
  | one => exact ⟨1, 1, fun g s ↦ by simp⟩
  | mul P P' _ _ hP hP' =>
    obtain ⟨r, f, h⟩ := hP
    obtain ⟨r', f', h'⟩ := hP'
    refine ⟨r * r', f * f', fun g s ↦ ?_⟩
    simp only [Pi.mul_apply, h, h', map_mul, Finset.prod_mul_distrib]
    ring

variable (G α) in
/-- Representations with vectors whose translates span them. -/
structure CyclicFamily where
  /-- The representations. -/
  rep : α → FDComod ℂ G.functions
  /-- The vectors. -/
  vec : ∀ a, rep a
  /-- The translates span. -/
  span_eq_top : ∀ a, Submodule.span ℂ
    (Set.range fun g : PointGroup G ↦ pointAct (rep a) g⁻¹ (vec a)) = ⊤

variable (hS : HasAbelianCentralisers S)

/-- The translates of the vectors as constant functions. -/
def CyclicFamily.translate (C : CyclicFamily G α) (g : α → PointGroup G) (a : α) :
    Lattice hS (C.rep a) :=
  Lattice.const hS (C.rep a) (pointAct (C.rep a) (g a)⁻¹ (C.vec a))

/-- Finitely many regular functions are multilinear forms of the translates of the same vectors. -/
theorem exists_multilinearForm [Algebra.Smooth ℂ G.functions] [Fintype α] {κ : Type} [Finite κ]
    {F : κ → (α → PointGroup G) → S → ℂ} (hF : ∀ k, F k ∈ regularFunctions S α) :
    ∃ (C : CyclicFamily G α) (z : κ → MultilinearMap (SliceRing S)
        (fun a ↦ Lattice hS (C.rep a)) (SliceRing S)),
      ∀ k g s, F k g s = sliceEval s (z k (C.translate hS g)) := by
  choose n c P hP using fun k ↦ Submodule.mem_span_set'.1 (mem_span_prod (hF k))
  choose r f hf using fun k i ↦ (P k i).2
  choose V v hv hη using fun a ↦ exists_cyclic_coefficient
    (Set.finite_range fun p : Σ k, Fin (n k) ↦ f p.1 p.2 a)
  choose η hη using fun k i a ↦ hη a (f k i a) ⟨⟨k, i⟩, rfl⟩
  let l (k : κ) (i : Fin (n k)) (a : α) : Lattice hS (V a) →ₗ[SliceRing S] SliceRing S :=
    Lattice.lift hS (Algebra.linearMap ℂ (SliceRing S) ∘ₗ η k i a)
  refine ⟨⟨V, v, hv⟩, fun k ↦ ∑ i, (algebraMap ℂ (SliceRing S) (c k i) * r k i) •
    (MultilinearMap.mkPiAlgebra (SliceRing S) α (SliceRing S)).compLinearMap (l k i),
    fun k g s ↦ ?_⟩
  have hl (i : Fin (n k)) (a : α) :
      sliceEval s (l k i a (Lattice.const hS (V a) (pointAct (V a) (g a)⁻¹ (v a)))) =
        (g a).ofConv (f k i a) := by
    rw [Lattice.lift_const, LinearMap.comp_apply, Algebra.linearMap_apply, AlgHom.commutes,
      Algebra.algebraMap_self_apply, hη]
  rw [← hP k]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hf, sum_apply,
    smul_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, CyclicFamily.translate, map_sum, map_mul, map_prod, hl,
    AlgHom.commutes, Algebra.algebraMap_self_apply, mul_assoc]

end FurtherTheory.GinzburgKazhdan
