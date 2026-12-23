import Canon.Lemmas.Topology.VectorBundleOfTrivialization
import Canon.Topology.VectorBundle.GVectorBundle

/-!
# Equivariant vector bundles and Mathlib's vector bundles

A `G`-vector bundle whose fibres all have dimension `n` is a vector bundle in the sense of Mathlib
with model fibre `ℂⁿ`, and a vector bundle of Mathlib on which `G` acts by bundle maps is a
`G`-vector bundle.

## Main results

* `FurtherNotions.exists_vectorBundle_of_gVectorBundle`.
* `FurtherNotions.exists_gVectorBundle_of_vectorBundle`.
-/

open Bundle Module Topology

namespace FurtherNotions

universe u v w

variable {X : Type v} {Fib : X → Type w} {n : ℕ}

/-- The total space does not depend on the model fibre. -/
def changeModel (A B : Type*) (Fib : X → Type w) : TotalSpace A Fib ≃ TotalSpace B Fib where
  toFun z := ⟨z.1, z.2⟩
  invFun z := ⟨z.1, z.2⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Agreement with Mathlib. A `G`-vector bundle with fibres of dimension `n` is a vector bundle with
model fibre `ℂⁿ` in the sense of Mathlib, for suitable topologies on the fibres, with the same
total space. -/
theorem exists_vectorBundle_of_gVectorBundle (E : GVectorBundle.{u, v, w} G X)
    (hE : ∀ x, finrank ℂ (E.Fiber x) = n) :
    ∃ (_ : TopologicalSpace (TotalSpace (Fin n → ℂ) E.Fiber))
      (_ : ∀ x, TopologicalSpace (E.Fiber x)) (_ : FiberBundle (Fin n → ℂ) E.Fiber),
      VectorBundle ℂ (Fin n → ℂ) E.Fiber ∧ IsHomeomorph (changeModel ℂ (Fin n → ℂ) E.Fiber) := by
  let t (m : ℕ) : TopologicalSpace (TotalSpace (Fin m → ℂ) E.Fiber) :=
    .induced (changeModel ℂ (Fin m → ℂ) E.Fiber).symm inferInstance
  let h (m : ℕ) : TotalSpace (Fin m → ℂ) E.Fiber ≃ₜ TotalSpace ℂ E.Fiber :=
    (changeModel ℂ (Fin m → ℂ) E.Fiber).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  let s (x : X) : TopologicalSpace (E.Fiber x) := .induced (TotalSpace.mk x) (t n)
  have key (x : X) : ∃ e : Trivialization (Fin n → ℂ) (π (Fin n → ℂ) E.Fiber),
      x ∈ e.baseSet ∧ e.IsLinear ℂ := by
    obtain ⟨m, e, hx, he⟩ := E.exists_trivialization x
    let e' : Trivialization (Fin m → ℂ) (π (Fin m → ℂ) E.Fiber) := e.compHomeomorph (h m)
    have he' : e'.IsLinear ℂ := ⟨he⟩
    obtain rfl : m = n := by
      rw [← hE x, (e'.linearEquivAt ℂ x hx).finrank_eq, finrank_fin_fun]
    exact ⟨e', hx, he'⟩
  obtain ⟨fb, hfb⟩ := exists_vectorBundle_of_trivialization (𝕜 := ℂ) (F := Fin n → ℂ)
    (E := E.Fiber) (fun x => ⟨rfl⟩) key
  exact ⟨t n, s, fb, hfb, (h n).symm.isHomeomorph⟩

/-- Agreement with Mathlib. A vector bundle with model fibre `ℂⁿ` in the sense of Mathlib, with a
continuous action of `G` on its total space that carries each fibre to the fibre over the image
point by a linear map, is a `G`-vector bundle with the same fibres, total space and action. -/
theorem exists_gVectorBundle_of_vectorBundle [∀ x, AddCommGroup (Fib x)] [∀ x, Module ℂ (Fib x)]
    [TopologicalSpace (TotalSpace (Fin n → ℂ) Fib)] [∀ x, TopologicalSpace (Fib x)]
    [FiberBundle (Fin n → ℂ) Fib] [VectorBundle ℂ (Fin n → ℂ) Fib]
    [MulAction G (TotalSpace (Fin n → ℂ) Fib)] [ContinuousSMul G (TotalSpace (Fin n → ℂ) Fib)]
    (hG : ∀ (g : G) (x : X), ∃ L : Fib x →ₗ[ℂ] Fib (g • x),
      ∀ v : Fib x, g • (⟨x, v⟩ : TotalSpace (Fin n → ℂ) Fib) = ⟨g • x, L v⟩) :
    ∃ (E : GVectorBundle.{u, v, w} G X) (e : ∀ x, E.Fiber x ≃ₗ[ℂ] Fib x)
      (h : TotalSpace ℂ E.Fiber ≃ₜ TotalSpace (Fin n → ℂ) Fib),
      (∀ (x : X) (v : E.Fiber x), h ⟨x, v⟩ = ⟨x, e x v⟩) ∧
        ∀ (g : G) (z : TotalSpace ℂ E.Fiber), h (g • z) = g • h z := by
  let c := changeModel ℂ (Fin n → ℂ) Fib
  let t : TopologicalSpace (TotalSpace ℂ Fib) := .induced c inferInstance
  let h : TotalSpace ℂ Fib ≃ₜ TotalSpace (Fin n → ℂ) Fib := c.toHomeomorphOfIsInducing ⟨rfl⟩
  let a : MulAction G (TotalSpace ℂ Fib) := c.mulAction G
  have ha : ContinuousSMul G (TotalSpace ℂ Fib) :=
    ⟨h.symm.continuous.comp (continuous_smul.comp (continuous_id.prodMap h.continuous))⟩
  let E : GVectorBundle.{u, v, w} G X :=
    { Fiber := Fib
      exists_linearMap_smul_mk := fun g x => by
        obtain ⟨L, hL⟩ := hG g x
        exact ⟨L, fun v => c.injective (hL v)⟩
      exists_trivialization := fun x =>
        ⟨n, (trivializationAt (Fin n → ℂ) Fib x).compHomeomorph h,
          FiberBundle.mem_baseSet_trivializationAt' x,
          (inferInstance : (trivializationAt (Fin n → ℂ) Fib x).IsLinear ℂ).linear⟩ }
  exact ⟨E, fun x => LinearEquiv.refl ℂ _, h, fun _ _ => rfl, fun _ _ => rfl⟩

end FurtherNotions
