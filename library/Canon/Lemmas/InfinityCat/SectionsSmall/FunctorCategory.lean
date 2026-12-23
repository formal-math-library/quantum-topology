import Canon.Lemmas.InfinityCat.SectionsSmall.Extensions
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Small fillers of quasicategories of functors

If `K` has small sets of simplices and the quasicategory `X` has small fillers, then `Fun(K, X)`
has small fillers: a simplex of `Fun(K, X)` is a map on a product with `K`, and maps to `X` on
small simplicial sets have small extensions.

## Main results

* `InfinityCat.HasSmallFillers.functors`: small fillers of `Fun(K, X)`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

namespace InfinityCat

variable {K X : SSet.{u}}

/-- Quasicategories of functors from small simplicial sets inherit small fillers. -/
theorem HasSmallFillers.functors [Quasicategory X] (hX : HasSmallFillers.{w} X)
    (hK : ∀ d, Small.{w} (K.obj d)) : HasSmallFillers.{w} ((ihom K).obj X) := by
  intro n σ
  let P : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let B : SSet.{u} := K ⊗ Δ[n + 1]
  let A : B.Subcomplex := P.preimage (snd K Δ[n + 1])
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ P.obj (op ⦋0⦌)
    simp [P, boundary_obj_eq_univ]
  have hB : ∀ d, Small.{w} (B.obj d) := fun d => by
    have := hK d
    obtain ⟨⟨m⟩⟩ := d
    have : Small.{w} ((Δ[n + 1] : SSet.{u}) _⦋m⦌) := Countable.toSmall _
    exact small_prod (α := K _⦋m⦌) (β := (Δ[n + 1] : SSet.{u}) _⦋m⦌)
  let incl : (A : SSet.{u}) ⟶ K ⊗ (P : SSet.{u}) :=
    lift (A.ι ≫ fst K Δ[n + 1]) (Subcomplex.lift (A.ι ≫ snd K Δ[n + 1]) (by
      rintro d _ ⟨x, rfl⟩
      exact x.2))
  have hincl : incl ≫ K ◁ P.ι = A.ι := rfl
  have hcomm : ∀ φ : Δ[n + 1] ⟶ (ihom K).obj X,
      P.ι ≫ φ = σ ↔ A.ι ≫ uncurry φ = incl ≫ uncurry σ := fun φ => by
    rw [← hincl, Category.assoc, ← uncurry_natural_left]
    refine ⟨fun h => by rw [h], fun h => uncurry_injective ?_⟩
    ext d ⟨k, b⟩
    exact congrArg (fun ψ : (A : SSet.{u}) ⟶ X => ψ.app d ⟨(k, b.1), b.2⟩) h
  obtain ⟨R, hR, hRa, hRcov⟩ := hX.hasSmallExtensions_of_small hB A hA (incl ≫ uncurry σ)
  refine ⟨Set.range fun r : R => curry r.1, small_range _, ?_, fun f hf => ?_⟩
  · rintro _ ⟨r, rfl⟩
    rw [hcomm, uncurry_curry]
    exact hRa _ r.2
  obtain ⟨r, hr, L, L₀, L₁, LA⟩ := hRcov _ ((hcomm f).1 hf)
  let assoc' : K ⊗ (Δ[n + 1] ⊗ Δ[1]) ⟶ B ⊗ Δ[1] :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _)
  refine ⟨_, ⟨⟨r, hr⟩, rfl⟩, curry (assoc' ≫ L), ?_, ?_, ?_⟩
  · rw [← curry_natural_left, ← Category.assoc, show K ◁ ι₀ ≫ assoc' = ι₀ from rfl, L₀,
      curry_uncurry]
  · rw [← curry_natural_left, ← Category.assoc, show K ◁ ι₁ ≫ assoc' = ι₁ from rfl, L₁]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_left, uncurry_natural_left]
    ext d ⟨k, ⟨b, t⟩⟩
    exact congrArg (fun ψ : (A : SSet.{u}) ⊗ Δ[1] ⟶ X => ψ.app d (⟨(k, b.1), b.2⟩, t)) LA

end InfinityCat
