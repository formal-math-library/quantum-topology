/-
Framed tangles are curves with a trivialisation of their normal bundle.
-/
import Canon.HigherFusion.Ribbon.OrientedTangle

/-!
# Framed tangles and normal bundles

The normal space of a curve in `ℝ³` at a point is the quotient of `ℝ³` by the tangent line.  The
families of oriented framed tangles are the families of curves in the boxes together with a
continuous trivialisation of their normal bundle, an isomorphism of each normal space with `ℝ²`.

## Main definitions

* `HigherFusion.OrientedTangSimplex.tangentLine`: the tangent line of a curve of a family.

## Main results

* `HigherFusion.OrientedTangSimplex.existsUnique_normal_eq_iff`: linear maps are the framing of a
  family of tangles exactly if they trivialise the normal bundle of the curves.

See more: Lurie, *On the classification of topological field theories*, Example 4.4.14.
-/

open HigherBord

namespace HigherFusion.OrientedTangSimplex

variable {k : Fin 3 → ℕ} {l : ℕ}

/-- The tangent line at the point `x` of a curve of the family `σ`. -/
noncomputable def tangentLine (σ : PBordSimplex 0 1 3 k l) (x : Total 0 3 l) :
    Submodule ℝ (Fin 3 → ℝ) :=
  (tangentSpace (Total.toAmbient '' σ.M) x.toAmbient).comap
    (LinearMap.inr ℝ (Fin 0 → ℝ) _ ∘ₗ LinearMap.inl ℝ (Fin 3 → ℝ) _)

/-- **Framed tangles are curves with a trivialisation of their normal bundle.**  Let `n` consist of
linear maps from `ℝ³` to `ℝ²` at the points of a family of curves.  Exactly one family of oriented
framed tangles has these curves and the framing `n` if `n` is continuous and induces at each point
an isomorphism of the normal space, the quotient of `ℝ³` by the tangent line, with `ℝ²`, and there
is none otherwise. -/
theorem existsUnique_normal_eq_iff (σ : PBordSimplex 0 1 3 k l)
    (n : Total 0 3 l → (Fin 3 → ℝ) →L[ℝ] (Fin 2 → ℝ)) :
    (∃! τ : OrientedTangSimplex k l, τ.toPBordSimplex = σ ∧ ∀ x ∈ σ.M, τ.normal x = n x) ↔
      ContinuousOn n σ.M ∧ ∀ x ∈ σ.M, ∃ e : ((Fin 3 → ℝ) ⧸ tangentLine σ x) ≃ₗ[ℝ] (Fin 2 → ℝ),
        ∀ v, n x v = e (Submodule.Quotient.mk v) := by
  have hmem (x : Total 0 3 l) (v : Fin 3 → ℝ) : v ∈ tangentLine σ x ↔
      ((0, v, 0) : Ambient 0 3 l) ∈ tangentSpace (Total.toAmbient '' σ.M) x.toAmbient := Iff.rfl
  constructor
  · rintro ⟨τ, ⟨rfl, hτ⟩, -⟩
    refine ⟨τ.continuousOn_normal.congr fun x hx => (hτ x hx).symm, fun x hx => ?_⟩
    have hk : tangentLine τ.toPBordSimplex x = (τ.normal x).toLinearMap.ker :=
      Submodule.ext fun v => (hmem x v).trans (τ.normal_eq_zero_iff x hx v).symm
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans
      (LinearMap.quotKerEquivOfSurjective _ (τ.surjective_normal x hx)), fun v => by
        rw [← hτ x hx]; rfl⟩
  · rintro ⟨hc, he⟩
    refine ⟨{ σ with
      normal := σ.M.indicator n
      normal_eq_zero := fun x hx => Set.indicator_of_notMem hx _
      continuousOn_normal := hc.congr fun x hx => Set.indicator_of_mem hx _
      surjective_normal := fun x hx w => ?_
      normal_eq_zero_iff := fun x hx v => ?_ }, ⟨rfl, fun x hx => Set.indicator_of_mem hx _⟩, ?_⟩
    · obtain ⟨e, he⟩ := he x hx
      obtain ⟨q, rfl⟩ := e.surjective w
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨v, by rw [Set.indicator_of_mem hx, he]⟩
    · obtain ⟨e, he⟩ := he x hx
      rw [Set.indicator_of_mem hx, he, e.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, hmem]
    · rintro τ ⟨rfl, hτ⟩
      exact ext_normal rfl fun x hx => (hτ x hx).trans (Set.indicator_of_mem hx _).symm

end HigherFusion.OrientedTangSimplex
