/-
The degree of a parametrised piece of an oriented surface as a local degree.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LocalDegree
import Canon.Published3.Manifold.LocalDegree

/-!
# The degree of a parametrised piece of an oriented surface

The proofs say that an injective continuous map of an open set of the plane to an oriented surface
has degree `a` when it carries the generators of the local homology of the plane to `a` times those
of the surface.  This means that `a` is its local degree at every point of the open set.

## Main results

* `Published3.Links.PlaneDegree.hasDegree_iff`: the degree is the local degree at every point.
-/

open AlgebraicTopology GarsideBaxter.DonaldsonThomas Set TopManifold

universe u

namespace Published3.Links.PlaneDegree

variable {X : Type u} [TopologicalSpace X] {q : ULift.{u} ℂ → X} {V : Set (ULift.{u} ℂ)} {a : ℤ}

/-- **The degree.**  A map that is continuous and injective on an open set `V` of the plane has the
degree `a` on `V` exactly when its local degree is `a` at every point of `V`. -/
theorem hasDegree_iff (ν : ROrientation ℤ 2 (ULift.{u} ℂ)) (μ : ROrientation ℤ 2 X)
    (hV : IsOpen V) (hc : Continuous (V.domRestrict q))
    (hi : Function.Injective (V.domRestrict q)) :
    HasDegree (fun c => (ν.toFun c).val) (fun x => (μ.toFun x).val) q V a ↔
      ∀ v ∈ V, HasLocalDegree ν μ q v a := by
  have hval := hV.isOpenEmbedding_subtypeVal
  constructor
  · rintro ⟨_, _, h⟩ v hv
    obtain ⟨α, hα⟩ := (homologyAlong.bijective_map ℤ _ hval ⟨v, hv⟩ 2).2 (ν.toFun v).val
    exact ⟨V, ⟨v, hv⟩, hc, fun y hy h' => hy (hi h'), α, hV, rfl, hα, h ⟨v, hv⟩ α hα⟩
  · intro h
    refine ⟨hc, hi, fun v β hβ => ?_⟩
    obtain ⟨U, ⟨p, hp⟩, hU, hpU, α, hUo, hpx, hα, hα'⟩ := h v v.2
    dsimp only at hpx
    subst hpx
    let O : Set V := Subtype.val ⁻¹' U
    have hO : IsOpen O := hUo.preimage continuous_subtype_val
    let k : O → U := fun w => ⟨w.1, w.2⟩
    have hk : Continuous k :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun w => w.2
    have hki : Function.Injective k := fun _ _ e =>
      Subtype.ext (Subtype.ext (congrArg (fun u : U => u.1) e))
    obtain ⟨γ, rfl⟩ := (homologyAlong.bijective_map ℤ _ hO.isOpenEmbedding_subtypeVal ⟨v, hp⟩ 2).2 β
    have hγ : (homologyAlong.map ℤ k hk hki ⟨v, hp⟩ 2).hom γ = α := by
      refine (homologyAlong.bijective_map ℤ _ hUo.isOpenEmbedding_subtypeVal ⟨v, hp⟩ 2).1 ?_
      exact (homologyAlong.map_map ℤ k hk hki _ continuous_subtype_val Subtype.val_injective _ 2
        γ).trans ((homologyAlong.map_map ℤ _ continuous_subtype_val Subtype.val_injective _
          continuous_subtype_val Subtype.val_injective (⟨v, hp⟩ : O) 2 γ).symm.trans
            (hβ.trans hα.symm))
    refine Eq.trans ?_ hα'
    rw [← hγ]
    exact relativeHomology.map_map_eq_map_map ℤ ⟨Subtype.val, continuous_subtype_val⟩
      ⟨V.domRestrict q, hc⟩ ⟨k, hk⟩ ⟨U.domRestrict q, hU⟩ (ContinuousMap.ext fun _ => rfl)
      _ _ _ _ _ _ _ _ _ _ _ _ 2 γ

end Published3.Links.PlaneDegree
