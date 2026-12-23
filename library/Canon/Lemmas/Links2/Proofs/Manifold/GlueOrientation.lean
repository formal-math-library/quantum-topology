/-
The orientation of a manifold glued along collars, in the proofs and officially.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.Manifold.CollarGluing
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.GlueOrientation
import Canon.Published2.CollarGluing.Orientation

/-!
# The orientation of a manifold glued along collars

Two oriented manifolds with boundary are glued along collars.  The proofs orient the glued manifold
when one collar preserves and the other reverses some orientation of `Y × [0, ∞)`; officially the
collars reverse and preserve a product orientation of `[0, ∞) × Y`.  The two conditions hold for the
same oriented manifolds and collars, and the two orientations of the glued manifold agree.

## Main results

* `Published2.Links.CollarGluing.exists_isOrientationPreserving_iff`: the conditions on the collars
  agree.
* `Published2.Links.CollarGluing.preserves_diffeomorph`: the orientations of the glued manifolds
  agree.
-/

open Set Function Manifold
open scoped Manifold ContDiff

namespace Published2.Links.CollarGluing

open BordismB (halfLine)
open Canon (ManifoldOrientation IsOrientationPreserving IsOrientationReversing)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold J ∞ Y]

/-- For every orientation of `Y × [0, ∞)` there is one of `Y` such that the exchange of the factors
reverses the product orientation of `[0, ∞) × Y`. -/
theorem exists_reverses_swap (oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1)) :
    ∃ oY : Orientation J Y,
      IsOrientationReversing (halfLine.prod oY).toOther oC Prod.swap := by
  let φ := Diffeomorph.prodComm (𝓡∂ 1) J (EuclideanHalfSpace 1) Y ∞
  have hφ : ∀ x, Bijective (Canon.differential ((𝓡∂ 1).prod J) (J.prod (𝓡∂ 1)) φ x) := fun x =>
    Canon.bijective_differential (φ.isLocalDiffeomorph x) (by simp)
  let P := (-oC).comap φ (φ.contMDiff.of_le (by simp)) hφ
  obtain ⟨oY, hY⟩ := Orientation.exists_eq_prod_right halfLine 0 (Orientation.ofOther P)
  refine ⟨oY, ?_⟩
  have hid : IsOrientationPreserving (halfLine.prod oY).toOther P id := by
    rintro ⟨t, y⟩
    refine Canon.PreservesOrientationAt.of_isPreconnected (x := (0, y))
      (isPreconnected_range (f := fun s => (s, y)) (by fun_prop)) (fun _ _ => contMDiffAt_id)
      (fun x _ => ?_) (mem_range_self 0) ?_ (mem_range_self t)
    · exact Canon.bijective_differential ((Diffeomorph.refl _ _ ∞).isLocalDiffeomorph x) (by simp)
    · have h := Canon.preservesOrientationAt_id (o := P) ((0 : EuclideanHalfSpace 1), y)
      change Canon.PreservesOrientation _ ((halfLine.prod oY).toFun (0, y)) _
      rw [← hY y]
      exact h
  exact ((-oC).isOrientationPreserving_comap φ _ hφ).comp hid
    (φ.mdifferentiable (by simp)) mdifferentiable_id

variable {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₁]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (ModelProd H (EuclideanHalfSpace 1)) W₂]
  [IsManifold (J.prod (𝓡∂ 1)) ∞ W₂] (G : Canon.Manifold.CollarGluing J Y W₁ W₂)
  (o₁ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₁) (o₂ : ManifoldOrientation (J.prod (𝓡∂ 1)) W₂)

/-- **The conditions on the collars agree.**  There is an orientation of `Y × [0, ∞)` that the first
collar preserves and the second reverses exactly when there is one of `Y` such that the first of the
official collars reverses and the second preserves the product orientation of `[0, ∞) × Y`. -/
theorem exists_isOrientationPreserving_iff :
    (∃ oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1),
      IsOrientationPreserving oC o₁ G.collar₁ ∧ IsOrientationReversing oC o₂ G.collar₂) ↔
    ∃ oY : Orientation J Y,
      (halfLine.prod oY).Reverses (Orientation.ofOther o₁) (equiv G).left ∧
      (halfLine.prod oY).Preserves (Orientation.ofOther o₂) (equiv G).right := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  constructor
  · rintro ⟨oC, h₁, h₂⟩
    obtain ⟨oY, hY⟩ := exists_reverses_swap oC
    have hs := (Diffeomorph.prodComm (𝓡∂ 1) J (EuclideanHalfSpace 1) Y ∞).mdifferentiable hn
    refine ⟨oY, (Orientation.reverses_toOther_iff _ _ _).1 ?_,
      (Orientation.preserves_toOther_iff _ _ _).1 ?_⟩
    · exact (Canon.isOrientationPreserving_neg_neg_iff.2 h₁).comp hY
        (G.isLocalDiffeomorph₁.mdifferentiable hn) hs
    · refine IsOrientationPreserving.comp (g := G.collar₂) ?_ hY
        (G.isLocalDiffeomorph₂.mdifferentiable hn) hs
      exact Canon.isOrientationPreserving_neg_neg_iff.1 (by rwa [neg_neg])
  · rintro ⟨oY, h₁, h₂⟩
    let φ := Diffeomorph.prodComm J (𝓡∂ 1) Y (EuclideanHalfSpace 1) ∞
    have hφ := (-(halfLine.prod oY).toOther).isOrientationPreserving_comap φ
      (φ.contMDiff.of_le (by simp))
      fun x => Canon.bijective_differential (φ.isLocalDiffeomorph x) hn
    refine ⟨_, IsOrientationPreserving.comp (g := (equiv G).left) ?_ hφ
      ((equiv G).isLocalDiffeomorph_left.mdifferentiable hn) (φ.mdifferentiable hn),
      IsOrientationPreserving.comp (g := (equiv G).right) ?_ hφ
      ((equiv G).isLocalDiffeomorph_right.mdifferentiable hn) (φ.mdifferentiable hn)⟩
    · refine Canon.isOrientationPreserving_neg_neg_iff.1 ?_
      rw [neg_neg]
      exact (Orientation.reverses_toOther_iff _ _ _).2 h₁
    · exact Canon.isOrientationPreserving_neg_neg_iff.2
        ((Orientation.preserves_toOther_iff _ _ _).2 h₂)

variable {G o₁ o₂}

/-- **The orientations of the glued manifolds agree.**  The diffeomorphism from the manifold that
the proofs glue to the official one, the identity on the two pieces, carries the orientation of the
proofs to the official one. -/
theorem preserves_diffeomorph
    {oC : ManifoldOrientation (J.prod (𝓡∂ 1)) (Y × EuclideanHalfSpace 1)} {oY : Orientation J Y}
    (hc₁ : IsOrientationPreserving oC o₁ G.collar₁) (hc₂ : IsOrientationReversing oC o₂ G.collar₂)
    (hl : (halfLine.prod oY).Reverses (Orientation.ofOther o₁) (equiv G).left)
    (hr : (halfLine.prod oY).Preserves (Orientation.ofOther o₂) (equiv G).right) :
    (Orientation.ofOther (G.orientation hc₁ hc₂)).Preserves
      ((equiv G).orientation hl hr) (diffeomorph G) := by
  have h := ((equiv G).existsUnique_orientation hl hr).choose_spec.1
  refine (Orientation.preserves_toOther_iff _ _ _).1 ?_
  exact G.isOrientationPreserving_of_away (hc₁ := hc₁) (hc₂ := hc₂)
    (diffeomorph G).isLocalDiffeomorph
    (fun w _ => ((Orientation.preserves_toOther_iff _ _ _).2 h.1) w)
    fun w _ => ((Orientation.preserves_toOther_iff _ _ _).2 h.2) w

end Published2.Links.CollarGluing
