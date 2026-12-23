import Canon.Lemmas.Links2.Penner.LambdaCoordinates
import Canon.Lemmas.Teichmuller.Penner.MappingClassAction

/-!
# Lambda-length coordinates

The proofs on the action of mapping classes compute with the lambda lengths of the arcs of an ideal
triangulation.  They have their own version of these coordinates, and they take two theorems of
Penner as hypotheses: that the lambda lengths are coordinates, and Ptolemy's relation.  Here the
hypotheses are restated for the official coordinates; on a punctured surface both hold.

## Main statements

* `Published2.Links.Teichmuller.lambdaCoord_eq`: the coordinates are the official ones.
* `Published2.Links.Teichmuller.hasLambdaCoordinates_iff`: the first hypothesis says that the
  official coordinates along every ideal triangulation are a bijection.
* `Published2.Links.Teichmuller.hasLambdaCoordinates`,
  `Published2.Links.Teichmuller.hasPtolemyRelation`: both hypotheses hold on a punctured surface.
-/

open Set Teichmuller

namespace Published2.Links.Teichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}

/-- **Lambda-length coordinates.** The lambda lengths that the proofs attach to the classes of arcs
in a set are the official coordinates along this set. -/
theorem lambdaCoord_eq (σ : Set (IsotopyClass S)) (x : DecoratedSpace ι) :
    DecoratedSpace.lambdaCoord σ x = Penner.lambdaCoordinates x σ :=
  rfl

/-- **Lambda lengths as coordinates.** The hypothesis of the proofs that lambda lengths are
coordinates says that the official coordinates along every ideal triangulation are a bijection onto
the families of positive numbers.  The proofs number the edges of the triangulation and use the
lambda lengths without the factor `√2`. -/
theorem hasLambdaCoordinates_iff (hS : Surface.IsPuncturedSurface ι g n) :
    DecoratedSpace.HasLambdaCoordinates ι ↔ ∀ τ, IsotopyClass.IsIdealTriangulation τ →
      Function.Bijective fun x : DecoratedSpace ι => Penner.lambdaCoordinates x τ := by
  refine ⟨fun h _ hτ => DecoratedSpace.lambdaCoord_bijective hS h hτ,
    fun h F E T => ⟨T.finite_edges, ?_⟩⟩
  have hinj : Function.Injective fun e => IsotopyClass.mk (T.edgeSet e) := fun e e' h =>
    T.eq_of_isotopic_edgeSet hS (IsotopyClass.isotopicArcs_of_mk_eq h)
  obtain ⟨h1, h2⟩ := h _ ⟨F, E, T, rfl⟩
  have hs : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hcoe (x : DecoratedSpace ι) (e : E) := DecoratedSpace.coe_lambdaCoord hS
    (range fun e => IsotopyClass.mk (T.edgeSet e)) x (A := T.edgeSet e) ⟨e, rfl⟩
  refine ⟨fun x x' hx => h1 (funext ?_), fun f => ?_⟩
  · rintro ⟨-, e, rfl⟩
    refine Subtype.ext ((hcoe x e).trans (Eq.trans ?_ (hcoe x' e).symm))
    exact congrArg (√2 * ·) (congrArg Subtype.val (congrFun hx e))
  · obtain ⟨x, hx⟩ := h2 fun c =>
      ⟨√2 * f ((Equiv.ofInjective _ hinj).symm c), mul_pos hs (f _).2⟩
    refine ⟨x, funext fun e => Subtype.ext (mul_left_cancel₀ hs.ne' ((hcoe x e).symm.trans ?_))⟩
    refine (congrArg Subtype.val (congrFun hx ⟨_, e, rfl⟩)).trans ?_
    exact congrArg (fun e => √2 * (f e : ℝ)) ((Equiv.ofInjective _ hinj).symm_apply_apply e)

/-- On a punctured surface lambda lengths are coordinates, as the proofs assume. -/
theorem hasLambdaCoordinates (hS : Surface.IsPuncturedSurface ι g n) :
    DecoratedSpace.HasLambdaCoordinates ι :=
  (hasLambdaCoordinates_iff hS).2 fun _ hτ =>
    (Penner.isHomeomorph_lambdaCoordinates hS hτ).bijective

/-- On a punctured surface lambda lengths obey Ptolemy's relation, as the proofs assume.  For the
official coordinates see `Published2.Penner.isPtolemyMove_lambdaCoordinates`. -/
theorem hasPtolemyRelation (hS : Surface.IsPuncturedSurface ι g n) :
    DecoratedSpace.HasPtolemyRelation ι :=
  fun _ _ _ T T' _ _ _ _ hne h x => DecoratedSpace.ptolemy_of_isDiagonalExchange hS T T' hne h x

end Published2.Links.Teichmuller
