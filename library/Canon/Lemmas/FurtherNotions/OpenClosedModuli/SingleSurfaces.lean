/-
Operations on single surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Laws
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedClasses

/-!
# Operations on single surfaces

Composition and disjoint union of the chains of single surfaces, with sections of their determinant
lines, are the chains of the glued surfaces and of the unions.

## Main results

* `FurtherNotions.OpenClosedModuli.comp_surfaceChain`
* `FurtherNotions.OpenClosedModuli.union_surfaceChain`
* `FurtherNotions.OpenClosedModuli.surfaceChain_eq_thin`
-/

open CategoryTheory Opposite Simplicial ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open FurtherNotions OrientedSimplicialSet SurfaceChains

variable {L K : Type u} [CommRing K] {d e e' : ℤ} {α α' β β' γ γ' : OpenClosedBoundary L} {n : ℕ}

theorem IsCompatible.cross_toChain_vertex
    {P : OrientedPairing ((surfaceCategory L).hom α α') ((surfaceCategory L).hom β β')
      ((surfaceCategory L).hom γ γ')}
    {R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex (det K d α α') n e →
      TwistedSimplex (det K d β β') n e' → TwistedSimplex (det K d γ γ') n (e + e') → Prop}
    (hR : IsCompatible P R) {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') 0 e'} {z : TwistedSimplex (det K d γ γ') 0 (e + e')}
    (h : R x y z) : P.cross K d (toChain x) (toChain y) = toChain z := by
  obtain ⟨o, r, hr⟩ := exists_line_eq x
  obtain ⟨o', r', hr'⟩ := exists_line_eq y
  obtain ⟨o'', hz, ho⟩ := hR.2 h hr hr'
  rw [toChain_eq hr, toChain_eq hr', map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    OrientedPairing.cross_vertex_right _ _ _ (𝟙 _), op_id, CategoryTheory.Functor.map_id,
    toChain_eq hz, ← ho, mul_comm]
  rfl

/-- The composite of two surfaces is the surface glued from them. -/
theorem comp_surfaceChain {y : TwistedSimplex (det K d β γ) 0 e}
    {x : TwistedSimplex (det K d α β) 0 e'} {z : TwistedSimplex (det K d α γ) 0 (e + e')}
    (h : IsComposite y x z) :
    comp K d α β γ (surfaceChain y) (surfaceChain x) = surfaceChain z :=
  (classEquiv K d α γ).injective (by
    rw [classEquiv_comp, classEquiv_surfaceChain, classEquiv_surfaceChain, classEquiv_surfaceChain]
    exact (isCompatible_isComposite α β γ).cross_toChain_vertex h)

/-- The composite of two oriented surfaces. -/
theorem comp_surfaceChain_ofOriented {x : OrientedFamily α β 0} {y : OrientedFamily β γ 0}
    {z : OrientedFamily α γ 0} (h : x.IsComposite y z) : comp K d α β γ
      (surfaceChain (ofOriented y)) (surfaceChain (ofOriented x)) = surfaceChain (ofOriented z) :=
  (classEquiv K d α γ).injective (by
    have hx : classEquiv K d α β (surfaceChain (ofOriented x)) = _ := toClassChains_ofOriented x
    have hy : classEquiv K d β γ (surfaceChain (ofOriented y)) = _ := toClassChains_ofOriented y
    have hz : classEquiv K d α γ (surfaceChain (ofOriented z)) = _ := toClassChains_ofOriented z
    rw [classEquiv_comp, hx, hy, hz, OrientedPairing.cross_vertex_right _ _ _ (𝟙 _), op_id,
      CategoryTheory.Functor.map_id, ← OrientedFamily.comp_cls h]
    rfl)

/-- The disjoint union of two surfaces. -/
theorem union_surfaceChain {x : TwistedSimplex (det K d α α') 0 e}
    {y : TwistedSimplex (det K d β β') 0 e'}
    {z : TwistedSimplex (det K d (α.union β) (α'.union β')) 0 (e + e')} (h : IsUnion x y z) :
    union K d α α' β β' (surfaceChain x) (surfaceChain y) = surfaceChain z :=
  (classEquiv K d (α.union β) (α'.union β')).injective (by
    rw [classEquiv_union, classEquiv_surfaceChain, classEquiv_surfaceChain, classEquiv_surfaceChain]
    exact (isCompatible_isUnion α α' β β').cross_toChain_vertex h)

/-- The thinnest strips and annuli of an identification are its chain. -/
theorem surfaceChain_eq_thin {f : BoundaryIso α β} {x : TwistedSimplex (det K d α β) 0 0}
    (h : IsThin f x) : surfaceChain x = thin K d f :=
  (existsUnique_isThin K d f).unique ⟨x, h, rfl⟩ (existsUnique_isThin K d f).choose_spec.1

end FurtherNotions.OpenClosedModuli

end
