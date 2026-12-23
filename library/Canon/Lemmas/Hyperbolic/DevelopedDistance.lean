/-
The distance of a hyperbolic structure on a 3-manifold and the lengths of developed paths.
-/
import Canon.Hyperbolic.DevelopingPair
import Canon.Hyperbolic.ManifoldCompletion
import Canon.Lemmas.Hyperbolic.DevelopedLength
import Canon.Lemmas.Hyperbolic.HalfSpaceModelLow
import Canon.Lemmas.Hyperbolic.PathDistanceLength
import Mathlib.Topology.Homotopy.Lifting

/-!
# The distance of a hyperbolic structure with a developing map

A hyperbolic structure on a 3-manifold `X` is given by an atlas of charts into hyperbolic
3-space, the set of pairs `(z, t)` of a complex number and a positive real number. The charts,
followed by the isometry `(x + i y, t) ↦ (x, y, t)` onto the upper half-space `U³`, lie in
exactly one hyperbolic structure of dimension 3 in the sense of `Hyperbolic.ManifoldStructure`.
When the structure comes with a developing map `dev` from the universal cover `E` of `X` to
hyperbolic 3-space, the length of a path of `X` is the length of the developed image of any of
its lifts to `E`: the distance of two points, the infimum of the lengths of the paths that join
them, measured in the charts, is the infimum of the lengths of the developed images of the
paths of `E` from a point over the first to a point over the second.

## Main definitions and results

* `Hyperbolic.HyperbolicStructure.manifoldStructure`: the hyperbolic manifold of dimension 3 of
  a hyperbolic structure on a 3-manifold.
* `Hyperbolic.HyperbolicStructure.trans_mem_atlas_manifoldStructure`: the charts of a hyperbolic
  structure, followed by the isometry onto the upper half-space `U³`, are charts of its
  hyperbolic manifold.
* `Hyperbolic.HyperbolicStructure.mem_atlas_manifoldStructure_iff`: the charts of the
  hyperbolic manifold are the charts compatible with these.
* `Hyperbolic.DevelopingPair.pathEDist_manifoldStructure`: the distance of the hyperbolic
  manifold is the infimum of the lengths of the developed images of lifted paths.
-/

open Set Filter Topology unitInterval
open scoped ENNReal

namespace Hyperbolic

variable {X : Type*} [TopologicalSpace X]

/-- The charts of a hyperbolic structure on `X`, each followed by the isometry
`(x + i y, t) ↦ (x, y, t)` from hyperbolic 3-space onto the upper half-space `U³`, form an atlas
of charts into `U³` that differ by isometries of `U³`. -/
theorem HyperbolicStructure.isAtlas_image_trans (H : HyperbolicStructure X) :
    GX.IsAtlas (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)
      ((fun φ : OpenPartialHomeomorph X UpperHalfSpace =>
        φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph) '' H.atlas) := by
  have hsrc : ∀ φ : OpenPartialHomeomorph X UpperHalfSpace,
      (φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).source =
        φ.source := fun φ => by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨φ, hφ, hx⟩ := H.exists_mem_atlas x
    exact ⟨_, ⟨φ, hφ, rfl⟩, by rw [hsrc]; exact hx⟩
  · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ x hx
    rw [hsrc, hsrc] at hx
    obtain ⟨g, hg⟩ := H.compatible φ hφ ψ hψ x hx
    refine ⟨conjUpperHalfSpace g, hg.mono fun y hy => ?_⟩
    change upperHalfSpaceIsometryEquiv (ψ y) =
      conjUpperHalfSpace g (upperHalfSpaceIsometryEquiv (φ y))
    rw [conjUpperHalfSpace_apply, hy]

/-- The hyperbolic manifold of dimension 3 that a hyperbolic structure `H` makes of the
3-manifold `X`: the hyperbolic structure of dimension 3 whose charts are all the charts of `X`
into the upper half-space `U³` that are compatible with the charts of `H`, followed by the
isometry `(x + i y, t) ↦ (x, y, t)` from hyperbolic 3-space onto `U³`. -/
noncomputable def HyperbolicStructure.manifoldStructure (H : HyperbolicStructure X) :
    ManifoldStructure 3 X where
  toStructure := GX.Structure.ofAtlas H.isAtlas_image_trans
  t2Space := H.t2Space
  secondCountableTopology := H.secondCountableTopology

/-- The charts of the hyperbolic manifold of a hyperbolic structure `H` on a 3-manifold are the
charts into `U³` that differ near each point of their domain, from each chart of `H` followed by
the isometry `(x + i y, t) ↦ (x, y, t)`, by an isometry of `U³`. -/
theorem HyperbolicStructure.mem_atlas_manifoldStructure_iff (H : HyperbolicStructure X)
    {ψ : OpenPartialHomeomorph X (HalfSpaceModel 2)} :
    ψ ∈ H.manifoldStructure.atlas ↔ ∀ φ ∈ H.atlas, ∀ x ∈ ψ.source ∩ φ.source,
      ∃ g : HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2,
        ∀ᶠ y in 𝓝 x, ψ y = g (upperHalfSpaceIsometryEquiv (φ y)) := by
  have hsrc : ∀ φ : OpenPartialHomeomorph X UpperHalfSpace,
      (φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph).source =
        φ.source := fun φ => by
    rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
  constructor
  · intro h φ hφ x hx
    exact h _ ⟨φ, hφ, rfl⟩ x (by rw [hsrc]; exact hx)
  · rintro h _ ⟨φ, hφ, rfl⟩ x hx
    rw [hsrc] at hx
    exact h φ hφ x hx

/-- The charts of a hyperbolic structure on a 3-manifold, followed by the isometry
`(x + i y, t) ↦ (x, y, t)` onto `U³`, are charts of its hyperbolic manifold. -/
theorem HyperbolicStructure.trans_mem_atlas_manifoldStructure (H : HyperbolicStructure X)
    {φ : OpenPartialHomeomorph X UpperHalfSpace} (hφ : φ ∈ H.atlas) :
    φ.trans upperHalfSpaceIsometryEquiv.toHomeomorph.toOpenPartialHomeomorph ∈
      H.manifoldStructure.atlas :=
  GX.Structure.subset_atlas_ofAtlas_self H.isAtlas_image_trans ⟨φ, hφ, rfl⟩

variable {E : Type*} [TopologicalSpace E] {Γ : Type*} [Group Γ] [MulAction Γ E]
  {e : X ≃ₜ MulAction.orbitRel.Quotient Γ E}

/-- The distance of two points for a hyperbolic structure with a developing map is at most the
length of the developed image of every path of the universal cover from a point over the first
to a point over the second. -/
theorem DevelopingPair.pathEDist_manifoldStructure_le (P : DevelopingPair e) (a : C(I, E)) :
    P.manifoldStructure.pathEDist (e.symm (Quotient.mk _ (a 0))) (e.symm (Quotient.mk _ (a 1))) ≤
      eVariationOn (fun t => P.dev (a t)) univ := by
  have hπ : Continuous fun p : E => e.symm (Quotient.mk _ p) :=
    P.isQuotientCoveringMap_proj.continuous
  let γ : Path (e.symm (Quotient.mk _ (a 0))) (e.symm (Quotient.mk _ (a 1))) :=
    { toFun := fun t => e.symm (Quotient.mk _ (a t))
      continuous_toFun := hπ.comp a.continuous
      source' := rfl
      target' := rfl }
  refine P.manifoldStructure.pathEDist_le_eVariationOn_of_eventually_eq γ fun t => ?_
  obtain ⟨φ, hφ, ht⟩ := P.exists_mem_atlas (e.symm (Quotient.mk _ (a t)))
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ (a t) ht
  have hev : ∀ᶠ s in 𝓝 t, P.dev (a s) = g (φ (e.symm (Quotient.mk _ (a s)))) :=
    (a.continuous.tendsto t).eventually hg
  refine ⟨_, P.trans_mem_atlas_manifoldStructure hφ, ?_,
    fun z => g (upperHalfSpaceIsometryEquiv.symm z),
    g.isometry.comp upperHalfSpaceIsometryEquiv.symm.isometry, hev.mono fun s hs => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      preimage_univ, inter_univ]
    exact ht
  · rw [hs]
    exact congrArg g (upperHalfSpaceIsometryEquiv.symm_apply_apply _).symm

/-- **The distance of a hyperbolic structure with a developing map.** For the hyperbolic
structure on a 3-manifold `X` with developing pair `P`, the distance of two points `x` and `y`
of `X` is the infimum of the lengths in hyperbolic 3-space of the developed images
`t ↦ P.dev (a t)` of the paths `a` of the universal cover that start at a point over `x` and end
at a point over `y`. -/
theorem DevelopingPair.pathEDist_manifoldStructure (P : DevelopingPair e) (x y : X) :
    P.manifoldStructure.pathEDist x y =
      ⨅ (a : C(I, E)) (_ : e.symm (Quotient.mk _ (a 0)) = x)
        (_ : e.symm (Quotient.mk _ (a 1)) = y), eVariationOn (fun t => P.dev (a t)) univ := by
  have hcov := P.isQuotientCoveringMap_proj
  have : ContinuousConstSMul Γ E := ⟨P.isQuotientCoveringMap.continuous_const_smul⟩
  refine le_antisymm (le_iInf fun a => le_iInf fun h0 => le_iInf fun h1 => ?_) ?_
  · subst h0 h1
    exact P.pathEDist_manifoldStructure_le a
  -- the infimum satisfies the triangle inequality
  have htri : ∀ x y z : X,
      ⨅ (a : C(I, E)) (_ : e.symm (Quotient.mk _ (a 0)) = x)
        (_ : e.symm (Quotient.mk _ (a 1)) = z), eVariationOn (fun t => P.dev (a t)) univ ≤
      (⨅ (a : C(I, E)) (_ : e.symm (Quotient.mk _ (a 0)) = x)
        (_ : e.symm (Quotient.mk _ (a 1)) = y), eVariationOn (fun t => P.dev (a t)) univ) +
      ⨅ (a : C(I, E)) (_ : e.symm (Quotient.mk _ (a 0)) = y)
        (_ : e.symm (Quotient.mk _ (a 1)) = z), eVariationOn (fun t => P.dev (a t)) univ := by
    intro x y z
    refine iInf_eVariationOn_lift_triangle (Γ := Γ) (π := fun p => e.symm (Quotient.mk _ p))
      (fun p q => ?_) P.continuous_dev
      (fun γ => ⟨P.hol γ, (P.hol γ).isometry, P.dev_apply γ⟩) x y z
    rw [e.symm.injective.eq_iff, Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨γ⁻¹, inv_smul_smul γ q⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨γ⁻¹, inv_smul_smul γ p⟩
  -- and it is at most the length of every path in the domain of a chart
  refine ENNReal.le_iInf_sum_zipWith_of_triangle htri (fun x y => le_iInf fun ψ =>
    le_iInf fun hψ => le_iInf fun γ => le_iInf fun hγ => ?_) x y
  obtain ⟨p₀, hp₀⟩ := hcov.surjective x
  let a : C(I, E) := hcov.isCoveringMap.liftPath γ p₀ (γ.source.trans hp₀.symm)
  have ha : ∀ t, e.symm (Quotient.mk _ (a t)) = γ t := fun t =>
    congrFun (hcov.isCoveringMap.liftPath_lifts γ p₀ (γ.source.trans hp₀.symm)) t
  have ha0 : e.symm (Quotient.mk _ (a 0)) = x := (ha 0).trans γ.source
  have ha1 : e.symm (Quotient.mk _ (a 1)) = y := (ha 1).trans γ.target
  refine iInf_le_of_le a (iInf_le_of_le ha0 (iInf_le_of_le ha1 (le_of_eq ?_)))
  rw [← eVariationOn.comp_isometry upperHalfSpaceIsometryEquiv.isometry]
  refine eVariationOn_univ_eq_of_eventually_eq_isometry fun t => ?_
  obtain ⟨φ, hφ, ht⟩ := P.exists_mem_atlas (γ t)
  obtain ⟨g, hg⟩ := P.dev_eventuallyEq φ hφ (a t) (by rw [ha]; exact ht)
  obtain ⟨k, hk⟩ := (P.mem_atlas_manifoldStructure_iff.1 hψ) φ hφ (γ t) ⟨hγ ⟨t, rfl⟩, ht⟩
  refine ⟨fun z => conjUpperHalfSpace g (k.symm z),
    (conjUpperHalfSpace g).isometry.comp k.symm.isometry, ?_⟩
  filter_upwards [(a.continuous.tendsto t).eventually hg, (γ.continuous.tendsto t).eventually hk]
    with s hs hs'
  have e1 : k.symm (ψ (γ s)) = upperHalfSpaceIsometryEquiv (φ (γ s)) :=
    (congrArg k.symm hs').trans (k.symm_apply_apply _)
  change upperHalfSpaceIsometryEquiv (P.dev (a s)) = conjUpperHalfSpace g (k.symm (ψ (γ s)))
  rw [e1, conjUpperHalfSpace_apply, hs, ha]

end Hyperbolic
