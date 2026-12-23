import Canon.Bridge.Proofs.Surface.CurveGraph.AxisCurveGraph

/-!
# Simple axes and essential curves

Let `p` present the punctured surface `S` as the quotient of the upper half-plane by a subgroup `Γ`
of the modular group. The proofs on curve graphs use the simple axes of hyperbolic matrices of `Γ`,
up to `Γ`, as vertices, and join two classes when their axes do not cross. Sending an axis to its
image in `S`, a simple closed geodesic, identifies these classes with the free isotopy classes of
essential simple closed curves of `S`, and the graph of simple axes with the curve graph.

## Main statement

* `Published2.Links.Surface.exists_axisGraph_iso_curveGraph`
-/

open scoped MatrixGroups UpperHalfPlane

open Surface

namespace Published2.Links.Surface

/-- **The graph of simple axes is the curve graph.** For every punctured surface presented as a
quotient of the upper half-plane by a subgroup of the modular group there is an isomorphism from
the graph of simple axes to the curve graph that sends the class of an axis to the isotopy class of
its image in the surface. -/
theorem exists_axisGraph_iso_curveGraph {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S]
    {p : ℍ → S} {Sbar : Type*} [TopologicalSpace Sbar] {ι : S → Sbar} {g n : ℕ}
    (hS : IsPuncturedSurface ι g n) (hp : IsModularUniformization Γ p) :
    ∃ e : axisGraph Γ ≃g curveGraph S,
      ∀ (c : AxisClass Γ) (γ : SL(2, ℤ)), IsAxisOf γ c → p '' axisSet γ ∈ e c := by
  have := hS.1.t2Space
  have : T2Space S := hS.2.1.isEmbedding.t2Space
  have himage : ∀ (c : AxisClass Γ) (a : EssentialCurveClass S) (γ : SL(2, ℤ)), AxisMatches p c a →
      IsAxisOf γ c → p '' axisSet γ ∈ a := fun c a γ ha hγ => by
    obtain ⟨b, hb, hcb⟩ := exists_axisMatches_image_axisSet hp hγ
    exact ha.unique_right hS hp hcb ▸ hb
  have hcurve : ∀ c : AxisClass Γ, ∃ a : EssentialCurveClass S, AxisMatches p c a := fun c => by
    obtain ⟨γ, hγ⟩ := exists_isAxisOf c
    obtain ⟨a, -, ha⟩ := exists_axisMatches_image_axisSet hp hγ
    exact ⟨a, ha⟩
  have haxis : ∀ a : EssentialCurveClass S, ∃ c : AxisClass Γ, AxisMatches p c a := fun a => by
    obtain ⟨C, hC, rfl⟩ := a.exists_mk
    obtain ⟨G, k, hG⟩ := hp.exists_isCurveLift hC.1
    have hk := hG.hyperbolic_of_isEssentialCurve hp hC
    exact ⟨_, C, G, k, ⟨hC, rfl⟩, hG, hG.isSimpleHyperbolic hp hk, rfl⟩
  choose f hf using hcurve
  choose f' hf' using haxis
  refine ⟨⟨⟨f, f', fun c => (hf' (f c)).unique_left hp (hf c),
    fun a => (hf (f' a)).unique_right hS hp (hf' a)⟩,
    fun {c d} => ⟨fun hadj => ?_, fun hadj => ?_⟩⟩, fun c γ => himage c (f c) γ (hf c)⟩
  · obtain ⟨hne, C, D, hC, hD, hCD⟩ := hadj
    obtain ⟨G, k, hG⟩ := hp.exists_isCurveLift hC.choose.1
    obtain ⟨G', k', hG'⟩ := hp.exists_isCurveLift hD.choose.1
    have hk := (hf c).of_mem hp hC hG
    have hk' := (hf d).of_mem hp hD hG'
    refine (axisGraph_adj_iff hk hk').2 ⟨fun e => hne (congrArg f e), fun j hj hx => ?_⟩
    obtain ⟨t, t', e⟩ := exists_eq_of_axesCross hk.hyperbolic (hk'.conj hj).hyperbolic hx
      hG.continuous (hG'.translate hp hj).continuous hG.map_add_one
      (hG'.translate hp hj).map_add_one
    exact hCD.le_bot ⟨hG.range_eq.subset ⟨t, rfl⟩, hG'.range_eq.subset
      ⟨t', ((congrArg p e).trans (hp.map_smul hj _)).symm⟩⟩
  · obtain ⟨γ, hγ⟩ := exists_isAxisOf c
    obtain ⟨δ, hδ⟩ := exists_isAxisOf d
    refine ⟨fun e => hadj.ne ((hf c).unique_left hp ((show f c = f d from e).symm ▸ hf d)), _, _,
      himage c (f c) γ (hf c) hγ, himage d (f d) δ (hf d) hδ,
      hp.disjoint_image_axisSet hγ.hyperbolic fun j hj => ⟨fun hx => ?_, fun hc => ?_⟩⟩
    · exact ((axisGraph_adj_iff hδ hγ).1 hadj.symm).2 j hj hx.symm
    · obtain ⟨h₁, e₁⟩ := (isAxisOf_iff hγ).2 ⟨hδ.1, j, hj, hc⟩
      obtain ⟨h₂, e₂⟩ := hδ
      exact hadj.ne (e₁.symm.trans e₂)

end Published2.Links.Surface
