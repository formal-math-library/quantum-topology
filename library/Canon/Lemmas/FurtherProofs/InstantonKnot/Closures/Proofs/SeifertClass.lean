/-
The classes of the capped Seifert surfaces of two closures of one knot.
-/
import Canon.Lemmas.ComplementaryLemmas.PreferredClosure.General.CappedClass
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Capping
import Canon.Lemmas.Supplements.SeifertMap.Closed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.KnotExteriors
import Canon.Sutured.KnotClosure

/-!
# The class of the Seifert surface on the exterior

The exteriors of two closures of one knot are diffeomorphic, by a diffeomorphism that is homotopic
to the identity in the complement of the knot.  So the capped Seifert surfaces of the closures have
one class on the exterior if the Seifert surfaces are the same.  In the 3-sphere they always have.

## Main definition

* `InstantonKnot.SameSeifertClass`: the capped Seifert surfaces have one class on the exterior.

## Main results

* `InstantonKnot.sameSeifertClass_of_seifertSurface_eq`: closures with one Seifert surface.
* `InstantonKnot.sameSeifertClass_sphere`: closures of a knot in the 3-sphere.
-/

open scoped Manifold ContDiff
open Set Topology Sutured

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] [T2Space Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}

/-- The capped Seifert surfaces of two closures of a knot have one class on the exterior, for some
diffeomorphism of the two exteriors as sutured manifolds. -/
def SameSeifertClass (G G' : KnotClosure K oZ) : Prop :=
  ∃ (μ : G.M ≃ₜ G'.M) (e : Fin G.sutures.numAnnuli ≃ Fin G'.sutures.numAnnuli),
    IsSuturedDiffeo G.sutures G'.sutures μ e ∧ SameClassOn univ (G.cappedDual ∘ G.closure.inclM)
      ((G'.cappedDual ∘ G'.closure.inclM) ∘ μ)

/-- **Closures with one Seifert surface** have capped Seifert surfaces of one class on the
exterior. -/
theorem sameSeifertClass_of_seifertSurface_eq [CompactSpace Z]
    [Fact (∃ F, Knot.IsSeifertSurface K F)] {G G' : KnotClosure K oZ}
    (h : G.seifertSurface = G'.seifertSurface) : SameSeifertClass G G' := by
  obtain ⟨T₀, -, ⟨hr, -⟩, ⟨⟨-, hF⟩, -⟩, -⟩ := id G.isSeifertCapping
  obtain ⟨-, hj, -⟩ := id G.isKnotExterior
  obtain ⟨T, δ, θ, hT, hδ, hδ1, hθ, hn, hθF, -, hθT⟩ :=
    Supplements.SeifertMap.exists_seifertMap oZ hF
  have h1 := GaugeAnalysis.turnsPositively_of_seifertMap (Subtype.val : T.exterior → Z) hδ hδ1 hθT
  obtain ⟨μ, e, Ξ, hμ, -, -, hμΞ, f, hf, hh⟩ :=
    exists_isSuturedDiffeo G.isKnotExterior G'.isKnotExterior
  have h2 := ComplementaryLemmas.PreferredClosure.sameClassOn_inclM G.isSeifertCapping hθ.continuousOn hn
    hθF hT h1
  have h3 := ComplementaryLemmas.PreferredClosure.sameClassOn_inclM G'.isSeifertCapping hθ.continuousOn hn
    (h ▸ hθF) hT h1
  let J : C(G.M, K.complement) := ⟨fun x => ⟨G.inclusion x,
    T₀.exterior_subset_coe_complement (hr ▸ mem_range_self x)⟩, hj.continuous.subtype_mk _⟩
  have h4 := SameClassOn.of_homotopic (hh.comp (.refl J))
    (θ := fun x : K.complement => θ x) (continuousOn_iff_continuous_domRestrict.1 hθ.continuousOn)
    fun x => hn x x.2
  refine ⟨μ, e, hμ, h2.trans (h4.symm.trans (((h3.comp μ.continuous.continuousOn
    (mapsTo_univ _ _)).symm).congr (fun x _ => ?_) fun _ _ => rfl))⟩
  exact congrArg θ ((hμΞ x).trans (hf (J x)).symm)

/-- In the 3-sphere the capped Seifert surfaces of two closures of a knot always have one class on
the exterior. -/
theorem sameSeifertClass_sphere
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (G G' : KnotClosure K) : SameSeifertClass G G' := by
  obtain ⟨T, _, -, -, -, -, ha, hT, hg, -⟩ :=
    exists_isCappedFibre_of_isSeifertCapping G.isSeifertCapping
  obtain ⟨T', _, -, -, -, -, ha', hT', hg', -⟩ :=
    exists_isCappedFibre_of_isSeifertCapping G'.isSeifertCapping
  obtain ⟨μ, e, Ξ, hμ, hΞ, hK, hμΞ, -⟩ :=
    exists_isSuturedDiffeo G.isKnotExterior G'.isKnotExterior
  exact ⟨μ, e, hμ, sameClassOn_comp_of_turnsPositively hΞ hK hμΞ ha'.isEmbedding_incl hT hT'
    ha.range_incl ha'.range_incl (ha.isCircleMap.1.continuous.comp G.closure.inclM.continuous)
    (fun _ => ha.isCircleMap.2 _) (ha'.isCircleMap.1.continuous.comp G'.closure.inclM.continuous)
    (fun _ => ha'.isCircleMap.2 _) hg hg'⟩

end FurtherProofs.InstantonKnot
