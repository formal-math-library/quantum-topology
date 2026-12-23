/-
The map of the cylinder of a web.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ExistsGood
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible
import Canon.Lemmas.FurtherProofs.Webs.IdentityLaw
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData

/-!
# Data on the cylinder of a web

The cobordism of the cylinder of a web has good data whose map of chains is homotopic to the
identity: those of the product with good perturbations on the ends.

## Main result

* `FurtherProofs.FoamMaps.exists_unit`
-/

open scoped Manifold ContDiff
open Set InstantonWeb FoamBifolds FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open GaugeAnalysis.WebProductCylinder StatementNotions.ConicalBifold

noncomputable section

namespace FurtherProofs.FoamMaps

/-- **The cylinder of a web** has good data which give the identity up to homotopy. -/
theorem exists_unit {K : Web} (a : SharpData K) :
    ∃ (ρ : ℝ → ℝ) (P : FoamCobordism (Foam.cylinder K) a a ρ),
      IsBallPath (Foam.cylinder K) a.radius a.radius ρ ∧ P.IsGood ∧
        ∃ H, P.chainMap + .id = H ∘ₗ a.data.differential + a.data.differential ∘ₗ H := by
  have hρ : IsBallPath (Foam.cylinder K) a.radius a.radius fun _ => a.radius :=
    ⟨contDiff_const, fun _ => a.ball.2.1, fun _ _ => rfl, fun _ _ => rfl, fun t x hx hx' =>
      disjoint_left.1 a.ball.2.2 ⟨x, hx.2, rfl⟩ hx'⟩
  have h0 : ∀ q, q ∉ (Foam.cylinder K).tetrahedralPoints :=
    eq_empty_iff_forall_notMem.1 (tetrahedralPoints_cylinder K)
  have key : ∀ S₄ U₄ w₄ : Set (ℝ × ThreeSphere), S₄ = univ ×ˢ sharpSet K a.radius →
      U₄ = univ ×ˢ markedBall a.radius → w₄ = univ ×ˢ hopfArc a.radius →
      (∀ A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × ThreeSphere) S₄,
        HasIndexStep 2 𝓘(ℝ, Coord 4) (Bifold A)) →
      ∃ X : CylinderCobordism a.data.metric a.data.perturbation a.data.metric a.data.perturbation
        S₄ U₄ w₄, (∀ i, Convex ℝ (X.atlas.domain i)) ∧ (∀ p ∈ S₄, X.atlas.IsConicalAt p) ∧
          ∀ p q : CollarPerturbation a.data.atlas (markedBall a.radius) (hopfArc a.radius),
            (X.perturb p q).IsGoodUpTo 1 → ∃ H, (X.perturb p q).chainMap + .id =
              H ∘ₗ a.data.differential + a.data.differential ∘ₗ H := by
    rintro _ _ _ rfl rfl rfl h
    have : ConnectedSpace ThreeSphere :=
      Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    have := WebHomology.finite_criticalClass a
    exact ⟨a.data.product ⟨endPerturbation _ _ _, 1, one_pos⟩ ⟨endPerturbation _ _ _, 1, one_pos⟩,
      CylinderCobordism.convex_domain _, fun p hp => isConicalAt_atlas (a.orientedData.2.2 _ hp.2),
      fun p q hg => FloerData.exists_homotopy_chainMap_product a.data.convex_domain
        (WebHomology.isFree_data a) (l := p) (r := q) hg (h _)⟩
  obtain ⟨X, h1, h2, h3⟩ := key _ _ _ (foamSharpSet_cylinder K a.radius)
    (Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ :
      markedTube (fun _ => a.radius) = univ ×ˢ markedBall a.radius)
    (Set.ext fun _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩ :
      hopfBand (fun _ => a.radius) = univ ×ˢ hopfArc a.radius)
    fun A => ⟨by norm_num, fun y => hasOrderAt_four hρ fun q hq => (h0 q hq).elim⟩
  have h4 : IsFoamMetric X.metric := ⟨fun p hp _ => h2 p hp, fun q hq => (h0 q hq).elim⟩
  obtain ⟨p, q, -, h5⟩ := exists_isGoodUpTo X hρ h1 h4 0
  exact ⟨_, X.perturb p q, hρ, ⟨h1, h4, h5⟩, h3 p q h5⟩

end FurtherProofs.FoamMaps
