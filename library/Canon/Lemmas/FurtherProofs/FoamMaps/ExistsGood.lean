/-
Good perturbations on the cobordisms of foams.
-/
import Canon.Lemmas.InstantonFloer.Webs.StandardPosition
import Canon.Lemmas.FurtherProofs.FoamMaps.ConePerturbations
import Canon.Lemmas.FurtherProofs.Orbifold.Official.FoamPoints
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.FoamPoint
import Canon.Lemmas.FurtherProofs.Orbifold.TetrahedralEnd.Link
import Canon.Lemmas.FurtherProofs.WebHomology.FiniteClasses
import Canon.Lemmas.FurtherProofs.WebHomology.TwinRegion

/-!
# Good perturbations on the cobordisms of foams

The orbifold of a foam is a cone near its tetrahedral points and has no other points of this kind.
So its cobordism has perturbations on the ends which make all moduli spaces of dimension at most one
regular, and they may begin as late as one likes.

## Main result

* `FurtherProofs.FoamMaps.exists_isGoodUpTo`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonWeb FoamBifolds FurtherProofs.Orbifold FurtherProofs.Orbifold.Official

noncomputable section

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one TetrahedralEnd.action

/-- **Good perturbations on the cobordism of a foam** begin as late as one likes. -/
theorem exists_isGoodUpTo (X : FoamCobordism F a b ρ) (hρ : IsBallPath F a.radius b.radius ρ)
    (hX : ∀ i, Convex ℝ (X.atlas.domain i)) (hX' : IsFoamMetric X.metric) (r : ℝ) :
    ∃ (p : CollarPerturbation a.data.atlas (markedBall a.radius) (hopfArc a.radius))
      (q : CollarPerturbation b.data.atlas (markedBall b.radius) (hopfArc b.radius)),
      (∀ s ≤ r, p.cutoff s = 0 ∧ p.bump s = 0 ∧ q.cutoff s = 0 ∧ q.bump s = 0) ∧
        (X.perturb p q).IsGoodUpTo 1 := by
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  have := WebHomology.finite_criticalClass a
  have := WebHomology.finite_criticalClass b
  have := (StandardPosition.finite_tetrahedralPoints F).to_subtype
  let q (z : F.tetrahedralPoints) : Bifold X.atlas := toCylinder z.1
  borelize StatementNotions.Berger.S3
  have h := TetrahedralEnd.isFiniteQuotient_sphere_orbits
  have := h.continuousConstSMul
  choose k R _ hk using fun z : F.tetrahedralPoints =>
    TetrahedralEnd.exists_forall_isConeAt X.metric X.isOriented hX h (x := q z)
      (hX'.2 z.1 z.2) Filter.univ_mem
  refine CylinderCobordism.exists_isGoodUpTo_of_isConeAt (X := X) (hb := b.data.convex_domain)
    (hX := hX) (q := q) (fun z w e => Subtype.ext (injective_toCylinder e))
    (fun z => Ioo_subset_Icc_self z.2.2.1)
    (fun y hy => hasOrderAt_four hρ fun z hz e => hy ⟨⟨z, hz⟩, e⟩)
    (fun x hx => not_isClopenOnStrata hρ fun z hz e => hx ⟨⟨z, hz⟩, e⟩)
    (N₀ := TetrahedralEnd.slice h) rfl (TetrahedralEnd.isRegularModTwo h) (k := k) (r := R)
    (fun hB _ _ _ _ hT hG i => hk i hB hT hG) (fun hs =>
      @WebHomology.exists_twinRegion (borel _) (@BorelSpace.mk _ _ (borel _) rfl) _ a _ hs) r

end FurtherProofs.FoamMaps
