/-
Integration over the flat bundles on a bordism in two steps: first with given restrictions to both
ends, then over the restriction to the incoming end.
-/
import Canon.Lemmas.Bordism.GluingBundleIntegral
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.BundleIntegralSum
import Canon.Lemmas.FiniteGauge.RestrictionIntegral
import Canon.Lemmas.Links2.Proofs.FiniteGauge.BoundaryField

/-!
# Integration over the restriction to the incoming end

The integral over the flat bundles on a bordism with a given restriction to the outgoing end is an
integral over the flat bundles of the incoming end: for each of them, integrate over the bundles on
the bordism with the given restrictions to both ends.

## Main results

* `Published2.Links.FiniteGauge.bundleIntegral_outEnd_eq`: the integral in two steps.
-/

open AlgebraicTopology BordismB FiniteGauge Function MulAction
open Published2.Bordism (boundaryInclusion)
open scoped Manifold

noncomputable section

namespace Published2.Links.FiniteGauge

variable {G : Type} [Group G] {d : ℕ} {M N : ClosedOrientedManifold d} (V : BordismB M N)

/-- The restriction to both ends is given by the restrictions to the two ends. -/
theorem comap_ends_eq_sum_iff {ρ : PathTransport V.carrier G} {τ : PathTransport M.carrier G}
    {τ' : PathTransport N.carrier G} :
    ρ.comap (boundaryInclusion V) = PathTransport.sum τ τ' ↔
      ρ.comap V.inEnd = τ ∧ ρ.comap V.outEnd = τ' := by
  rw [PathTransport.eq_sum_comap (ρ.comap (boundaryInclusion V)), PathTransport.sum_eq_sum_iff]
  exact Iff.rfl

/-- The images of the two ends are disjoint. -/
theorem inEnd_ne_outEnd (x : M.carrier) (z : N.carrier) : V.inEnd x ≠ V.outEnd z := fun h =>
  Set.disjoint_left.1 V.disjoint_range ⟨_, h⟩ ⟨_, rfl⟩

/-- The restriction of gauge transformations, `1` on the outgoing end, to the incoming end. -/
def gaugeInEnd (G : Type) [Group G] :
    gaugeSubgroup G (Set.range V.outEnd) →* gaugeSubgroup G (∅ : Set M.carrier) :=
  (gaugeComp G V.inEnd).comp (gaugeIncl G (Set.range V.outEnd))

/-- Every gauge transformation of the incoming end extends to one that is `1` on the outgoing
end. -/
theorem gaugeInEnd_surjective : Surjective (gaugeInEnd V G) := fun h =>
  ⟨⟨extend V.inEnd (h : M.carrier → G) 1, by
    rintro _ ⟨z, rfl⟩
    exact extend_apply' _ _ _ fun ⟨x, hx⟩ => inEnd_ne_outEnd V x z hx⟩,
    Subtype.ext (funext fun x => Injective.extend_apply
      (fun _ _ h => (Prod.mk.inj (V.injective_inCollar h)).2) _ _ x)⟩

/-- The gauge transformations that are `1` on the outgoing end. -/
theorem gaugeSubgroup_ends_le :
    gaugeSubgroup G (Set.range (boundaryInclusion V)) ≤ gaugeSubgroup G (Set.range V.outEnd) :=
  fun _ hk _ ⟨z, hz⟩ => hk _ ⟨Sum.inr z, hz⟩

/-- The gauge transformations that are `1` on both ends are those with trivial restriction to the
incoming end. -/
theorem range_inclusion_gaugeSubgroup_ends :
    (Subgroup.inclusion (gaugeSubgroup_ends_le (G := G) V)).range = (gaugeInEnd V G).ker := by
  ext k
  rw [MonoidHom.mem_ker]
  constructor
  · rintro ⟨k, rfl⟩
    exact Subtype.ext (funext fun x => k.2 _ ⟨Sum.inl x, rfl⟩)
  · intro hk
    refine ⟨⟨k, ?_⟩, rfl⟩
    rintro _ ⟨x | z, rfl⟩
    · exact congrFun (congrArg Subtype.val hk) x
    · exact k.2 _ ⟨z, rfl⟩

/-- **Integration over the restriction to the incoming end.** -/
theorem bundleIntegral_outEnd_eq [Finite G] (τ' : PathTransport N.carrier G)
    (F : PathTransport V.carrier G → ℂ)
    (hF : ∀ (ρ : PathTransport V.carrier G) (k : V.carrier → G), ρ.comap V.outEnd = τ' →
      (∀ z, k (V.outEnd z) = 1) → F (ρ.gauge k) = F ρ) :
    bundleIntegral (Set.range V.outEnd) {ρ | ρ.comap V.outEnd = τ'} F =
      bundleIntegral ∅ Set.univ fun τ : PathTransport M.carrier G =>
        bundleIntegral (Set.range (boundaryInclusion V))
          {ρ | ρ.comap (boundaryInclusion V) = PathTransport.sum τ τ'} F := by
  have : LocallyPathConnectedSpace M.carrier :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) M.carrier
  have hactV := coe_restriction_smul (G := G) V.outEnd τ'
  have hactM := coe_univ_smul (G := G) (X := M.carrier)
  have hact₁ := fun b : (Set.univ : Set (PathTransport M.carrier G)) =>
    coe_restriction_smul (G := G) (boundaryInclusion V) (PathTransport.sum b.1 τ')
  rw [bundleIntegral_eq_finsum_orbit hactV, bundleIntegral_eq_finsum_orbit hactM]
  have hin := fun b : (Set.univ : Set (PathTransport M.carrier G)) =>
    bundleIntegral_eq_finsum_orbit (hact₁ b) F
  simp only [hin]
  have : Finite (orbitRel.Quotient (gaugeSubgroup G (Set.range V.outEnd))
      {ρ : PathTransport V.carrier G | ρ.comap V.outEnd = τ'}) :=
    have := V.finite_quotient_gaugeSetoid_outEnd (G := G) τ'
    Finite.of_equiv _ (gaugeOrbitEquiv hactV)
  let π : {ρ : PathTransport V.carrier G | ρ.comap V.outEnd = τ'} →
      (Set.univ : Set (PathTransport M.carrier G)) := fun ρ => ⟨ρ.1.comap V.inEnd, Set.mem_univ _⟩
  let glue : ∀ b : (Set.univ : Set (PathTransport M.carrier G)),
      {ρ : PathTransport V.carrier G | ρ.comap (boundaryInclusion V) = PathTransport.sum b.1 τ'} ≃
        {a : {ρ : PathTransport V.carrier G | ρ.comap V.outEnd = τ'} // π a = b} := fun b =>
    { toFun := fun ρ => ⟨⟨ρ.1, ((comap_ends_eq_sum_iff V).1 ρ.2).2⟩,
        Subtype.ext ((comap_ends_eq_sum_iff V).1 ρ.2).1⟩
      invFun := fun a => ⟨a.1.1, (comap_ends_eq_sum_iff V).2 ⟨congrArg Subtype.val a.2, a.1.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact finsum_orbit_fubini ℂ (Subgroup.inclusion (gaugeSubgroup_ends_le V)) (gaugeInEnd V G)
    (Subgroup.inclusion_injective _) (gaugeInEnd_surjective V)
    (range_inclusion_gaugeSubgroup_ends V) π
    (fun _ _ => rfl) glue (fun _ _ _ => rfl)
    (fun a => have := V.finite_gauge_stabilizer (G := G) (Set.range V.outEnd) a.1
      Finite.of_equiv _ (gaugeStabilizerEquiv hactV a).symm)
    (fun b => have := FiniteGauge.finite_gauge_stabilizer (G := G) (∅ : Set M.carrier) b.1
      Finite.of_equiv _ (gaugeStabilizerEquiv hactM b).symm)
    (fun ρ => F ρ.1) (fun g a => hF a.1 _ a.2 fun z => g⁻¹.2 _ ⟨z, rfl⟩)
    (gaugeOrbitRep hactV) (mk_gaugeOrbitRep hactV) (gaugeOrbitRep hactM) (mk_gaugeOrbitRep hactM)
    (fun b => gaugeOrbitRep (hact₁ b)) (fun b => mk_gaugeOrbitRep (hact₁ b))

end Published2.Links.FiniteGauge
