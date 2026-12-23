/-
The maps of foams for two good data are homotopic.
-/
import Canon.Lemmas.FurtherProofs.FoamMaps.ConicalFoam
import Canon.Lemmas.FurtherProofs.WebHomology.FiniteClasses
import Canon.Lemmas.FurtherProofs.WebHomology.SharpIrreducible
import Canon.Lemmas.FurtherProofs.Webs.ConicalHomotopy

/-!
# The homotopy law for the maps of foams

Two good data on the cobordism of a foam have the same bifold off the tetrahedral points.  Then
their maps of chains are homotopic.

## Main result

* `FurtherProofs.FoamMaps.FoamCobordism.IsGood.exists_homotopy`: **the homotopy law**.
-/

open scoped Manifold Quaternion
open Set InstantonWeb FoamBifolds FurtherProofs.Orbifold FurtherProofs.Orbifold.OrbifoldSpace

namespace FurtherProofs.FoamMaps

variable {K₀ K₁ : Web} {F : Foam K₀ K₁} {a : SharpData K₀} {b : SharpData K₁} {ρ : ℝ → ℝ}
  {X Y : FoamCobordism F a b ρ}

attribute [local instance] borel Quaternion.fact_finrank_eq_three_add_one TetrahedralEnd.action

local instance : BorelSpace ℍ[ℝ] := ⟨rfl⟩

/-- At a tetrahedral point all axes of the charts of a good bifold vanish. -/
private theorem FoamCobordism.IsGood.exists_axes_eq_univ (hX : X.IsGood) {q : SpaceTime}
    (hq : q ∈ F.tetrahedralPoints) : ∃ i, X.atlas.axes i = Finset.univ ∧ 0 ∈ X.atlas.domain i ∧
      X.atlas.chart i 0 = toCylinder q := by
  obtain ⟨i, x, hx, hxq⟩ := X.atlas.exists_chart (toCylinder q)
  obtain ⟨rfl, hi, -⟩ := (hX.isFoamMetric.2 q hq).exists_flatChart hx hxq
  exact ⟨i, hi, hx, hxq⟩

/-- **The homotopy law** for good data on a foam whose bifolds are the same off the tetrahedral
points. -/
theorem FoamCobordism.IsGood.exists_homotopy (hX : X.IsGood) (hY : Y.IsGood)
    (hρ : IsBallPath F a.radius b.radius ρ)
    (h : ∀ p, p ∉ toCylinder '' F.tetrahedralPoints → X.atlas.IsIsoAt Y.atlas id p) :
    ∃ H, X.chainMap + Y.chainMap = H ∘ₗ a.data.differential + b.data.differential ∘ₗ H := by
  have : ConnectedSpace ThreeSphere := Manifold.connectedSpace_sphere 3
  have hF := StandardPosition.finite_tetrahedralPoints F
  have := hF.fintype
  have := WebHomology.finite_criticalClass a
  have := WebHomology.finite_criticalClass b
  have := TetrahedralEnd.isFiniteQuotient_sphere_orbits.continuousConstSMul
  have : SimplyConnectedSpace (Cover (𝓡 3) tetrahedralLink.datum.Slice) :=
    Quaternion.simplyConnectedSpace_sphere
  obtain ⟨c, r, O, h1⟩ := X.exists_isConical hρ hX.convex hX.isFoamMetric isClosed_empty
    (empty_disjoint _)
  obtain ⟨c', r', O', h2⟩ := Y.exists_isConical hρ hY.convex hY.isFoamMetric isClosed_empty
    (empty_disjoint _)
  have hz (p : CylinderSpace) : (¬∀ z : F.tetrahedralPoints, p ≠ toCylinder z) ↔
      p ∈ toCylinder '' F.tetrahedralPoints := by
    simp only [not_forall, not_not, Subtype.exists, exists_prop, mem_image, eq_comm]
  have hO (p : CylinderSpace) : p ∉ O ↔ p ∈ toCylinder '' F.tetrahedralPoints :=
    (not_congr (h1.mem_iff p)).trans (hz p)
  have hO' (p : CylinderSpace) : p ∉ O' ↔ p ∈ toCylinder '' F.tetrahedralPoints :=
    (not_congr (h2.mem_iff p)).trans (hz p)
  have ht {p : CylinderSpace} (hp : p ∈ toCylinder '' F.tetrahedralPoints) :
      0 ≤ p.1 ∧ p.1 ≤ 1 := by
    obtain ⟨q, hq, rfl⟩ := hp
    exact ⟨hq.2.1.1.le, hq.2.1.2.le⟩
  refine h1.exists_homotopy_chainMap h2 TetrahedralEnd.isFiniteQuotient_sphere_orbits.isUniformized
    isSlight_tetrahedralLink (WebHomology.isFree_data a) (WebHomology.isFree_data b)
    (fun I hI k hk => hX.isGoodUpTo I hI k (hk.trans zero_le_one))
    (fun I hI k hk => hY.isGoodUpTo I hI k (hk.trans zero_le_one)) a.data.convex_domain
    b.data.convex_domain (fun _ => rfl) (fun hα hβ c hcα hcβ => ?_) fun hα hβ d hdα hdβ => ?_
  · exact CylinderCobordism.exists_arePartners _ _ _ _ ((hF.image _).subset fun p => (hO' p).1)
      (fun p hp => ht ((hO' p).1 hp)) (fun p hp => h p fun h => (hO' p).2 h hp)
      (fun p hp => have ⟨q, hq, e⟩ := (hO' p).1 hp; e ▸ hX.exists_axes_eq_univ hq)
      (fun p hp => have ⟨q, hq, e⟩ := (hO' p).1 hp; e ▸ hY.exists_axes_eq_univ hq) hα hβ hcα hcβ
  · obtain ⟨c, hc⟩ := CylinderCobordism.exists_arePartners a.data.convex_domain b.data.convex_domain
      hY.convex hX.convex ((hF.image _).subset fun p => (hO p).1) (fun p hp => ht ((hO p).1 hp))
      (fun p hp => (h p fun h => (hO p).2 h hp).symm (.of_forall fun _ => rfl))
      (fun p hp => have ⟨q, hq, e⟩ := (hO p).1 hp; e ▸ hY.exists_axes_eq_univ hq)
      (fun p hp => have ⟨q, hq, e⟩ := (hO p).1 hp; e ▸ hX.exists_axes_eq_univ hq) hα hβ hdα hdβ
    exact ⟨c, hc.symm (Set.ext fun p => not_iff_not.1 ((hO' p).trans (hO p).symm))⟩

end FurtherProofs.FoamMaps
