/-
A bidisc with a positive local sign is positively embedded.
-/
import Canon.Lemmas.AlgebraicTopology.RelChainClassMap
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.FurtherNotions.TransverseCount.BoxValue
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Published3.Manifold.TopologicalOrientation

/-!
# Positive bidiscs

An embedding of the bidisc in a smooth manifold of dimension four that has the local sign `1` is
positive for the orientation of the interior on chains.

## Main result

* `TransverseCount.isPositiveBidisc_of_hasLocalSign`
-/

open AlgebraicTopology FloerTheory.NegativeDefinite.TraceSquare Metric Set Module
open Manifold.FlatTorus (cubeCentre)
open TopManifold (manifoldInterior)

noncomputable section

namespace TransverseCount

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {oM : Manifold.Orientation I M}

/-- The box of a bidisc with the local sign `1` represents the orientation along the middle disc. -/
theorem isLocalCycleAt_boxChain_of_hasLocalSign [T2Space M] {e : C(↥fullHandle, M)}
    (he : Function.Injective e) (hopen : ∀ U : Set (Plane × Plane), IsOpen U →
      U ⊆ ball 0 1 ×ˢ ball 0 1 → IsOpen (e '' (Subtype.val ⁻¹' U)))
    {E : EuclideanSpace ℝ (Fin 4) → M} (hE : ∀ q : ↥fullHandle, E (planes.symm q) = e q)
    (hs : ∀ x, planes x ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 → oM.HasLocalSign E x 1)
    (hi : ∀ q : ↥fullHandle, (q : Plane × Plane) ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 →
      I.IsInteriorPoint (e q))
    {r : ℝ} (hr : r ∈ Ioo (3 / 4 : ℝ) 1) {q : ↥fullHandle} (hq : (q : Plane × Plane).1 = 0)
    (hqr : ‖(q : Plane × Plane).2‖ < r) :
    Manifold.IsLocalCycleAt oM (boxChain (e.comp (boxMap hr))) (e q) := by
  obtain ⟨Ω, hΩ, hΩc, hΩe, hcentre, hmid, hbd⟩ := exists_boxRegion hr he hopen (Z := univ)
    (O := univ) (fun _ _ => mem_univ _) fun _ _ => mem_univ _
  have hbd' : singularChainBoundary M 4 (boxChain (e.comp (boxMap hr))) ∈
      singularChainsIn M Ωᶜ 3 :=
    sup_le (singularChainsIn_mono inter_subset_right _) (singularChainsIn_mono inter_subset_right _)
      hbd
  have hΩi : ∀ y ∈ Ω, I.IsInteriorPoint y := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := hΩe hy
    exact hi p hp
  have h := isLocalCycleAt_boxChain_boxMap hr he hE hs
  rw [one_smul] at h
  exact h.of_isPreconnected finrank_euclideanSpace_fin hΩ hΩc hΩi hbd' hcentre (hmid q hq hqr)

/-- The inclusion of the interior. -/
def interiorInclusion (M : Type) [TopologicalSpace M] : C(↥(manifoldInterior (2 + 2) M), M) :=
  ⟨Subtype.val, continuous_subtype_val⟩

variable {o : TopManifold.Orientation (2 + 2) M}
  {O : singularChain ↥(manifoldInterior (2 + 2) M) (2 + 2) → ↥(manifoldInterior (2 + 2) M) → Prop}

/-- A chain of the interior that represents the orientation of the tangent spaces represents the
topological orientation that belongs to it. -/
theorem apply_of_isLocalCycleAt (hM : TopManifold.IsTopologicalManifold (2 + 2) M)
    (ho : Published3.IsTopologicalOrientation oM o)
    (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (2 + 2) z ∈
        singularChainsIn ↥(manifoldInterior (2 + 2) M) {p}ᶜ (2 + 2 - 1) ∧
      relChainClass {p}ᶜ (2 + 2) z = (o.toFun p).val)
    {z : singularChain ↥(manifoldInterior (2 + 2) M) (2 + 2)} {p : ↥(manifoldInterior (2 + 2) M)}
    (hp : I.IsInteriorPoint (p : M))
    (h : Manifold.IsLocalCycleAt oM (singularChainPush (2 + 2) (interiorInclusion M) z) p) :
    O z p := by
  have := hM.2.1
  obtain ⟨z', hz', e⟩ := ho p
  have hm : MapsTo (interiorInclusion M) {p}ᶜ {(p : M)}ᶜ := fun _ hy h => hy (Subtype.ext h)
  have hz : singularChainBoundary _ (2 + 2) z ∈ singularChainsIn _ {p}ᶜ (2 + 2 - 1) := by
    have h1 := Published3.singularChainBoundary_mem_of_isLocalCycleAt finrank_euclideanSpace_fin h
    rw [singularChainBoundary_singularChainPush] at h1
    refine mem_singularChainsIn_of_singularChainPush_mem Subtype.val_injective
      (singularChainsIn_mono ?_ _ (mem_singularChainsIn_inter h1
        (singularChainPush_mem_singularChainsIn_of_forall _ _ (fun y => mem_range_self y) _)))
    rintro _ ⟨hy, y, rfl⟩
    exact ⟨y, fun h => hy (congrArg Subtype.val h), rfl⟩
  refine (hOo z p).2 ⟨hz, (homologyAlong.bijective_map ℤ Subtype.val
    hM.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal p (2 + 2)).1 ?_⟩
  exact (map_relChainClass (interiorInclusion M) hm hz).trans
    ((Published3.relChainClass_eq_of_isLocalCycleAt finrank_euclideanSpace_fin hp h hz').trans e)

/-- **Positive bidiscs.**  An embedding of the bidisc in the interior with the local sign `1` is
positive. -/
theorem isPositiveBidisc_of_hasLocalSign (hM : TopManifold.IsTopologicalManifold (2 + 2) M)
    (ho : Published3.IsTopologicalOrientation oM o)
    (hOo : ∀ z p, O z p ↔ singularChainBoundary _ (2 + 2) z ∈
        singularChainsIn ↥(manifoldInterior (2 + 2) M) {p}ᶜ (2 + 2 - 1) ∧
      relChainClass {p}ᶜ (2 + 2) z = (o.toFun p).val)
    {e : C(↥fullHandle, ↥(manifoldInterior (2 + 2) M))} (he : Function.Injective e)
    (hopen : ∀ U : Set (Plane × Plane), IsOpen U → U ⊆ ball 0 1 ×ˢ ball 0 1 →
      IsOpen ((fun q => (e q : M)) '' (Subtype.val ⁻¹' U)))
    {E : EuclideanSpace ℝ (Fin 4) → M} (hE : ∀ q : ↥fullHandle, E (planes.symm q) = e q)
    (hs : ∀ x, planes x ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 → oM.HasLocalSign E x 1)
    (hi : ∀ q : ↥fullHandle, (q : Plane × Plane) ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 →
      I.IsInteriorPoint (e q : M)) : IsPositiveBidisc O e := by
  have := hM.2.1
  refine ⟨he, fun U hU hUb => ?_, fun {r} hr q hq hqr => ?_⟩
  · have h := (hopen U hU hUb).preimage (interiorInclusion M).continuous
    rwa [show (fun q => (e q : M)) '' (Subtype.val ⁻¹' U) =
        interiorInclusion M '' (e '' (Subtype.val ⁻¹' U)) from (image_image _ _ _).symm,
      preimage_image_eq (f := interiorInclusion M) _ Subtype.val_injective] at h
  · have h := isLocalCycleAt_boxChain_of_hasLocalSign (e := (interiorInclusion M).comp e)
      (Subtype.val_injective.comp he) hopen hE hs hi hr hq hqr
    refine apply_of_isLocalCycleAt hM ho hOo (hi q ?_) ?_
    · rw [← Prod.mk.eta (p := (q : Plane × Plane)), hq]
      exact ⟨mem_ball_self one_pos, mem_ball_zero_iff.2 (hqr.trans hr.2)⟩
    · rw [Manifold.singularChainPush_boxChain]
      exact h

end TransverseCount
