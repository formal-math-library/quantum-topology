/-
The components of a glued curve on which its map is constant.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GluedMap
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Retraction.Identity
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable

/-!
# Stability of a glued map

The components on which the map of a glued curve is constant are those of the two parts, with the
same branches of nodes.  So a glued map is stable if and only if its two parts are.

## Main results

* `GromovWitten.IsGlued.stable_iff`
-/

open Function Set OnePoint Manifold Filter Topology StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

/-- A holomorphic map is constant on a component if it is so near one point. -/
theorem forall_mem_connectedComponent_iff {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {f : X → Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (x : X) :
    (∀ y ∈ connectedComponent x, f y = f x) ↔ ∀ᶠ y in 𝓝 x, f y = f x := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  exact ⟨fun h => eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent) h,
    fun h y hy => apply_eq_of_eventuallyEq hf mdifferentiable_const h hy⟩

variable {n : ℕ} {μ : Fin n → ℕ} {C : NodalCurve 0} {f : C.carrier → OnePoint ℂ} {P Q : PolarMap μ}
  {R : ℝ} {D : Fin n → ℂ → P.curve.carrier} {E : Fin n → ℂ → Q.curve.carrier}
  {j : P.curve.carrier → C.carrier} {k : Q.curve.carrier → C.carrier}

/-- A polar map is not constant near a point over the outside of a circle. -/
theorem PolarMap.IsRoots.not_eventually_eq (hR : 1 < R) (hD : P.IsRoots R D) {x : P.curve.carrier}
    (h : sphereInv (P.toFun x) ∈ sphereDisc R) : ¬ ∀ᶠ y in 𝓝 x, P.toFun y = P.toFun x := by
  intro hx
  obtain ⟨i, u, hu, rfl⟩ := hD.exists_apply_eq x h
  have h1 : ∀ᶠ v in 𝓝 u, v ^ μ i = u ^ μ i := by
    filter_upwards [(hD.isLocalDiffeomorphAt i u hu).contMDiffAt.continuousAt.eventually hx,
      (isOpen_rootDisc _ _).mem_nhds hu] with v hv hv'
    rw [hD.toFun_apply i v hv', hD.toFun_apply i u hu] at hv
    exact OnePoint.coe_injective (sphereInvHomeomorph.injective hv)
  refine infinite_of_mem_nhds u h1
    ((Polynomial.nthRoots (μ i) (u ^ μ i)).toFinset.finite_toSet.subset fun v hv => ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_nthRoots (hD.pos hR i)]
  exact hv

/-- The left part of a glued curve is embedded as an open set. -/
theorem IsGlued.map_nhds (h : IsGlued f P Q R D E j k) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) : map j (𝓝 x) = 𝓝 (j x) := by
  have h1 : IsLocalDiffeomorphOn 𝓘(ℂ) 𝓘(ℂ) ω j {x | P.toFun x ∈ sphereDisc R} :=
    fun x => h.isLocalDiffeomorphAt_left x x.2
  exact h1.isLocalHomeomorphOn.map_nhds_eq hx

/-- The branches of nodes on the left side of a glued curve are those of the left curve. -/
theorem IsGlued.apply_mem_branchSet_iff (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) {x : P.curve.carrier} (hx : P.toFun x ∈ sphereDisc R) :
    j x ∈ C.branchSet ↔ x ∈ P.curve.branchSet := by
  constructor
  · rw [NodalCurve.mem_branchSet_iff_exists_pair, h.nodePairs_eq]
    rintro ⟨_, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, hxz⟩
    · obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hxz
      have hyb := P.curve.mem_branchSet_iff_exists_pair.2 ⟨z, hz, hy⟩
      obtain ⟨p, rfl⟩ := hyb
      rw [← h.bijOn_left.injOn ((mem_sphereDisc_or hR _).resolve_right (hD.toFun_branch p)) hx hyx]
      exact mem_range_self p
    · obtain ⟨y, hy, hyx⟩ := Sym2.mem_map.1 hxz
      have hyb := Q.curve.mem_branchSet_iff_exists_pair.2 ⟨z, hz, hy⟩
      obtain ⟨p, rfl⟩ := hyb
      have h1 := hE.toFun_branch p
      rw [← h.apply_right _ ((mem_sphereDisc_or hR _).resolve_right h1), hyx, h.apply_left x hx]
        at h1
      exact absurd hx h1
  · rw [NodalCurve.mem_branchSet_iff_exists_pair, NodalCurve.mem_branchSet_iff_exists_pair]
    rintro ⟨z, hz, hxz⟩
    exact ⟨_, h.nodePairs_eq ▸ Or.inl ⟨z, hz, rfl⟩, Sym2.mem_map.2 ⟨x, hxz, rfl⟩⟩

/-- The map is constant on a component on the left side if and only if that of the left curve is. -/
theorem IsGlued.const_iff (hR : 1 < R) (h : IsGlued f P Q R D E j k) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) : (∀ y ∈ connectedComponent (j x), f y = f (j x)) ↔
      ∀ y ∈ connectedComponent x, P.toFun y = P.toFun x := by
  rw [forall_mem_connectedComponent_iff (h.mdifferentiable hR),
    forall_mem_connectedComponent_iff P.mdifferentiable, ← h.map_nhds hx, eventually_map]
  refine eventually_congr ?_
  filter_upwards [(P.isOpen_preimage R).mem_nhds hx] with y hy
  rw [h.apply_left y hy, h.apply_left x hx]

/-- A component on the left side on which the map is constant. -/
theorem IsGlued.image_connectedComponent (h : IsGlued f P Q R D E j k) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) (hc : ∀ y ∈ connectedComponent x, P.toFun y = P.toFun x) :
    j '' connectedComponent x = connectedComponent (j x) := by
  have := ChartedSpace.locallyConnectedSpace ℂ P.curve.carrier
  have hK : ∀ y ∈ connectedComponent x, P.toFun y ∈ sphereDisc R := fun y hy => hc y hy ▸ hx
  have hcont : ContinuousOn j (connectedComponent x) := fun y hy =>
    (h.isLocalDiffeomorphAt_left y (hK y hy)).contMDiffAt.continuousAt.continuousWithinAt
  have hmem : j x ∈ j '' connectedComponent x := mem_image_of_mem j mem_connectedComponent
  refine ((isPreconnected_connectedComponent.image j hcont).subset_connectedComponent hmem).antisymm
    (IsClopen.connectedComponent_subset ⟨?_, ?_⟩ hmem)
  · exact (isClosed_connectedComponent.isCompact.image_of_continuousOn hcont).isClosed
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [← h.map_nhds (hK y hy)]
    exact image_mem_map (isOpen_connectedComponent.mem_nhds hy)

/-- The genus of a component on the left side where the map is constant. -/
theorem IsGlued.genus_connectedComponent (h : IsGlued f P Q R D E j k) {x : P.curve.carrier}
    (hx : P.toFun x ∈ sphereDisc R) (hc : ∀ y ∈ connectedComponent x, P.toFun y = P.toFun x) :
    Surface.genus (connectedComponent (j x)) = Surface.genus (connectedComponent x) := by
  have hK : ∀ y ∈ connectedComponent x, P.toFun y ∈ sphereDisc R := fun y hy => hc y hy ▸ hx
  have hcont : ContinuousOn j (connectedComponent x) := fun y hy =>
    (h.isLocalDiffeomorphAt_left y (hK y hy)).contMDiffAt.continuousAt.continuousWithinAt
  have := isCompact_iff_compactSpace.1 (isClosed_connectedComponent (x := x)).isCompact
  have hemb : IsClosedEmbedding ((connectedComponent x).domRestrict j) :=
    (continuousOn_iff_continuous_domRestrict.1 hcont).isClosedEmbedding
      (injOn_iff_injective.1 (h.bijOn_left.injOn.mono hK))
  rw [← h.image_connectedComponent hx hc, genus_eq_of_homeomorph
    (hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict j _)))]

/-- The number of branches of nodes on a component on the left side where the map is constant. -/
theorem IsGlued.ncard_branchSet_inter (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) {x : P.curve.carrier} (hx : P.toFun x ∈ sphereDisc R)
    (hc : ∀ y ∈ connectedComponent x, P.toFun y = P.toFun x) :
    (C.branchSet ∩ connectedComponent (j x)).ncard =
      (P.curve.branchSet ∩ connectedComponent x).ncard := by
  have hK : ∀ y ∈ connectedComponent x, P.toFun y ∈ sphereDisc R := fun y hy => hc y hy ▸ hx
  have hS : C.branchSet ∩ j '' connectedComponent x =
      j '' (P.curve.branchSet ∩ connectedComponent x) := by
    ext y
    constructor
    · rintro ⟨hy, x', hx', rfl⟩
      exact ⟨x', ⟨(h.apply_mem_branchSet_iff hR hD hE (hK x' hx')).1 hy, hx'⟩, rfl⟩
    · rintro ⟨x', ⟨hy, hx'⟩, rfl⟩
      exact ⟨(h.apply_mem_branchSet_iff hR hD hE (hK x' hx')).2 hy, x', hx', rfl⟩
  rw [← h.image_connectedComponent hx hc, hS]
  exact (h.bijOn_left.injOn.mono fun y hy => hK y hy.2).ncard_image

/-- The number that stability asks to be large, on a component on the left side where the map is
constant. -/
theorem IsGlued.stable_apply_eq (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) {x : P.curve.carrier} (hx : P.toFun x ∈ sphereDisc R)
    (hc : ∀ y ∈ connectedComponent x, P.toFun y = P.toFun x) :
    2 * Surface.genus (connectedComponent (j x)) +
        (C.specialSet ∩ connectedComponent (j x)).ncard =
      2 * Surface.genus (connectedComponent x) +
        (P.curve.specialSet ∩ connectedComponent x).ncard := by
  have h1 : P.curve.specialSet ∩ connectedComponent x = P.curve.branchSet ∩ connectedComponent x :=
    Set.ext fun y => and_congr_left fun hy => or_iff_left fun hm =>
      infty_notMem_sphereDisc ((P.toFun_eq_infty_iff y).2 hm ▸ hc y hy ▸ hx)
  rw [h1, NodalCurve.specialSet, range_eq_empty C.mark, union_empty,
    h.genus_connectedComponent hx hc, h.ncard_branchSet_inter hR hD hE hx hc]

/-- **Stability of a glued map**: it is stable if and only if its two parts are. -/
theorem IsGlued.stable_iff (hR : 1 < R) (hD : P.IsRoots R D) (hE : Q.IsRoots R E)
    (h : IsGlued f P Q R D E j k) :
    (∀ x, (∀ y ∈ connectedComponent x, f y = f x) → 2 < 2 * Surface.genus (connectedComponent x) +
        (C.specialSet ∩ connectedComponent x).ncard) ↔
      (∀ x, (∀ y ∈ connectedComponent x, P.toFun y = P.toFun x) → 2 <
        2 * Surface.genus (connectedComponent x) +
          (P.curve.specialSet ∩ connectedComponent x).ncard) ∧
      ∀ x, (∀ y ∈ connectedComponent x, Q.toFun y = Q.toFun x) → 2 <
        2 * Surface.genus (connectedComponent x) +
          (Q.curve.specialSet ∩ connectedComponent x).ncard := by
  have hsymm : ∀ {x : C.carrier}, (∀ y ∈ connectedComponent x, sphereInv (f y) = sphereInv (f x)) ↔
      ∀ y ∈ connectedComponent x, f y = f x :=
    forall₂_congr fun y _ => sphereInvHomeomorph.injective.eq_iff
  constructor
  · refine fun hs => ⟨fun x hc => ?_, fun x hc => ?_⟩
    · have hx := (mem_sphereDisc_or hR _).resolve_right fun h' => hD.not_eventually_eq hR h'
        ((forall_mem_connectedComponent_iff P.mdifferentiable x).1 hc)
      rw [← h.stable_apply_eq hR hD hE hx hc]
      exact hs _ ((h.const_iff hR hx).2 hc)
    · have hx := (mem_sphereDisc_or hR _).resolve_right fun h' => hE.not_eventually_eq hR h'
        ((forall_mem_connectedComponent_iff Q.mdifferentiable x).1 hc)
      rw [← h.symm.stable_apply_eq hR hE hD hx hc]
      exact hs _ (hsymm.1 ((h.symm.const_iff hR hx).2 hc))
  · rintro ⟨hP, hQ⟩ y hc
    rcases mem_sphereDisc_or hR (f y) with hy | hy
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_left.surjOn hy
      have hc' := (h.const_iff hR hx).1 hc
      rw [h.stable_apply_eq hR hD hE hx hc']
      exact hP x hc'
    · obtain ⟨x, hx, rfl⟩ := h.bijOn_right.surjOn hy
      have hc' := (h.symm.const_iff hR hx).1 (hsymm.2 hc)
      rw [h.symm.stable_apply_eq hR hE hD hx hc']
      exact hQ x hc'

end GromovWitten

end
