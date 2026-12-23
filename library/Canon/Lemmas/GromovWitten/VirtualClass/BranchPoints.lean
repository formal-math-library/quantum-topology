/-
The branch points of a stable map to the sphere.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Laws
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Count
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Stable

/-!
# The branch points of a stable map

The branch divisor of a stable map to the sphere consists of the values at the critical points on
the components where the map is not constant, of the value at every node, twice, and of the value on
every component of genus `h` where the map is constant, `2 h - 2` times.  In the form used here no
point counts negatively: on a component where the map is not constant every branch of a node counts
once, and a component where it is constant, with `k` branches of nodes, counts `2 h - 2 + k` times.

## Main definitions

* `GromovWitten.mapRamification`: the number of critical points of a map at a point.
* `GromovWitten.FixedMaps.branchPoints`: the branch divisor of a map of a nodal curve.
* `GromovWitten.FixedMaps.StableMap.Moduli.branchPoints`: the branch divisor of a class of stable
  maps.

## Main results

* `GromovWitten.ramification_comp_coordinate`: the coordinate on the target does not matter.
* `GromovWitten.FixedMaps.branchPoints_comp_left`: biholomorphisms of the sphere.
* `GromovWitten.FixedMaps.branchPoints_comp_right`: isomorphisms of curves.
* `GromovWitten.FixedMaps.StableMap.Moduli.branchPoints_gl_smul`: Möbius transformations.
-/

open Function Set Filter Topology OnePoint StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

section Surface

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

/-- The number of critical points of a map of surfaces that lie together at one point: its local
degree less one, zero where it is constant. -/
def mapRamification (f : X → Y) (x : X) : ℕ :=
  ramification (fun y => chartAt ℂ (f x) (f y)) x

variable [RiemannSurface Y] [TopologicalSpace Z] [ChartedSpace ℂ Z] [RiemannSurface Z] {f : X → Y}
  {x : X}

/-- The order of the increment of a holomorphic map is the same in all coordinates `φ` on the
target. -/
theorem order_sub_comp_coordinate (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) {φ : Y → ℂ}
    (hφ : ∀ᶠ z in 𝓝 (f x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z)
    (h1 : RiemannSurface.order (fun z => φ z - φ (f x)) (f x) = 1) :
    RiemannSurface.order (fun y => φ (f y) - φ (f x)) x =
      RiemannSurface.order (fun y => chartAt ℂ (f x) (f y) - chartAt ℂ (f x) (f x)) x := by
  set χ := chartAt ℂ x
  set c := chartAt ℂ (f x)
  have hx : x ∈ χ.source := mem_chart_source ℂ x
  have hfx : f x ∈ c.source := mem_chart_source ℂ (f x)
  have hcont : ContinuousAt f x := hf.self_of_nhds.continuousAt
  have hc : ∀ᶠ y in 𝓝 x, f y ∈ c.source := hcont.eventually (c.open_source.mem_nhds hfx)
  have hF : AnalyticAt ℂ ((fun y => φ (f y)) ∘ χ.symm) (χ x) := analyticAt_chart hx <|
    (hf.and (hcont.eventually hφ)).mono fun y hy => hy.2.comp y hy.1
  have hG : AnalyticAt ℂ ((fun y => c (f y)) ∘ χ.symm) (χ x) := analyticAt_chart hx <|
    (hf.and hc).mono fun y hy =>
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (f x)) hy.2).comp y hy.1
  have hμ := analyticAt_chart hfx hφ
  rw [order_sub_eq_analyticOrderAt hx hF, order_sub_eq_analyticOrderAt hx hG]
  rw [order_sub_eq_analyticOrderAt hfx hμ] at h1
  set G := (fun y => c (f y)) ∘ χ.symm
  set μ := φ ∘ c.symm
  have hGx : G (χ x) = c (f x) := by simp [G, χ.left_inv hx]
  have hsymm : Tendsto χ.symm (𝓝 (χ x)) (𝓝 x) := by
    have := χ.continuousAt_symm (χ.map_source hx)
    rwa [ContinuousAt, χ.left_inv hx] at this
  have heq : (fun w => ((fun y => φ (f y)) ∘ χ.symm) w - ((fun y => φ (f y)) ∘ χ.symm) (χ x))
      =ᶠ[𝓝 (χ x)] (fun w => μ w - μ (c (f x))) ∘ G := by
    filter_upwards [hsymm.eventually hc] with w hw
    simp [G, μ, c.left_inv hw, χ.left_inv hx, c.left_inv hfx]
  have hμ' : AnalyticAt ℂ (fun w => μ w - μ (c (f x))) (G (χ x)) := by
    rw [hGx]
    exact hμ.sub analyticAt_const
  have h2 : analyticOrderAt (fun w => μ w - μ (c (f x))) (c (f x)) = 1 := by
    generalize analyticOrderAt (fun w => μ w - μ (c (f x))) (c (f x)) = k at h1 ⊢
    cases k with
    | top => exact absurd h1 (by simp)
    | coe k =>
      simp only [ENat.map_natCast] at h1
      exact_mod_cast h1
  rw [analyticOrderAt_congr heq, hμ'.analyticOrderAt_comp hG, hGx, h2, one_mul]

/-- **The coordinate on the target does not matter** for the number of critical points. -/
theorem ramification_comp_coordinate (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) {φ : Y → ℂ}
    (hφ : ∀ᶠ z in 𝓝 (f x), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ z)
    (h1 : RiemannSurface.order (fun z => φ z - φ (f x)) (f x) = 1) :
    ramification (fun y => φ (f y)) x = mapRamification f x := by
  rw [mapRamification, ramification, ramification, order_sub_comp_coordinate hf hφ h1]

/-- A biholomorphism of the target does not change the number of critical points. -/
theorem mapRamification_comp_left (m : RiemannSurface.Biholomorph Y Z)
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    mapRamification (fun y => m.toEquiv (f y)) x = mapRamification f x := by
  set c := chartAt ℂ (m.toEquiv (f x))
  have hc : m.toEquiv (f x) ∈ c.source := mem_chart_source ℂ _
  refine ramification_comp_coordinate hf (φ := fun z => c (m.toEquiv z)) ?_ ?_
  · filter_upwards [(m.mdifferentiable_toFun (f x)).continuousAt.eventually
      (c.open_source.mem_nhds hc)] with z hz
    exact (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hz).comp z (m.mdifferentiable_toFun z)
  · exact (order_comp_biholomorph m (fun w => c w - c (m.toEquiv (f x))) (f x)).trans
      (order_sub_eq_one_of_isLocalDiffeomorphAt
        (isLocalDiffeomorphAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) hc))

omit [RiemannSurface Y] in
/-- The number of critical points under a biholomorphism of the source. -/
theorem mapRamification_comp_right (e : RiemannSurface.Biholomorph Z X) (f : X → Y) (z : Z) :
    mapRamification (fun y => f (e.toEquiv y)) z = mapRamification f (e.toEquiv z) := by
  unfold mapRamification ramification
  rw [← order_comp_biholomorph e]

end Surface

namespace FixedMaps

variable {n : ℕ}

open scoped Classical in
/-- The part of the branch divisor that comes from the component of a point. -/
def componentBranchPoints (C : NodalCurve n) (f : C.carrier → OnePoint ℂ) (x : C.carrier) :
    Multiset (OnePoint ℂ) :=
  if ∀ y ∈ connectedComponent x, f y = f x then
    .replicate (2 * Surface.genus (connectedComponent x) +
      (C.branchSet ∩ connectedComponent x).ncard - 2) (f x)
  else ∑ᶠ y ∈ connectedComponent x,
    .replicate (mapRamification f y + if y ∈ C.branchSet then 1 else 0) (f y)

/-- The **branch divisor** of a holomorphic map of a nodal curve to the sphere. -/
def branchPoints (C : NodalCurve n) (f : C.carrier → OnePoint ℂ) : Multiset (OnePoint ℂ) :=
  ∑ᶠ K : ConnectedComponents C.carrier, componentBranchPoints C f (componentPoint K)

variable {C D : NodalCurve n} {f : C.carrier → OnePoint ℂ}

/-- The part of a component does not depend on its point. -/
theorem componentBranchPoints_eq {x y : C.carrier} (hy : y ∈ connectedComponent x) :
    componentBranchPoints C f y = componentBranchPoints C f x := by
  have hK := connectedComponent_eq hy
  unfold componentBranchPoints
  rw [← hK]
  by_cases h : ∀ z ∈ connectedComponent x, f z = f x
  · rw [if_pos h, if_pos fun z hz => (h z hz).trans (h y hy).symm, h y hy]
  · rw [if_neg h, if_neg fun h' => h fun z hz =>
      (h' z hz).trans (h' x mem_connectedComponent).symm]

/-- **A biholomorphism of the sphere** moves the branch points. -/
theorem branchPoints_comp_left (m : RiemannSurface.Biholomorph (OnePoint ℂ) (OnePoint ℂ))
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    branchPoints C (fun x => m.toEquiv (f x)) = (branchPoints C f).map m.toEquiv := by
  unfold branchPoints
  rw [map_finsum_multiset]
  refine finsum_congr fun K => ?_
  unfold componentBranchPoints
  by_cases h : ∀ y ∈ connectedComponent (componentPoint K), f y = f (componentPoint K)
  · rw [if_pos h, if_pos fun y hy => congrArg _ (h y hy), Multiset.map_replicate]
  · rw [if_neg h, if_neg fun h' => h fun y hy => m.toEquiv.injective (h' y hy)]
    simp only [map_finsum_multiset, Multiset.map_replicate,
      mapRamification_comp_left m (Eventually.of_forall fun y => hf y)]

/-- An isomorphism of curves moves branches to branches. -/
theorem apply_mem_branchSet_iff {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs) {x : C.carrier} :
    e.toEquiv x ∈ D.branchSet ↔ x ∈ C.branchSet := by
  simp only [NodalCurve.mem_branchSet_iff_exists_pair, ← he, exists_mem_image, Sym2.mem_map,
    e.toEquiv.injective.eq_iff, exists_eq_right]

open scoped Classical in
/-- The part of a component under an isomorphism of curves. -/
theorem componentBranchPoints_comp_right {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs) (f : D.carrier → OnePoint ℂ)
    (x : C.carrier) :
    componentBranchPoints C (fun y => f (e.toEquiv y)) x =
      componentBranchPoints D f (e.toEquiv x) := by
  have hemb : IsOpenEmbedding e.toEquiv := (biholHomeomorph e).isOpenEmbedding
  have himage : e.toEquiv '' connectedComponent x = connectedComponent (e.toEquiv x) :=
    image_connectedComponent_eq hemb (by simp) x
  have hgenus : Surface.genus (connectedComponent (e.toEquiv x)) =
      Surface.genus (connectedComponent x) := by
    rw [← himage]
    exact genus_eq_of_homeomorph (hemb.isEmbedding.homeomorphImage _).symm
  have hcard : (D.branchSet ∩ connectedComponent (e.toEquiv x)).ncard =
      (C.branchSet ∩ connectedComponent x).ncard := by
    rw [← himage, ← ncard_image_of_injective _ e.toEquiv.injective]
    congr 1
    ext y
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
    simp only [mem_inter_iff, e.toEquiv.injective.mem_set_image, apply_mem_branchSet_iff he]
  unfold componentBranchPoints
  by_cases h : ∀ y ∈ connectedComponent x, f (e.toEquiv y) = f (e.toEquiv x)
  · rw [if_pos h, if_pos (by rw [← himage]; exact forall_mem_image.2 h), hgenus, hcard]
  · rw [if_neg h, if_neg (by rw [← himage]; exact fun h' => h (forall_mem_image.1 h')), ← himage,
      finsum_mem_image e.toEquiv.injective.injOn]
    simp only [mapRamification_comp_right, apply_mem_branchSet_iff he]

/-- **Isomorphisms of curves** keep the branch points. -/
theorem branchPoints_comp_right {e : RiemannSurface.Biholomorph C.carrier D.carrier}
    (he : Sym2.map e.toEquiv '' C.nodePairs = D.nodePairs) (f : D.carrier → OnePoint ℂ) :
    branchPoints C (fun y => f (e.toEquiv y)) = branchPoints D f := by
  unfold branchPoints
  set σ := (biholHomeomorph e).continuous.connectedComponentsMap
  have hσ : Function.Bijective σ :=
    (biholHomeomorph e).isQuotientMap.isCoinducing.connectedComponentsMap_bijective fun y => by
      rw [← (biholHomeomorph e).image_symm, image_singleton]
      exact isConnected_singleton
  rw [← finsum_comp σ hσ]
  refine finsum_congr fun K => (componentBranchPoints_comp_right he f _).trans
    (componentBranchPoints_eq ?_)
  rw [← ConnectedComponents.coe_eq_coe']
  exact (congrArg σ (surjInv_eq ConnectedComponents.surjective_coe K)).trans
    (surjInv_eq ConnectedComponents.surjective_coe _).symm

/-- The **branch divisor of a class of stable maps** to the sphere. -/
def StableMap.Moduli.branchPoints {g d : ℕ} (x : StableMap.Moduli g 0 d) :
    Multiset (OnePoint ℂ) :=
  Quotient.liftOn x (fun f => FixedMaps.branchPoints f.curve f.toFun) fun f f' ⟨_, he, _, h⟩ => by
    rw [← branchPoints_comp_right he]
    exact congrArg _ (funext h).symm

/-- Möbius transformations move the branch points. -/
theorem StableMap.Moduli.branchPoints_gl_smul {g d : ℕ} (A : GL (Fin 2) ℂ)
    (x : StableMap.Moduli g 0 d) : (A • x).branchPoints = x.branchPoints.map (A • ·) :=
  Quotient.inductionOn x fun f => branchPoints_comp_left
    ⟨MulAction.toPerm A, mdifferentiable_smul A, mdifferentiable_smul A⁻¹⟩ f.mdifferentiable

end FixedMaps

end GromovWitten
