/-
The points reached through handles from a cut, and maps of them which keep orbits.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Defs
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.StageBoxes

/-!
# Maps through handles

Over a cut with boxes above it the lower side, the crossed orbits and the second axes of the boxes
form a set which the maps through the handles relate: they extend a given map of the lower sides
and send orbits above the cut to orbits, in increasing times.

## Main definitions

* `HandleCalculus.stageSet φ h c`: the set.
* `HandleCalculus.IsThroughMap`: the maps.
-/

noncomputable section

open Set Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']

/-- The lower side, the orbits through the level and the second axes of the boxes. -/
def stageSet {m : ℕ} (φ : ℝ → M → M) (h : M → ℝ) (c : Fin m → ℂ × ℂ → M) : Set M :=
  {x | h x ≤ 0 ∨ x ∈ IsFlowCut.crossed φ h ∨ ∃ i v, boxExtend φ (c i) ((0 : ℂ), v) = x}

/-- A point above the cut on the orbit of a first axis or of a centre: it runs into a centre. -/
def IsOnCore {m : ℕ} (φ : ℝ → M → M) (c : Fin m → ℂ × ℂ → M) (x : M) : Prop :=
  ∃ i, ∃ q : ℂ × ℂ, q ∈ boxOrbits ∧ q.2 = 0 ∧ boxExtend φ (c i) q = x

/-- The map `G` on the set `D` extends `F` from the lower side and above it carries orbits to
orbits in increasing times, with all its values in `D'`. -/
structure IsThroughMap (φ : ℝ → M → M) (h : M → ℝ) (D : Set M) (φ' : ℝ → M' → M')
    (h' : M' → ℝ) (D' : Set M') (F G : M → M') : Prop where
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∈ D, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ G x
  /-- Near the lower side it is the given map. -/
  eventuallyEq_lower : ∀ x, h x ≤ 0 → G =ᶠ[𝓝 x] F
  /-- Above the cut its values are above the cut. -/
  mapsTo : ∀ x ∈ D, 0 < h x → 0 < h' (G x) ∧ G x ∈ D'
  /-- Above the cut it covers. -/
  exists_preimage : ∀ x' ∈ D', 0 < h' x' → ∃ x ∈ D, 0 < h x ∧ G x = x'
  /-- Above the cut it carries orbits to orbits in increasing times. -/
  exists_time : ∀ x ∈ D, 0 < h x → ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ ∀ s, 0 < h (φ s x) →
    φ s x ∈ D ∧ G (φ s x) = φ' (θ s) (G x) ∧ ∃ κ > 0, HasDerivAt θ κ s
  /-- Above the cut the map is injective. -/
  injOn : InjOn G {x | x ∈ D ∧ 0 < h x}
  /-- Different orbits go to different orbits. -/
  exists_eq_flow : ∀ x ∈ D, ∀ y ∈ D, 0 < h x → 0 < h y → ∀ r, φ' r (G x) = G y →
    ∃ s, φ s x = y
  /-- Crossed orbits go where the given map sends their crossings. -/
  crossPoint_eq : ∀ x ∈ IsFlowCut.crossed φ h, 0 < h x → G x ∈ IsFlowCut.crossed φ' h' ∧
    crossPoint φ' h' (G x) = F (crossPoint φ h x)

variable {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ} {D : Set M}
  {X' : M' → EuclideanSpace ℝ (Fin 4)} {φ' : ℝ → M' → M'} {h' : M' → ℝ} {D' : Set M'}
  {F G : M → M'}

omit [IsManifold (𝓡 4) ∞ M] [IsManifold (𝓡 4) ∞ M'] in
/-- On the lower side it is the given map. -/
theorem IsThroughMap.eq_lower (hG : IsThroughMap φ h D φ' h' D' F G) {x : M} (hx : h x ≤ 0) :
    G x = F x :=
  (hG.eventuallyEq_lower x hx).self_of_nhds

omit [IsManifold (𝓡 4) ∞ M'] in
/-- The times for which an orbit is above a cut form an open interval. -/
theorem isOpen_ordConnected_pos (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) (x : M) :
    IsOpen {s | 0 < h (φ s x)} ∧ OrdConnected {s | 0 < h (φ s x)} :=
  ⟨isOpen_lt continuous_const (hh.contMDiff.continuous.comp
    (hφ.continuous.comp (continuous_id.prodMk continuous_const))),
    ⟨fun _ hs _ _ _ hu => hu.1.eq_or_lt.elim (fun e => e ▸ hs)
      fun hl => hh.pos_of_lt hφ (le_of_lt hs) hl⟩⟩

omit [IsManifold (𝓡 4) ∞ M'] in
/-- The time of the image orbit is strictly increasing. -/
theorem IsThroughMap.exists_time_strictMonoOn (hG : IsThroughMap φ h D φ' h' D' F G)
    (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} (hxD : x ∈ D) (h0 : 0 < h x) :
    ∃ θ : ℝ → ℝ, θ 0 = 0 ∧ StrictMonoOn θ {s | 0 < h (φ s x)} ∧
      ∀ s, 0 < h (φ s x) → φ s x ∈ D ∧ G (φ s x) = φ' (θ s) (G x) ∧ ∃ κ > 0, HasDerivAt θ κ s := by
  obtain ⟨θ, h1, h2⟩ := hG.exists_time x hxD h0
  refine ⟨θ, h1, ?_, h2⟩
  have hd : ∀ s ∈ {s | 0 < h (φ s x)}, ∃ κ > 0, HasDerivAt θ κ s := fun s hs => (h2 s hs).2.2
  refine strictMonoOn_of_deriv_pos (isOpen_ordConnected_pos hh hφ x).2.convex
    (fun s hs => (hd s hs).choose_spec.2.continuousAt.continuousWithinAt) fun s hs => ?_
  obtain ⟨κ, hκ, hder⟩ := hd s (interior_subset hs)
  rwa [hder.deriv]

end HandleCalculus

end
