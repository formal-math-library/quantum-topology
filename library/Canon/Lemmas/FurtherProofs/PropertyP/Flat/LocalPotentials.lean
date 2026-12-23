/-
Path transports from local potentials on any space.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Canon.Lemmas.Covering.TransportPotential

/-!
# Path transports from local potentials on any space

Functions with values in a group on the sets of an open cover, with locally constant quotients on
the overlaps, are the potentials of a path transport.  The space need not be compact: the transport
is the monodromy of a local cocycle.

## Main results

* `IsLocalCocycle.pathTransport`: the path transport of a local cocycle.
* `PathTransport.exists_isPotentialOn_of_isOpen`: the path transport of a cover with potentials.
-/

open Set Filter Topology unitInterval

universe u v

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

/-- The path transport of a local cocycle. -/
noncomputable def IsLocalCocycle.pathTransport {φ : X → X → G} (hφ : IsLocalCocycle φ) :
    PathTransport X G where
  toFun {x _} γ := (hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩).1.value
  map_trans {x y z} γ γ' := by
    rw [Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    generalize hφ.isCoveringMap.monodromy (.mk γ) ⟨⟨x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = y := hq
    exact hφ.monodromy_mul_left _ g
  map_homotopic h := by rw [Path.Homotopic.Quotient.eq.mpr h]

/-- The transport along a path from a function that follows the cocycle. -/
theorem IsLocalCocycle.pathTransport_toFun {φ : X → X → G} (hφ : IsLocalCocycle φ) {x y : X}
    (γ : Path x y) (h : I → G) (hh : ∀ t, ∀ᶠ s in 𝓝 t, h s = h t * φ (γ t) (γ s)) :
    hφ.pathTransport.toFun γ = (h 0)⁻¹ * h 1 := by
  have h1 := hφ.monodromy_mul_left (.mk γ) (h 0)
  rw [hφ.monodromy_mk γ h hh] at h1
  exact eq_inv_mul_iff_mul_eq.2 h1.symm

/-- **Path transports from local potentials.**  Functions on the sets of an open cover with locally
constant quotients on the overlaps are the potentials of a path transport. -/
theorem PathTransport.exists_isPotentialOn_of_isOpen {ι : Type*} {U : ι → Set X}
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ x, ∃ i, x ∈ U i) {u : ι → X → G}
    (hc : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, u j y * (u i y)⁻¹ = u j x * (u i x)⁻¹) :
    ∃ τ : PathTransport X G, ∀ i, τ.IsPotentialOn (U i) (u i) := by
  choose c hcU using hcov
  have key : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ᶠ y in 𝓝 x, (u j x)⁻¹ * u j y = (u i x)⁻¹ * u i y :=
    fun i j x hx => by
      filter_upwards [hc i j x hx] with y hy
      rw [mul_inv_eq_iff_eq_mul.1 hy, mul_assoc, inv_mul_cancel_left]
  have hφ : IsLocalCocycle fun x y => (u (c x) x)⁻¹ * u (c x) y := by
    refine ⟨fun x => inv_mul_cancel _, fun x => ?_⟩
    filter_upwards [(hU (c x)).mem_nhds (hcU x)] with y hy
    filter_upwards [key (c x) (c y) y ⟨hy, hcU y⟩] with z hz
    rw [hz, mul_assoc, mul_inv_cancel_left]
  refine ⟨hφ.pathTransport, fun i a b γ hγ => ?_⟩
  rw [hφ.pathTransport_toFun γ (fun t => u i (γ t)) fun t => ?_, γ.source, γ.target]
  filter_upwards [γ.continuous.continuousAt.eventually (key i (c (γ t)) (γ t) ⟨hγ t, hcU _⟩)]
    with s hs
  rw [hs, mul_inv_cancel_left]
