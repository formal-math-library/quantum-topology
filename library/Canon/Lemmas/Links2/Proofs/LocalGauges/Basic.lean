/-
Local gauges of flat structures, in the proofs and officially.
-/
import Canon.Other.Proofs.Lemmas.Topology.GaugeWinding
import Canon.Published2.LocalGauges.Transport
import Canon.Published2.PathTransport.Holonomy

/-!
# Local gauges

The proofs give a flat structure by functions to the group on the whole space, of which only the
values on the members of an open cover matter. Officially the functions are defined on the members
only. Restriction turns the first into the second, with the same flat sections, parallel sections,
pullbacks, products, powers and holonomies.

## Main definitions and results

* `Published2.Links.LocalGauges.official`: the official flat structure. Every one arises
  (`official_surjective`), and only the values outside the members are lost (`official_eq_iff`).
* `isFlatSection_official_iff`, `isParallel_official_iff`: flat and parallel sections.
* `pullback_official`, `mul_official`, `zpow_official`: pullbacks, products and powers.
* `transport_official`, `holonomy_official`, `transport_official_eq_monodromy`: holonomies.
-/

open Filter Topology unitInterval

namespace Published2.Links.LocalGauges

/-- A function on an open set is locally constant exactly when it is constant near each point. -/
private theorem isLocallyConstant_iff {X α : Type*} [TopologicalSpace X] {V : Set X}
    (hV : IsOpen V) {f : X → α} :
    (IsLocallyConstant fun x : V => f x) ↔ ∀ x ∈ V, ∀ᶠ y in 𝓝 x, f y = f x := by
  rw [IsLocallyConstant.iff_eventually_eq, Subtype.forall]
  refine forall₂_congr fun x hx => ?_
  rw [← hV.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩, eventually_map]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {G ι κ : Type*}

section Group

variable [Group G]

/-- The official flat structure that belongs to local gauges of the proofs: the cover is the same,
and the gauges are restricted to its members. -/
def official (L : Canon.LocalGauges X G ι) : Published2.LocalGauges ι X G where
  baseSet := L.baseSet
  isOpen_baseSet := L.isOpen_baseSet
  exists_mem_baseSet := L.exists_mem
  gauge i x := L.gauge i x
  isLocallyConstant i j :=
    (isLocallyConstant_iff ((L.isOpen_baseSet i).inter (L.isOpen_baseSet j))).2
      (L.eventually_eq i j)

/-- Official flat structures are equal exactly when their covers and their gauges are. -/
private theorem ext_iff {A B : Published2.LocalGauges ι X G} : A = B ↔
    ∃ h : A.baseSet = B.baseSet,
      ∀ i x (hx : x ∈ A.baseSet i), A.gauge i ⟨x, hx⟩ = B.gauge i ⟨x, h ▸ hx⟩ := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ _ => rfl⟩
  · obtain ⟨U, -, -, a, -⟩ := A
    obtain ⟨V, -, -, b, -⟩ := B
    rintro ⟨h, h'⟩
    obtain rfl : U = V := h
    obtain rfl : a = b := funext₂ fun i x => h' i x x.2
    rfl

/-- **Flat structures agree**: every official flat structure belongs to local gauges of the
proofs. -/
theorem official_surjective :
    Function.Surjective (official : Canon.LocalGauges X G ι → Published2.LocalGauges ι X G) := by
  classical
  intro A
  let g (i : ι) (x : X) : G := if h : x ∈ A.baseSet i then A.gauge i ⟨x, h⟩ else 1
  have hg (i x) (h : x ∈ A.baseSet i) : g i x = A.gauge i ⟨x, h⟩ := dif_pos h
  refine ⟨⟨A.baseSet, A.isOpen_baseSet, A.exists_mem_baseSet, g, fun i j => ?_⟩,
    ext_iff.2 ⟨rfl, hg⟩⟩
  refine (isLocallyConstant_iff ((A.isOpen_baseSet i).inter (A.isOpen_baseSet j))
    (f := fun x => g i x * (g j x)⁻¹)).1 ?_
  refine (congrArg IsLocallyConstant (funext fun x => ?_)).mpr (A.isLocallyConstant i j)
  rw [hg i x x.2.1, hg j x x.2.2]

/-- Local gauges of the proofs give the same official flat structure exactly when the covers are the
same and the gauges agree on the members. -/
theorem official_eq_iff {L L' : Canon.LocalGauges X G ι} : official L = official L' ↔
    L.baseSet = L'.baseSet ∧ ∀ i, Set.EqOn (L.gauge i) (L'.gauge i) (L.baseSet i) :=
  ext_iff.trans ⟨fun ⟨h, h'⟩ => ⟨h, h'⟩, fun h => ⟨h.1, h.2⟩⟩

variable (L : Canon.LocalGauges X G ι)

/-- **Flat sections agree**: the potentials of the proofs are the official flat sections. -/
theorem isFlatSection_official_iff {s : X → G} :
    (official L).IsFlatSection s ↔ L.IsPotential s :=
  forall_congr' fun i =>
    isLocallyConstant_iff (L.isOpen_baseSet i) (f := fun x => s x * (L.gauge i x)⁻¹)

/-- **Pullbacks agree**, along every continuous map. -/
theorem pullback_official (f : C(Y, X)) : (official L).pullback f = official (L.comap f) := rfl

variable {x y : X}

/-- **Parallel sections agree**, along every path. -/
theorem isParallel_official_iff {γ : Path x y} {s : I → G} :
    (official L).IsParallel γ s ↔ L.IsParallel γ s :=
  (isFlatSection_official_iff (L.comap γ.toContinuousMap)).trans
    ⟨fun h t => (L.exists_mem (γ t)).imp fun i hi => ⟨hi, h i t hi⟩, fun h => .of_exists h⟩

/-- **Holonomies agree**: the official parallel transport along a path is the holonomy of the class
of the path. -/
theorem transport_official (γ : Path x y) : (official L).transport.toFun γ = L.holonomy (.mk γ) :=
  have h := ((official L).exists_isParallel γ).choose_spec
  inv_mul_eq_iff_eq_mul.2 (L.eq_mul_holonomy ((isParallel_official_iff L).1 h))

/-- **Monodromies agree**, as homomorphisms on the fundamental group at any point. -/
theorem holonomy_official (x : X) :
    PathTransport.holonomy (official L).transport x = L.monodromyHom x :=
  MonoidHom.ext fun γ => by
    obtain ⟨⟨p⟩⟩ := γ
    exact transport_official L p

end Group

section CommGroup

variable [CommGroup G] (L : Canon.LocalGauges X G ι)

/-- **Products agree**, for all local gauges in a commutative group. -/
theorem mul_official (L' : Canon.LocalGauges X G κ) :
    (official L).mul (official L') = official (L.mul L') := rfl

/-- **Powers agree**, for all local gauges in a commutative group and all integral exponents. -/
theorem zpow_official (n : ℤ) : (official L).zpow n = official (L.pow n) := rfl

/-- **The monodromy along a path of period `2π`** is the official parallel transport along one
period. The path need not close up. -/
theorem transport_official_eq_monodromy {γ : C(ℝ, X)} {p : Path (γ 0) (γ (2 * Real.pi))}
    (hp : ∀ t : I, p t = γ (2 * Real.pi * t)) :
    (official L).transport.toFun p = L.monodromy γ := by
  obtain ⟨s, hs⟩ := Canon.LocalGauges.exists_potential_path (L := L) γ
  let i : C(I, ℝ) := ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
  have h : (official L).IsParallel p fun t => s (i t) := by
    have hi := (isFlatSection_official_iff _).2 (Canon.LocalGauges.IsPotential.comp hs i)
    rwa [← show p.toContinuousMap = γ.comp i from ContinuousMap.ext hp] at hi
  have hs' : s (2 * Real.pi) = s 0 * L.holonomy (.mk p) := by
    simpa [i] using L.eq_mul_holonomy ((isParallel_official_iff L).1 h)
  rw [transport_official, Canon.LocalGauges.monodromy_eq hs, hs', mul_inv_cancel_comm]

end CommGroup

end Published2.Links.LocalGauges
