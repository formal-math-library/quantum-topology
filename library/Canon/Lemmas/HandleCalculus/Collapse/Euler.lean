/-
Collapses keep the Euler characteristic.
-/
import Canon.Lemmas.HandleCalculus.Collapse.Matching
import Canon.Lemmas.SimplicialComplex.EulerCharacteristicSpace
import Canon.Lemmas.SimplicialComplex.LinearImage
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The Euler characteristic and collapses

An elementary collapse removes two faces of adjacent dimensions, and the alternating number of faces
depends only on the polyhedron.

## Main results

* `HandleCalculus.euler_sum_eq_of_homeomorph`, `HandleCalculus.euler_sum_eq_of_plEquiv`: the
  alternating number of faces is the same for homeomorphic polyhedra.
* `HandleCalculus.euler_sum_eq_of_polyhedronCollapses`: it is the same after a collapse.
-/

universe u

open Set Geometry Geometry.SimplicialComplex AlgebraicTopology

namespace HandleCalculus

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {K : SimplicialComplex ℝ E}

/-- The alternating number of faces is the Euler characteristic of the polyhedron. -/
theorem eulerCharacteristic_space (hK : K.faces.Finite) :
    eulerCharacteristic K.space = ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  obtain ⟨-, -, h⟩ := K.exists_isHomologyFinite_and_eulerCharacteristic_space hK
  refine h.trans (Finset.sum_congr rfl fun s hs => ?_)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le'
    (Finset.card_pos.2 (K.nonempty_of_mem_faces (hK.mem_toFinset.1 hs)))
  simp [hn, pow_succ]

/-- **Homeomorphic polyhedra have the same alternating number of faces.** -/
theorem euler_sum_eq_of_homeomorph {L : SimplicialComplex ℝ F} (e : K.space ≃ₜ L.space)
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ s ∈ hL.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  rw [← eulerCharacteristic_space hK, ← eulerCharacteristic_space hL]
  exact eulerCharacteristic_eq_of_homeomorph e

/-- A piecewise linear homeomorphism keeps the alternating number of faces. -/
theorem euler_sum_eq_of_plEquiv {L : SimplicialComplex ℝ F} (e : PLEquiv K L)
    (hK : K.faces.Finite) (hL : L.faces.Finite) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ s ∈ hL.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  obtain ⟨-, S, hS, hSK, haff⟩ := e.isPLMap_toFun
  obtain ⟨-, T, hT, hTL, haff'⟩ := e.isPLMap_invFun
  exact euler_sum_eq_of_homeomorph ⟨e.toEquiv,
    (continuous_of_forall_faces_exists_affineMap S hS hSK _ haff).subtype_mk _,
    (continuous_of_forall_faces_exists_affineMap T hT hTL _ haff').subtype_mk _⟩ hK hL

variable {L : SimplicialComplex ℝ E}

/-- An elementary collapse keeps the alternating number of faces. -/
theorem euler_sum_eq_of_isElementaryCollapse (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : IsElementaryCollapse K L) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ s ∈ hL.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  classical
  obtain ⟨σ, τ, hσ, hτ, -, hcard, -, hKL⟩ := h
  have hne : σ ≠ τ := fun h => by rw [h] at hcard; omega
  have hLK : hL.toFinset = hK.toFinset \ {σ, τ} := by
    ext s
    simp [hKL]
  have hsub : {σ, τ} ⊆ hK.toFinset := Finset.insert_subset_iff.2
    ⟨hK.mem_toFinset.2 hσ, Finset.singleton_subset_iff.2 (hK.mem_toFinset.2 hτ)⟩
  rw [hLK, ← Finset.sum_sdiff hsub, Finset.sum_pair hne]
  have hpos := Finset.card_pos.2 (K.nonempty_of_mem_faces hτ)
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hpos
  rw [hcard, hn]
  simp [pow_succ]

/-- **A collapse keeps the alternating number of faces.** -/
theorem euler_sum_eq_of_polyhedronCollapses (hK : K.faces.Finite) (hL : L.faces.Finite)
    (h : PolyhedronCollapses K.space L.space) :
    ∑ s ∈ hK.toFinset, (-1 : ℤ) ^ (s.card - 1) = ∑ s ∈ hL.toFinset, (-1 : ℤ) ^ (s.card - 1) := by
  obtain ⟨S, T, hS, hSK, hTL, hcol⟩ := h
  suffices ∀ hT : T.faces.Finite, ∑ s ∈ hS.toFinset, (-1 : ℤ) ^ (s.card - 1) =
      ∑ s ∈ hT.toFinset, (-1 : ℤ) ^ (s.card - 1) from
    (euler_sum_eq_of_homeomorph (.setCongr hSK.symm) hK hS).trans
      ((this (finite_of_reflTransGen hcol hS)).trans
        (euler_sum_eq_of_homeomorph (.setCongr hTL) _ hL))
  clear hTL
  induction hcol with
  | refl => exact fun _ => rfl
  | tail h₁ h₂ ih =>
    exact fun hT => (ih (finite_of_reflTransGen h₁ hS)).trans
      (euler_sum_eq_of_isElementaryCollapse _ hT h₂)

end HandleCalculus
