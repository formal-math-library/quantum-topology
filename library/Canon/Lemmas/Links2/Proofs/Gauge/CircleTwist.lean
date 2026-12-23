import Canon.Lemmas.Links2.Proofs.Gauge.LocalSystem
import Canon.Lemmas.Topology.CircleClass
import Canon.Lemmas.Triangulation.TriangulatedCircle
import Canon.Published2.CircleHolonomy

/-!
# The local systems of rank one on a triangulated circle

The torsion of a circle with coefficients in a local system of rank one is computed on the boundary
of a triangle.  There the local system is given by the transitions from the vertices to the edges,
all equal to one except for one, which is the holonomy.  It is the official local system on the
circle with the same holonomy.

## Main results

* `Published2.Links.Gauge.exists_frames_twist_iff`: the local systems agree.
-/

open AbstractSimplicialComplex Gauge.IsReidemeisterTorsion Published2.CircleHolonomy unitInterval

namespace Published2.Links.Gauge

/-- The circle, triangulated by the boundary of a triangle: the vertices `0`, `1`, `2` follow one
another counterclockwise. -/
noncomputable abbrev circleTriangulation : TriangulationB Circle :=
  .ofHomeomorph hollowTriangle (hollowTriangleHomeomorph.trans
    ((Homeomorph.funUnique (Fin 1) (AddCircle (1 : ℝ))).trans
      (AddCircle.homeomorphCircle one_ne_zero)))

/-- The faces of the triangulated circle. -/
theorem faces_circleTriangulation : faces circleTriangulation = circleFaces := by
  have h : ∀ s : Finset (Fin 3), s.Nonempty ∧ s ≠ Finset.univ ↔ s ∈ circleFaces := by decide
  ext s
  exact mem_faces.trans (h s)

/-- A point of the triangulated circle from its angle. -/
theorem toHomeomorph_circleTriangulation {x : hollowTriangle.stdRealization} {t : ℝ}
    (h : hollowTriangleToCircle x = t) :
    circleTriangulation.toHomeomorph x = Circle.exp (2 * Real.pi * t) := by
  change AddCircle.homeomorphCircle one_ne_zero (hollowTriangleToCircle x) = _
  rw [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- The boundary of the triangle runs once around the circle. -/
theorem windingNumber_boundary (h₀ : {0, 1} ∈ circleTriangulation.complex.faces)
    (h₁ : {1, 2} ∈ circleTriangulation.complex.faces)
    (h₂ : {2, 0} ∈ circleTriangulation.complex.faces) :
    Circle.windingNumber (circleTriangulation.vertex 0) (FundamentalGroup.fromPath
      (.mk (((circleTriangulation.edgePath h₀).trans (circleTriangulation.edgePath h₁)).trans
        (circleTriangulation.edgePath h₂)))) = Multiplicative.ofAdd 1 := by
  let Γ : Path (0 : ℝ) 1 :=
    ((realSegment 0 (1 / 3)).trans (realSegment (1 / 3) (2 / 3))).trans (realSegment (2 / 3) 1)
  refine (Circle.ofAdd_round_monodromy_exp _ _).trans ((Circle.fundamentalGroupEquiv_apply_eq_iff _
    ⟨fun t => 2 * Real.pi * Γ t, by fun_prop⟩ (fun t => ?_) 1).2 (by simp))
  simp only [ContinuousMap.coe_mk, Γ, Path.trans_apply]
  split_ifs
  · exact (toHomeomorph_circleTriangulation (hollowTriangleToCircle_edge_zero_one _ _)).symm
  · exact (toHomeomorph_circleTriangulation (hollowTriangleToCircle_edge_one_two _ _)).symm
  · exact (toHomeomorph_circleTriangulation (hollowTriangleToCircle_edge_two_zero _ _)).symm

/-- The local system with holonomy `u` on the edges of the triangulated circle. -/
theorem localSystem_edgeLoop {G : Type*} [CommGroup G] (u : G)
    (γ : ∀ x, Path.Homotopic.Quotient (circleTriangulation.vertex 0) x) :
    localSystem u _ (circleTriangulation.edgeLoop γ 0 1) *
      localSystem u _ (circleTriangulation.edgeLoop γ 1 2) =
        u * localSystem u _ (circleTriangulation.edgeLoop γ 0 2) := by
  have hf (a b : Fin 3) : {a, b} ∈ circleTriangulation.complex.faces :=
    pair_mem_hollowTriangle a b
  obtain ⟨τ, hτ⟩ := PathTransport.exists_holonomyHom_eq (circleTriangulation.vertex 0)
    (localSystem u (circleTriangulation.vertex 0))
  choose p hp using fun x => Path.Homotopic.Quotient.mk_surjective (γ x)
  have h : localSystem u _ (FundamentalGroup.fromPath (.mk (((circleTriangulation.edgePath
      (hf 0 1)).trans (circleTriangulation.edgePath (hf 1 2))).trans
        (circleTriangulation.edgePath (hf 2 0))))) = u := by
    rw [localSystem, MonoidHom.comp_apply, windingNumber_boundary, zpowersHom_apply, toAdd_ofAdd,
      zpow_one]
  rw [← hτ, PathTransport.holonomyHom_mk, τ.map_trans, τ.map_trans] at h
  rw [← circleTriangulation.edgeLoop_inv γ (hf 2 0), map_inv, ← hτ,
    holonomyHom_edgeLoop τ _ hp (hf 0 1), holonomyHom_edgeLoop τ _ hp (hf 1 2),
    holonomyHom_edgeLoop τ _ hp (hf 2 0), ← h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The transition from a vertex to an edge of the triangulated circle. -/
theorem twist_vertex_edge {R : Type*} [CommRing R] (c : R) {a b v : Fin 3} (hab : a < b)
    (hv : v ∈ ({a, b} : Finset (Fin 3))) :
    twist c {v} {a, b} 0 0 = if v = 0 ∧ b = 2 then c else 1 := by
  have h : ({v} : Finset (Fin 3)) = {0} ∧ ({a, b} : Finset (Fin 3)) = {0, 2} ↔ v = 0 ∧ b = 2 := by
    revert a b v
    decide
  rw [twist, if_congr h rfl rfl]
  split_ifs <;> rfl

/-- **The local systems of rank one on the circle agree.** The transitions with the parameter `c`
are those of the official local system with the holonomy `u`, in suitable frames `P`, exactly when
`c` is `u`.  The official transition from a vertex `v` to an edge is the transport along the edge
from its first vertex to `v`, for any paths `γ` to the vertices. -/
theorem exists_frames_twist_iff {R : Type*} [CommRing R] {c : R} {u : Rˣ}
    (γ : ∀ x, Path.Homotopic.Quotient (circleTriangulation.vertex 0) x) :
    (∃ P : Finset (Fin 3) → Rˣ, ∀ a b v : Fin 3, a < b → v ∈ ({a, b} : Finset (Fin 3)) →
      P {a, b} * twist c {v} {a, b} 0 0 =
        (localSystem u _ (circleTriangulation.edgeLoop γ a v) * P {v} : Rˣ)) ↔ u = c := by
  have hu := localSystem_edgeLoop u γ
  set l : Fin 3 → Fin 3 → Rˣ := fun a b => localSystem u _ (circleTriangulation.edgeLoop γ a b)
  have hl (a) : l a a = 1 := (congrArg _ (circleTriangulation.edgeLoop_self γ a)).trans (map_one _)
  change l 0 1 * l 1 2 = u * l 0 2 at hu
  constructor
  · rintro ⟨P, hP⟩
    replace hP {a b v : Fin 3} (hab : a < b) (hv : v ∈ ({a, b} : Finset (Fin 3))) :
        P {a, b} * (if v = 0 ∧ b = 2 then c else 1) = (l a v * P {v} : Rˣ) := by
      rw [← twist_vertex_edge c hab hv]
      exact hP a b v hab hv
    have h1 : P {0, 1} = l 0 0 * P {0} := Units.ext (by simpa using hP (a := 0) (b := 1) (v := 0))
    have h2 : P {0, 1} = l 0 1 * P {1} := Units.ext (by simpa using hP (a := 0) (b := 1) (v := 1))
    have h3 : P {1, 2} = l 1 1 * P {1} := Units.ext (by simpa using hP (a := 1) (b := 2) (v := 1))
    have h4 : P {1, 2} = l 1 2 * P {2} := Units.ext (by simpa using hP (a := 1) (b := 2) (v := 2))
    have h5 : P {0, 2} * c = (l 0 0 * P {0} : Rˣ) := by simpa using hP (a := 0) (b := 2) (v := 0)
    have h6 : P {0, 2} = l 0 2 * P {2} := Units.ext (by simpa using hP (a := 0) (b := 2) (v := 2))
    rw [hl, one_mul] at h3
    rw [← h1, h2, ← h3, h4, ← mul_assoc, hu, mul_assoc, ← h6, mul_comm, Units.val_mul] at h5
    exact ((P {0, 2}).isUnit.mul_right_cancel h5).symm
  · rintro rfl
    refine ⟨fun s => if 0 ∈ s then if 2 ∈ s then u⁻¹ else 1 else
      if 1 ∈ s then (l 0 1)⁻¹ else (u * l 0 2)⁻¹, fun a b v hab hv => ?_⟩
    rw [twist_vertex_edge _ hab hv, show (if v = 0 ∧ b = 2 then (u : R) else 1) =
      ((if v = 0 ∧ b = 2 then u else 1 : Rˣ) : R) by split_ifs <;> rfl, ← Units.val_mul]
    refine congrArg Units.val ?_
    change _ = l a v * _
    have hc : (a, b, v) = (0, 1, 0) ∨ (a, b, v) = (0, 1, 1) ∨ (a, b, v) = (1, 2, 1) ∨
        (a, b, v) = (1, 2, 2) ∨ (a, b, v) = (0, 2, 0) ∨ (a, b, v) = (0, 2, 2) := by
      revert a b v
      decide
    simp only [Prod.mk.injEq] at hc
    obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ := hc
    · simp [hl]
    · simp
    · simp [hl]
    · simp [← hu]
    · simp [hl]
    · simp

end Published2.Links.Gauge
