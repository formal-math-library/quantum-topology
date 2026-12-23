/-
The upper half-space model in dimensions 2 and 3, and complete hyperbolic 3-manifolds as
hyperbolic manifolds.
-/
import Canon.Hyperbolic.HyperbolicManifold
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.ManifoldStructure
import Canon.Lemmas.Hyperbolic.StructureTransport
import Canon.Lemmas.Geometry.GX.Developing
import Canon.Lemmas.Topology.IsometricCovering
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

/-!
# The upper half-space model in dimensions 2 and 3

The upper half-plane of Mathlib, with its hyperbolic distance, is isometric to the upper
half-space model `U²`, and hyperbolic 3-space `Hyperbolic.UpperHalfSpace`, a set of pairs in
`ℂ × ℝ`, is isometric to `U³`. Through the second isometry a complete hyperbolic structure on a
space `X`, which presents `X` as an orbit space of hyperbolic 3-space, defines a hyperbolic
structure of dimension 3 on `X`.

## Main definitions

* `Hyperbolic.upperHalfPlaneIsometryEquiv`: the isometry `z ↦ (re z, im z)` from the upper
  half-plane onto `U²`.
* `Hyperbolic.upperHalfSpaceIsometryEquiv`: the isometry `(x + i y, t) ↦ (x, y, t)` from
  hyperbolic 3-space onto `U³`.
* `Hyperbolic.CompleteStructure.manifoldStructure`: the hyperbolic structure of dimension 3
  of a complete hyperbolic structure.
-/

open Filter Topology

noncomputable section

namespace Hyperbolic

/-- The Euclidean distance of two vectors of the plane. -/
theorem norm_vec2_sub (a b c d : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]‖ = √((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp

/-- The Euclidean distance of two vectors of 3-space. -/
theorem norm_vec3_sub (a b c a' b' c' : ℝ) :
    ‖(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) - !₂[a', b', c']‖ =
      √((a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp

/-- The isometry `z ↦ (re z, im z)` from the upper half-plane of Mathlib, with its hyperbolic
distance, onto the upper half-space model `U²`. -/
def upperHalfPlaneIsometryEquiv : UpperHalfPlane ≃ᵢ HalfSpaceModel 1 where
  toFun z := ⟨!₂[z.re, z.im], z.im_pos⟩
  invFun x := UpperHalfPlane.mk ⟨x.1 0, x.1 1⟩ x.2
  left_inv z := UpperHalfPlane.ext_re_im rfl rfl
  right_inv x := Subtype.ext (by ext i; fin_cases i <;> rfl)
  isometry_toFun := Isometry.of_dist_eq fun z w => by
    rw [UpperHalfPlane.dist_eq]
    change 2 * Real.arsinh (‖(!₂[z.re, z.im] : EuclideanSpace ℝ (Fin 2)) - !₂[w.re, w.im]‖ /
      (2 * √(z.im * w.im))) = _
    rw [norm_vec2_sub, Complex.dist_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp

/-- The isometry `(x + i y, t) ↦ (x, y, t)` from hyperbolic 3-space, a set of pairs in `ℂ × ℝ`,
onto the upper half-space model `U³`. -/
def upperHalfSpaceIsometryEquiv : UpperHalfSpace ≃ᵢ HalfSpaceModel 2 where
  toFun p := ⟨!₂[p.z.re, p.z.im, p.t], p.t_pos⟩
  invFun x := UpperHalfSpace.mk ⟨x.1 0, x.1 1⟩ (x.1 2) x.2
  left_inv p := UpperHalfSpace.ext (Complex.ext rfl rfl) rfl
  right_inv x := Subtype.ext (by ext i; fin_cases i <;> rfl)
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    change 2 * Real.arsinh (‖(!₂[p.z.re, p.z.im, p.t] : EuclideanSpace ℝ (Fin 3)) -
        !₂[q.z.re, q.z.im, q.t]‖ / (2 * √(p.t * q.t))) =
      2 * Real.arsinh (√(Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2) / (2 * √(p.t * q.t)))
    rw [norm_vec3_sub, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im]
    ring_nf

/-- Conjugation by the isometry from hyperbolic 3-space onto `U³`: the isomorphism of the
isometry groups, as a homomorphism. -/
def conjUpperHalfSpace :
    (UpperHalfSpace ≃ᵢ UpperHalfSpace) →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2) where
  toFun g := upperHalfSpaceIsometryEquiv.symm.trans (g.trans upperHalfSpaceIsometryEquiv)
  map_one' := IsometryEquiv.ext fun x => upperHalfSpaceIsometryEquiv.apply_symm_apply x
  map_mul' g h := IsometryEquiv.ext fun x => by
    change upperHalfSpaceIsometryEquiv (g (h (upperHalfSpaceIsometryEquiv.symm x))) =
      upperHalfSpaceIsometryEquiv (g (upperHalfSpaceIsometryEquiv.symm
        (upperHalfSpaceIsometryEquiv (h (upperHalfSpaceIsometryEquiv.symm x)))))
    rw [IsometryEquiv.symm_apply_apply]

/-- The conjugate of an isometry `g` of hyperbolic 3-space moves the image of a point `p` in
`U³` to the image of `g p`. -/
theorem conjUpperHalfSpace_apply (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    conjUpperHalfSpace g (upperHalfSpaceIsometryEquiv p) = upperHalfSpaceIsometryEquiv (g p) := by
  change upperHalfSpaceIsometryEquiv (g (upperHalfSpaceIsometryEquiv.symm
    (upperHalfSpaceIsometryEquiv p))) = _
  rw [IsometryEquiv.symm_apply_apply]

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The hyperbolic structure of dimension 3 of a complete hyperbolic structure `S` on `X`: its
charts are the charts compatible with the local inverses of the projection `H³ → X`, followed by
the isometry from hyperbolic 3-space onto the upper half-space model `U³`. -/
def manifoldStructure (S : CompleteStructure X) : ManifoldStructure 3 X where
  toStructure := GX.Structure.ofDeveloping S.proj_isQuotientCoveringMap
    upperHalfSpaceIsometryEquiv.toHomeomorph.isLocalHomeomorph
    (conjUpperHalfSpace.comp S.Γ.subtype) fun γ p => (conjUpperHalfSpace_apply γ.1 p).symm
  t2Space :=
    have : IsIsometricSMul S.Γ UpperHalfSpace := ⟨fun g => g.1.isometry⟩
    S.proj_isQuotientCoveringMap.t2Space_of_isIsometricSMul
  secondCountableTopology :=
    have : SecondCountableTopology UpperHalfSpace :=
      upperHalfSpaceIsometryEquiv.toHomeomorph.secondCountableTopology
    S.proj_isQuotientCoveringMap.secondCountableTopology

/-- Near each point `p` of hyperbolic 3-space some chart of the hyperbolic structure of a
complete hyperbolic structure, after the projection, is the isometry onto `U³`. -/
theorem exists_mem_atlas_manifoldStructure (S : CompleteStructure X) (p : UpperHalfSpace) :
    ∃ φ ∈ S.manifoldStructure.atlas, S.proj p ∈ φ.source ∧
      ∀ᶠ q in 𝓝 p, upperHalfSpaceIsometryEquiv q = φ (S.proj q) := by
  obtain ⟨φ, hφ, hp, h⟩ := GX.exists_mem_developingCharts_eventually_eq
    S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
    upperHalfSpaceIsometryEquiv.toHomeomorph.isLocalHomeomorph p
  exact ⟨φ, GX.Structure.developingCharts_subset_atlas_ofDeveloping
    S.proj_isQuotientCoveringMap upperHalfSpaceIsometryEquiv.toHomeomorph.isLocalHomeomorph
    (conjUpperHalfSpace.comp S.Γ.subtype) (fun γ p => (conjUpperHalfSpace_apply γ.1 p).symm) hφ,
    hp, h⟩

end CompleteStructure

end Hyperbolic

end
