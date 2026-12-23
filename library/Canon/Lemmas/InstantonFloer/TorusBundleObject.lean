/-
The flat `SO(3)`-bundle over the flat three-torus with holonomy the Klein four-group: the bundle,
its non-integrality, its flip and its product with the segment.
-/
import Canon.Lemmas.InstantonFloer.CylinderChart
import Canon.Lemmas.InstantonFloer.TorusBundleSlice
import Canon.Lemmas.InstantonFloer.TorusFlip
import Canon.Lemmas.InstantonFloer.TorusSlice
import Canon.Lemmas.Topology.FiberBundle.PrincipalProd

/-!
# A non-integral `SO(3)`-bundle over the flat three-torus

* `InstantonFloer.TorusBundle.bundle`: the flat `SO(3)`-bundle over the flat three-torus whose
  holonomy along the first two coordinate circles consists of the half-turns `diag(1, -1, -1)`
  and `diag(-1, 1, -1)`.
* `InstantonFloer.TorusBundle.exists_isTransverseSurface_odd`: the bundle has no section over
  the coordinate two-torus `{q | q 2 = 0}`, a closed bicollared surface: it satisfies the
  non-integral condition.
* `InstantonFloer.TorusBundle.flipMap`: the bundle map `(q, M) ↦ (flip q, M̄)` over the flip
  `(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` of the torus.
* `InstantonFloer.TorusBundle.twist`: the bundle map `(q, M) ↦ (q, diag(1, -1, -1) M)` over the
  identity of the torus, a fixed-point-free involution.
* `InstantonFloer.TorusBundle.cylinderBundle`: the product of the segment with the bundle, over
  the cylinder `[0, 1] × ℝ³ / ℤ³`.
* `InstantonFloer.TorusBundle.cylinderEnds`, `flipEnds`, `twistEnds`: the copies of the bundle
  at the levels `0` and `1` of the product bundle: plain, with the flipped copy at the level
  `1`, and with both copies twisted.
-/

open Set MulOpposite
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace

noncomputable section

namespace InstantonFloer.TorusBundle

/-- The flat `SO(3)`-bundle over the flat three-torus with holonomy the Klein four-group. -/
def bundle : SO3Bundle (FlatTorus 3) where
  E := Total
  continuousSMul := continuousSMul
  proj := proj
  proj_smul := proj_smul
  exists_trivialization := exists_trivialization

/-- **The bundle is non-integral.**  The coordinate two-torus `{q | q 2 = 0}` of the flat
three-torus is a closed bicollared surface, it is connected, and the bundle has no section over
it: the number of its connected components without a section is one. -/
theorem exists_isTransverseSurface_odd :
    ∃ S : Set (FlatTorus 3), IsTransverseSurface (∅ : Set (FlatTorus 3)) S ∅ ∧
      Odd {c : ConnectedComponents S | ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → bundle.E,
        Continuous σ ∧ ∀ x, bundle.proj (σ x) = (x.1 : FlatTorus 3)}.ncard := by
  refine ⟨{q : FlatTorus 3 | q 2 = 0}, ?_, ?_⟩
  · exact TorusSlice.isTransverseSurface 2 0 (r := 1 / 2) (by norm_num) le_rfl ∅ ∅
      fun y s _ _ => by simp
  · have := connectedSpace_slice
    have hsub : ∀ c d : ConnectedComponents {q : FlatTorus 3 | q 2 = 0}, c = d := by
      intro c d
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
      exact ConnectedComponents.coe_eq_coe'.2 (by
        rw [PreconnectedSpace.connectedComponent_eq_univ y]
        exact mem_univ x)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty {q : FlatTorus 3 | q 2 = 0})
    have hset : {c : ConnectedComponents {q : FlatTorus 3 | q 2 = 0} |
        ¬ ∃ σ : ConnectedComponents.mk ⁻¹' {c} → bundle.E,
          Continuous σ ∧ ∀ x, bundle.proj (σ x) = (x.1 : FlatTorus 3)} =
        {ConnectedComponents.mk x₀} := by
      refine eq_singleton_iff_unique_mem.2 ⟨?_, fun c _ => hsub _ _⟩
      rintro ⟨σ, hσ, hσp⟩
      exact not_exists_section_slice ⟨fun x => σ ⟨x, hsub _ _⟩,
        hσ.comp (continuous_id.subtype_mk _), fun x => hσp ⟨x, hsub _ _⟩⟩
    rw [hset, ncard_singleton]
    exact odd_one

/-- The complex conjugate of the matrix `Θ(x, y)` is `Θ(-x, -y)`. -/
theorem map_conj_phase (x y : ℝ) : (phase x y).map (starRingEnd ℂ) = phase (-x) (-y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phase, Matrix.diagonal, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  ring

/-- The complex matrix of a rotation is real: it is its own complex conjugate. -/
theorem map_conj_complexify (g : SO3) : (complexify g).map (starRingEnd ℂ) = complexify g := by
  ext i j
  simp [complexify, Complex.conj_ofReal]

/-- The flip of the total space: `(q, M) ↦ (flip q, M̄)`, with the flip
`(θ₀, θ₁, θ₂) ↦ (-θ₀, -θ₁, θ₂)` of the torus and the complex conjugate matrix. -/
def flipMap (p : Total) : Total :=
  ⟨(TorusAxis.flip (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).1,
    (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2.map (starRingEnd ℂ)), by
    obtain ⟨x, y, g, hx, hy, hM⟩ := p.2
    refine ⟨-x, -y, g, ?_, ?_, ?_⟩
    · change ((-x : ℝ) : AddCircle (1 : ℝ)) = TorusAxis.flip _ 0
      rw [TorusAxis.flip_apply_of_ne _ (by decide), ← hx, AddCircle.coe_neg]
    · change ((-y : ℝ) : AddCircle (1 : ℝ)) = TorusAxis.flip _ 1
      rw [TorusAxis.flip_apply_of_ne _ (by decide), ← hy, AddCircle.coe_neg]
    · change (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2.map (starRingEnd ℂ) = _
      rw [hM, Matrix.map_mul, map_conj_phase, map_conj_complexify]⟩

/-- The flip of the total space lies over the flip of the torus. -/
theorem proj_flipMap (p : Total) : proj (flipMap p) = TorusAxis.flip (proj p) :=
  rfl

/-- The flip of the total space commutes with the action of the rotation group. -/
theorem flipMap_smul (g : SO3ᵐᵒᵖ) (p : Total) : flipMap (g • p) = g • flipMap p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change ((p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 * complexify (unop g)).map
    (starRingEnd ℂ) = (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2.map (starRingEnd ℂ) *
      complexify (unop g)
  rw [Matrix.map_mul, map_conj_complexify]

/-- The flip of the total space is continuous. -/
theorem continuous_flipMap : Continuous flipMap :=
  ((TorusAxis.continuous_flip.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    ((continuous_snd.comp continuous_subtype_val).matrix_map Complex.continuous_conj)).subtype_mk _

/-- The complex matrix of the half-turn about the first axis commutes with `Θ(x, y)`: both are
diagonal. -/
theorem complexify_rotationPi_mul_phase (x y : ℝ) :
    complexify rotationPi * phase x y = phase x y * complexify rotationPi := by
  rw [complexify_rotationPi, phase, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

/-- The twist of the total space: `(q, M) ↦ (q, diag(1, -1, -1) M)`, the multiplication on the
left by the half-turn about the first axis, which commutes with the matrices `Θ(x, y)`. -/
def twist (p : Total) : Total :=
  ⟨((p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).1,
    complexify rotationPi * (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2), by
    obtain ⟨x, y, g, hx, hy, hM⟩ := p.2
    refine ⟨x, y, rotationPi * g, hx, hy, ?_⟩
    change complexify rotationPi * (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 = _
    rw [hM, ← Matrix.mul_assoc, complexify_rotationPi_mul_phase, Matrix.mul_assoc,
      ← complexify_mul]⟩

/-- The twist of the total space lies over the identity of the torus. -/
theorem proj_twist (p : Total) : proj (twist p) = proj p :=
  rfl

/-- The twist of the total space commutes with the action of the rotation group. -/
theorem twist_smul (g : SO3ᵐᵒᵖ) (p : Total) : twist (g • p) = g • twist p :=
  Subtype.ext (Prod.ext rfl (Matrix.mul_assoc _ _ _).symm)

/-- The twist of the total space is an involution. -/
theorem twist_twist (p : Total) : twist (twist p) = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change complexify rotationPi *
    (complexify rotationPi * (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2) = _
  rw [← Matrix.mul_assoc, complexify_rotationPi_mul_self, Matrix.one_mul]

/-- The twist of the total space is continuous. -/
theorem continuous_twist : Continuous twist :=
  ((continuous_fst.comp continuous_subtype_val).prodMk
    (continuous_const.matrix_mul (continuous_snd.comp continuous_subtype_val))).subtype_mk _

/-- The twist of the total space has no fixed point. -/
theorem twist_ne (p : Total) : twist p ≠ p := by
  intro h
  obtain ⟨x, y, g, -, -, hM⟩ := p.2
  have h2 : complexify rotationPi * (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 =
      (p : FlatTorus 3 × Matrix (Fin 3) (Fin 3) ℂ).2 := congrArg (fun q : Total => q.1.2) h
  rw [hM, ← Matrix.mul_assoc, complexify_rotationPi_mul_phase, Matrix.mul_assoc,
    ← complexify_mul] at h2
  have h3 : rotationPi * g = g := eq_of_phase_mul_complexify_eq h2
  have h4 : (rotationPi : Matrix (Fin 3) (Fin 3) ℝ) 1 1 = 1 := by
    rw [mul_eq_right.1 h3]
    rfl
  rw [coe_rotationPi] at h4
  norm_num at h4

/-- The identity of `[0, 1] × ℝ³ / ℤ³`, as a homeomorphism onto the cylinder charted over the
half-space. -/
def cylinderHomeomorph :
    Icc (0 : ℝ) 1 × FlatTorus 3 ≃ₜ Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × FlatTorus 3) :=
  Manifold.ModelChange.homeomorph _ _ _

/-- The product of the segment with the flat `SO(3)`-bundle, as a bundle over the cylinder
`[0, 1] × ℝ³ / ℤ³`: the pull-back of the bundle along the projection of the cylinder onto the
torus. -/
def cylinderBundle : SO3Bundle (Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × FlatTorus 3)) :=
  bundle.prod (Icc (0 : ℝ) 1) cylinderHomeomorph

/-- The point `(t, p)` of the product bundle lies over the point `(t, proj p)` of the
cylinder. -/
theorem cylinderBundle_proj (p : Icc (0 : ℝ) 1 × Total) :
    cylinderBundle.proj p = (ofProd (p.1, proj p.2) :
      Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × FlatTorus 3)) :=
  rfl

/-- The rotation group acts on the product bundle through the second factor. -/
theorem cylinderBundle_smul (g : SO3ᵐᵒᵖ) (p : Icc (0 : ℝ) 1 × Total) :
    (g • (show cylinderBundle.E from p) : cylinderBundle.E) = (p.1, g • p.2) :=
  rfl

/-- The bundle maps of the two ends of the cylinder: the copies `p ↦ (0, p)` and `p ↦ (1, p)`
of the bundle at the levels `0` and `1` of the product bundle. -/
def cylinderEnds : Total ⊕ Total → Icc (0 : ℝ) 1 × Total :=
  Sum.elim (fun p => (⊥, p)) fun p => (⊤, p)

/-- The bundle maps of the two ends of the cylinder are continuous. -/
theorem continuous_cylinderEnds : Continuous cylinderEnds :=
  (continuous_const.prodMk continuous_id).sumElim (continuous_const.prodMk continuous_id)

/-- The bundle maps of the two ends of the cylinder lie over the two levels `y ↦ (0, y)` and
`y ↦ (1, y)`. -/
theorem cylinderBundle_proj_cylinderEnds (q : Total ⊕ Total) :
    cylinderBundle.proj (cylinderEnds q) =
      Sum.elim (fun y => (ofProd (⊥, y) :
          Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × FlatTorus 3)))
        (fun y => ofProd (⊤, y)) (Sum.map proj proj q) := by
  rcases q with q | q <;> rfl

/-- The bundle maps of the two ends of the cylinder commute with the action of the rotation
group. -/
theorem cylinderEnds_smul (g : SO3ᵐᵒᵖ) (q : Total ⊕ Total) :
    cylinderEnds (Sum.map (g • ·) (g • ·) q) = (g • (show cylinderBundle.E from cylinderEnds q) :
      cylinderBundle.E) := by
  rcases q with q | q <;> rfl

/-- The bundle maps of the two ends of the cylinder with the flipped outgoing end: the copy
`p ↦ (0, p)` of the bundle at the level `0` and its flipped copy `p ↦ (1, flipMap p)` at the
level `1`. -/
def flipEnds : Total ⊕ Total → Icc (0 : ℝ) 1 × Total :=
  Sum.elim (fun p => (⊥, p)) fun p => (⊤, flipMap p)

/-- The bundle maps of the two ends of the flipped cylinder are continuous. -/
theorem continuous_flipEnds : Continuous flipEnds :=
  (continuous_const.prodMk continuous_id).sumElim (continuous_const.prodMk continuous_flipMap)

/-- The bundle maps of the two ends of the flipped cylinder lie over `y ↦ (0, y)` and
`y ↦ (1, flip y)`. -/
theorem cylinderBundle_proj_flipEnds (q : Total ⊕ Total) :
    cylinderBundle.proj (flipEnds q) =
      Sum.elim (fun y => (ofProd (⊥, y) :
          Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × FlatTorus 3)))
        (fun y => ofProd (⊤, TorusAxis.flip y)) (Sum.map proj proj q) := by
  rcases q with q | q <;> rfl

/-- The bundle maps of the two ends of the flipped cylinder commute with the action of the
rotation group. -/
theorem flipEnds_smul (g : SO3ᵐᵒᵖ) (q : Total ⊕ Total) :
    flipEnds (Sum.map (g • ·) (g • ·) q) = (g • (show cylinderBundle.E from flipEnds q) :
      cylinderBundle.E) := by
  rcases q with q | q
  · rfl
  · exact congrArg (Prod.mk (⊤ : Icc (0 : ℝ) 1)) (flipMap_smul g q)

/-- The bundle maps of the two ends of the cylinder, both through the twist: the twisted copies
`p ↦ (0, twist p)` and `p ↦ (1, twist p)` of the bundle at the levels `0` and `1`. -/
def twistEnds : Total ⊕ Total → Icc (0 : ℝ) 1 × Total :=
  Sum.elim (fun p => (⊥, twist p)) fun p => (⊤, twist p)

/-- The twisted bundle maps of the two ends of the cylinder are continuous. -/
theorem continuous_twistEnds : Continuous twistEnds :=
  (continuous_const.prodMk continuous_twist).sumElim (continuous_const.prodMk continuous_twist)

/-- The twisted bundle maps of the two ends of the cylinder lie over the two levels
`y ↦ (0, y)` and `y ↦ (1, y)`. -/
theorem cylinderBundle_proj_twistEnds (q : Total ⊕ Total) :
    cylinderBundle.proj (twistEnds q) =
      Sum.elim (fun y => (ofProd (⊥, y) :
          Manifold.ProdOverHalfSpace 3 (Icc (0 : ℝ) 1 × FlatTorus 3)))
        (fun y => ofProd (⊤, y)) (Sum.map proj proj q) := by
  rcases q with q | q <;> rfl

/-- The twisted bundle maps of the two ends of the cylinder commute with the action of the
rotation group. -/
theorem twistEnds_smul (g : SO3ᵐᵒᵖ) (q : Total ⊕ Total) :
    twistEnds (Sum.map (g • ·) (g • ·) q) = (g • (show cylinderBundle.E from twistEnds q) :
      cylinderBundle.E) := by
  rcases q with q | q
  · exact congrArg (Prod.mk (⊥ : Icc (0 : ℝ) 1)) (twist_smul g q)
  · exact congrArg (Prod.mk (⊤ : Icc (0 : ℝ) 1)) (twist_smul g q)

end InstantonFloer.TorusBundle
