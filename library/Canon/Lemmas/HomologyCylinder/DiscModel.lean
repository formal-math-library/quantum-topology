/-
The closed disc with its generator, its rotations and its radial twists.
-/
import Canon.Lemmas.HomologyCylinder.HemisphereBall
import Canon.Lemmas.SingularHomology.DetectionGenerator
import Canon.Lemmas.SingularHomology.RelativeHomotopy
import Canon.Lemmas.TopManifold.Basic

/-!
# The disc as a space

The closed disc has a generator of its second homology modulo the circle, and every generator is
the fundamental class of an orientation.  The homeomorphisms `y ↦ R(a (1 - ‖y‖)) y` fix the circle
pointwise; they and the rotations act as the identity on these classes.

## Main results

* `HomologyCylinder.Disc.exists_generator`, `HomologyCylinder.Disc.exists_rOrientation_disc`.
* `HomologyCylinder.Disc.map_turn`: a turning fixes the classes modulo the circle.
-/

open CategoryTheory Set Metric AlgebraicTopology TopManifold

noncomputable section

namespace HomologyCylinder.Disc

/-- The boundary of the disc is its circle. -/
theorem manifoldBoundary_D2 : manifoldBoundary 2 D2 = ballSphere 2 := boundary_closedBall

/-- The boundary of the 3-ball is its sphere. -/
theorem manifoldBoundary_D3 : manifoldBoundary 3 D3 = ballSphere 3 := boundary_closedBall

/-- A generator stays one when the subset is rewritten. -/
theorem span_eq_top_of_eq {X : Type} [TopologicalSpace X] {C C' : Set X} (hC : C = C') {n : ℕ}
    {d : relativeHomology ℤ (univ : Set X) C (subset_univ _) n}
    (h : Submodule.span ℤ {d} = ⊤) : Submodule.span ℤ
      {(hC ▸ d : relativeHomology ℤ (univ : Set X) C' (subset_univ _) n)} = ⊤ := by
  subst hC
  exact h

/-- A generator of the disc modulo its circle is the fundamental class of an orientation. -/
theorem exists_rOrientation_disc
    (d : relativeHomology ℤ (univ : Set D2) (manifoldBoundary 2 D2) (subset_univ _) 2)
    (hd : Submodule.span ℤ {d} = ⊤) : ∃ μ, IsRelativeFundamentalClass μ d :=
  exists_rOrientation_ball_of_span_eq_top two_ne_zero d hd

/-- The east point of the disc. -/
def east : D2 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The east point is on the circle. -/
theorem east_mem : east ∈ manifoldBoundary 2 D2 := by
  rw [manifoldBoundary_D2]
  change ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1
  simp

/-- The disc has a generator of its second homology modulo the circle. -/
theorem exists_generator :
    ∃ d : relativeHomology ℤ (univ : Set D2) (manifoldBoundary 2 D2) (subset_univ _) 2,
      Submodule.span ℤ {d} = ⊤ := by
  obtain ⟨d, hd⟩ := relativeHomology.exists_bijective_smul_ball ℤ 2
  exact ⟨manifoldBoundary_D2.symm ▸ d, span_eq_top_of_eq manifoldBoundary_D2.symm
    ((span_singleton_eq_top_iff_bijective_smul hd d).2 hd)⟩

/-- The rotation of the plane by the angle `θ`. -/
def rotVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]

/-- The rotation by zero is the identity. -/
theorem rotVec_zero (v : EuclideanSpace ℝ (Fin 2)) : rotVec 0 v = v := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rotVec]

/-- Rotations add their angles. -/
theorem rotVec_rotVec (θ θ' : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    rotVec θ (rotVec θ' v) = rotVec (θ + θ') v := by
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [rotVec, Real.cos_add, Real.sin_add] <;> ring

/-- Rotations keep norms. -/
theorem norm_rotVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ‖rotVec θ v‖ = ‖v‖ := by
  have h : ‖rotVec θ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_two, norm_sq_two]
    simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The rotations form a continuous family. -/
theorem continuous_rotVec : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => rotVec p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have h0 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_snd
  have h1 : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (PiLp.continuous_apply 2 _ 1).comp continuous_snd
  have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Real.cos p.1 :=
    Real.continuous_cos.comp continuous_fst
  have hs : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 2) => Real.sin p.1 :=
    Real.continuous_sin.comp continuous_fst
  fin_cases i
  · exact (hc.mul h0).sub (hs.mul h1)
  · exact (hs.mul h0).add (hc.mul h1)

/-- The turning of the disc by an angle which depends continuously on the norm. -/
def turn (f : C(ℝ, ℝ)) : C(D2, D2) :=
  ⟨fun y => ⟨rotVec (f ‖(y : EuclideanSpace ℝ (Fin 2))‖) y,
      mem_closedBall_zero_iff.2 ((norm_rotVec _ _).trans_le (mem_closedBall_zero_iff.1 y.2))⟩,
    Continuous.subtype_mk (continuous_rotVec.comp ((f.continuous.comp
      (continuous_norm.comp continuous_subtype_val)).prodMk continuous_subtype_val)) _⟩

/-- The turning, as a homeomorphism. -/
def turnHomeomorph (f : C(ℝ, ℝ)) : D2 ≃ₜ D2 where
  toFun := turn f
  invFun := turn (-f)
  left_inv y := Subtype.ext <| by
    simp [turn, norm_rotVec, rotVec_rotVec, rotVec_zero]
  right_inv y := Subtype.ext <| by
    simp [turn, norm_rotVec, rotVec_rotVec, rotVec_zero]
  continuous_toFun := (turn f).continuous
  continuous_invFun := (turn (-f)).continuous

/-- The angle of the twist of parameter `a`. -/
def twistAngle (a : ℝ) : C(ℝ, ℝ) := ⟨fun r => a * (1 - r), by fun_prop⟩

/-- The twist of parameter `a`: it fixes the circle. -/
def twist (a : ℝ) : D2 ≃ₜ D2 := turnHomeomorph (twistAngle a)

/-- The half turn of the disc. -/
def halfTurn : D2 ≃ₜ D2 := turnHomeomorph (ContinuousMap.const ℝ Real.pi)

/-- A twist fixes the circle. -/
theorem twist_fixes (a : ℝ) {y : D2} (hy : y ∈ manifoldBoundary 2 D2) : twist a y = y := by
  rw [manifoldBoundary_D2] at hy
  apply Subtype.ext
  change rotVec (a * (1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖)) y = y
  rw [show ‖(y : EuclideanSpace ℝ (Fin 2))‖ = 1 from hy, sub_self, mul_zero, rotVec_zero]

/-- The twist by zero is the identity. -/
theorem twist_zero : twist 0 = 1 := by
  ext1 y
  apply Subtype.ext
  change rotVec (0 * (1 - ‖(y : EuclideanSpace ℝ (Fin 2))‖)) y = y
  rw [zero_mul, rotVec_zero]

/-- A turning maps the circle into itself. -/
theorem mapsTo_turn (f : C(ℝ, ℝ)) :
    MapsTo (turn f) (manifoldBoundary 2 D2) (manifoldBoundary 2 D2) := by
  rw [manifoldBoundary_D2]
  intro y hy
  change ‖rotVec _ _‖ = 1
  rw [norm_rotVec]
  exact hy

/-- A turning acts as the identity on the classes of the disc modulo its circle. -/
theorem map_turn (f : C(ℝ, ℝ)) :
    relativeHomology.map ℤ (turn f) (subset_univ (manifoldBoundary 2 D2))
      (subset_univ (manifoldBoundary 2 D2)) (mapsTo_univ _ _) (mapsTo_turn f) 2 = 𝟙 _ := by
  let H : C(D2 × unitInterval, D2) :=
    ⟨fun p => ⟨rotVec ((p.2 : ℝ) * f ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖) p.1,
        mem_closedBall_zero_iff.2
          ((norm_rotVec _ _).trans_le (mem_closedBall_zero_iff.1 p.1.2))⟩,
      Continuous.subtype_mk (continuous_rotVec.comp (((continuous_subtype_val.comp
        continuous_snd).mul (f.continuous.comp (continuous_norm.comp
          (continuous_subtype_val.comp continuous_fst)))).prodMk
            (continuous_subtype_val.comp continuous_fst))) _⟩
  have hH : ∀ x ∈ manifoldBoundary 2 D2, ∀ t, H (x, t) ∈ manifoldBoundary 2 D2 := by
    rw [manifoldBoundary_D2]
    intro x hx t
    change ‖rotVec _ _‖ = 1
    rw [norm_rotVec]
    exact hx
  exact ((relativeHomology.map_eq_of_homotopy ℤ (f := ContinuousMap.id D2) (g := turn f)
    (mapsTo_id _) (mapsTo_turn f) H (fun x => Subtype.ext (by simp [H, rotVec_zero]))
    (fun x => Subtype.ext (by simp [H, turn])) hH 2).symm).trans
    (relativeHomology.map_id ℤ _ _ _ 2)

/-- The half turn moves the east point. -/
theorem halfTurn_east : halfTurn east ≠ east := by
  intro h
  have h' := congrArg (fun y : D2 => (y : EuclideanSpace ℝ (Fin 2)) 0) h
  simp [halfTurn, turnHomeomorph, turn, rotVec, east] at h'
  norm_num at h'

/-- A twist other than the identity. -/
theorem twist_pi_ne_one : twist Real.pi ≠ 1 := by
  intro h
  have hp : ‖(EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 2))‖ = 1 / 2 := by
    simp
  let y : D2 := ⟨EuclideanSpace.single 0 (1 / 2), mem_closedBall_zero_iff.2 (by rw [hp]; norm_num)⟩
  have h' := congrArg (fun F : D2 ≃ₜ D2 => ((F y : D2) : EuclideanSpace ℝ (Fin 2)) 1) h
  simp [twist, turnHomeomorph, turn, rotVec, twistAngle, y] at h'
  rw [show Real.pi * (1 - 2⁻¹) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h'
  norm_num at h'

end HomologyCylinder.Disc
