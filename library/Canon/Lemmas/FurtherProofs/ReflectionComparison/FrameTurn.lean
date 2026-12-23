import Canon.Lemmas.FurtherProofs.ReflectionComparison.BallExtension
import Canon.Lemmas.FurtherProofs.ReflectionComparison.HopfLoop
import Canon.Lemmas.StableHomotopy.ThomLine

/-!
# The Hopf map in the Thom spectrum of a group that contains the rotations

The Hopf map `(c, a) ↦ c ā / |a|` differs from the projection `(c, a) ↦ c` by a rotation.  In the
Thom spectrum of a group of rotations a point `[p, A, v]` does not change if a rotation is applied
to the frame `A` and to `p`, so there the Hopf map extends over the ball: the vectors of the frame
are turned into the plane of `v`, and `v` into the plane of the first two of them.

## Main results

* `FurtherProofs.ReflectionComparison.homotopic_const_of_turn`: the Hopf map is homotopic to the
  constant loop in such a spectrum.
-/

open StiefelThom Topology Matrix
open scoped unitInterval ComplexConjugate

noncomputable section

namespace FurtherProofs.ReflectionComparison

/-- The rotation of the plane of the first two coordinates of `ℝ⁴` by a complex number. -/
def turn (l : ℂ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![l.re, -l.im, 0, 0; l.im, l.re, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The frame of four vectors of `ℝ² ⊕ ℝ⁴` of which the first two lie between the plane `ℝ²` and the
plane of the first two coordinates of `ℝ⁴`, where they are turned by a complex number. -/
def turnFrame (r : ℝ) (l : ℂ) : Matrix (Fin 2 ⊕ Fin 4) (Fin 4) ℝ :=
  Matrix.of (Sum.elim ![![√(1 - r ^ 2), 0, 0, 0], ![0, √(1 - r ^ 2), 0, 0]]
    ![![r * l.re, -(r * l.im), 0, 0], ![r * l.im, r * l.re, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])

/-- The vector orthogonal to the frame. -/
def turnVec (r : ℝ) (l c : ℂ) : Fin 2 ⊕ Fin 4 → ℝ :=
  Sum.elim ![r * (c * conj l).re, r * (c * conj l).im]
    ![-(√(1 - r ^ 2) * c.re), -(√(1 - r ^ 2) * c.im), 0, 0]

/-- The squares of the two lengths have sum one. -/
theorem sqrt_mul_self_add (r : I) :
    √(1 - (r : ℝ) ^ 2) * √(1 - (r : ℝ) ^ 2) + (r : ℝ) * r = 1 := by
  rw [Real.mul_self_sqrt (one_sub_sq_nonneg r)]
  ring

/-- The vectors of the frame are orthonormal. -/
theorem transpose_turnFrame_mul (r : I) (l : Circle) :
    (turnFrame r l)ᵀ * turnFrame r l = 1 := by
  have h := sqrt_mul_self_add r
  have hl := Circle.normSq_coe l
  rw [Complex.normSq_apply] at hl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnFrame, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ] <;>
    first | ring1 | linear_combination h + (r : ℝ) * r * hl

/-- The vector is orthogonal to the frame. -/
theorem transpose_turnFrame_mulVec (r : I) (l : Circle) (c : ℂ) :
    (turnFrame r l)ᵀ *ᵥ turnVec r l c = 0 := by
  funext i
  fin_cases i <;>
    simp [turnFrame, turnVec, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_succ] <;>
    ring1

/-- The length of the vector. -/
theorem turnVec_dotProduct (r : I) (l : Circle) (c : ℂ) :
    turnVec r l c ⬝ᵥ turnVec r l c = Complex.normSq c := by
  have h := sqrt_mul_self_add r
  have hl := Circle.normSq_coe l
  rw [Complex.normSq_apply] at hl
  simp only [turnVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_succ, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  simp
  linear_combination (c.re * c.re + c.im * c.im) * (h + (r : ℝ) * r * hl)

variable {P : Type}

/-- The point of the disc bundle given by the frame, the vector and a point `p`. -/
def turnDisc (p : P) (l : Circle) (r : I) (c : Metric.closedBall (0 : ℂ) 1) : Disc P true 2 4 4 :=
  ⟨(p, turnFrame r l, turnVec r l c), transpose_turnFrame_mul r l,
    fun _ => transpose_turnFrame_mulVec r l c,
    (turnVec_dotProduct r l c).trans_le (normSq_le_one c)⟩

/-- The point depends continuously on all data. -/
theorem continuous_turnDisc [TopologicalSpace P] :
    Continuous fun z : P × Circle × I × Metric.closedBall (0 : ℂ) 1 =>
      turnDisc z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  have hr : Continuous fun z : P × Circle × I × Metric.closedBall (0 : ℂ) 1 => (z.2.2.1 : ℝ) := by
    fun_prop
  have hl : Continuous fun z : P × Circle × I × Metric.closedBall (0 : ℂ) 1 => (z.2.1 : ℂ) := by
    fun_prop
  have hc : Continuous fun z : P × Circle × I × Metric.closedBall (0 : ℂ) 1 => (z.2.2.2 : ℂ) := by
    fun_prop
  have hs : Continuous fun z : P × Circle × I × Metric.closedBall (0 : ℂ) 1 =>
      √(1 - (z.2.2.1 : ℝ) ^ 2) := by fun_prop
  have hlr := Complex.continuous_re.comp hl
  have hli := Complex.continuous_im.comp hl
  have hcl : Continuous fun z : P × Circle × I × Metric.closedBall (0 : ℂ) 1 =>
      (z.2.2.2 : ℂ) * conj (z.2.1 : ℂ) := hc.mul (Complex.continuous_conj.comp hl)
  refine Continuous.subtype_mk (continuous_fst.prodMk (Continuous.prodMk ?_ ?_)) _
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases i with i | i <;> fin_cases i <;> fin_cases j
    all_goals first
      | exact continuous_const
      | exact hs
      | exact hr.mul hlr
      | exact hr.mul hli
      | exact (hr.mul hli).neg
  · refine continuous_pi fun i => ?_
    rcases i with i | i <;> fin_cases i
    all_goals first
      | exact continuous_const
      | exact hr.mul (Complex.continuous_re.comp hcl)
      | exact hr.mul (Complex.continuous_im.comp hcl)
      | exact (hs.mul (Complex.continuous_re.comp hc)).neg
      | exact (hs.mul (Complex.continuous_im.comp hc)).neg

/-- At the time zero the point does not depend on the rotation. -/
theorem turnDisc_zero (p : P) (l l' : Circle) (c : Metric.closedBall (0 : ℂ) 1) :
    turnDisc p l 0 c = turnDisc p l' 0 c := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · change turnFrame ((0 : I) : ℝ) l = turnFrame ((0 : I) : ℝ) l'
    simp [turnFrame]
  · change turnVec ((0 : I) : ℝ) l c = turnVec ((0 : I) : ℝ) l' c
    simp [turnVec]

section Space

variable {Γ : Type} [Group Γ] [MulAction Γ P] (ρ : Γ →* orthogonalGroup (Fin 4) ℝ)

/-- At the time one the frame is the frame of the coordinate vectors of `ℝ⁴`, turned. -/
theorem smul_extend_discPoint {g : Γ} {l : Circle}
    (hg : (ρ g⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) = turn l) (p : P) (c : Metric.closedBall (0 : ℂ) 1)
    (h : Complex.normSq (c * conj (l : ℂ)) ≤ 1) :
    Disc.smul ρ g (Disc.extend (Nat.zero_le 4) (fun _ => p) (discPoint (c * conj (l : ℂ)) h)) =
      turnDisc (g • p) l 1 c := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
  · change extendFrame (Nat.zero_le 4) 0 * (ρ g⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) =
      turnFrame ((1 : I) : ℝ) l
    rw [hg]
    ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;>
      simp [turnFrame, turn, extendFrame, Matrix.mul_apply]
  · change extendZero (Nat.zero_le 4) (ofComplex (c * conj (l : ℂ))) = turnVec ((1 : I) : ℝ) l c
    funext i
    rcases i with i | i <;> fin_cases i <;> simp [turnVec, extendZero, ofComplex]

/-- **The Hopf map is homotopic to the constant loop** in the Thom spectrum of a group with a
contractible space `P` that contains the rotations of a plane. -/
theorem homotopic_const_of_turn [TopologicalSpace P] [ContractibleSpace P] (p : P) {g : Circle → Γ}
    (hgc : Continuous fun l => g l • p)
    (hg : ∀ l, (ρ (g l)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) = turn l)
    (φ : pointThom ⟶ spectrum ρ P true 4)
    (hφ : ∀ x, SequentialSpectrum.Hom.app φ 2 (Space.mk _ x) =
      Space.mk ρ (Disc.extend (Nat.zero_le 4) (fun _ => p) x)) :
    GenLoop.Homotopic (φ.mapLoop 2 hopfLoop) GenLoop.const := by
  obtain ⟨p₀, ⟨H⟩⟩ := id_nullhomotopic P
  let H' := H.symm
  let f : C(Circle × I × Metric.closedBall (0 : ℂ) 1, Space ρ P true 4 2) :=
    ⟨fun z => Space.mk ρ (turnDisc (H' (z.2.1, g z.1 • p)) z.1 z.2.1 z.2.2), by
      refine (continuous_quotient_mk'.comp continuous_inl).comp (continuous_turnDisc.comp
        (Continuous.prodMk (H'.continuous.comp ?_) continuous_id))
      exact (continuous_fst.comp continuous_snd).prodMk (hgc.comp continuous_fst)⟩
  obtain ⟨G, hG⟩ := exists_ball_extension f (Space.base ρ)
    (fun l r c hc => Space.mk_eq_base ((turnVec_dotProduct r l c).trans hc)) (fun l l' c => by
      change Space.mk ρ (turnDisc (H' (0, g l • p)) l 0 c) =
        Space.mk ρ (turnDisc (H' (0, g l' • p)) l' 0 c)
      rw [H'.apply_zero, H'.apply_zero]
      exact congrArg (Space.mk ρ) (turnDisc_zero _ l l' c))
  refine homotopic_const_of_ball _ G fun t => ?_
  obtain ⟨l, ht⟩ := exists_phase t
  have hc : (cubeSphere t).1 ∈ Metric.closedBall (0 : ℂ) 1 := by
    have h := normSq_cubeSphere t
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    linarith [Complex.normSq_nonneg (cubeSphere t).2]
  have hp : (⟨cubeSphere t, cubeSphere_mem_ballTwo t⟩ : ballTwo) = polar (l, 1, ⟨_, hc⟩) := by
    refine Subtype.ext (Prod.ext rfl (ht.trans ?_))
    change _ = ((((1 : I) : ℝ) * √(1 - Complex.normSq (cubeSphere t).1) : ℝ) : ℂ) * l
    rw [Set.Icc.coe_one, one_mul]
  refine (congrArg G hp).trans ((hG _).trans ?_)
  change Space.mk ρ (turnDisc (H' (1, g l • p)) l 1 ⟨_, hc⟩) =
    SequentialSpectrum.Hom.app φ 2 (hopfLoop t)
  rw [H'.apply_one, hopfLoop_apply ht, hφ]
  exact (congrArg (Space.mk ρ) (smul_extend_discPoint ρ (hg l) p ⟨_, hc⟩
    (normSq_mul_conj_le t l)).symm).trans (Space.mk_smul (g l) _)

/-- The class of the Hopf map goes to the identity of `π_1` of such a spectrum. -/
theorem homotopyGroupMap_hopfLoop_eq_one [TopologicalSpace P] [ContractibleSpace P] (p : P)
    {g : Circle → Γ} (hgc : Continuous fun l => g l • p)
    (hg : ∀ l, (ρ (g l)⁻¹ : Matrix (Fin 4) (Fin 4) ℝ) = turn l)
    (φ : pointThom ⟶ spectrum ρ P true 4)
    (hφ : ∀ x, SequentialSpectrum.Hom.app φ 2 (Space.mk _ x) =
      Space.mk ρ (Disc.extend (Nat.zero_le 4) (fun _ => p) x)) :
    φ.homotopyGroupMap 1 (pointThom.homotopyGroupOf 1 0 (Quotient.mk _ hopfLoop)) = 1 := by
  refine (congrArg ((spectrum ρ P true 4).homotopyGroupOf 1 0) ((Quotient.sound
    (homotopic_const_of_turn ρ p hgc hg φ hφ) : Quotient.mk _ (φ.mapLoop 2 hopfLoop) = _).trans
      HomotopyGroup.one_def.symm)).trans (map_one _)

end Space

end FurtherProofs.ReflectionComparison
