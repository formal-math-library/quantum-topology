import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerTheory.TorusTwist.Twist
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diagram.CliffordPointed
import Canon.Published3.HeegaardFloer.GenusOneDiagrams
import Canon.Published3.Topology.CliffordTorus

/-!
# The standard diagram of genus one of the three-sphere

The proofs about rational surgery draw the standard diagram with the meridian and the longitude
through the angle `π` and the basepoint `(0, -π / 2)`.  The official diagram has the circles
through the angle `0` and the basepoint `(π / 2, π)`.

## Main results

* `Published3.Links.CliffordDiagram.areDiffeomorphic_lensDiagram`: an orientation-preserving
  diffeomorphism of the torus carries the first diagram to the second.
* `Published3.Links.CliffordDiagram.lowerBody_eq_cliffordLower`: the solid tori agree.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis FloerTheory.TorusTwist

noncomputable section

namespace Published3.Links.CliffordDiagram

/-- A Möbius map of the first angle and its inverse on the second, followed by a half turn. -/
def move (s : ℝ) (p : AngleTorus) : AngleTorus :=
  AngleTorus.mk (Circle.exp π * circleMoebius s p.1) (Circle.exp π * circleMoebius (-s) p.2)

/-- The inverse map. -/
def moveBack (s : ℝ) (p : AngleTorus) : AngleTorus :=
  AngleTorus.mk (circleMoebius (-s) (Circle.exp π * p.1)) (circleMoebius s (Circle.exp π * p.2))

/-- Two half turns cancel. -/
theorem exp_pi_mul_exp_pi_mul (u : Circle) : Circle.exp π * (Circle.exp π * u) = u := by
  rw [← mul_assoc, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi, one_mul]

/-- The derivative of a Möbius map at a point of the circle. -/
theorem hasDerivAt_moebius (s : ℝ) (v : Circle) :
    HasDerivAt (moebius s) (4 / (2 - (s : ℂ) * Complex.I * ((v : ℂ) + 1)) ^ 2) (v : ℂ) := by
  have h1 : HasDerivAt (fun v : ℂ => (s : ℂ) * Complex.I * (v + 1)) ((s : ℂ) * Complex.I)
      (v : ℂ) := by
    simpa using ((hasDerivAt_id (v : ℂ)).add_const 1).const_mul ((s : ℂ) * Complex.I)
  have h2 : HasDerivAt (fun v : ℂ => 2 * v) 2 (v : ℂ) := by
    simpa using (hasDerivAt_id (v : ℂ)).const_mul 2
  refine ((h2.add h1).div (h1.const_sub 2) (den_ne_zero s v)).congr_deriv ?_
  congr 1
  simp
  ring

/-- The Möbius maps are smooth near the circle. -/
theorem contDiffAt_moebius (s : ℝ) (v : Circle) : ContDiffAt ℝ ∞ (moebius s) (v : ℂ) := by
  have h1 : ContDiffAt ℂ ∞ (fun v : ℂ => (s : ℂ) * Complex.I * (v + 1)) v :=
    contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const)
  exact (((contDiffAt_const.mul contDiffAt_id).add h1).div (contDiffAt_const.sub h1)
    (den_ne_zero s v)).restrict_scalars ℝ

/-- The map is smooth. -/
theorem contMDiff_move (s : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (move s) := by
  have h (t : ℝ) (v : Circle) :
      ContDiffAt ℝ ∞ (fun z : ℂ => (Circle.exp π : ℂ) * moebius t z) (v : ℂ) :=
    contDiffAt_const.mul (contDiffAt_moebius t v)
  exact contMDiff_of_coord
    (fun p => (h s p.1).contMDiffAt.comp (f := fun q : AngleTorus => (q.1 : ℂ)) p
      (contMDiff_coord_fst p))
    fun p => (h (-s) p.2).contMDiffAt.comp (f := fun q : AngleTorus => (q.2 : ℂ)) p
      (contMDiff_coord_snd p)

/-- The inverse map is smooth. -/
theorem contMDiff_moveBack (s : ℝ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (moveBack s) := by
  have h (t : ℝ) (v : Circle) :
      ContDiffAt ℝ ∞ (fun z : ℂ => moebius t ((Circle.exp π : ℂ) * z)) (v : ℂ) :=
    (contDiffAt_moebius t (Circle.exp π * v)).comp (v : ℂ) (contDiffAt_const.mul contDiffAt_id)
  exact contMDiff_of_coord
    (fun p => (h (-s) p.1).contMDiffAt.comp (f := fun q : AngleTorus => (q.1 : ℂ)) p
      (contMDiff_coord_fst p))
    fun p => (h s p.2).contMDiffAt.comp (f := fun q : AngleTorus => (q.2 : ℂ)) p
      (contMDiff_coord_snd p)

/-- The map as a diffeomorphism. -/
def moveDiffeo (s : ℝ) : AngleTorus ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ AngleTorus where
  toFun := move s
  invFun := moveBack s
  left_inv p := by
    refine Prod.ext ?_ ?_
    · change circleMoebius (-s) (Circle.exp π * (Circle.exp π * circleMoebius s p.1)) = p.1
      rw [exp_pi_mul_exp_pi_mul, circleMoebius_add, neg_add_cancel, circleMoebius_zero]
    · change circleMoebius s (Circle.exp π * (Circle.exp π * circleMoebius (-s) p.2)) = p.2
      rw [exp_pi_mul_exp_pi_mul, circleMoebius_add, add_neg_cancel, circleMoebius_zero]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · change Circle.exp π * circleMoebius s (circleMoebius (-s) (Circle.exp π * p.1)) = p.1
      rw [circleMoebius_add, add_neg_cancel, circleMoebius_zero, exp_pi_mul_exp_pi_mul]
    · change Circle.exp π * circleMoebius (-s) (circleMoebius s (Circle.exp π * p.2)) = p.2
      rw [circleMoebius_add, neg_add_cancel, circleMoebius_zero, exp_pi_mul_exp_pi_mul]
  contMDiff_toFun := contMDiff_move s
  contMDiff_invFun := contMDiff_moveBack s

/-- Read by angles, a Möbius map has a positive derivative. -/
theorem exists_hasDerivAt_angle (s : ℝ) (v : Circle) : ∃ k : ℝ, 0 < k ∧
    HasDerivAt (fun θ : ℝ => ((Circle.exp π * circleMoebius s (v * Circle.exp θ) /
      (Circle.exp π * circleMoebius s v) : Circle) : ℂ).arg) k 0 := by
  set D := 2 - (s : ℂ) * Complex.I * ((v : ℂ) + 1) with hD
  have hD0 : D ≠ 0 := den_ne_zero s v
  have hN : 2 * (v : ℂ) + (s : ℂ) * Complex.I * ((v : ℂ) + 1) = v * starRingEnd ℂ D := by
    have hv : starRingEnd ℂ (v : ℂ) * (v : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
    simp [hD, map_ofNat]
    linear_combination (-(s : ℂ) * Complex.I) * hv
  refine ⟨4 / Complex.normSq D, div_pos four_pos (Complex.normSq_pos.2 hD0), ?_⟩
  have he : HasDerivAt (fun θ : ℝ => (v : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
      ((v : ℂ) * Complex.I) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).const_mul (v : ℂ)
  have h0 : (v : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = v := by simp
  have hM : moebius s v ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_moebius]; exact one_ne_zero)
  have h1 := ((h0.symm ▸ hasDerivAt_moebius s v :
    HasDerivAt (moebius s) _ ((v : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * Complex.I))).comp
      (0 : ℝ) he).div_const (moebius s v)
  have h2 := h1.clog_real (by
    simp only [Function.comp_apply, h0, div_self hM]
    exact Complex.one_mem_slitPlane)
  have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2
  refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  · have hDc : starRingEnd ℂ D ≠ 0 := (map_ne_zero _).2 hD0
    have hv := Circle.coe_ne_zero v
    have e : 4 / D ^ 2 * ((v : ℂ) * Complex.I) / moebius s v =
        ((4 / Complex.normSq D : ℝ) : ℂ) * Complex.I := by
      rw [moebius, hN, ← hD, Complex.ofReal_div, ← Complex.mul_conj]
      push_cast
      field_simp
    simp only [Function.comp_apply, h0, div_self hM, div_one, ← hD, e]
    simp
  · simp only [mul_div_mul_left_eq_div, Function.comp_apply, Complex.imCLM_apply, Complex.log_im,
      Circle.coe_div, coe_circleMoebius, Circle.coe_mul, Circle.coe_exp]

/-- The derivative of the map at a point. -/
abbrev moveDeriv (s : ℝ) (p : AngleTorus) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (move s) p

/-- The derivative of the map multiplies both angles by positive numbers. -/
theorem exists_moveDeriv (s : ℝ) (p : AngleTorus) : ∃ k l : ℝ, 0 < k ∧ 0 < l ∧
    moveDeriv s p 1 = k ∧ moveDeriv s p Complex.I = l * Complex.I := by
  obtain ⟨k, hk, hk'⟩ := exists_hasDerivAt_angle s p.1
  obtain ⟨l, hl, hl'⟩ := exists_hasDerivAt_angle (-s) p.2
  have h0 (c : Circle) : (((c / c : Circle) : ℂ).arg : ℂ) = 0 := by simp
  refine ⟨k, l, hk, hl, ?_, ?_⟩
  · have h1 : velocity (fun u => AngleTorus.mk u p.2) p.1 = 1 :=
      AngleTorus.deriv_chartAt_fst p.2 p.1
    have h := velocity_comp (contMDiff_move s) (fun u => AngleTorus.mk u p.2) p.1
      (by rw [h1]; exact one_ne_zero)
    rw [h1] at h
    refine h.symm.trans (HasDerivAt.deriv ?_)
    refine hk'.ofReal_comp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
    exact (AngleTorus.chartAt_mk_apply _ _ _ _).trans
      ((congrArg (_ + · * Complex.I) (h0 _)).trans (by rw [zero_mul, add_zero]; rfl))
  · have h1 : velocity (fun u => AngleTorus.mk p.1 u) p.2 = Complex.I :=
      AngleTorus.deriv_chartAt_snd p.1 p.2
    have h := velocity_comp (contMDiff_move s) (fun u => AngleTorus.mk p.1 u) p.2
      (by rw [h1]; exact Complex.I_ne_zero)
    rw [h1] at h
    refine h.symm.trans (HasDerivAt.deriv ?_)
    refine (hl'.ofReal_comp.mul_const Complex.I).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ => ?_)
    exact (AngleTorus.chartAt_mk_apply _ _ _ _).trans
      ((congrArg (· + _) (h0 _)).trans (zero_add _))

/-- The map preserves the orientation. -/
theorem isOrientationPreservingOn_move (s : ℝ) : IsOrientationPreservingOn (moveDiffeo s) univ := by
  intro p _
  obtain ⟨k, l, hk, hl, h1, hI⟩ := exists_moveDeriv s p
  change 0 < LinearMap.det (moveDeriv s p : ℂ →ₗ[ℝ] ℂ)
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, h1, hI, mul_pos hk hl]

/-- **The standard diagram of genus one of the three-sphere agrees** with the official one: an
orientation-preserving diffeomorphism of the torus carries the circles and the basepoint of the one
to those of the other. -/
theorem areDiffeomorphic_lensDiagram : PointedDiagram.AreDiffeomorphic
    FurtherProofs.RationalSurgery.FloerAnalysis.CliffordDiagram.diagram ∅
    (lensDiagram 1 0 one_ne_zero isCoprime_one_left) ∅ := by
  have hs (t : ℝ) : Function.Surjective fun u => Circle.exp π * circleMoebius t u := fun v =>
    ⟨circleMoebius (-t) (Circle.exp π * v), by
      simp only [circleMoebius_add, add_neg_cancel, circleMoebius_zero, exp_pi_mul_exp_pi_mul]⟩
  have h1 (t : ℝ) : Circle.exp π * circleMoebius t (Circle.exp π) = 1 := by
    rw [circleMoebius_exp_pi]
    simpa using exp_pi_mul_exp_pi_mul 1
  refine ⟨moveDiffeo (-1), ⟨isOrientationPreservingOn_move _, ?_, ?_, ?_⟩, image_empty _⟩
  · refine congrArg range (funext fun i : Fin 1 => ?_)
    refine (congrArg range (funext fun u => congrArg (AngleTorus.mk _) (h1 _))).trans
      ((hs (-1)).range_comp fun u => AngleTorus.mk u 1)
  · refine congrArg range (funext fun i : Fin 1 => ?_)
    refine (congrArg range (funext fun u => congrArg (AngleTorus.mk · _) (h1 _))).trans
      (((hs (- -1)).range_comp fun u => AngleTorus.mk 1 u).trans ?_)
    refine congrArg range (funext fun u => ?_)
    change AngleTorus.mk 1 u = AngleTorus.mk (u ^ (-0 : ℤ)) (u ^ ((1 : ℕ) : ℤ))
    simp
  · have e0 : circleMoebius (-1) 1 = Circle.exp (-(π / 2)) := by
      have h : ((Circle.exp (-(π / 2)) : Circle) : ℂ) = -Complex.I := by
        apply Complex.ext <;> simp [Circle.coe_exp]
      refine Circle.ext ?_
      rw [h, coe_circleMoebius, moebius, div_eq_iff (den_ne_zero _ _)]
      apply Complex.ext <;> simp <;> norm_num
    have e : move (-1) (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) =
        AngleTorus.mk (Circle.exp (π / (2 * (1 : ℕ)))) (Circle.exp π) := by
      refine Prod.ext ?_ ?_
      · change Circle.exp π * circleMoebius (-1) 1 = Circle.exp (π / (2 * (1 : ℕ)))
        rw [e0, ← Circle.exp_add]
        congr 1
        push_cast
        ring
      · change Circle.exp π * circleMoebius (- -1) (Circle.exp (-(π / 2))) = Circle.exp π
        rw [← e0, circleMoebius_add, neg_add_cancel, circleMoebius_zero, mul_one]
    refine (congrArg _ (range_const (ι := Fin 1))).trans
      ((image_singleton.trans ?_).trans (range_const (ι := Fin 1)).symm)
    exact congrArg _ e

/-- **The lower solid torus agrees** with the official one. -/
theorem lowerBody_eq_cliffordLower :
    FurtherProofs.RationalSurgery.FloerAnalysis.CliffordDiagram.lowerBody = cliffordLower := by
  ext x
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  change x.1 0 ^ 2 + x.1 1 ^ 2 ≤ x.1 2 ^ 2 + x.1 3 ^ 2 ↔ x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2
  constructor <;> intro h' <;> linarith

end Published3.Links.CliffordDiagram
