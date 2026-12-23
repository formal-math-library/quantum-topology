/-
The round circle of the cube with vertical framing, as a framed oriented link of space.
-/
import Canon.Lasagna.FramedLink
import Canon.Lemmas.RibbonGraph.SpaceDrawing
import Canon.Published3.RibbonGraph.Unknot

/-!
# The round circle as a framed oriented link

## Main definition

* `Published3.roundLink`: the horizontal circle of radius `1/4` around the centre of the cube, run
  counterclockwise and framed by the vertical unit vector.

## Main result

* `Published3.mem_strands_spaceGraph_unknot`: the points of the coloured unknot of space, with their
  tangent and framing vectors.
-/

open CategoryTheory RibbonGraphB Set
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace Published3

/-- The horizontal circle of radius `1/4` around the centre of the cube, run counterclockwise when
seen from above, with the vertical unit vector as its framing field. -/
def roundLink : Lasagna.OrientedFramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) where
  tangents := {v | ∃ s : ℝ, ∃ a > (0 : ℝ), v = ⟨roundStrand s, a • deriv roundStrand s⟩}
  framing := {v | ∃ s : ℝ, v = ⟨roundStrand s, ((0, 0, 1) : ℝ × ℝ × ℝ)⟩}
  exists_parametrization' := by
    have hpi := Real.pi_pos
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have hd : ∀ t : ℝ, HasDerivAt (fun t => roundStrand (t / (2 * Real.pi)))
        ((2 * Real.pi)⁻¹ • deriv roundStrand (t / (2 * Real.pi))) t := fun t => by
      have h1 := (hasDerivAt_id t).div_const (2 * Real.pi)
      rw [one_div] at h1
      rw [deriv_roundStrand]
      exact (hasDerivAt_roundStrand (t / (2 * Real.pi))).scomp t h1
    have hm : ∀ t : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => roundStrand (t / (2 * Real.pi))) t
        (1 : ℝ) : ℝ × ℝ × ℝ) = (2 * Real.pi)⁻¹ • deriv roundStrand (t / (2 * Real.pi)) := fun t =>
      (DFunLike.congr_fun mfderiv_eq_fderiv (1 : ℝ)).trans
        ((fderiv_apply_one_eq_deriv (f := fun t => roundStrand (t / (2 * Real.pi)))).trans
          (hd t).deriv)
    have hs : ∀ (a : ℝ) (v : ℝ × ℝ × ℝ), (a * (2 * Real.pi)) • (2 * Real.pi)⁻¹ • v = a • v :=
      fun a v => by rw [smul_smul, mul_inv_cancel_right₀ h2pi]
    have h0 : ∀ s, deriv roundStrand s ≠ 0 := fun s h => by
      have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      rw [deriv_roundStrand, Prod.ext_iff, Prod.ext_iff] at h
      obtain ⟨h2, h3, -⟩ := h
      simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero, mul_eq_zero] at h2 h3
      rw [h2.resolve_left (by positivity), h3.resolve_left (by positivity)] at h1
      norm_num at h1
    let K : Knot.Link 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) 1 :=
      { toFun := fun _ t => roundStrand (t / (2 * Real.pi))
        contMDiff' := fun _ => (contDiff_roundStrand.comp (contDiff_id.div_const _)).contMDiff
        periodic' := fun _ t => by
          simp only [add_div, div_self h2pi]
          exact periodic_roundStrand _
        mfderiv_ne_zero' := fun _ t h => smul_ne_zero (inv_ne_zero h2pi) (h0 _)
          ((hm t).symm.trans (DFunLike.congr_fun h (1 : ℝ)))
        injective' := fun i j s t h => by
          obtain ⟨k, hk⟩ := roundStrand_eq_iff.1 h
          refine ⟨Subsingleton.elim _ _, k, ?_⟩
          rw [← sub_div, div_eq_iff h2pi] at hk
          exact hk }
    refine ⟨1, K, fun _ t => ⟨roundStrand (t / (2 * Real.pi)), ((0, 0, 1) : ℝ × ℝ × ℝ)⟩,
      fun _ t => ?_, fun _ t => ?_, fun _ _ => rfl, fun _ t c h => ?_, ?_, ?_⟩
    · refine Bundle.contMDiffAt_totalSpace.2 ⟨K.contMDiff 0 t, ?_⟩
      simpa using contMDiffAt_const
    · exact congrArg (fun p : ℝ × ℝ × ℝ =>
        (⟨p, ((0, 0, 1) : ℝ × ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) (K.periodic 0 t)
    · have h1 : ((0, 0, 1) : ℝ × ℝ × ℝ) =
          c • (2 * Real.pi)⁻¹ • deriv roundStrand (t / (2 * Real.pi)) :=
        (eq_of_heq (Bundle.TotalSpace.mk.inj h).2).trans (congrArg (c • ·) (hm t))
      rw [deriv_roundStrand] at h1
      simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1
    · ext v
      constructor
      · rintro ⟨s, a, ha, rfl⟩
        refine ⟨0, 2 * Real.pi * s, a * (2 * Real.pi), by positivity,
          (congrArg (fun s => (⟨roundStrand s, a • deriv roundStrand s⟩ :
            TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) (mul_div_cancel_left₀ s h2pi).symm).trans
          (congrArg (Bundle.TotalSpace.mk _)
            ((congrArg ((a * (2 * Real.pi)) • ·) (hm _)).trans (hs a _)).symm)⟩
      · rintro ⟨i, t, a, ha, rfl⟩
        refine ⟨t / (2 * Real.pi), a * (2 * Real.pi)⁻¹, by positivity, ?_⟩
        refine congrArg (Bundle.TotalSpace.mk _) ((congrArg (a • ·) (hm t)).trans (smul_smul _ _ _))
    · ext v
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨0, 2 * Real.pi * s, congrArg (fun s => (⟨roundStrand s, ((0, 0, 1) : ℝ × ℝ × ℝ)⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))) (mul_div_cancel_left₀ s h2pi).symm⟩
      · rintro ⟨i, t, rfl⟩
        exact ⟨_, rfl⟩

/-- The points of the coloured unknot of space, with their tangent and framing vectors. -/
theorem mem_strands_spaceGraph_unknot {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (X : C) (z : Σ x : ℝ × ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x ×
      TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x × C) :
    z ∈ (spaceGraph (RibbonGraph.unknot X)).strands ↔
      ∃ s : ℝ, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨roundStrand s,
        a • deriv roundStrand s, b • (0, 0, 1) + c • deriv roundStrand s, X⟩ := by
  have hid : ∀ p v : ℝ × ℝ × ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) id p v : ℝ × ℝ × ℝ) = v :=
    fun p v => DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (x := p)) v
  constructor
  · rintro ⟨_, ⟨r, s, -, a, ha, b, hb, c, rfl⟩, rfl⟩
    refine ⟨s, a, ha, b, hb, c, congrArg (Sigma.mk _) (Prod.ext ((hid _ _).trans ?_)
      (Prod.ext (hid _ _) rfl))⟩
    exact congrArg (· • deriv roundStrand s) (mul_one a)
  · rintro ⟨s, a, ha, b, hb, c, rfl⟩
    have h : roundStrand (Int.fract s) = roundStrand s :=
      roundStrand_eq_iff.2 ⟨-⌊s⌋, by rw [Int.fract]; push_cast; ring⟩
    have h' : deriv roundStrand (Int.fract s) = deriv roundStrand s := by
      have h1 : (fun t => roundStrand (t + 1)) = roundStrand := funext periodic_roundStrand
      have h2 : Function.Periodic (deriv roundStrand) 1 := fun t => by
        rw [← deriv_comp_add_const, h1]
      rw [Int.fract]
      simpa using h2.sub_int_mul_eq (x := s) ⌊s⌋
    rw [← h, ← h']
    refine ⟨_, ⟨(0 : Fin 1), Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, a, ha, b,
      hb, c, rfl⟩, congrArg (Sigma.mk _) (Prod.ext ((hid _ _).trans ?_) (Prod.ext (hid _ _) rfl))⟩
    exact congrArg (· • deriv roundStrand (Int.fract s)) (mul_one a)

end Published3

end
