/-
The dual knot of an integral surgery on the unknot.
-/
import Canon.Lemmas.FloerApplications.LensSpace.UnknotSurgery
import Canon.Lemmas.GukovManolescu.TorusPlumbing.SurgeryMoves
import Canon.Lemmas.Knot.GreatCircleTubes
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.Manifold3.OrientedSurgeryTwist

/-!
# The dual knot of the unknot

The surgery with coefficient `p` on the unknot is the lens space `L(p, -1)`, and the dual knot is
the image of the circle `w = 0`, a core of the lens space.
-/

open Knot Knot.SphereTube Manifold3.UnknotSurgery Metric Set
open FarFloer.LensSpace
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.DualKnot

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {p : ℕ} {m : ℤ}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The coordinates of the points of the great circle. -/
theorem coords_tubeMap_zero (t : ℝ) :
    zCoord (tubeMap 0 (t, 0) : EuclideanSpace ℝ (Fin 4)) = Circle.exp t ∧
      wCoord (tubeMap 0 (t, 0) : EuclideanSpace ℝ (Fin 4)) = 0 := by
  rw [coe_tubeMap, tubeFun_zero, Circle.coe_exp]
  simp [zCoord, wCoord, Complex.ext_iff, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The image of the circle `w = 0` in a lens space, run through once. -/
def sideCore [T2Space M] (hp : 0 < p)
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p m (π ∘ Manifold3.complexCoordinates)) :
    Link (𝓡 3) M 1 :=
  have hd : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ π := by
    refine Manifold3.isLocalDiffeomorph_of_comp_coordSphere (p := p) (q := m) ?_
    rwa [show (Manifold3.coordSphere : _ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Manifold3.complexCoordinates from funext fun x => Subtype.ext rfl]
  have hc := hd.contMDiff.comp (contMDiff_tubeMap 0)
  { toFun := fun _ t => π (tubeMap 0 (t / p, 0))
    contMDiff' := fun _ => Tube.contMDiff_comp_curve hc (contDiff_id.div_const _) contDiff_const
    periodic' := fun _ t => by
      refine ((projection_eq_iff hπ _ _).2 ⟨1, ?_, ?_⟩).symm
      · rw [(coords_tubeMap_zero _).1, (coords_tubeMap_zero _).1, zpow_one, add_div,
          Circle.exp_add, Circle.coe_mul, mul_comm]
      · rw [(coords_tubeMap_zero _).2, (coords_tubeMap_zero _).2, mul_zero]
    mfderiv_ne_zero' := fun _ t => by
      refine Tube.mfderiv_comp_ne_zero hc ((hasDerivAt_id t).div_const (p : ℝ))
        (hasDerivAt_const t (0 : ℂ)) (Or.inl (by positivity)) ?_
      rw [mfderiv_comp _ ((hd.contMDiff _).mdifferentiableAt (by simp))
        ((contMDiff_tubeMap 0 _).mdifferentiableAt (by simp))]
      exact ((hd _).bijective_mfderiv (by simp)).injective.comp (mfderiv_tubeMap_injective 0 _)
    injective' := fun _ _ s t h => by
      refine ⟨Subsingleton.elim _ _, ?_⟩
      obtain ⟨k, hk, -⟩ := (projection_eq_iff hπ _ _).1 h
      rw [(coords_tubeMap_zero _).1, (coords_tubeMap_zero _).1, ← Circle.coe_mul,
        ← Circle.exp_zsmul, ← Circle.exp_add] at hk
      obtain ⟨j, hj⟩ := Circle.exp_eq_exp.1 (Subtype.ext hk)
      refine ⟨-(k + p * j), ?_⟩
      have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
      simp only [zsmul_eq_mul] at hj
      field_simp at hj
      push_cast
      linarith }

/-- **The dual knot of the unknot** for the surgery with coefficient `p` is a core of the lens space
`L(p, -1)`. -/
theorem exists_isSurgeryMap_sideCore {o : Manifold.Orientation (𝓡 3) M} (hp : 0 < p)
    (hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p (-1) (π ∘ Manifold3.complexCoordinates))
    (ho : (Manifold.sphereOrientation 3).Preserves o π) :
    ∃ (_ : T2Space M) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) ![(p : ℤ)] ![1] o g ∧
        (sideCore hp hπ).carrier = (g '' greatCircle.carrierᶜ)ᶜ := by
  obtain ⟨g, hg, hgc⟩ := exists_isSurgeryMap_of_projection (n := -1) hp hπ ho (by norm_num)
  have e : ∀ x : ℤ, (fun _ => x : Fin 1 → ℤ) = ![x] := fun x => funext fun i => by
    fin_cases i; rfl
  rw [neg_neg, e, e] at hg
  refine ⟨hg.1, g, hg, ?_⟩
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have himg : g '' greatCircle.carrierᶜ =
      π '' {y | wCoord (y : EuclideanSpace ℝ (Fin 4)) ≠ 0} := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := surjective_complMap ⟨y, hy⟩
      obtain rfl : (complMap x).1 = y := congrArg Subtype.val hx
      refine ⟨sphereSwap (scaledTube p (-1) x), ?_, (hgc x).symm⟩
      rw [mem_ofPred_eq, wCoord_sphereSwap, (coords_scaledTube p (-1) x).1]
      exact mul_ne_zero (by exact_mod_cast (inv_pos.2 (rho_pos x)).ne') (Complex.exp_ne_zero _)
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx⟩ := surjective_complMap ⟨y, (mem_complement_greatCircle y).2 hy⟩
      obtain rfl : (complMap x).1 = y := congrArg Subtype.val hx
      let x' : ℝ × ℂ := (p * x.1, Complex.exp (x.1 * Complex.I) * x.2)
      refine ⟨complMap x', (complMap x').2, (hgc x').trans (congrArg π ?_)⟩
      rw [coe_complMap]
      refine congrArg sphereSwap (Subtype.ext ?_)
      have h1 : rho (x.1, Complex.exp (x.1 * Complex.I) * x.2) = rho x := by
        simp [rho, Complex.norm_exp_ofReal_mul_I]
      have h2 : twist (-1) (x.1, Complex.exp (x.1 * Complex.I) * x.2) = twist 0 x := by
        simp [twist, ← mul_assoc, ← Complex.exp_add]
      rw [scaledTube_eq, coe_tubeMap, coe_tubeMap, mul_div_cancel_left₀ _ hp', tubeFun, tubeFun, h1,
        h2]
  have := hg.1
  have hC : (sideCore hp hπ).carrier = range fun t : ℝ => π (tubeMap 0 (t / p, 0)) := iSup_unique _
  rw [hC, himg]
  ext z
  constructor
  · rintro ⟨t, rfl⟩ ⟨y, hy, hyt⟩
    obtain ⟨k, -, hk⟩ := (projection_eq_iff hπ _ _).1 hyt.symm
    rw [(coords_tubeMap_zero _).2, mul_zero] at hk
    exact hy hk
  · intro hz
    obtain ⟨y, rfl⟩ := hπ.2.1 z
    set v := Manifold3.complexCoordinates y with hvdef
    have hw : wCoord (v : EuclideanSpace ℝ (Fin 4)) = 0 := by
      by_contra h
      exact hz ⟨v, h, rfl⟩
    have h1 : ‖zCoord (v : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      have := norm_sq_coords v
      rwa [hw, norm_zero, zero_pow two_ne_zero, add_zero,
        pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at this
    refine ⟨p * Complex.arg (zCoord (v : EuclideanSpace ℝ (Fin 4))), congrArg π (Subtype.ext ?_)⟩
    rw [mul_div_cancel_left₀ _ hp']
    refine ext_coords ?_ ((coords_tubeMap_zero _).2.trans hw.symm)
    rw [(coords_tubeMap_zero _).1, Circle.coe_exp]
    simpa [h1] using Complex.norm_mul_exp_arg_mul_I (zCoord (v : EuclideanSpace ℝ (Fin 4)))

/-- The surgery with coefficient `1 / n` on the unknot gives the 3-sphere back. -/
theorem exists_isSurgeryMap_sphere (n : ℤ) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) ![1] ![n]
        (Manifold.sphereOrientation 3) g := by
  have e : ∀ x : ℤ, (fun _ => x : Fin 1 → ℤ) = ![x] := fun x => funext fun i => by
    fin_cases i; rfl
  have hπ : Manifold3.IsLensSpaceProjection (𝓡 3) 1 1
      ((id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) ∘ Manifold3.complexCoordinates) := by
    rw [Function.id_comp, show Manifold3.complexCoordinates = Manifold3.coordSphere from
      funext fun x => Subtype.ext rfl]
    exact ⟨Manifold3.coordSphere.isLocalDiffeomorph, Manifold3.coordSphere.surjective,
      fun x y => (Manifold3.coordSphere.injective.eq_iff).trans
        (Manifold3.LensSpace.mk_injective_of_exp_eq_one (by simp) 1).eq_iff.symm⟩
  obtain ⟨g, hg, -⟩ := exists_isSurgeryMap_of_projection (n := -n)
    (o := Manifold.sphereOrientation 3) Nat.one_pos hπ (Manifold.Orientation.Preserves.id _)
    Int.modEq_one
  rw [neg_neg, e, e, Nat.cast_one] at hg
  exact ⟨g, hg⟩

/-- The parallel of the tube with `k` twists of the great circle winds `k` times about it. -/
theorem hasFraming_tube (k : ℤ) : (tube k).HasFraming 0 k := by
  have h := ((tube 0).hasFraming_twist_iff (fun _ => k) 0 0).2
    ((Tube.isZeroFramed_iff_forall_hasFraming_zero _).1 ((tube_isZeroFramed_iff 0).2 rfl) 0)
  rwa [zero_add, ← tube_eq_twist] at h

/-- **The dual knot of the unknot** with framing `p ≥ 1` is the core `w = 0` of the lens space
`L(p, -1)`. -/
theorem exists_isSurgeryMap_core (hp : 0 < p) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Manifold3.LensSpace p (-1)))
      (_ : IsManifold (𝓡 3) ∞ (Manifold3.LensSpace p (-1)))
      (o : Manifold.Orientation (𝓡 3) (Manifold3.LensSpace p (-1)))
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → Manifold3.LensSpace p (-1))
      (C : Link (𝓡 3) (Manifold3.LensSpace p (-1)) 1),
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube p) ![0] ![1] o g ∧
        C.carrier = (g '' greatCircle.carrierᶜ)ᶜ ∧
          ∀ (t : ℝ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1),
            (x : EuclideanSpace ℂ (Fin 2)) = !₂[Complex.exp (t / p * Complex.I), 0] →
              C 0 t = Manifold3.LensSpace.mk p (-1) x := by
  obtain ⟨cs, hM, hloc⟩ := Manifold3.LensSpace.exists_chartedSpace_isManifold_smooth p hp (-1)
    (isCoprime_one_right (x := (p : ℤ))).neg_right
  have h : Manifold3.IsLensSpaceProjection (𝓡 3) p (-1) (Manifold3.LensSpace.mk p (-1)) :=
    ⟨hloc, Quotient.mk_surjective, fun _ _ => Iff.rfl⟩
  obtain ⟨o, ho⟩ := h.exists_orientation
  have hπ : Manifold3.IsLensSpaceProjection (𝓡 3) p (-1)
      ((Manifold3.LensSpace.mk p (-1) ∘ Manifold3.coordSphere.symm) ∘
        Manifold3.complexCoordinates) := by
    rwa [show (Manifold3.LensSpace.mk p (-1) ∘ Manifold3.coordSphere.symm) ∘
      Manifold3.complexCoordinates = Manifold3.LensSpace.mk p (-1) from funext fun x =>
        congrArg (Manifold3.LensSpace.mk p (-1)) (Manifold3.coordSphere.symm_apply_apply x)]
  obtain ⟨_, g, hg, hC⟩ := exists_isSurgeryMap_sideCore hp hπ ho
  refine ⟨cs, hM, o, g, sideCore hp hπ, ?_, hC, fun t x hx => ?_⟩
  · rw [tube_eq_twist]
    convert hg.twist fun _ => (p : ℤ) using 1
    exact funext fun i => by fin_cases i; simp
  · refine congrArg (Manifold3.LensSpace.mk p (-1)) (Manifold3.ComplexSphere.ext
      ((coords_tubeMap_zero _).1.trans ?_) ((coords_tubeMap_zero _).2.trans ?_)) <;>
    simp [hx, Circle.coe_exp]

end Published2.Links.DualKnot

end
