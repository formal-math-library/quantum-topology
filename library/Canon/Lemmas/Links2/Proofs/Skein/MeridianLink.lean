/-
The framed meridian of a tube round a knot.
-/
import Canon.Bridge.Proofs.Skein.MeridianExtension
import Canon.Lemmas.Links2.Proofs.Knot.CircleTubes
import Canon.Lemmas.Links2.Proofs.Skein.LinkClass
import Canon.Published2.MeridianBand

/-!
# The framed meridian of a tube round a knot

In the proofs the framed meridian of a tube round a knot has half the radius of the tube, and its
vectors point away from the knot.  The official meridian is an annulus on the boundary torus of the
tube.  The two framed links are isotopic in the complement of the knot.

## Main results

* `Published2.Links.MeridianLink.linkClassEquiv_meridianLink`: the two framed meridians agree.
* `Published2.Links.MeridianLink.exists_tube`: every tube of the proofs is an official tube.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.MeridianLink

open _root_.Skein _root_.Skein.OtherBridge

variable {K : Canon.Knot} {f : Circle × ℂ → Canon.SphereThree}

/-- A tube round a knot in the sense of the proofs is a family of solid tori with one member. -/
theorem isSmoothTubeFamily (hf : K.IsSmoothTube f) :
    CircleTubes.IsSmoothTubeFamily fun _ : Fin 1 => f where
  isLocalDiffeomorph _ p := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun _ => hf.2.1.contMDiffAt)
    ⟨hf.2.2.1 p, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) f p).toLinearMap)
      (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × ℂ) =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)).1 (hf.2.2.1 p)⟩
  injective _ := hf.1.injective
  disjoint h := absurd (Subsingleton.elim _ _) h

/-- Polar coordinates round a knot: the first coordinate runs along the knot, and the second one is
the logarithm of the coordinate of the discs of a tube. -/
def polar (hf : K.IsSmoothTube f) (p : ℝ × ℂ) : K.sphereComplement :=
  ⟨f (Circle.exp p.1, Complex.exp p.2), hf.mem_sphereComplement (Complex.exp_ne_zero _)⟩

variable (hf : K.IsSmoothTube f)

/-- Polar coordinates are smooth. -/
theorem contMDiff_polar : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (polar hf) :=
  Manifold.contMDiff_opens_iff.2 (hf.2.1.comp
    ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
      (Complex.contDiff_exp.comp contDiff_snd).contMDiff))

/-- The differential of polar coordinates is injective. -/
theorem injective_mfderiv_polar (p : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (polar hf) p) := by
  let T := (isSmoothTubeFamily hf).tube
  have hg : HasFDerivAt (fun p : ℝ × ℂ => (p.1, Complex.exp p.2)) _ p :=
    hasFDerivAt_fst.prodMk
      (((Complex.hasDerivAt_exp p.2).hasFDerivAt.restrictScalars ℝ).comp p hasFDerivAt_snd)
  have h := mfderiv_comp p ((T.contMDiff_self 0).mdifferentiableAt (by simp))
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  intro v w hvw
  rw [← mfderiv_comp_val _ ((contMDiff_polar hf).mdifferentiableAt (by simp)),
    ← mfderiv_comp_val _ ((contMDiff_polar hf).mdifferentiableAt (by simp))] at hvw
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (T.mfderiv_self_injective 0 _
    ((DFunLike.congr_fun h v).symm.trans (hvw.trans (DFunLike.congr_fun h w))))
  exact Prod.ext h1 (mul_right_cancel₀ (Complex.exp_ne_zero p.2) h2)

/-- The annulus round the knot whose distance from the knot has the logarithm `c`. -/
def annulus (c : ℝ) (_ : Fin 1) (p : ℝ × ℝ) : K.sphereComplement :=
  polar hf (p.2, p.1 * (2 * Real.pi * Complex.I) + c)

/-- The differential of an annulus. -/
theorem mfderiv_annulus (c : ℝ) (i : Fin 1) (p v : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (annulus hf c i) p v =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (polar hf) (p.2, p.1 * (2 * Real.pi * Complex.I) + c)
        (v.2, 2 * Real.pi * Complex.I * v.1) := by
  have h : HasFDerivAt (fun p : ℝ × ℝ => (p.2, (p.1 : ℂ) * (2 * Real.pi * Complex.I) + c)) _ p :=
    hasFDerivAt_snd.prodMk
      (((Complex.ofRealCLM.hasFDerivAt.comp p hasFDerivAt_fst).mul_const _).add_const _)
  refine (DFunLike.congr_fun (mfderiv_comp p ((contMDiff_polar hf).mdifferentiableAt (by simp))
    h.differentiableAt.mdifferentiableAt) v).trans ?_
  rw [mfderiv_eq_fderiv, h.fderiv]
  rfl

/-- The annuli round the knot are embedded annuli. -/
theorem isBandFamily_annulus (c : ℝ) : IsBandFamily (𝓡 3) (annulus hf c) := by
  refine ⟨fun _ => (contMDiff_polar hf).comp (contDiff_snd.prodMk
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const).add
        contDiff_const)).contMDiff, fun _ s t => Subtype.ext ?_, fun i s t _ v w h => ?_,
    fun i j s t s' t' ht ht' h => ⟨Subsingleton.elim _ _, ?_⟩,
    fun _ _ _ _ => BoundarylessManifold.isInteriorPoint⟩
  · simp [annulus, polar, add_mul, Complex.exp_add]
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (injective_mfderiv_polar hf _
      ((mfderiv_annulus hf c i _ v).symm.trans (h.trans (mfderiv_annulus hf c i _ w))))
    exact Prod.ext (Complex.ofReal_injective (mul_left_cancel₀ Complex.two_pi_I_ne_zero h2)) h1
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hf.1.injective (congrArg Subtype.val h))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    obtain rfl : m = 0 := by
      rw [← Int.abs_lt_one_iff, ← Int.cast_lt (R := ℝ), Int.cast_abs, Int.cast_one]
      have h3 : |(m : ℝ)| * (2 * Real.pi) ≤ 2 := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← sub_eq_iff_eq_add'.2 hm]
        exact (abs_sub _ _).trans (by linarith)
      nlinarith [Real.two_le_pi, abs_nonneg (m : ℝ)]
    have h4 : (s : ℂ) = s' + k := mul_right_cancel₀ Complex.two_pi_I_ne_zero (by
      rw [add_mul]
      linear_combination hk)
    have h5 : s = s' + k := by exact_mod_cast h4
    exact ⟨by simpa using hm, -k, by push_cast; linarith⟩

/-- The disc of a meridian in polar coordinates. -/
theorem discMap_eq : hf.discMap = fun u => polar hf (0, u + (-Real.log 2 : ℝ)) := by
  funext u
  refine Subtype.ext (congrArg f (Prod.ext Circle.exp_zero.symm ?_))
  show _ = Complex.exp _
  rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_log two_pos, mul_comm]
  simp

/-- The framing of the meridian of the proofs points away from the knot. -/
theorem meridianBand_snd (t : ℝ) :
    (hf.meridianBand t).2 = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (polar hf)
      (0, t * (2 * Real.pi * Complex.I) + (-Real.log 2 : ℝ)) ((0 : ℝ), (1 : ℂ)) := by
  have h (u : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) hf.discMap u (1 : ℂ) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (polar hf) (0, u + (-Real.log 2 : ℝ)) ((0 : ℝ), (1 : ℂ)) := by
    have h : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => ((0 : ℝ), u + (-Real.log 2 : ℝ))) _ u :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_id u).add_const _)
    rw [discMap_eq]
    refine (DFunLike.congr_fun (mfderiv_comp u ((contMDiff_polar hf).mdifferentiableAt (by simp))
      h.differentiableAt.mdifferentiableAt) _).trans ?_
    rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  rw [show (t : ℂ) * (2 * Real.pi * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast
    ring]
  exact h _

/-- The centre line of the annulus of half the radius is the meridian of the proofs. -/
theorem annulus_zero (i : Fin 1) (s : ℝ) :
    annulus hf (-Real.log 2) i (s, 0) = (hf.meridianBand s).proj := by
  refine .trans ?_ (congrFun (discMap_eq hf) _).symm
  rw [annulus]
  push_cast
  ring_nf

/-- The framings by the vectors that point away from the knot and by the vectors along the knot give
isotopic meridians. -/
theorem linkClass_meridianLink_eq_germClass :
    linkClass hf.meridianLink = germClass (annulus hf (-Real.log 2)) := by
  refine linkClass_eq_germClass_of_image_transverse (fun _ _ => BoundarylessManifold.isInteriorPoint)
    (isBandFamily_annulus hf _).isBandGerm ?_ fun i s j t h => ?_
  · ext x
    simp only [annulus_zero, mem_ofPred_eq, Canon.FramedLink.mem_image]
    rfl
  · obtain ⟨-, k, rfl⟩ := hf.isFramedLinkBand_meridianBand.injective 0 0 s t
      ((annulus_zero hf i s).symm.trans h)
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (polar hf)
      (0, s * (2 * Real.pi * Complex.I) + (-Real.log 2 : ℝ))
    have hk : hf.meridianBand (s + k) = hf.meridianBand s := by
      simpa using (hf.isFramedLinkBand_meridianBand.periodic 0).int_mul k s
    have e : ![coreVel (I := 𝓡 3) (annulus hf (-Real.log 2)) i s,
        framingVec hf.meridianLink j (s + k),
        coreWidth (I := 𝓡 3) (annulus hf (-Real.log 2)) i s] =
        D ∘ ![(0, 2 * Real.pi * Complex.I * (1 : ℝ)), (0, 1),
          (1, 2 * Real.pi * Complex.I * (0 : ℝ))] := by
      funext l
      fin_cases l
      · exact mfderiv_annulus hf _ i (s, 0) (1, 0)
      · exact (congrArg (fun p : TangentBundle (𝓡 3) K.sphereComplement =>
          (p.2 : EuclideanSpace ℝ (Fin 3))) hk).trans (meridianBand_snd hf s)
      · exact mfderiv_annulus hf _ i (s, 0) (0, 1)
    rw [e]
    refine LinearIndependent.map' ?_ D.toLinearMap
      (LinearMap.ker_eq_bot.2 (injective_mfderiv_polar hf _))
    rw [Fintype.linearIndependent_iff]
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have h1 := congrArg Prod.fst hg
    have h2 := congrArg (fun p => p.2.re) hg
    have h3 := congrArg (fun p => p.2.im) hg
    simp at h1 h2 h3
    intro l
    fin_cases l
    exacts [h3, h2, h1]

/-- The annuli of all radii are isotopic. -/
theorem germClass_annulus (c c' : ℝ) :
    germClass (I := 𝓡 3) (annulus hf c) = germClass (annulus hf c') := by
  have h := germClass_eq_of_family (I := 𝓡 3) (Φ := fun u => annulus hf (c + u * (c' - c)))
    (fun _ => (contMDiff_polar hf).comp (ContDiff.contMDiff (f := fun p : ℝ × ℝ × ℝ =>
      (p.2.2, (p.2.1 : ℂ) * (2 * Real.pi * Complex.I) + ((c + p.1 * (c' - c) : ℝ) : ℂ)))
      (contDiff_snd.snd.prodMk (((Complex.ofRealCLM.contDiff.comp contDiff_snd.fst).mul
        contDiff_const).add (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.add (contDiff_fst.mul contDiff_const)))))))
    fun _ _ => (isBandFamily_annulus hf _).isBandGerm
  simpa using h

include hf in
/-- The tube of a knot in the proofs is the solid torus of an official tube of the same knot. -/
theorem exists_tube : ∃ (L : Knot.Link (𝓡 3) Canon.SphereThree 1) (T : Knot.Tube L),
    L.carrier = K.1.sphereImage ∧ T.circleTube 0 = f := by
  let T := (isSmoothTubeFamily hf).tube
  have hT : T.circleTube 0 = f := (isSmoothTubeFamily hf).circleTube_tube 0
  exact ⟨_, T, (iSup_unique (ι := Fin 1) _).trans ((T.range_circleTube_core 0).symm.trans
    ((congrArg (fun g => range fun z : Circle => g (z, 0)) hT).trans hf.2.2.2)), hT⟩

/-- **The framed meridian of a tube.**  Let `f` be a tube round a knot in the sense of the proofs,
and `T` the official tube with the same solid torus.  The framed meridian of `f` corresponds, up to
isotopy in the complement of the knot, to the official framed meridian of `T`. -/
theorem linkClassEquiv_meridianLink {L : Knot.Link (𝓡 3) Canon.SphereThree 1} {T : Knot.Tube L}
    (hT : T.circleTube 0 = f) (o : Manifold.Orientation (𝓡 3) K.sphereComplement)
    {U : FramedLink (𝓡 3) K.sphereComplement} (hU : Subtype.val '' (U : Set K.sphereComplement) =
      Subtype.val '' (MeridianBand.meridians T Finset.univ : Set L.complement)) :
    LinkClass.linkClassEquiv o (by simp) (Canon.LinkClass.mk hf.meridianLink) =
      Quotient.mk (FramedLink.isotopySetoid (𝓡 3) K.sphereComplement) U := by
  rw [LinkClass.linkClassEquiv_mk _ _ fun _ _ => BoundarylessManifold.isInteriorPoint,
    linkClass_meridianLink_eq_germClass, germClass_annulus hf _ 0]
  refine germClass_eq_of_isBandFamily (isBandFamily_annulus hf 0) U
    (Subtype.val_injective.image_injective (hU.trans ?_))
  have h : (MeridianBand.meridians T Finset.univ : Set L.complement) =
      bandSet fun i => MeridianBand.band T i := by
    refine .trans ?_ (MeridianBand.bandSet_band T id).symm
    ext x
    exact exists_congr fun i => and_iff_right (Finset.mem_univ i)
  rw [h, ← bandSet_comp, ← bandSet_comp]
  refine congrArg bandSet (funext fun i => funext fun p => ?_)
  obtain rfl : i = 0 := Subsingleton.elim _ _
  refine (T.circleTube_exp 0 p.2 _).symm.trans ((congrFun hT _).trans ?_)
  simp [annulus, polar]

end Published2.Links.MeridianLink
