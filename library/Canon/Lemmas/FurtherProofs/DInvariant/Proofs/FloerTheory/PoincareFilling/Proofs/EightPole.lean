import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Retraction
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Proofs.TraceModelExists
import Canon.Lemmas.Surface.CurveSystem

/-!
# Joining to the pole off the great circle

The complement of the great circle in the three-sphere retracts onto the linking circle, on which
the last two coordinates have length one, and every loop of non-zero vectors of `ℝ × ℂ` is
homotopic to the pole.  So in a trace model whose core is the great circle every map without zeros
on the outgoing end is joined to the pole of the incoming one.  The direction of the last two
coordinates turns `n` times along the parallel of the tube twisted `n` times.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.PoincareFilling.exists_joinData_pole`: the joining.
* `FurtherProofs.DInvariant.FloerTheory.PoincareFilling.linkDir_tube`: the direction along a tube.
-/

open Set Function Metric

open FloerTheory.NegativeDefinite FloerTheory.NegativeDefinite.SpinC
  FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.PoincareFilling

variable {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The last two coordinates of a point of the three-sphere as one number. -/
def linkCoord (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℂ :=
  ⟨y.1 2, y.1 3⟩

/-- The point of the linking circle of the great circle. -/
def linkPoint (z : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[0, 0, (z : ℂ).re, (z : ℂ).im], by
    have h := Circle.normSq_coe z
    rw [Complex.normSq_apply] at h
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, ← sq] at h ⊢
    linarith⟩

/-- The direction around the great circle. -/
def linkDir (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Circle :=
  Canon.circleDir (linkCoord y)

/-- The coordinates are continuous. -/
theorem continuous_linkCoord : Continuous linkCoord := by
  show Continuous fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (⟨y.1 2, y.1 3⟩ : ℂ)
  simp only [Complex.mk_eq_add_mul_I]
  fun_prop

/-- The points of the linking circle depend continuously on their directions. -/
theorem continuous_linkPoint : Continuous linkPoint :=
  Continuous.subtype_mk (by fun_prop) _

/-- The sum of the squares of the coordinates. -/
theorem sum_sq_coord (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 + y.1 3 ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere y
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h
  simpa [Fin.sum_univ_four] using h

/-- The great circle is where the last two coordinates vanish. -/
theorem mem_range_greatCircle_iff :
    y ∈ range (Knot.SphereTube.greatCircle 0) ↔ linkCoord y = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact Complex.ext (by simp [linkCoord, Knot.SphereTube.coe_greatCircle])
      (by simp [linkCoord, Knot.SphereTube.coe_greatCircle])
  · intro h
    have h2 : y.1 2 = 0 := congrArg Complex.re h
    have h3 : y.1 3 = 0 := congrArg Complex.im h
    have hs := sum_sq_coord y
    simp only [h2, h3] at hs
    set w : ℂ := ⟨y.1 0, y.1 1⟩
    have hw : ‖w‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
      simpa [w, pow_two] using hs
    refine ⟨w.arg, Subtype.ext ?_⟩
    rw [Knot.SphereTube.coe_greatCircle]
    have hc := Complex.norm_mul_cos_arg w
    have hsn := Complex.norm_mul_sin_arg w
    rw [hw, one_mul] at hc hsn
    ext i
    fin_cases i <;> simp [hc, hsn, h2, h3, w]

/-- The coordinates at a point of the standard tube of the great circle. -/
theorem linkCoord_tube (t : ℝ) (w : ℂ) :
    linkCoord (Knot.SphereTube.tube 0 0 (t, w)) = ((√(1 + ‖w‖ ^ 2))⁻¹ : ℝ) * w := by
  show (⟨(Knot.SphereTube.tubeFun 0 (t, w)) 2, (Knot.SphereTube.tubeFun 0 (t, w)) 3⟩ : ℂ) = _
  refine Complex.ext ?_ ?_ <;>
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.twist, Knot.SphereTube.rho]

/-- Along a point off the core of the tube the direction is that of the disc. -/
theorem linkDir_tube (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (z : Circle) :
    linkDir (Knot.SphereTube.tube 0 0 (t, (ρ : ℂ) * z)) = z := by
  rw [linkDir, linkCoord_tube, ← mul_assoc, ← Complex.ofReal_mul]
  exact Canon.circleDir_mul (by positivity) z

/-- The direction is continuous off the great circle. -/
theorem continuousOn_linkDir : ContinuousOn linkDir (range (Knot.SphereTube.greatCircle 0))ᶜ :=
  Canon.RokhlinTrace.contMDiffOn_circleDir.continuousOn.comp continuous_linkCoord.continuousOn
    fun _ hy e => hy (mem_range_greatCircle_iff.2 e)

/-- A point of the linking circle is the point of its direction. -/
theorem linkPoint_linkDir (h0 : y.1 0 = 0) (h1 : y.1 1 = 0) : linkPoint (linkDir y) = y := by
  have hs := sum_sq_coord y
  simp only [h0, h1] at hs
  have hn : ‖linkCoord y‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simpa [linkCoord, pow_two] using hs
  have hc : (linkDir y : ℂ) = linkCoord y := by
    rw [linkDir, Canon.circleDir_coe (norm_ne_zero_iff.1 (hn.trans_ne one_ne_zero)), hn,
      Complex.ofReal_one, inv_one, one_mul]
  refine Subtype.ext ?_
  ext i
  fin_cases i <;> simp [linkPoint, hc, h0, h1, linkCoord]

/-- A point of the linking circle is off the great circle. -/
theorem linkPoint_notMem (z : Circle) : linkPoint z ∉ range (Knot.SphereTube.greatCircle 0) :=
  fun h => Circle.coe_ne_zero z (by
    have e : linkCoord (linkPoint z) = (z : ℂ) := Complex.ext rfl rfl
    rw [← e]
    exact mem_range_greatCircle_iff.1 h)

/-- The straight push of a point towards the linking circle, before it is normalised. -/
def linkPush (t : ℝ) (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4) :=
  !₂[(1 - t) * y.1 0, (1 - t) * y.1 1, y.1 2, y.1 3]

open Classical in
/-- The retraction onto the linking circle. -/
def linkRetract (q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  if h : linkPush q.1 q.2 = 0 then q.2 else
    ⟨‖linkPush q.1 q.2‖⁻¹ • linkPush q.1 q.2, by simp [norm_smul, h]⟩

/-- Off the great circle the push is not zero. -/
theorem linkPush_ne_zero (t : ℝ) (hy : y ∉ range (Knot.SphereTube.greatCircle 0)) :
    linkPush t y ≠ 0 := fun h => hy (mem_range_greatCircle_iff.2 (Complex.ext
  (by simpa [linkPush, linkCoord] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h)
  (by simpa [linkPush, linkCoord] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h)))

/-- The retraction is the normalised push. -/
theorem coe_linkRetract (t : ℝ) (hy : y ∉ range (Knot.SphereTube.greatCircle 0)) :
    (linkRetract (t, y) : EuclideanSpace ℝ (Fin 4)) = ‖linkPush t y‖⁻¹ • linkPush t y := by
  rw [linkRetract, dif_neg (linkPush_ne_zero t hy)]

/-- The retraction stays off the great circle. -/
theorem linkRetract_notMem (t : ℝ) (hy : y ∉ range (Knot.SphereTube.greatCircle 0)) :
    linkRetract (t, y) ∉ range (Knot.SphereTube.greatCircle 0) := fun h => hy (by
  have e := mem_range_greatCircle_iff.1 h
  have hn : ‖linkPush t y‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (linkPush_ne_zero t hy))
  refine mem_range_greatCircle_iff.2 (Complex.ext ?_ ?_)
  · have h2 := congrArg Complex.re e
    simp only [linkCoord, coe_linkRetract t hy, PiLp.smul_apply, smul_eq_mul] at h2
    simpa [linkCoord, linkPush] using (mul_eq_zero.1 h2).resolve_left hn
  · have h3 := congrArg Complex.im e
    simp only [linkCoord, coe_linkRetract t hy, PiLp.smul_apply, smul_eq_mul] at h3
    simpa [linkCoord, linkPush] using (mul_eq_zero.1 h3).resolve_left hn)

/-- The retraction is continuous off the great circle. -/
theorem continuousOn_linkRetract :
    ContinuousOn linkRetract (univ ×ˢ (range (Knot.SphereTube.greatCircle 0))ᶜ) := by
  refine Topology.IsInducing.subtypeVal.continuousOn_iff.2 ?_
  have hp : Continuous fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => linkPush q.1 q.2 := by
    unfold linkPush
    fun_prop
  exact ((hp.norm.continuousOn.inv₀ fun q hq =>
    norm_ne_zero_iff.2 (linkPush_ne_zero q.1 hq.2)).smul hp.continuousOn).congr
      fun q hq => coe_linkRetract q.1 hq.2

/-- The retraction begins at the identity. -/
theorem linkRetract_zero (hy : y ∉ range (Knot.SphereTube.greatCircle 0)) :
    linkRetract (0, y) = y := by
  refine Subtype.ext ?_
  have e : linkPush 0 y = y.1 := by
    ext i
    fin_cases i <;> simp [linkPush]
  rw [coe_linkRetract 0 hy, e, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- It ends on the linking circle. -/
theorem linkRetract_one (hy : y ∉ range (Knot.SphereTube.greatCircle 0)) :
    (linkRetract (1, y)).1 0 = 0 ∧ (linkRetract (1, y)).1 1 = 0 := by
  simp [coe_linkRetract 1 hy, linkPush]

/-- It keeps the points of the linking circle. -/
theorem linkRetract_of_mem (t : ℝ) (hy : y ∉ range (Knot.SphereTube.greatCircle 0))
    (h0 : y.1 0 = 0) (h1 : y.1 1 = 0) : linkRetract (t, y) = y := by
  refine Subtype.ext ?_
  have e : linkPush t y = y.1 := by
    ext i
    fin_cases i <;> simp [linkPush, h0, h1]
  rw [coe_linkRetract t hy, e, norm_eq_of_mem_sphere, inv_one, one_smul]

/-- **A loop of non-zero vectors is homotopic to the pole.** -/
theorem exists_homotopy_pole {g : Circle → ℝ × ℂ} (hg : Continuous g) (h0 : ∀ z, g z ≠ 0) :
    ∃ h : ℝ → Circle → ℝ × ℂ, Continuous (uncurry h) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z, h t z ≠ 0) ∧ (∀ z, h 0 z = (1, 0)) ∧ ∀ z, h 1 z = g z := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  let e := coordEquiv
  have hne : ∀ {v : ℝ × ℂ}, v ≠ 0 → e.symm v ≠ 0 := fun hv h =>
    hv (e.symm.injective (h.trans (map_zero _).symm))
  let u : ∀ v : ℝ × ℂ, v ≠ 0 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v hv =>
    ⟨‖e.symm v‖⁻¹ • e.symm v, by simp [norm_smul, hne hv]⟩
  have hpole : ((1 : ℝ), (0 : ℂ)) ≠ 0 := fun h => by simpa using congrArg Prod.fst h
  let G : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun z => u (g z) (h0 z), Continuous.subtype_mk (((e.symm.continuous.comp hg).norm.inv₀
      fun z => norm_ne_zero_iff.2 (hne (h0 z))).smul (e.symm.continuous.comp hg)) _⟩
  obtain ⟨c, hc⟩ := Surface.CurveSystem.nullhomotopic_of_simplyConnectedSpace G
  obtain ⟨γ⟩ := PathConnectedSpace.joined (u _ hpole) c
  have hcc : (ContinuousMap.const Circle (u _ hpole)).Homotopic (ContinuousMap.const Circle c) :=
    ⟨{ toFun := fun q => γ q.1
       map_zero_left := fun _ => γ.source
       map_one_left := fun _ => γ.target }⟩
  obtain ⟨F⟩ := hcc.trans hc.symm
  let a : ℝ → Circle → ℝ := fun t z => (1 - t) * ‖e.symm ((1 : ℝ), (0 : ℂ))‖ + t * ‖e.symm (g z)‖
  refine ⟨fun t z => a t z • e ((F (projIcc 0 1 zero_le_one t, z)) : EuclideanSpace ℝ (Fin 3)),
    ?_, fun t ht z => ?_, fun z => ?_, fun z => ?_⟩
  · have ha : Continuous fun q : ℝ × Circle => a q.1 q.2 := by
      have := (e.symm.continuous.comp hg).norm
      fun_prop
    exact ha.smul (e.continuous.comp (continuous_subtype_val.comp (F.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd))))
  · have ha : a t z ≠ 0 := by
      refine ne_of_gt ?_
      have h1 : 0 < ‖e.symm ((1 : ℝ), (0 : ℂ))‖ := norm_pos_iff.2 (hne hpole)
      have h2 : 0 < ‖e.symm (g z)‖ := norm_pos_iff.2 (hne (h0 z))
      show 0 < (1 - t) * _ + t * _
      rcases ht.1.eq_or_lt with h | h
      · simp [← h, h1]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) h1.le) (mul_pos h h2)
    exact smul_ne_zero ha fun h => ne_zero_of_mem_unit_sphere (F (projIcc 0 1 zero_le_one t, z))
      (e.injective (h.trans (map_zero _).symm))
  · simp only [a, projIcc_left]
    rw [show F ((⟨0, left_mem_Icc.2 zero_le_one⟩ : unitInterval), z) = u _ hpole from
      F.apply_zero z]
    simp [u, ← map_smul, hne hpole]
  · simp only [a, projIcc_right]
    rw [show F ((⟨1, right_mem_Icc.2 zero_le_one⟩ : unitInterval), z) = G z from F.apply_one z]
    show ((1 - 1) * ‖e.symm ((1 : ℝ), (0 : ℂ))‖ + 1 * ‖e.symm (g z)‖) •
      e (‖e.symm (g z)‖⁻¹ • e.symm (g z)) = g z
    rw [map_smul, smul_smul, sub_self, zero_mul, zero_add, one_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hne (h0 z))), one_smul, e.apply_symm_apply]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {N : Type} [TopologicalSpace N]

open Classical in
/-- **The joining to the pole.** -/
theorem exists_joinData_pole (D : TraceModel X (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) N)
    (hcore : D.core = range (Knot.SphereTube.greatCircle 0)) {b : N → ℝ × ℂ} (hb : Continuous b)
    (hb0 : ∀ z, b z ≠ 0) :
    ∃ (P : Finset (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (J : D.JoinData (P : Set (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))),
      J.lowerMap = (fun _ => (1, 0)) ∧ J.upperMap = b := by
  set L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {y | y.1 0 = 0 ∧ y.1 1 = 0}
  have hL : Disjoint L D.core := disjoint_left.2 fun y hy hc => linkPoint_notMem (linkDir y)
    (hcore ▸ (linkPoint_linkDir hy.1 hy.2).symm ▸ hc)
  have hpc : ∀ z, linkPoint z ∈ D.coreᶜ := fun z => hcore ▸ linkPoint_notMem z
  set g : Circle → ℝ × ℂ := fun z =>
    Ring.inverse (D.transfer (linkPoint z)) (b (D.across (linkPoint z)))
  have hg : Continuous g := (continuous_iff_continuousAt.2 fun z => by
    obtain ⟨v, hv⟩ := D.isUnit_transfer (hpc z)
    exact ContinuousAt.comp (g := Ring.inverse) (hv ▸ NormedRing.inverse_continuousAt v)
      ((D.continuousOn_transfer.comp_continuous continuous_linkPoint hpc).continuousAt)).clm_apply
    (hb.comp (D.continuousOn_across.comp_continuous continuous_linkPoint hpc))
  have hgt : ∀ z, D.transfer (linkPoint z) (g z) = b (D.across (linkPoint z)) := fun z =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (D.isUnit_transfer (hpc z))) _
  obtain ⟨h, hh, hh0, hhz, hh1⟩ := exists_homotopy_pole hg fun z e =>
    hb0 _ ((hgt z).symm.trans ((congrArg _ e).trans (map_zero _)))
  obtain ⟨P, J, hJa, hJb, -⟩ := D.exists_joinData_of_retraction (r := linkRetract) (K := L) (S := L)
    (a := fun _ => (1, 0)) (b := b) (P := ∅) (H := fun t y => h t (linkDir y))
    (continuousOn_linkRetract.mono fun q hq => ⟨mem_univ _, hcore ▸ hq.2⟩)
    (fun q hq => hcore ▸ linkRetract_notMem q.1 (hcore ▸ hq.2))
    (fun y hy => linkRetract_zero (hcore ▸ hy)) (fun y hy => linkRetract_one (hcore ▸ hy))
    (fun y hy => linkRetract_of_mem 1 (hcore ▸ hy.1) hy.2.1 hy.2.2)
    (fun y hy => linkRetract_one (hcore ▸ hy.1)) hL continuous_const
    (fun _ e => by simpa using congrArg Prod.fst e) hb hb0 finite_empty
    (fun q hq => absurd hq (Set.notMem_empty q))
    (hh.comp_continuousOn (continuous_fst.continuousOn.prodMk (continuousOn_linkDir.comp
      continuous_snd.continuousOn fun q hq hc => disjoint_left.1 hL hq.2 (hcore ▸ hc))))
    (fun t ht y _ _ => hh0 t ht _) (fun y _ => hhz _)
    fun y hy => by
      have e := hgt (linkDir y)
      rw [linkPoint_linkDir hy.1 hy.2] at e
      rwa [hh1]
  exact ⟨P, J, hJa, hJb⟩

end FurtherProofs.DInvariant.FloerTheory.PoincareFilling

end
