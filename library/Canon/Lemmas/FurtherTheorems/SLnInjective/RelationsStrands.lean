/-
Framed braids that show the standard pictures of strands.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsEnds
import Canon.Lemmas.Tangle.GraphBraid.Product

/-!
# Braids that show the standard pictures of strands

The standard pictures of the relations between webs consist of strands over the graphs of functions,
which are constant for `x ≤ -1` and for `x ≥ 1`.  Drawn in the middle of a box they are framed
braids.

## Main definitions

* `FurtherTheorems.SLnInjective.strandPicture`: a framed strand over the graph of a function.
* `FurtherTheorems.SLnInjective.IsStrandFamily`: disjoint strands of this kind.

## Main results

* `FurtherTheorems.SLnInjective.showsPictures_strands`: the braids show the pictures.
-/

open scoped Manifold ContDiff
open Set Skein TangleB

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- The strand over the graph of the function `y`, at the height `h`, with the upward framing turned
by the angle `θ`. -/
def strandPicture (y h θ : ℝ → ℝ) : Picture :=
  framedPoints (fun t => ⟨!₂[t, y t, h t], (!₂[0, -Real.sin (θ t), Real.cos (θ t)] :
    EuclideanSpace ℝ (Fin 3))⟩) univ

/-- The functions describe disjoint strands which are constant for `t ≤ -1` and for `1 ≤ t`, at
the height `0` and with the upward framing there. -/
structure IsStrandFamily {m : ℕ} (y h θ : Fin m → ℝ → ℝ) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (y k) ∧ ContDiff ℝ ∞ (h k) ∧ ContDiff ℝ ∞ (θ k)
  bound : ∀ k t, |y k t| ≤ 1 ∧ |h k t| ≤ 1
  low : ∀ k t, t ≤ -1 → y k t = y k (-1) ∧ h k t = 0 ∧ Real.sin (θ k t) = 0 ∧ Real.cos (θ k t) = 1
  high : ∀ k t, 1 ≤ t → y k t = y k 1 ∧ h k t = 0 ∧ Real.sin (θ k t) = 0 ∧ Real.cos (θ k t) = 1
  inj : ∀ k l t, y k t = y l t → h k t = h l t → k = l

/-- The curve over the height of a strand drawn in the middle of the box. -/
def strandCurve (y h : ℝ → ℝ) (z : ℝ) : ℝ × ℝ :=
  (1 / 2 - y (8 * z - 4) / 8, -h (8 * z - 4) / 8)

/-- The ball in the middle of the box. -/
def middleBall (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[1 / 2, -1 / 2, 0] + (1 / 8 : ℝ) • p

variable {m : ℕ} {y h θ : Fin m → ℝ → ℝ}

/-- Disjoint strands are a braid. -/
theorem IsStrandFamily.isGraphBraid (H : IsStrandFamily y h θ) :
    IsGraphBraid 1 1 fun k => strandCurve (y k) (h k) where
  width_pos := one_pos
  height_pos := one_pos
  contDiff k := by
    have e : ContDiff ℝ ∞ fun z : ℝ => 8 * z - 4 :=
      (contDiff_const.mul contDiff_id).sub contDiff_const
    exact (contDiff_const.sub (((H.contDiff k).1.comp e).div_const 8)).prodMk
      (((H.contDiff k).2.1.comp e).neg.div_const 8)
  mem k z _ := by
    obtain ⟨h1, h2⟩ := H.bound k (8 * z - 4)
    rw [abs_le] at h1 h2
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [strandCurve] <;> linarith
  bot k := by
    show -h k (8 * 0 - 4) / 8 = 0
    rw [(H.low k _ (by norm_num)).2.1, neg_zero, zero_div]
  top k := by
    show -h k (8 * 1 - 4) / 8 = 0
    rw [(H.high k _ (by norm_num)).2.1, neg_zero, zero_div]
  inj k l z _ e := by
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact H.inj k l (8 * z - 4) (by linarith) (by linarith)

/-- The framings of disjoint strands are framings of the braid. -/
theorem IsStrandFamily.isGraphFraming (H : IsStrandFamily y h θ) :
    IsGraphFraming 1 fun k z => θ k (8 * z - 4) where
  contDiff k := (H.contDiff k).2.2.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  sin_bot k := (H.low k _ (by norm_num)).2.2.1
  cos_bot k := (H.low k _ (by norm_num)).2.2.2
  sin_top k := (H.high k _ (by norm_num)).2.2.1
  cos_top k := (H.high k _ (by norm_num)).2.2.2

/-- The framed braid of disjoint strands, run upwards. -/
def IsStrandFamily.braid (H : IsStrandFamily y h θ) : FramedTangleB m 0 :=
  FramedTangleB.graphBraid H.isGraphBraid H.isGraphFraming fun _ => false

/-- The velocity of the curve over the height. -/
theorem hasDerivAt_strandCurve {y h : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hh : ContDiff ℝ ∞ h) (z : ℝ) :
    HasDerivAt (strandCurve y h) (-deriv y (8 * z - 4), -deriv h (8 * z - 4)) z := by
  have e : HasDerivAt (fun z : ℝ => 8 * z - 4) 8 z := by
    simpa using ((hasDerivAt_id z).const_mul 8).sub_const 4
  have h1 := ((hy.differentiable (by simp) (8 * z - 4)).hasDerivAt.comp z e).div_const 8
  have h2 := ((hh.differentiable (by simp) (8 * z - 4)).hasDerivAt.comp z e).div_const 8
  rw [mul_div_cancel_right₀ _ (by norm_num : (8 : ℝ) ≠ 0)] at h1 h2
  have e' : strandCurve y h = fun z => (1 / 2 - y (8 * z - 4) / 8, -(h (8 * z - 4) / 8)) :=
    funext fun z => by rw [strandCurve, neg_div]
  rw [e']
  exact (h1.const_sub (1 / 2)).prodMk h2.neg

/-- The oriented framed points of a strand. -/
theorem mem_strandPicture_iff {y h θ : ℝ → ℝ} (hy : ContDiff ℝ ∞ y) (hh : ContDiff ℝ ∞ h)
    {x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))} :
    x ∈ strandPicture y h θ ↔ ∃ t a b c : ℝ, 0 < a ∧ 0 < b ∧ x = ⟨!₂[t, y t, h t],
      a • !₂[1, deriv y t, deriv h t],
      b • !₂[0, -Real.sin (θ t), Real.cos (θ t)] + c • !₂[1, deriv y t, deriv h t]⟩ := by
  have hv (t : ℝ) : mfderivWithin 𝓘(ℝ, ℝ) (𝓡 3)
      (fun t => (!₂[t, y t, h t] : EuclideanSpace ℝ (Fin 3))) univ t (1 : ℝ) =
        !₂[1, deriv y t, deriv h t] := by
    have h1 := (hy.differentiable (by simp) t).hasDerivAt
    have h2 := (hh.differentiable (by simp) t).hasDerivAt
    have h3 : HasDerivAt (fun t => boxCoord (-y t, -h t, t)) (boxCoord (-deriv y t, -deriv h t, 1))
        t := boxCoord.hasFDerivAt.comp_hasDerivAt t
          (h1.neg.prodMk (h2.neg.prodMk (hasDerivAt_id t)))
    simp only [boxCoord_apply, neg_neg] at h3
    rw [mfderivWithin_univ, mfderiv_eq_fderiv, h3.hasFDerivAt.fderiv]
    exact one_smul ℝ _
  constructor
  · rintro ⟨t, -, a, b, c, ha, hb, rfl⟩
    refine ⟨t, a, b, c, ha, hb, tangentPair_ext rfl ?_ ?_⟩
    · exact congrArg (a • ·) (hv t)
    · exact congrArg (b • _ + c • ·) (hv t)
  · rintro ⟨t, a, b, c, ha, hb, rfl⟩
    refine ⟨t, mem_univ t, a, b, c, ha, hb, tangentPair_ext rfl ?_ ?_⟩
    · exact congrArg (a • ·) (hv t).symm
    · exact congrArg (b • _ + c • ·) (hv t).symm

/-! ### The ball in the middle of the box -/

theorem hasFDerivAt_middleBall (p : EuclideanSpace ℝ (Fin 3)) : HasFDerivAt middleBall
    ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
  ((hasFDerivAt_id p).const_smul (1 / 8 : ℝ)).const_add _

theorem tangentPairMap_middleBall (x : TangentPair (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    tangentPairMap (J' := 𝓡 3) middleBall x =
      ⟨middleBall x.1, (1 / 8 : ℝ) • x.2.1, (1 / 8 : ℝ) • x.2.2⟩ := by
  have h : mfderiv (𝓡 3) (𝓡 3) middleBall x.1 =
      ((1 / 8 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_middleBall x.1).fderiv]
  exact tangentPair_ext rfl (DFunLike.congr_fun h x.2.1) (DFunLike.congr_fun h x.2.2)

theorem injective_middleBall : Function.Injective middleBall :=
  (add_right_injective _).comp (smul_right_injective _ (by norm_num))

theorem contDiff_middleBall : ContDiff ℝ ∞ middleBall :=
  contDiff_const.add (contDiff_id.const_smul _)

theorem boxCoord_eq_middleBall (p : EuclideanSpace ℝ (Fin 3)) :
    boxCoord (1 / 2 - p 1 / 8, -p 2 / 8, 1 / 2 + p 0 / 8) = middleBall p := by
  ext i
  fin_cases i <;> simp [boxCoord_apply, middleBall] <;> ring

theorem preserves_middleBall : (Manifold.Orientation.euclidean 3).Preserves
    (Manifold.Orientation.euclidean 3) middleBall := by
  intro p
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp [Module.Basis.toMatrix_apply, (hasFDerivAt_middleBall p).fderiv]

theorem boxCoord_symm_middleBall (p : EuclideanSpace ℝ (Fin 3)) :
    boxCoord.symm (middleBall p) = (1 / 2 - p 1 / 8, -p 2 / 8, 1 / 2 + p 0 / 8) := by
  rw [← boxCoord_eq_middleBall, ContinuousLinearEquiv.symm_apply_apply]

/-- The ball is in the box. -/
theorem boxCoord_symm_middleBall_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    boxCoord.symm (middleBall p) ∈ TangleB.openBox 1 1 := by
  have h0 := abs_le.1 (hp 0)
  have h1 := abs_le.1 (hp 1)
  have h2 := abs_le.1 (hp 2)
  rw [boxCoord_symm_middleBall]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> linarith

/-- A point of a strand in the box. -/
theorem boxCoord_strandCurve (y h : ℝ → ℝ) (z : ℝ) :
    boxCoord ((strandCurve y h z).1, (strandCurve y h z).2, z) =
      middleBall !₂[8 * z - 4, y (8 * z - 4), h (8 * z - 4)] := by
  rw [← boxCoord_eq_middleBall]
  refine congrArg boxCoord (Prod.ext rfl (Prod.ext rfl ?_))
  simp
  ring

/-- The braid of disjoint strands is their picture. -/
theorem IsStrandFamily.tanglePicture_inter (H : IsStrandFamily y h θ) :
    tanglePicture H.braid ∩ pairsOver (middleBall '' standardBall) =
      tangentPairMap middleBall '' ((⋃ k, strandPicture (y k) (h k) (θ k)) ∩
        pairsOver standardBall) := by
  have h₁ (k : Fin m) (z : ℝ) : boxCoord ((deriv (strandCurve (y k) (h k)) z).1,
      (deriv (strandCurve (y k) (h k)) z).2, (1 : ℝ)) =
        !₂[1, deriv (y k) (8 * z - 4), deriv (h k) (8 * z - 4)] := by
    rw [(hasDerivAt_strandCurve (H.contDiff k).1 (H.contDiff k).2.1 z).deriv, boxCoord_apply]
    simp
  have h₂ (r : ℝ) :
      boxCoord (Real.sin r, -Real.cos r, 0) = !₂[0, -Real.sin r, Real.cos r] := by
    rw [boxCoord_apply]
    simp
  have ho : H.braid.orientedCarrier = _ := H.isGraphBraid.orientedCarrier_tangle fun _ => false
  have hf : H.braid.framing = _ :=
    FramedTangleB.framing_graphBraid H.isGraphBraid H.isGraphFraming _
  ext x
  constructor
  · rintro ⟨⟨p, v, f, hpv, hpf, b, r, hb, rfl⟩, hx⟩
    rw [ho, mem_iUnion] at hpv
    rw [hf, mem_iUnion] at hpf
    obtain ⟨k, z, hz, κ, hκ, e⟩ := hpv
    obtain ⟨l, z', -, e'⟩ := hpf
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e'
    obtain rfl : z = z' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e1
    obtain rfl : k = l := H.isGraphBraid.inj k l z hz
      (Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.1) e1)
        (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e1))
    obtain ⟨s, hs, e2⟩ := hx
    obtain rfl : s = !₂[8 * z - 4, y k (8 * z - 4), h k (8 * z - 4)] :=
      injective_middleBall (e2.trans (boxCoord_strandCurve _ _ z))
    refine ⟨⟨_, _, _⟩, ⟨mem_iUnion.2 ⟨k, (mem_strandPicture_iff (H.contDiff k).1
      (H.contDiff k).2.1).2 ⟨8 * z - 4, 8 * κ, 8 * b, 8 * (r * κ), by positivity, by positivity,
        rfl⟩⟩, hs⟩, ?_⟩
    rw [tangentPairMap_middleBall]
    simp only [Bool.false_eq_true, if_false, map_smul, h₁, h₂]
    refine tangentPair_ext e2 ?_ ?_
    · refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
      ring
    · refine (smul_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
      · refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
        ring
      · refine (smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (smul_smul _ _ _).symm)
        ring
  · rintro ⟨_, ⟨hx, hx'⟩, rfl⟩
    obtain ⟨k, hx⟩ := mem_iUnion.1 hx
    obtain ⟨t, a, b, c, ha, hb, rfl⟩ :=
      (mem_strandPicture_iff (H.contDiff k).1 (H.contDiff k).2.1).1 hx
    obtain ⟨z, rfl⟩ : ∃ z, t = 8 * z - 4 := ⟨(t + 4) / 8, by ring⟩
    have hz : z ∈ Icc (0 : ℝ) 1 := by
      have := abs_le.1 (hx' 0)
      simp only [Matrix.cons_val_zero] at this
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨((strandCurve (y k) (h k) z).1, (strandCurve (y k) (h k) z).2, z),
      (a / 8) • ((deriv (strandCurve (y k) (h k)) z).1, (deriv (strandCurve (y k) (h k)) z).2, 1),
      (Real.sin (θ k (8 * z - 4)), -Real.cos (θ k (8 * z - 4)), 0), ?_, ?_, b / 8, c / a,
      by positivity, ?_⟩, _, hx', rfl⟩
    · rw [ho]
      exact mem_iUnion.2 ⟨k, z, hz, a / 8, by positivity, rfl⟩
    · rw [hf]
      exact mem_iUnion.2 ⟨k, z, hz, rfl⟩
    · rw [tangentPairMap_middleBall]
      simp only [map_smul, h₁, h₂]
      refine tangentPair_ext (boxCoord_strandCurve _ _ z).symm ?_ ?_
      · refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
        ring
      · refine (smul_add _ _ _).trans (congrArg₂ (· + ·) ?_ ?_)
        · refine (smul_smul _ _ _).trans (congrArg (· • _) ?_)
          ring
        · refine (smul_smul _ _ _).trans ((congrArg (· • _) ?_).trans (smul_smul _ _ _).symm)
          field_simp

/-- Away from the middle, disjoint strands are constant. -/
theorem IsStrandFamily.deriv_eq_zero (H : IsStrandFamily y h θ) (k : Fin m) {t : ℝ}
    (ht : 1 < |t|) : deriv (y k) t = 0 ∧ deriv (h k) t = 0 := by
  obtain ht | ht := lt_abs.1 ht
  · have h1 : y k =ᶠ[nhds t] fun _ => y k 1 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (H.high k s hs.le).1
    have h2 : h k =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (H.high k s hs.le).2.1
    rw [h1.deriv_eq, h2.deriv_eq, deriv_const, deriv_const]
    exact ⟨rfl, rfl⟩
  · have ht' : t < -1 := by linarith
    have h1 : y k =ᶠ[nhds t] fun _ => y k (-1) := by
      filter_upwards [Iio_mem_nhds ht'] with s hs using (H.low k s hs.le).1
    have h2 : h k =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds ht'] with s hs using (H.low k s hs.le).2.1
    rw [h1.deriv_eq, h2.deriv_eq, deriv_const, deriv_const]
    exact ⟨rfl, rfl⟩

/-- Outside the ball in the middle of the box, the strands of one family are those of another one
with the same ends. -/
theorem exists_strand_eq {ι : Type*} {y h θ : ι → Fin m → ℝ → ℝ}
    (H : ∀ i, IsStrandFamily (y i) (h i) (θ i))
    (hl : ∀ i j, range (fun k => y i k (-1)) ⊆ range fun k => y j k (-1))
    (hr : ∀ i j, range (fun k => y i k 1) ⊆ range fun k => y j k 1) (i j : ι) (k : Fin m) (z : ℝ)
    (hq : boxCoord ((strandCurve (y i k) (h i k) z).1, (strandCurve (y i k) (h i k) z).2, z) ∉
      middleBall '' standardBall) :
    ∃ l, strandCurve (y i k) (h i k) z = strandCurve (y j l) (h j l) z ∧
      deriv (strandCurve (y i k) (h i k)) z = deriv (strandCurve (y j l) (h j l)) z ∧
      Real.sin (θ i k (8 * z - 4)) = Real.sin (θ j l (8 * z - 4)) ∧
      Real.cos (θ i k (8 * z - 4)) = Real.cos (θ j l (8 * z - 4)) := by
  have ht : 1 < |8 * z - 4| := by
    by_contra h'
    refine hq ⟨_, fun r => ?_, (boxCoord_strandCurve _ _ z).symm⟩
    have h1 := (H i).bound k (8 * z - 4)
    fin_cases r
    · exact (not_lt.1 h').trans (by norm_num)
    · exact h1.1.trans (by norm_num)
    · exact h1.2.trans (by norm_num)
  have key (l : Fin m) (h1 : y i k (8 * z - 4) = y j l (8 * z - 4))
      (h2 : h i k (8 * z - 4) = h j l (8 * z - 4)) :
      strandCurve (y i k) (h i k) z = strandCurve (y j l) (h j l) z ∧
        deriv (strandCurve (y i k) (h i k)) z = deriv (strandCurve (y j l) (h j l)) z := by
    rw [(hasDerivAt_strandCurve ((H i).contDiff k).1 ((H i).contDiff k).2.1 z).deriv,
      (hasDerivAt_strandCurve ((H j).contDiff l).1 ((H j).contDiff l).2.1 z).deriv,
      ((H i).deriv_eq_zero k ht).1, ((H i).deriv_eq_zero k ht).2, ((H j).deriv_eq_zero l ht).1,
      ((H j).deriv_eq_zero l ht).2, strandCurve, strandCurve, h1, h2]
    exact ⟨rfl, rfl⟩
  obtain ht | ht := lt_abs.1 ht
  · obtain ⟨l, hl'⟩ := hr i j (mem_range_self k)
    have h1 := (H i).high k _ ht.le
    have h2 := (H j).high l _ ht.le
    have h3 := key l (h1.1.trans (hl'.symm.trans h2.1.symm)) (h1.2.1.trans h2.2.1.symm)
    exact ⟨l, h3.1, h3.2, h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩
  · have ht' : 8 * z - 4 ≤ -1 := by linarith
    obtain ⟨l, hl'⟩ := hl i j (mem_range_self k)
    have h1 := (H i).low k _ ht'
    have h2 := (H j).low l _ ht'
    have h3 := key l (h1.1.trans (hl'.symm.trans h2.1.symm)) (h1.2.1.trans h2.2.1.symm)
    exact ⟨l, h3.1, h3.2, h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩

/-- **Braids show the pictures of strands.**  The braids of families of disjoint strands with the
same ends show their pictures in the ball in the middle of the box. -/
theorem showsPictures_strands {ι : Type*} {y h θ : ι → Fin m → ℝ → ℝ}
    (H : ∀ i, IsStrandFamily (y i) (h i) (θ i))
    (hl : ∀ i j, range (fun k => y i k (-1)) ⊆ range fun k => y j k (-1))
    (hr : ∀ i j, range (fun k => y i k 1) ⊆ range fun k => y j k 1) :
    ShowsPictures middleBall (fun i => (H i).braid)
      fun i => ⋃ k, strandPicture (y i k) (h i k) (θ i k) where
  contDiff := contDiff_middleBall
  preserves := preserves_middleBall
  injOn := injective_middleBall.injOn
  mem_box _ _ := boxCoord_symm_middleBall_mem
  inside i := (H i).tanglePicture_inter
  carrier_iff i j q hq := by
    have key (i j : ι) (hq' : q ∈ (H i).braid.orientedCarrier) :
        q ∈ (H j).braid.orientedCarrier := by
      have ho (i : ι) : (H i).braid.orientedCarrier = _ :=
        (H i).isGraphBraid.orientedCarrier_tangle fun _ => false
      rw [ho, mem_iUnion] at hq' ⊢
      obtain ⟨k, z, hz, κ, hκ, rfl⟩ := hq'
      obtain ⟨l, h1, h2, -⟩ := exists_strand_eq H hl hr i j k z hq
      exact ⟨l, z, hz, κ, hκ, by rw [h1, h2]⟩
    exact ⟨key i j, key j i⟩
  framing_iff i j q hq := by
    have key (i j : ι) (hq' : q ∈ (H i).braid.framing) : q ∈ (H j).braid.framing := by
      have ho (i : ι) : (H i).braid.framing = _ :=
        FramedTangleB.framing_graphBraid (H i).isGraphBraid (H i).isGraphFraming _
      rw [ho, mem_iUnion] at hq' ⊢
      obtain ⟨k, z, hz, rfl⟩ := hq'
      obtain ⟨l, h1, -, h2, h3⟩ := exists_strand_eq H hl hr i j k z hq
      exact ⟨l, z, hz, by rw [h1, h2, h3]⟩
    exact ⟨key i j, key j i⟩

/-- The curve of a strand is constant near the faces. -/
theorem IsStrandFamily.strandCurve_eq (H : IsStrandFamily y h θ) (k : Fin m) :
    (∀ z, z < 1 / 4 → strandCurve (y k) (h k) z = strandCurve (y k) (h k) 0) ∧
      ∀ z, 1 - 1 / 4 < z → strandCurve (y k) (h k) z = strandCurve (y k) (h k) 1 := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := H.low k (8 * z - 4) (by linarith)
    have h2 := H.low k (8 * 0 - 4) (by norm_num)
    rw [strandCurve, strandCurve, h1.1, h2.1, h1.2.1, h2.2.1]
  · have h1 := H.high k (8 * z - 4) (by linarith)
    have h2 := H.high k (8 * 1 - 4) (by norm_num)
    rw [strandCurve, strandCurve, h1.1, h2.1, h1.2.1, h2.2.1]

/-- The braid of disjoint strands has plain ends. -/
theorem IsStrandFamily.isPlain (H : IsStrandFamily y h θ) : IsPlain H.braid where
  straight k := by
    have ha (t : ℝ) : H.braid.arc k t =
        ((strandCurve (y k) (h k) t).1, (strandCurve (y k) (h k) t).2, t) := by
      refine (H.isGraphBraid.arc_apply false k t).trans ?_
      simp
    have hd (t : ℝ) (ht : 1 < |8 * t - 4|) : deriv (H.braid.arc k) t = (0, 0, 1) := by
      refine (H.isGraphBraid.deriv_arc false k t).trans ?_
      have h1 := H.deriv_eq_zero k ht
      simp [(hasDerivAt_strandCurve (H.contDiff k).1 (H.contDiff k).2.1 t).deriv, h1]
    have h0 := hd 0 (by norm_num)
    have h1 := hd 1 (by norm_num)
    refine ⟨⟨1 / 4, by norm_num, fun t ht => ?_⟩, by rw [h0, h1]⟩
    obtain ⟨h2, h3⟩ := abs_lt.1 ht
    rw [h0, h1, ha, ha, ha, ha, (H.strandCurve_eq k).1 t h3,
      (H.strandCurve_eq k).2 (1 + t) (by linarith)]
    exact ⟨by simp, by simp⟩
  vertical := H.isGraphBraid.hasVerticalEnds_tangle _ (by norm_num : (0 : ℝ) < 1 / 4)
    (fun k => (H.strandCurve_eq k).1) fun k => (H.strandCurve_eq k).2
  blackboard k := by
    refine ⟨1 / 4, by norm_num, fun t ht => ?_⟩
    have hs : Real.sin (θ k (8 * t - 4)) = 0 ∧ Real.cos (θ k (8 * t - 4)) = 1 := by
      obtain ht | ht := ht
      · exact (H.low k _ (by linarith [ht.2])).2.2
      · exact (H.high k _ (by linarith [ht.1])).2.2
    refine (FramedTangleB.graphBraid_arcFrame H.isGraphBraid H.isGraphFraming _ k t).trans ?_
    simp [hs]

/-- Framed tangles of height `1` that show pictures in the ball in the middle of the box have the
same end points. -/
theorem ShowsPictures.sameEnds {ι : Type*} {N M : ι → ℕ} {T : ∀ i, FramedTangleB (N i) (M i)}
    {P : ι → Picture} (H : ShowsPictures middleBall T P) (hw : ∀ i, (T i).width = 1)
    (hh : ∀ i, (T i).height = 1) (i j : ι) : SameEnds (T i) (T j) where
  width := by rw [hw, hw]
  height := by rw [hh, hh]
  bot x v := H.carrier_iff i j _ fun ⟨p, hp, e⟩ => by
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
    have h2 := abs_le.1 (hp 0)
    simp [middleBall, boxCoord_apply] at h1
    linarith
  top x v := by
    rw [hh, hh]
    refine H.carrier_iff i j _ fun ⟨p, hp, e⟩ => ?_
    have h1 := congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) e
    have h2 := abs_le.1 (hp 0)
    simp [middleBall, boxCoord_apply] at h1
    linarith

end FurtherTheorems.SLnInjective
