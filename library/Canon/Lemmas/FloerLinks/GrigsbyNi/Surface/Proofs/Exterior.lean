/-
Lemmas only: the exterior of a link cut out of space by a map to the plane, with its sheet.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExists
import Canon.Lemmas.Knot.StereographicEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.RegularLevelTube.Tube
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet

/-!
# The exterior of a link cut out by a map to the plane

A smooth map of space to the plane that is minus one outside a compact set, vanishes exactly on a
link, regularly, and is regular on the positive half of the real axis gives the link tubes in
which it is a radial coordinate of the discs. Its angle outside them is a sheet of the exterior,
and the sheet is the part of space where the map is real and at least the radius of the tubes.

## Main results

* `FloerLinks.GrigsbyNi.exists_linkExterior_of_planeMap`
-/

noncomputable section

open Set Metric Function Filter Topology Module Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

open FloerLinks.Detection

/-- The plane shrunk radially into the disc of radius `√2`, the unit disc onto itself. -/
def discShrink (w : ℂ) : ℂ := (√((1 + ‖w‖ ^ 2) / 2))⁻¹ • w

/-- The shrunk plane is smooth. -/
theorem contDiff_discShrink : ContDiff ℝ ∞ discShrink :=
  ((((contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2).sqrt fun _ => by positivity).inv
    fun _ => by positivity).smul contDiff_id

/-- The square of the norm in the shrunk plane. -/
theorem norm_discShrink_sq (w : ℂ) : ‖discShrink w‖ ^ 2 = 2 * ‖w‖ ^ 2 / (1 + ‖w‖ ^ 2) := by
  rw [discShrink, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by positivity)]
  field_simp

/-- The shrunk plane is in the disc of radius `√2`, and the unit disc goes to the unit disc. -/
theorem norm_discShrink_bounds (w : ℂ) : ‖discShrink w‖ ^ 2 < 2 ∧
    (‖discShrink w‖ < 1 ↔ ‖w‖ < 1) ∧ (1 / 2 < ‖w‖ → 1 / 2 < ‖discShrink w‖) := by
  have hd : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  refine ⟨?_, ?_, fun h => lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_⟩
  · rw [norm_discShrink_sq, div_lt_iff₀ hd]
    linarith
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), ← sq_lt_one_iff₀ (norm_nonneg w), norm_discShrink_sq,
      div_lt_one hd]
    constructor <;> intro h <;> linarith
  · rw [norm_discShrink_sq, lt_div_iff₀ hd]
    nlinarith

/-- Shrinking keeps the angle. -/
theorem discShrink_div_norm {w : ℂ} :
    discShrink w / (‖discShrink w‖ : ℂ) = w / (‖w‖ : ℂ) := by
  have hs : 0 < (√((1 + ‖w‖ ^ 2) / 2))⁻¹ := by positivity
  rw [discShrink, norm_smul, Real.norm_of_nonneg hs.le, Complex.real_smul, Complex.ofReal_mul,
    mul_div_mul_left _ _ (by exact_mod_cast hs.ne')]

/-- The disc of radius `√2` spread out over the plane. -/
def discSpread (v : ℂ) : ℂ := (√(2 - ‖v‖ ^ 2))⁻¹ • v

/-- Spreading out undoes shrinking. -/
theorem discSpread_discShrink (w : ℂ) : discSpread (discShrink w) = w := by
  have hd : (0 : ℝ) < 1 + ‖w‖ ^ 2 := by positivity
  have hp : √((1 + ‖w‖ ^ 2) / 2) * √(2 - ‖discShrink w‖ ^ 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), norm_discShrink_sq, ← Real.sqrt_one]
    congr 1
    field_simp
    ring
  rw [discSpread, discShrink, smul_smul, ← mul_inv, mul_comm]
  rw [discShrink] at hp
  rw [hp, inv_one, one_smul]

/-- Shrinking undoes spreading out. -/
theorem discShrink_discSpread {v : ℂ} (hv : ‖v‖ ^ 2 < 2) : discShrink (discSpread v) = v := by
  have hd : (0 : ℝ) < 2 - ‖v‖ ^ 2 := by linarith
  have hn : ‖discSpread v‖ ^ 2 = ‖v‖ ^ 2 / (2 - ‖v‖ ^ 2) := by
    rw [discSpread, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt hd.le]
    field_simp
  have hp : √((1 + ‖discSpread v‖ ^ 2) / 2) * √(2 - ‖v‖ ^ 2) = 1 := by
    rw [← Real.sqrt_mul (by positivity), hn, ← Real.sqrt_one]
    congr 1
    field_simp
    ring
  rw [discShrink, discSpread, smul_smul, ← mul_inv]
  rw [discSpread] at hp
  rw [hp, inv_one, one_smul]

/-- Shrinking has injective differential. -/
theorem injective_fderiv_discShrink (w : ℂ) : Injective (fderiv ℝ discShrink w) := by
  have hg : DifferentiableAt ℝ discSpread (discShrink w) := by
    refine ((((contDiff_const (c := (2 : ℝ))).sub (contDiff_norm_sq ℝ)).contDiffAt.sqrt ?_).inv
      ?_ |>.smul contDiffAt_id).differentiableAt (n := (∞ : ℕ∞ω)) (by simp)
    · exact (sub_pos.2 (norm_discShrink_bounds w).1).ne'
    · exact (Real.sqrt_pos.2 (sub_pos.2 (norm_discShrink_bounds w).1)).ne'
  have h := fderiv_comp w hg (contDiff_discShrink.differentiable (by simp) w)
  rw [show discSpread ∘ discShrink = id from funext discSpread_discShrink, fderiv_id] at h
  intro a b hab
  have ha := DFunLike.congr_fun h a
  have hb := DFunLike.congr_fun h b
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq]
    at ha hb
  rw [ha, hb, hab]

/-- At the centre shrinking is a dilation. -/
theorem hasFDerivAt_discShrink_zero :
    HasFDerivAt discShrink ((√(1 / 2))⁻¹ • ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hc : DifferentiableAt ℝ (fun w : ℂ => (√((1 + ‖w‖ ^ 2) / 2))⁻¹) 0 :=
    ((((contDiff_const.add (contDiff_norm_sq ℝ)).div_const 2).sqrt fun _ => by positivity).inv
      fun _ => by positivity).differentiable (n := (∞ : ℕ∞ω)) (by simp) 0
  refine (hc.hasFDerivAt.smul (hasFDerivAt_id 0)).congr_fderiv ?_
  ext v
  simp

variable {n : ℕ}

/-- **A map to the plane that vanishes regularly exactly on a link of space** has tubes of the
link in which it is the shrunk coordinate of the discs, scaled down. -/
theorem exists_tube_planeMap (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {Z : EuclideanSpace ℝ (Fin 3) → ℂ} (hZ : ContDiff ℝ ∞ Z)
    (hout : ∃ K, IsCompact K ∧ ∀ x ∉ K, Z x = -1) (hzero : ∀ x, Z x = 0 ↔ ∃ i, x ∈ range (L i))
    (hreg : ∀ x, Z x = 0 → Surjective (fderiv ℝ Z x)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 32 ∧ ∃ T : Knot.Tube L,
      (∀ i t w, Z (T i (t, w)) = ρ • discShrink w) ∧
      ∀ x, ‖Z x‖ ≤ ρ → ∃ i t w, T i (t, w) = x := by
  set f : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ := ![fun x => (Z x).re, fun x => (Z x).im]
  have hf0 : ∀ x, x ∈ Manifold.zeroSet f ↔ Z x = 0 := fun x =>
    ⟨fun h => Complex.ext (h 0) (h 1), fun h l => by fin_cases l <;> simp [f, h]⟩
  have hsm : ∀ l, ContDiff ℝ ∞ (f l) := fun l => by
    fin_cases l
    exacts [Complex.reCLM.contDiff.comp hZ, Complex.imCLM.contDiff.comp hZ]
  have h : Manifold.IsRegularZeroSet (𝓡 3) 1 f := by
    refine ⟨fun l => (hsm l).contMDiff, fun x _ => BoundarylessManifold.isInteriorPoint,
      by rw [finrank_euclideanSpace_fin], fun x hx w => ?_⟩
    obtain ⟨v, hv⟩ := hreg x ((hf0 x).1 hx) ⟨w 0, w 1⟩
    have hd := (hZ.differentiable (by simp) x).hasFDerivAt
    refine ⟨v, fun l => ?_⟩
    rw [mfderiv_eq_fderiv]
    fin_cases l
    · exact (DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hd).fderiv v).trans
        (congrArg Complex.re hv)
    · exact (DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hd).fderiv v).trans
        (congrArg Complex.im hv)
  let _ := h.chartedSpace
  have := h.isManifold
  obtain ⟨K, hK, hKZ⟩ := hout
  have hsub : {x | ∀ l, |f l x| ≤ 1 / 2} ⊆ K := fun x hx => by
    by_contra hxK
    have h0 : |(Z x).re| ≤ 1 / 2 := hx 0
    rw [hKZ x hxK] at h0
    norm_num at h0
  have hcl : IsClosed {x | ∀ l, |f l x| ≤ 1 / 2} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun l => isClosed_le (hsm l).continuous.abs continuous_const
  obtain ⟨δ, T₀, hδ, -, hT₀, hT₀0, hT₀d, hT₀inj, hT₀img, hT₀f⟩ := h.exists_tube
    (δ₀ := 1 / 2) one_half_pos (hK.of_isClosed_subset hcl hsub)
    fun x _ => BoundarylessManifold.isInteriorPoint
  set ρ := min (1 / 32 : ℝ) (δ / 2)
  have hρ : 0 < ρ := lt_min (by norm_num) (half_pos hδ)
  -- the coordinates of a point of a tube
  set coord : ℂ → Fin 2 → ℝ := fun w => ![(ρ • discShrink w).re, (ρ • discShrink w).im]
  have hcoord : ∀ w l, |coord w l| < δ := fun w l => by
    have h1 := (norm_discShrink_bounds w).1
    have hn : ‖ρ • discShrink w‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      have h2 : ‖discShrink w‖ < 2 := by nlinarith [norm_nonneg (discShrink w)]
      nlinarith [min_le_right (1 / 32 : ℝ) (δ / 2), norm_nonneg (discShrink w)]
    fin_cases l
    exacts [(Complex.abs_re_le_norm _).trans_lt hn, (Complex.abs_im_le_norm _).trans_lt hn]
  let core : Fin n → ℝ → Manifold.zeroSet f := fun i t =>
    ⟨L i t, (hf0 _).2 ((hzero _).2 ⟨i, t, rfl⟩)⟩
  have hcore : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (core i) := fun i =>
    contMDiffOn_univ.1 (h.contMDiffOn_of_comp_val (L.contMDiff i).contMDiffOn)
  let ι : Fin n → ℝ × ℂ → (Fin 2 → ℝ) × Manifold.zeroSet f := fun i p =>
    (coord p.2, core i p.1)
  have hι : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) ∞ (ι i) := fun i => by
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => coord p.2 := by
      refine contDiff_pi.2 fun l => ?_
      fin_cases l
      exacts [Complex.reCLM.contDiff.comp ((contDiff_discShrink.comp contDiff_snd).const_smul ρ),
        Complex.imCLM.contDiff.comp ((contDiff_discShrink.comp contDiff_snd).const_smul ρ)]
    exact hc.contMDiff.prodMk ((hcore i).comp (contDiff_fst (E := ℝ) (F := ℂ)).contMDiff)
  let τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun i p => T₀ (ι i p)
  have hτ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (τ i) := fun i => hT₀.comp (hι i)
  have hZτ : ∀ i (p : ℝ × ℂ), Z (τ i p) = ρ • discShrink p.2 := fun i p =>
    Complex.ext (hT₀f (ι i p) (hcoord _) 0) (hT₀f (ι i p) (hcoord _) 1)
  have hτinj : ∀ i p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ i) p) := fun i p => by
    let D : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ (τ i) p
    rw [mfderiv_eq_fderiv]
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    -- the disc part from the map to the plane
    have hb : v.2 = 0 := by
      have h1 := fderiv_comp p (hZ.differentiable (by simp) _)
        ((hτ i).contDiff.differentiable (by simp) p)
      rw [show Z ∘ τ i = fun q : ℝ × ℂ => ρ • discShrink q.2 from funext (hZτ i)] at h1
      have hs : HasFDerivAt (fun q : ℝ × ℂ => ρ • discShrink q.2) _ p :=
        ((contDiff_discShrink.differentiable (by simp) p.2).hasFDerivAt.comp p
          hasFDerivAt_snd).const_smul ρ
      have h2 := DFunLike.congr_fun h1 v
      rw [ContinuousLinearMap.comp_apply, show fderiv ℝ (τ i) p v = 0 from hv, map_zero,
        hs.fderiv] at h2
      exact (injective_iff_map_eq_zero _).1 (injective_fderiv_discShrink p.2) _
        ((smul_eq_zero.1 h2).resolve_left hρ.ne')
    -- the part along the core from the projection
    have hP : ContMDiff (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (𝓡 3) ∞
        fun q : (Fin 2 → ℝ) × Manifold.zeroSet f => q.2.1 :=
      h.contMDiff_val.comp contMDiff_snd
    have hιd := (hι i).mdifferentiableAt (x := p) (by simp)
    have hι0 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (ι i) p v = 0 := by
      refine (injective_iff_map_eq_zero _).1
        ((hT₀d (ι i p) (hcoord _)).mfderivToContinuousLinearEquiv (by simp)).injective _ ?_
      refine (DFunLike.congr_fun (mfderiv_comp (I' := 𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) p
        (hT₀.mdifferentiableAt (x := ι i p) (by simp)) hιd) v).symm.trans ?_
      rw [mfderiv_eq_fderiv]
      exact hv
    have h3 := (DFunLike.congr_fun (mfderiv_comp (I' := 𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) p
      (hP.mdifferentiableAt (x := ι i p) (by simp)) hιd) v).trans ((congrArg (mfderiv
        (𝓘(ℝ, Fin 2 → ℝ).prod (𝓡 1)) (𝓡 3) (fun q : (Fin 2 → ℝ) × Manifold.zeroSet f => q.2.1)
        (ι i p)) hι0).trans (map_zero _))
    have hLd : HasDerivAt (L i) (deriv (L i) p.1) p.1 :=
      (((L.contMDiff i).contDiff).differentiable (by simp) _).hasDerivAt
    have hcomp : HasFDerivAt (fun q : ℝ × ℂ => L i q.1)
        ((ContinuousLinearMap.toSpanSingleton ℝ (deriv (L i) p.1)).comp
          (ContinuousLinearMap.fst ℝ ℝ ℂ)) p :=
      hLd.hasFDerivAt.comp p hasFDerivAt_fst
    rw [show ((fun q : (Fin 2 → ℝ) × Manifold.zeroSet f => q.2.1) ∘ ι i) =
      fun q : ℝ × ℂ => L i q.1 from rfl, mfderiv_eq_fderiv, hcomp.fderiv] at h3
    have ha : v.1 = 0 := (smul_eq_zero.1 h3).resolve_right fun h0 =>
      L.mfderiv_ne_zero i p.1 (by
        rw [mfderiv_eq_fderiv, hLd.hasFDerivAt.fderiv, h0]
        exact ContinuousLinearMap.ext fun u => smul_zero u)
    exact Prod.ext ha hb
  refine ⟨ρ, hρ, min_le_left _ _,
    { toFun := τ
      contMDiff' := fun i => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hτ i
      periodic' := fun i t w => by
        refine congrArg T₀ (Prod.ext rfl (Subtype.ext ?_))
        exact L.periodic i t
      mfderiv_injective' := fun i p => by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact hτinj i p
      injective' := fun i j s t w w' e => by
        have e' := hT₀inj (show ι i (s, w) ∈ {q | ∀ l, |q.1 l| < δ} from hcoord w)
          (show ι j (t, w') ∈ {q | ∀ l, |q.1 l| < δ} from hcoord w') e
        have hw : ρ • discShrink w = ρ • discShrink w' := by
          have e1 : coord w = coord w' := congrArg Prod.fst e'
          exact Complex.ext (congrFun e1 0) (congrFun e1 1)
        obtain ⟨hij, k, hk⟩ := L.injective (congrArg (fun q => q.2.1) e')
        refine ⟨hij, ?_, k, hk⟩
        rw [← discSpread_discShrink w, smul_right_injective ℂ hρ.ne' hw, discSpread_discShrink]
      core' := fun i t => by
        have e : coord 0 = 0 := by
          funext l
          fin_cases l <;> simp [coord, discShrink]
        show T₀ (coord 0, core i t) = _
        rw [e, hT₀0] },
    fun i t w => hZτ i (t, w), fun x hx => ?_⟩
  have hx' : x ∈ {y | ∀ l, |f l y| < δ} := fun l => by
    have hρδ : ρ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    fin_cases l
    exacts [((Complex.abs_re_le_norm _).trans hx).trans_lt hρδ,
      ((Complex.abs_im_le_norm _).trans hx).trans_lt hρδ]
  rw [← hT₀img] at hx'
  obtain ⟨⟨c, z⟩, hc, rfl⟩ := hx'
  obtain ⟨i, t, ht⟩ := (hzero z).1 ((hf0 _).1 z.2)
  set v := ρ⁻¹ • Z (T₀ (c, z))
  have hv : ‖v‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ.le, inv_mul_le_one₀ hρ]
    exact hx
  have hv2 : ‖v‖ ^ 2 < 2 := by nlinarith [norm_nonneg v]
  refine ⟨i, t, discSpread v, congrArg T₀ (Prod.ext (funext fun l => ?_) (Subtype.ext ht))⟩
  show coord (discSpread v) l = c l
  simp only [coord, discShrink_discSpread hv2, v, smul_inv_smul₀ hρ.ne']
  have e := hT₀f (c, z) hc l
  fin_cases l <;> simpa [f] using e

/-- Adding multiples of the first vector to two others and scaling them scales the determinant. -/
theorem det_basisFun_add_smul (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) (c a b : ℝ) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, c • v₁ + a • u, c • v₂ + b • u] =
      c ^ 2 * (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v₁, v₂] := by
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

/-- The determinant of three vectors of space in the standard basis has them as its rows. -/
theorem det_basisFun (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det ![u, v₁, v₂] =
      Matrix.det (Matrix.of ![(⇑u : Fin 3 → ℝ), ⇑v₁, ⇑v₂]) := by
  simp [Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
  ring

/-- A tube with such a coordinate preserves orientation where the coordinate does. -/
theorem preservesOrientation_toSphere {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (T : Knot.Tube L) {Z : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hZ : ContDiff ℝ ∞ Z) {ρ : ℝ} (hρ : 0 < ρ) (hZT : ∀ i t w, Z (T i (t, w)) = ρ • discShrink w)
    (horient : ∀ i, ∃ (θ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)), fderiv ℝ Z (L i θ) v₁ = 1 ∧
      fderiv ℝ Z (L i θ) v₂ = Complex.I ∧
      0 < Matrix.det (Matrix.of ![(⇑(deriv (L i) θ) : Fin 3 → ℝ), ⇑v₁, ⇑v₂])) :
    T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) := by
  intro i
  obtain ⟨θ, v₁, v₂, h₁, h₂, hdet⟩ := horient i
  refine T.toSphere.preserves_of_preservesAt i (x₀ := (θ, 0)) ?_
  have hT := (T.contMDiff_self i).contDiff.differentiable (by simp) (θ, (0 : ℂ))
  set D := fderiv ℝ (T i) (θ, 0)
  set D' := fderiv ℝ Z (L i θ)
  set c := ρ * (√(1 / 2))⁻¹
  have hc : 0 < c := mul_pos hρ (by positivity)
  have hDZ : ∀ v : ℝ × ℂ, D' (D v) = c • v.2 := fun v => by
    have hdZ : HasFDerivAt Z D' (T i (θ, 0)) := by
      rw [T.core]
      exact (hZ.differentiable (by simp) _).hasFDerivAt
    have e := (hdZ.comp (θ, 0) hT.hasFDerivAt).fderiv
    have hs : HasFDerivAt (fun q : ℝ × ℂ => ρ • discShrink q.2) _ (θ, (0 : ℂ)) :=
      ((show HasFDerivAt discShrink _ ((θ, (0 : ℂ)).2) from hasFDerivAt_discShrink_zero).comp
        (θ, (0 : ℂ)) hasFDerivAt_snd).const_smul ρ
    rw [show Z ∘ T i = fun q : ℝ × ℂ => ρ • discShrink q.2 from funext fun q => hZT i q.1 q.2,
      hs.fderiv] at e
    refine (DFunLike.congr_fun e v).symm.trans ?_
    simp [c, smul_smul]
  have hu : D (1, 0) = deriv (L i) θ := by
    have e := hT.hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℂ)))
    rw [show T i ∘ (fun s : ℝ => (id s, (0 : ℂ))) = L i from funext (T.core i)] at e
    exact e.deriv.symm
  -- the kernel is spanned by the velocity
  have hu0 : deriv (L i) θ ≠ 0 := fun h0 => by
    have e : Injective D := by
      have := T.mfderiv_self_injective i (θ, 0)
      rwa [mfderiv_eq_fderiv] at this
    exact absurd (congrArg Prod.fst (e ((hu.trans h0).trans (map_zero D).symm))) one_ne_zero
  have hsurj : Surjective D' := fun z => ⟨z.re • v₁ + z.im • v₂, by
    rw [map_add, map_smul, map_smul, h₁, h₂]
    exact Complex.ext (by simp) (by simp)⟩
  have hker : finrank ℝ D'.toLinearMap.ker = 1 := by
    have e := D'.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Complex.finrank_real_complex,
      finrank_euclideanSpace_fin] at e
    omega
  have hu' : deriv (L i) θ ∈ D'.toLinearMap.ker := by
    show D' _ = 0
    rw [← hu, hDZ, smul_zero]
  have hspan : ∀ y, D' y = 0 → ∃ a : ℝ, a • deriv (L i) θ = y := fun y hy => by
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (⟨_, hu'⟩ : D'.toLinearMap.ker)
      (fun e => hu0 (congrArg Subtype.val e))).1 hker ⟨y, hy⟩
    exact ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨a, ha⟩ := hspan (D (0, 1) - c • v₁) (by rw [map_sub, map_smul, h₁, hDZ, sub_self])
  obtain ⟨b, hb⟩ := hspan (D (0, Complex.I) - c • v₂)
    (by rw [map_sub, map_smul, h₂, hDZ, sub_self])
  set std := Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex
  have hp : std.PreservesAt (Manifold.Orientation.euclidean 3) (T i) (θ, 0) := by
    set bs := Manifold3.realComplexBasis.reindex
      (finCongr Manifold3.finrank_real_prod_complex.symm)
    have hbs : bs.orientation = std.toFun (θ, 0) := Manifold3.stdOrientationRealComplex_eq.symm
    rw [Manifold.Orientation.preservesAt_euclidean_iff_det_pos Manifold3.finrank_real_prod_complex
      bs hbs]
    simp only [mfderiv_eq_fderiv]
    have e : ![deriv (L i) θ, c • v₁ + a • deriv (L i) θ, c • v₂ + b • deriv (L i) θ] =
        fun j => D (bs (Fin.cast Manifold3.finrank_real_prod_complex.symm j)) := by
      rw [ha, hb, add_sub_cancel, add_sub_cancel, ← hu]
      funext j
      fin_cases j <;> simp [bs, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
        Manifold3.realComplexBasis_two]
    refine lt_of_lt_of_eq (mul_pos (pow_pos hc 2) hdet) ?_
    rw [← det_basisFun _ v₁ v₂, ← det_basisFun_add_smul _ v₁ v₂ c a b, e]
    rfl
  exact (Knot.preserves_stereoInv _).comp hp
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
    ((T.contMDiff_self i).mdifferentiableAt (by simp))

/-- **A map of space to the plane cuts out the exterior of a link with a sheet**: if it is minus
one far away, vanishes exactly on the link, regularly and turning positively about it, and is
regular on the positive real half-axis, then for some small `ρ` the places where it is real and at
least `ρ` are the sheet of an exterior of the link in the sphere. -/
theorem exists_linkExterior_of_planeMap (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {Z : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hZ : ContDiff ℝ ∞ Z) (hout : ∃ K, IsCompact K ∧ ∀ x ∉ K, Z x = -1)
    (hzero : ∀ x, Z x = 0 ↔ ∃ i, x ∈ range (L i))
    (hreg : ∀ x, Z x = 0 → Surjective (fderiv ℝ Z x))
    (hpos : ∀ x, (Z x).im = 0 → 0 < (Z x).re → fderiv ℝ (fun y => (Z y).im) x ≠ 0)
    (horient : ∀ i, ∃ (θ : ℝ) (v₁ v₂ : EuclideanSpace ℝ (Fin 3)), fderiv ℝ Z (L i θ) v₁ = 1 ∧
      fderiv ℝ Z (L i θ) v₂ = Complex.I ∧
      0 < Matrix.det (Matrix.of ![(⇑(deriv (L i) θ) : Fin 3 → ℝ), ⇑v₁, ⇑v₂])) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 32 ∧ ∃ (T : Knot.Tube L.toSphere) (E : Piece SphereThree)
      (φ : SphereThree → ℂ), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        IsLinkExterior L.toSphere T.circleTube E φ ∧
        Manifold3.DoubleSum.sheet E.height φ =
          Knot.stereoInv '' {x | (Z x).im = 0 ∧ ρ ≤ (Z x).re} ∧
        ∀ x, Z x = (ρ : ℂ) → E.height (Knot.stereoInv x) = 0 := by
  classical
  obtain ⟨ρ, hρ, hρ', T₀, hZT, hcover⟩ := exists_tube_planeMap L hZ hout hzero hreg
  obtain ⟨K, hK, hKZ⟩ := hout
  set T := T₀.toSphere
  -- the map on the sphere
  set Φ : SphereThree → ℂ := fun y =>
    if y = Knot.spherePole then -1 else Z (Knot.stereoProj y)
  have hpole : ∀ x, Knot.stereoInv x ≠ Knot.spherePole := fun x e =>
    (Knot.range_stereoInv_eq_compl_pole.subset ⟨x, rfl⟩) e
  have hout' : ∀ y, y ≠ Knot.spherePole → ∃ x, Knot.stereoInv x = y := fun y hy =>
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole hy⟩
  have hΦs : ∀ x, Φ (Knot.stereoInv x) = Z x := fun x => by
    simp only [Φ, if_neg (hpole x), Knot.stereoProj_stereoInv]
  have hΦ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ Φ := fun y => by
    rcases eq_or_ne y Knot.spherePole with rfl | hy
    · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
      have hmem : Knot.spherePole ∉ Knot.stereoInv '' K := fun ⟨x, _, hx⟩ => hpole x hx
      filter_upwards [(hK.image Knot.continuous_stereoInv).isClosed.isOpen_compl.mem_nhds hmem]
        with z hz
      by_cases hzp : z = Knot.spherePole
      · simp [Φ, hzp]
      · obtain ⟨x, rfl⟩ := hout' z hzp
        exact (hΦs x).trans (hKZ x fun h => hz ⟨x, h, rfl⟩)
    · refine ((hZ.contMDiff.contMDiffAt).comp y (Knot.contMDiffOn_stereoProj_coe.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hy))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
      exact if_neg hz
  have hΦT : ∀ i z w, Φ (T.circleTube i (z, w)) = ρ • discShrink w := fun i z w => by
    show Φ (Knot.stereoInv (T₀ i (Complex.arg z, w))) = _
    rw [hΦs, hZT]
  have hlow : ∀ y, y ∈ ⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1) ↔ ‖Φ y‖ < ρ := fun y => by
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      rw [hΦT, norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ ((norm_discShrink_bounds w).2.1.2 (mem_ball_zero_iff.1 hw))
    · have hyp : y ≠ Knot.spherePole := fun e => by
        simp only [Φ, if_pos e, norm_neg, norm_one] at hy
        linarith
      obtain ⟨x, rfl⟩ := hout' y hyp
      rw [hΦs] at hy
      obtain ⟨i, t, w, rfl⟩ := hcover x hy.le
      rw [hZT, norm_smul, Real.norm_of_nonneg hρ.le, mul_lt_iff_lt_one_right hρ] at hy
      have hw := (norm_discShrink_bounds w).2.1.1 hy
      exact mem_iUnion.2 ⟨i, (Circle.exp t, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩,
        T.circleTube_exp i t w⟩
  obtain ⟨E, hside, hheight, hone, hsign, hfill⟩ := exists_exteriorPiece T
  have hE : ∀ y, 0 ≤ E.height y ↔ ρ ≤ ‖Φ y‖ := fun y => by
    exact (Set.ext_iff.1 hside y).trans ((not_congr (hlow y)).trans not_lt)
  obtain ⟨g, hg, hgv⟩ := exists_contDiff_angle
  set φ : SphereThree → ℂ := fun y => g (ρ⁻¹ • Φ y)
  have hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ :=
    (hg.comp (contDiff_id.const_smul ρ⁻¹)).contMDiff.comp hΦ
  have hang : ∀ y, ρ / 2 ≤ ‖Φ y‖ → φ y = Φ y / (‖Φ y‖ : ℂ) := fun y hy => by
    have hn : ‖ρ⁻¹ • Φ y‖ = ρ⁻¹ * ‖Φ y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρ.le)]
    show g _ = _
    rw [hgv _ (by rw [hn, ← div_eq_inv_mul, le_div_iff₀ hρ]; linarith), hn, Complex.real_smul,
      Complex.ofReal_mul, mul_div_mul_left _ _ (by exact_mod_cast (inv_pos.2 hρ).ne')]
  have hangT : ∀ i z (w : ℂ), 1 / 2 < ‖w‖ → φ (T.circleTube i (z, w)) = w / (‖w‖ : ℂ) :=
    fun i z w hw => by
      have hn : ‖ρ • discShrink w‖ = ρ * ‖discShrink w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρ.le]
      rw [hang _ (by rw [hΦT, hn]; nlinarith [(norm_discShrink_bounds w).2.2 hw]), hΦT, hn,
        Complex.real_smul, Complex.ofReal_mul, mul_div_mul_left _ _ (by exact_mod_cast hρ.ne'),
        discShrink_div_norm]
  -- the angle is one on the positive half-axis
  have hone' : ∀ y, 0 ≤ E.height y →
      (φ y = 1 ↔ (Φ y).im = 0 ∧ ρ ≤ (Φ y).re) := fun y hy => by
    have hge := (hE y).1 hy
    rw [hang y (by linarith), div_eq_one_iff_eq (by exact_mod_cast (hρ.trans_le hge).ne')]
    refine ⟨fun e => ?_, fun ⟨hi, hr⟩ => ?_⟩
    · rw [e]
      simpa using hge
    · apply Complex.ext
      · have e : ‖Φ y‖ = |(Φ y).re| := by rw [Complex.abs_re_eq_norm.2 hi]
        rw [Complex.ofReal_re, e, abs_of_pos (hρ.trans_le hr)]
      · rw [hi, Complex.ofReal_im]
  refine ⟨ρ, hρ, hρ', T, E, φ, preservesOrientation_toSphere T₀ hZ hρ hZT horient,
    ⟨fun i => T.isOpenEmbedding_circleTube i, fun i => T.isLocalDiffeomorph_circleTube i,
      fun i j h => T.disjoint_range_circleTube h, T.range_circleTube_core, hside, hheight, hone,
      hsign, hfill, ⟨hφ, fun y hy => ?_, fun y hy h1 => ?_, fun y hy h1 => ?_,
        fun y _ h => absurd ((hsign y).symm.trans h) two_ne_zero,
        fun y h => absurd (hfill ▸ h) (notMem_empty y)⟩,
      fun i z w h1 _ => hangT i z w h1⟩, ?_, fun x hx => ?_⟩
  · have hge := (hE y).1 hy
    rw [hang y (by linarith), norm_div, Complex.norm_real, norm_norm,
      div_self (hρ.trans_le hge).ne']
  · obtain ⟨hi, hr⟩ := (hone' y hy).1 h1
    have hyp : y ≠ Knot.spherePole := fun e => by
      simp [Φ, e] at hr
      linarith
    obtain ⟨x, rfl⟩ := hout' y hyp
    intro h0
    rw [hΦs] at hi hr
    refine hpos x hi (hρ.trans_le hr) ?_
    have hne : Z x ≠ 0 := fun e => by
      rw [e] at hr
      simp only [Complex.zero_re] at hr
      linarith
    have hdi : HasFDerivAt (fun z => (Z z).im) (fderiv ℝ (fun z => (Z z).im) x) x :=
      ((Complex.imCLM.contDiff.comp hZ).differentiable (n := (∞ : ℕ∞ω)) (by simp) x).hasFDerivAt
    have hdn : HasFDerivAt (fun z => ‖Z z‖⁻¹) (fderiv ℝ (fun z => ‖Z z‖⁻¹) x) x :=
      ((((hZ.differentiable (by simp)) x).norm ℝ hne).inv (norm_ne_zero_iff.2 hne)).hasFDerivAt
    have hev : (fun z => (φ (Knot.stereoInv z)).im) =ᶠ[𝓝 x] fun z => (Z z).im * ‖Z z‖⁻¹ := by
      filter_upwards [(isOpen_lt continuous_const hZ.continuous.norm).mem_nhds
        (show ρ / 2 < ‖Z x‖ from by linarith [Complex.re_le_norm (Z x)])] with z hz
      rw [hang _ (by rw [hΦs]; exact le_of_lt hz), hΦs, Complex.div_ofReal_im, div_eq_mul_inv]
    have h2 := ((hdi.mul hdn).congr_of_eventuallyEq hev).fderiv
    have h3 := mfderiv_comp x
      ((Complex.imCLM.contDiff.contMDiff.comp hφ).mdifferentiableAt (x := Knot.stereoInv x)
        (by simp)) (Knot.contMDiff_stereoInv.mdifferentiableAt (x := x) (by simp))
    rw [mfderiv_eq_fderiv] at h3
    ext v
    have h4 := DFunLike.congr_fun (h2.symm.trans (h3.trans (by rw [show mfderiv (𝓡 3) 𝓘(ℝ, ℝ)
      (Complex.imCLM ∘ φ) (Knot.stereoInv x) = 0 from h0, ContinuousLinearMap.zero_comp]))) v
    simp [hi] at h4
    exact (mul_eq_zero.1 h4).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hne))
  · obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ : ∃ i, y ∈ T.circleTube i '' (univ ×ˢ ball 0 2) := by
      by_contra! h
      linarith [hone y h]
    rw [mem_ball_zero_iff] at hw
    rw [hheight i z w hw] at hy
    have hw1 : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    obtain rfl : w = 1 := by
      rw [hangT i z w (by linarith), hw1, Complex.ofReal_one, div_one] at h1
      exact h1
    refine surjective_mfderiv_height_im T hφ hheight ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (1 / 2 : ℝ) < ‖(1 : ℂ)‖ by norm_num)] with v hv
    exact hangT i z v hv
  · ext y
    refine ⟨fun ⟨hy, h1⟩ => ?_, ?_⟩
    · obtain ⟨hi, hr⟩ := (hone' y hy).1 h1
      have hyp : y ≠ Knot.spherePole := fun e => by
        simp [Φ, e] at hr
        linarith
      obtain ⟨x, rfl⟩ := hout' y hyp
      rw [hΦs] at hi hr
      exact ⟨x, ⟨hi, hr⟩, rfl⟩
    · rintro ⟨x, ⟨hi, hr⟩, rfl⟩
      have hy : 0 ≤ E.height (Knot.stereoInv x) :=
        (hE _).2 (by rw [hΦs]; exact hr.trans (Complex.re_le_norm _))
      exact ⟨hy, (hone' _ hy).2 (by rw [hΦs]; exact ⟨hi, hr⟩)⟩
  · have hn : ‖Z x‖ = ρ := by rw [hx, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    obtain ⟨i, t, w, rfl⟩ := hcover x hn.le
    rw [hZT, norm_smul, Real.norm_of_nonneg hρ.le, mul_eq_left₀ hρ.ne'] at hn
    have h2 := norm_discShrink_sq w
    rw [hn, one_pow, eq_div_iff (by positivity)] at h2
    have hw : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
    show E.height (T i (t, w)) = 0
    rw [← T.circleTube_exp, hheight i _ w (by linarith), hw]
    norm_num

end FloerLinks.GrigsbyNi

end
