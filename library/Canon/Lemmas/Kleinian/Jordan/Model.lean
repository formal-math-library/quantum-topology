/-
The model group of an invariant simply connected region of the sphere.
-/
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.Kleinian.Uniformisation.Dynamics
import Canon.Lemmas.Kleinian.Uniformisation.HalfPlaneAutomorphism
import Canon.Lemmas.Kleinian.Uniformisation.JordanDomain
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Marking
import Canon.Lemmas.Port.Topology.Plane.RiemannMap
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# The model of a group preserving a simply connected region

A simply connected region of the sphere with an exterior point is the image of the upper half of
the sphere under a map `φ` that is holomorphic and injective in some coordinates.  A group `H` of
matrices preserving the region corresponds to the group of pairs of a real matrix and an element of
`H` that `φ` intertwines.  Both projections have finite kernels and discrete images when `H` is
discrete, and the second is onto `H`.

## Main results

* `Kleinian.Jordan.exists_riemannMap`: the Riemann map.
* `Kleinian.Jordan.exists_mem_modelGroup`: every element of `H` is intertwined with a real matrix.
* `Kleinian.Jordan.tendsto_modelLeft`, `tendsto_modelRight`: both projections leave compact sets.
* `Kleinian.Jordan.fg_modelGroup`: the model group is finitely generated when `H` is.
-/

open Complex Filter Topology Set Hyperbolic Kleinian.Uniformisation
open UpperHalfPlane (ofComplex ofComplex_apply)
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.Jordan

/-- A function without zeros on a simply connected open set of the plane has a continuous
logarithm there. -/
theorem hasLogOn_of_simplyConnectedSpace {W : Set ℂ} (hW : IsOpen W) [SimplyConnectedSpace W]
    {f : ℂ → ℂ} (hf : ContinuousOn f W) (h0 : ∀ z ∈ W, f z ≠ 0) : Port.HasLogOn f W := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty W)
  have := hW.locallyPathConnectedSpace
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun z : W => ⟨f z, h0 z z.2⟩,
      (continuousOn_iff_continuous_domRestrict.1 hf).subtype_mk _⟩ a (log (f a))
    (Subtype.ext (exp_log (h0 a a.2)))
  refine ⟨fun z => if hz : z ∈ W then F ⟨z, hz⟩ else 0,
    continuousOn_iff_continuous_domRestrict.2 (F.continuous.congr fun z => by simp [z.2]),
    fun z hz => ?_⟩
  simp only [dif_pos hz]
  exact congrArg Subtype.val (congrFun hF ⟨z, hz⟩)

/-- **The Riemann map** of a simply connected region of the sphere with an exterior point. -/
theorem exists_riemannMap {U : Set (OnePoint ℂ)} (hU : IsOpen U) [SimplyConnectedSpace U]
    (hext : (closure U)ᶜ.Nonempty) :
    ∃ (φ : OnePoint ℂ → OnePoint ℂ) (h : ℂ → ℂ) (m : SL(2, ℂ)), φ '' upperSphere = U ∧
      DifferentiableOn ℂ h {z | 0 < z.im} ∧ InjOn h {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z := by
  classical
  obtain ⟨x, hx⟩ := hext
  -- the exterior point at infinity
  obtain ⟨m, hm⟩ : ∃ m : SL(2, ℂ), moebiusAtInfinity m x = ∞ := by
    induction x using OnePoint.rec with
    | infty => exact ⟨1, moebiusAtInfinity_one _⟩
    | coe e => exact ⟨⟨!![0, I; I, -I * e], by simp⟩, moebiusAtInfinity_coe_pole (by simp)⟩
  set μ := moebiusHomeomorph m
  have hcl : ∞ ∉ closure (μ '' U) := by
    rw [← μ.image_closure, ← hm]
    exact μ.injective.mem_set_image.not.2 hx
  set W : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (μ '' U)
  have hWU : ((↑) '' W : Set (OnePoint ℂ)) = μ '' U := image_preimage_eq_of_subset fun y hy =>
    OnePoint.ne_infty_iff_exists.1 fun e => hcl (subset_closure (e ▸ hy))
  have hWo : IsOpen W := (μ.isOpenMap _ hU).preimage OnePoint.continuous_coe
  have hWb : Bornology.IsBounded W :=
    ((OnePoint.isOpen_iff_of_mem (s := (closure (μ '' U))ᶜ) hcl).1
      isClosed_closure.isOpen_compl).2.isBounded.subset fun z hz => by
      simpa using subset_closure (s := μ '' U) hz
  have : SimplyConnectedSpace W :=
    ContinuousMap.HomotopyEquiv.simplyConnectedSpace (Homeomorph.toHomotopyEquiv
      (((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage W).trans
        (Homeomorph.setCongr hWU)).trans (μ.image U).symm))
  have hWc : IsConnected W := isConnected_iff_connectedSpace.2 inferInstance
  obtain ⟨f, g, hf, hfW, -, hgW, hgf⟩ := Port.exists_invOn_ball_of_hasLogOn hWo hWc hWb
    fun q hq hq0 => hasLogOn_of_simplyConnectedSpace hWo hq.continuousOn hq0
  set H : Set ℂ := {z | 0 < z.im}
  have hc : DifferentiableOn ℂ cayleyCoord H := fun z hz => by
    have := add_I_ne_zero_of_im_pos hz
    exact DifferentiableAt.differentiableWithinAt
      (by unfold cayleyCoord; fun_prop (disch := assumption))
  have hcH : MapsTo cayleyCoord H (Metric.ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_cayleyCoord_lt_one hz)
  have himg : (f ∘ cayleyCoord) '' H = W :=
    Subset.antisymm (image_subset_iff.2 fun z hz => hfW (hcH hz)) fun w hw =>
      ⟨cayleyPoint (g w), im_cayleyPoint_pos (mem_ball_zero_iff.1 (hgW hw)), by
        rw [Function.comp_apply, cayleyCoord_cayleyPoint (mem_ball_zero_iff.1 (hgW hw)),
          hgf.2 hw]⟩
  refine ⟨fun y => μ.symm ((f (cayleyCoord (y.getD 0)) : ℂ) : OnePoint ℂ), f ∘ cayleyCoord, m,
    ?_, hf.comp hc hcH, hgf.1.injOn.comp (fun a ha b hb e => ?_) hcH,
    fun z _ => μ.apply_symm_apply _⟩
  · refine (image_image _ _ _).trans (?_ : (fun z : ℂ => μ.symm ((f ∘ cayleyCoord) z)) '' H = U)
    rw [← image_image (fun w : ℂ => μ.symm (w : OnePoint ℂ)) (f ∘ cayleyCoord), himg,
      ← image_image μ.symm ((↑) : ℂ → OnePoint ℂ), hWU, image_image]
    simp
  · rw [← cayleyPoint_cayleyCoord ha, e, cayleyPoint_cayleyCoord hb]

variable {U : Set (OnePoint ℂ)} {φ : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {m : SL(2, ℂ)}
  {H : Subgroup SL(2, ℂ)}

/-- A map univalent in some coordinates is injective on the half. -/
theorem injective_of_univalent (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) :
    Function.Injective fun z : ℍ => φ ((z : ℂ) : OnePoint ℂ) := fun z w e => by
  have := congrArg (moebiusAtInfinity m) e
  simp only [hφ _ z.im_pos, hφ _ w.im_pos, OnePoint.coe_eq_coe] at this
  exact UpperHalfPlane.ext (hi z.im_pos w.im_pos this)

/-- The pairs of a real matrix and an element of `H` intertwined by `φ`. -/
def modelGroup (φ : OnePoint ℂ → OnePoint ℂ) (H : Subgroup SL(2, ℂ)) :
    Subgroup (SL(2, ℝ) × SL(2, ℂ)) where
  carrier := {p | p.2 ∈ H ∧ ∀ z : ℍ, φ ((p.1 • z : ℍ) : ℂ) = moebiusAtInfinity p.2 (φ (z : ℂ))}
  one_mem' := ⟨one_mem H, fun z => by simp [moebiusAtInfinity_one]⟩
  mul_mem' := fun {p q} hp hq => ⟨mul_mem hp.1 hq.1, fun z => by
    rw [Prod.fst_mul, Prod.snd_mul, mul_smul, hp.2, hq.2, moebiusAtInfinity_mul]⟩
  inv_mem' := fun {p} hp => ⟨inv_mem hp.1, fun z => by
    have h := hp.2 (p.1⁻¹ • z)
    rw [smul_inv_smul] at h
    rw [Prod.fst_inv, Prod.snd_inv, h, moebiusAtInfinity_inv_apply]⟩

/-- The real side of the model group, as complex matrices. -/
def modelLeft (φ : OnePoint ℂ → OnePoint ℂ) (H : Subgroup SL(2, ℂ)) :
    modelGroup φ H →* SL(2, ℂ) :=
  (Matrix.SpecialLinearGroup.map (algebraMap ℝ ℂ)).comp
    ((MonoidHom.fst SL(2, ℝ) SL(2, ℂ)).comp (modelGroup φ H).subtype)

/-- The side of `H` of the model group. -/
def modelRight (φ : OnePoint ℂ → OnePoint ℂ) (H : Subgroup SL(2, ℂ)) :
    modelGroup φ H →* SL(2, ℂ) :=
  (MonoidHom.snd SL(2, ℝ) SL(2, ℂ)).comp (modelGroup φ H).subtype

/-- The real side is the complexified first coordinate. -/
theorem modelLeft_apply (p : modelGroup φ H) : modelLeft φ H p = complexMatrix p.1.1 :=
  rfl

/-- The side of `H` is the second coordinate. -/
theorem modelRight_apply (p : modelGroup φ H) : modelRight φ H p = p.1.2 :=
  rfl

/-- Every element of a group preserving the image is intertwined with a real matrix. -/
theorem exists_mem_modelGroup (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (himg : φ '' upperSphere = U) (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U)
    {b : SL(2, ℂ)} (hb : b ∈ H) : ∃ a : SL(2, ℝ), (a, b) ∈ modelGroup φ H := by
  classical
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : ∀ z : ℂ, 0 < z.im → φ z ∈ U := fun z hz =>
    himg ▸ mem_image_of_mem φ (coe_mem_upperSphere.2 hz)
  -- the self-map of an element
  have hmap : ∀ c ∈ H, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} ∧
      MapsTo f {z | 0 < z.im} {z | 0 < z.im} ∧
      ∀ z : ℂ, 0 < z.im → φ (f z) = moebiusAtInfinity c (φ z) := by
    intro c hc
    set c' := m * c * m⁻¹
    have hc' : ∀ z : ℂ, 0 < z.im → ∃ w : ℂ, 0 < w.im ∧ φ w = moebiusAtInfinity c (φ z) ∧
        moebiusAtInfinity c' (h z) = (h w : OnePoint ℂ) := fun z hz => by
      obtain ⟨_, ⟨w, hw, rfl⟩, e⟩ := himg.symm ▸ hinv c hc _ (hmem z hz)
      refine ⟨w, hw, e, ?_⟩
      rw [← hφ z hz, ← hφ w hw, e]
      simp only [c', moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
    have hden : ∀ z : ℂ, 0 < z.im → c' 1 0 * h z + c' 1 1 ≠ 0 := fun z hz e => by
      obtain ⟨w, -, -, he⟩ := hc' z hz
      rw [moebiusAtInfinity_coe_pole e] at he
      exact OnePoint.infty_ne_coe _ he
    set u : ℂ → ℂ := fun z => (c' 0 0 * h z + c' 0 1) / (c' 1 0 * h z + c' 1 1)
    have hu : ∀ z : ℂ, 0 < z.im →
        ∃ w : ℂ, 0 < w.im ∧ φ w = moebiusAtInfinity c (φ z) ∧ u z = h w := fun z hz => by
      obtain ⟨w, hw, e, he⟩ := hc' z hz
      rw [moebiusAtInfinity_coe_div (hden z hz), OnePoint.coe_eq_coe] at he
      exact ⟨w, hw, e, he⟩
    refine ⟨Function.invFunOn h {z | 0 < z.im} ∘ u, ?_, fun z hz => ?_, fun z hz => ?_⟩
    · refine (differentiableOn_invFunOn ho hd hi).comp (((hd.const_mul _).add_const _).div
        ((hd.const_mul _).add_const _) hden) fun z hz => ?_
      obtain ⟨w, hw, -, e⟩ := hu z hz
      exact ⟨w, hw, e.symm⟩
    · obtain ⟨w, hw, -, e⟩ := hu z hz
      exact Function.invFunOn_mem ⟨w, hw, e.symm⟩
    · obtain ⟨w, hw, e, he⟩ := hu z hz
      rw [Function.comp_apply, he, hi.leftInvOn_invFunOn hw, e]
  obtain ⟨f, hfd, hfm, hf⟩ := hmap b hb
  obtain ⟨f', hfd', hfm', hf'⟩ := hmap b⁻¹ (inv_mem hb)
  have hinj := injective_of_univalent hi hφ
  let G : ℍ ≃ ℍ :=
    { toFun := fun z => ⟨f z, hfm z.im_pos⟩
      invFun := fun z => ⟨f' z, hfm' z.im_pos⟩
      left_inv := fun z => hinj (by
        simp only
        rw [hf' _ (hfm z.im_pos), hf _ z.im_pos, moebiusAtInfinity_inv_apply])
      right_inv := fun z => hinj (by
        simp only
        rw [hf _ (hfm' z.im_pos), hf' _ z.im_pos]
        simpa using moebiusAtInfinity_inv_apply b⁻¹ (φ (z : ℂ))) }
  obtain ⟨a, ha⟩ := exists_smul_eq_of_differentiableOn G
    (hfd.congr fun z hz => by simp [G, UpperHalfPlane.ofComplex_apply_of_im_pos hz])
    (hfd'.congr fun z hz => by simp [G, UpperHalfPlane.ofComplex_apply_of_im_pos hz])
  exact ⟨a, hb, fun z => by rw [← ha]; exact hf _ z.im_pos⟩

/-- The side of `H` is onto `H`. -/
theorem range_modelRight (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (himg : φ '' upperSphere = U) (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U) :
    (modelRight φ H).range = H := by
  refine le_antisymm ?_ fun b hb => ?_
  · rintro _ ⟨p, rfl⟩
    exact p.2.1
  · obtain ⟨a, ha⟩ := exists_mem_modelGroup hd hi hφ himg hinv hb
    exact ⟨⟨(a, b), ha⟩, rfl⟩

/-- A real matrix acting trivially on the half-plane is `1` or `-1`. -/
theorem eq_one_or_eq_neg_one_of_smul_eq {a : SL(2, ℝ)} (ha : ∀ z : ℍ, a • z = z) :
    a = 1 ∨ a = -1 := by
  have h := eq_one_or_eq_neg_one_of_moebiusAtInfinity (g := complexMatrix a) fun x => by
    rw [moebiusAtInfinity_complexMatrix_congr (B := 1) (fun u => by rw [ha, one_smul]) x,
      show complexMatrix 1 = 1 from map_one _, moebiusAtInfinity_one]
  refine h.imp (fun e => ?_) (fun e => ?_) <;>
    refine Subtype.ext (Matrix.ext fun i j => ?_) <;>
    · have := congrFun (congrFun (congrArg Subtype.val e) i) j
      fin_cases i <;> fin_cases j <;>
        exact Complex.ofReal_injective (by simpa [complexMatrix] using this)

/-- A pair acting trivially on the image has trivial real side up to sign. -/
theorem smul_eq_of_mem_modelGroup (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) {p : SL(2, ℝ) × SL(2, ℂ)}
    (hp : p ∈ modelGroup φ H) (htriv : ∀ x, moebiusAtInfinity p.2 x = x) (z : ℍ) :
    p.1 • z = z :=
  injective_of_univalent hi hφ ((hp.2 z).trans (htriv _))

/-- A pair with trivial real side has trivial side of `H` up to sign. -/
theorem eq_one_or_eq_neg_one_of_mem_modelGroup (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) {p : SL(2, ℝ) × SL(2, ℂ)}
    (hp : p ∈ modelGroup φ H) (htriv : ∀ z : ℍ, p.1 • z = z) : p.2 = 1 ∨ p.2 = -1 := by
  set c := m * p.2 * m⁻¹
  have hfix : ∀ z : ℍ, c 1 0 * h z ^ 2 + (c 1 1 - c 0 0) * h z - c 0 1 = 0 := fun z => by
    have e := congrArg (moebiusAtInfinity m) (hp.2 z)
    rw [htriv, hφ _ z.im_pos] at e
    have e' : (h z : OnePoint ℂ) = moebiusAtInfinity c (h z) := by
      conv_rhs => rw [← hφ _ z.im_pos]
      simpa only [c, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply] using e
    by_cases h0 : c 1 0 * h z + c 1 1 = 0
    · rw [moebiusAtInfinity_coe_pole h0] at e'
      exact absurd e' (OnePoint.coe_ne_infty _)
    · rw [moebiusAtInfinity_coe_div h0, OnePoint.coe_eq_coe, eq_div_iff h0] at e'
      linear_combination e'
  -- a quadratic with three zeros vanishes
  set z₂ : ℍ := ⟨2 * I, by simp⟩
  set z₃ : ℍ := ⟨3 * I, by simp⟩
  have hne : ∀ z w : ℍ, (z : ℂ) ≠ w → h z ≠ h w := fun z w hzw e =>
    hzw (hi z.im_pos w.im_pos e)
  have h12 := hne UpperHalfPlane.I z₂ fun e => by simpa [z₂] using congrArg Complex.im e
  have h13 := hne UpperHalfPlane.I z₃ fun e => by simpa [z₃] using congrArg Complex.im e
  have h23 := hne z₂ z₃ fun e => by
    have := congrArg Complex.im e
    simp [z₂, z₃] at this
  have e1 := hfix UpperHalfPlane.I
  have e2 := hfix z₂
  have e3 := hfix z₃
  have d12 : c 1 0 * (h UpperHalfPlane.I + h z₂) + (c 1 1 - c 0 0) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h12) (by linear_combination e1 - e2)
  have d13 : c 1 0 * (h UpperHalfPlane.I + h z₃) + (c 1 1 - c 0 0) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h13) (by linear_combination e1 - e3)
  have hc10 : c 1 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : c 1 0 * (h z₂ - h z₃) = 0)).resolve_right (sub_ne_zero.2 h23)
    linear_combination d12 - d13
  have hcd : c 1 1 - c 0 0 = 0 := by simpa [hc10] using d12
  have hc01 : c 0 1 = 0 := by simpa [hc10, hcd] using e1
  have hall : ∀ x, moebiusAtInfinity c x = x := fun x => by
    have hdet : c 0 0 * c 1 1 = 1 := by
      have := c.det_coe
      rwa [Matrix.det_fin_two, hc10, mul_zero, sub_zero] at this
    have hd0 : c 1 1 ≠ 0 := fun e => by simp [e] at hdet
    induction x using OnePoint.rec with
    | infty => rw [moebiusAtInfinity_infty, if_pos hc10]
    | coe w =>
      rw [moebiusAtInfinity_coe_div (by simpa [hc10] using hd0), hc10, hc01, ← sub_eq_zero.1 hcd]
      simp [hd0]
  refine eq_one_or_eq_neg_one_of_moebiusAtInfinity fun x => ?_
  refine (moebiusHomeomorph m).injective ?_
  show moebiusAtInfinity m (moebiusAtInfinity p.2 x) = moebiusAtInfinity m x
  rw [← hall (moebiusAtInfinity m x)]
  simp only [c, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]

/-- The real side has finite kernel. -/
theorem finite_ker_modelLeft (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) :
    {p : modelGroup φ H | modelLeft φ H p = 1}.Finite := by
  refine Finite.of_finite_image ((Set.toFinite {((1 : SL(2, ℝ)), (1 : SL(2, ℂ))), (1, -1)}).subset
    ?_) Subtype.val_injective.injOn
  rintro _ ⟨p, hp, rfl⟩
  have h1 : p.1.1 = 1 :=
    Subtype.ext (Matrix.map_injective Complex.ofReal_injective
      (congrArg Subtype.val (hp.trans (map_one (Matrix.SpecialLinearGroup.map
        (algebraMap ℝ ℂ))).symm)))
  rcases eq_one_or_eq_neg_one_of_mem_modelGroup hi hφ p.2 (fun z => by rw [h1, one_smul]) with
    e | e <;> simp [Prod.ext_iff, h1, e]

/-- The side of `H` has finite kernel. -/
theorem finite_ker_modelRight (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) :
    {p : modelGroup φ H | modelRight φ H p = 1}.Finite := by
  refine Finite.of_finite_image ((Set.toFinite {((1 : SL(2, ℝ)), (1 : SL(2, ℂ))), (-1, 1)}).subset
    ?_) Subtype.val_injective.injOn
  rintro _ ⟨p, hp, rfl⟩
  have h1 : p.1.2 = 1 := hp
  rcases eq_one_or_eq_neg_one_of_smul_eq (smul_eq_of_mem_modelGroup hi hφ p.2
      (fun x => by rw [h1, moebiusAtInfinity_one])) with e | e <;> simp [Prod.ext_iff, h1, e]

/-- The side of `H` leaves every compact set. -/
theorem tendsto_modelRight [DiscreteTopology H] (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) :
    Tendsto (modelRight φ H) cofinite (cocompact SL(2, ℂ)) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => eventually_cofinite.2 ?_
  have hfin : (K ∩ (H : Set SL(2, ℂ))).Finite :=
    (hK.inter_right H.isClosed_of_discrete).finite (IsDiscrete.mono ⟨‹_›⟩ inter_subset_right)
  refine (hfin.biUnion fun b _ => ?_).subset
    (fun p hp => mem_biUnion (x := modelRight φ H p) ⟨not_not.1 hp, p.2.1⟩ rfl :
      _ ⊆ ⋃ b ∈ K ∩ (H : Set SL(2, ℂ)), {p | modelRight φ H p = b})
  rcases eq_empty_or_nonempty {p : modelGroup φ H | modelRight φ H p = b} with e | ⟨q, hq⟩
  · rw [e]; exact finite_empty
  · refine ((finite_ker_modelRight hi hφ).image (q * ·)).subset fun p hp =>
      ⟨q⁻¹ * p, ?_, mul_inv_cancel_left q p⟩
    simp only [mem_ofPred_eq] at hp hq ⊢
    rw [map_mul, map_inv, hp, hq, inv_mul_cancel]

/-- The real side leaves every compact set. -/
theorem tendsto_modelLeft [DiscreteTopology H] (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) :
    Tendsto (modelLeft φ H) cofinite (cocompact SL(2, ℂ)) := by
  refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => eventually_cofinite.2 ?_
  by_contra hinf
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  have : FirstCountableTopology SL(2, ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  set e := Set.Infinite.natEmbedding _ hinf
  have hmem : ∀ n, modelLeft φ H (e n) ∈ K := fun n => not_not.1 (e n).2
  obtain ⟨α, -, ns, hns, hα⟩ := hK.tendsto_subseq hmem
  set q : ℕ → modelGroup φ H := fun n => e (ns n)
  -- the limit is real
  have hent : ∀ i j, Tendsto (fun n => (q n).1.1 i j) atTop (𝓝 ((α i j).re)) := fun i j => by
    have h1 : Continuous fun g : SL(2, ℂ) => (g i j).re :=
      Complex.continuous_re.comp (continuous_subtype_val.matrix_elem i j)
    exact ((h1.tendsto α).comp hα).congr fun n => by simp [q, modelLeft_apply, complexMatrix]
  set M : Matrix (Fin 2) (Fin 2) ℝ := fun i j => (α i j).re
  have hM : Tendsto (fun n => ((q n).1.1 : Matrix (Fin 2) (Fin 2) ℝ)) atTop (𝓝 M) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hent i j
  have hdet : M.det = 1 := tendsto_nhds_unique ((continuous_id.matrix_det.tendsto M).comp hM)
    (tendsto_const_nhds.congr fun n => ((q n).1.1.det_coe).symm)
  obtain ⟨M', hM'⟩ : ∃ M' : SL(2, ℝ), (M' : Matrix (Fin 2) (Fin 2) ℝ) = M := ⟨⟨M, hdet⟩, rfl⟩
  rw [← hM'] at hM
  have hlim : Tendsto (fun n => (q n).1.1) atTop (𝓝 M') :=
    tendsto_subtype_rng.2 hM
  -- the other side collapses
  have hq : Tendsto (fun n => modelRight φ H (q n)) atTop (cocompact SL(2, ℂ)) :=
    (tendsto_modelRight hi hφ).comp (Function.Injective.tendsto_cofinite
      ((Subtype.val_injective.comp e.injective).comp hns.injective) |>.mono_left
        Nat.cofinite_eq_atTop.ge)
  obtain ⟨r, hr, a, b, hab, -⟩ := exists_collapsesTo hq
  have hkey : ∀ z : ℍ, φ (z : ℂ) ≠ b →
      φ ((M' • z : ℍ) : ℂ) = a := by
    intro z hz
    refine tendsto_nhds_unique ?_ ((hab.tendsto_apply hz).congr fun n =>
      ((q (r n)).2.2 z).symm)
    have hcont : ∀ w : ℍ, ContinuousAt (fun u : ℍ => φ ((u : ℂ) : OnePoint ℂ)) w := fun w => by
      have h1 : ContinuousAt h (w : ℂ) := hd.continuousOn.continuousAt
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos)
      refine (((continuous_moebiusAtInfinity m⁻¹).continuousAt.comp
        (OnePoint.continuous_coe.continuousAt.comp
          (h1.comp UpperHalfPlane.continuous_coe.continuousAt)))).congr
        (Eventually.of_forall fun u => ?_)
      simp only [Function.comp_apply]
      rw [← hφ _ u.im_pos, moebiusAtInfinity_inv_apply]
    exact (hcont _).tendsto.comp ((continuous_smul.tendsto _).comp
      ((hlim.comp hr.tendsto_atTop).prodMk_nhds (tendsto_const_nhds (x := z))))
  set z₂ : ℍ := ⟨2 * I, by simp⟩
  set z₃ : ℍ := ⟨3 * I, by simp⟩
  have hinj := injective_of_univalent hi hφ
  have hpair : ∀ z w : ℍ, z ≠ w → φ (z : ℂ) ≠ b → φ (w : ℂ) ≠ b → False := fun z w hzw hz hw =>
    hzw (smul_left_cancel _ (hinj ((hkey z hz).trans (hkey w hw).symm)))
  have h12 : UpperHalfPlane.I ≠ z₂ := fun e => by
    simpa [z₂] using congrArg (fun u : ℍ => (u : ℂ).im) e
  have h13 : UpperHalfPlane.I ≠ z₃ := fun e => by
    simpa [z₃] using congrArg (fun u : ℍ => (u : ℂ).im) e
  have h23 : z₂ ≠ z₃ := fun e => by
    have := congrArg (fun u : ℍ => (u : ℂ).im) e
    simp [z₂, z₃] at this
  by_cases e1 : φ ((UpperHalfPlane.I : ℍ) : ℂ) = b
  · exact hpair z₂ z₃ h23 (fun e => h12 (hinj (e1.trans e.symm)))
      fun e => h13 (hinj (e1.trans e.symm))
  · by_cases e2 : φ (z₂ : ℂ) = b
    · exact hpair _ z₃ h13 e1 fun e => h23 (hinj (e2.trans e.symm))
    · exact hpair _ z₂ h12 e1 e2

/-- A homomorphism leaving every compact set has discrete image. -/
theorem discreteTopology_range_of_tendsto {G : Type*} [Group G] {ρ : G →* SL(2, ℂ)}
    (hρ : Tendsto ρ cofinite (cocompact SL(2, ℂ))) : DiscreteTopology ρ.range := by
  have : LocallyCompactSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  have : LocallyCompactSpace SL(2, ℂ) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : SL(2, ℂ))
  have hfin : {g | ρ g ∈ K}.Finite := by
    simpa using eventually_cofinite.1 (hρ.eventually hK.compl_mem_cocompact)
  obtain ⟨V, hVsub, hVo, h1V⟩ := mem_nhds_iff.1 (Filter.inter_mem hK1
    (((hfin.image ρ).sdiff (t := {1})).isClosed.isOpen_compl.mem_nhds (by simp) :
      ((ρ '' {g | ρ g ∈ K}) \ {1})ᶜ ∈ 𝓝 (1 : SL(2, ℂ))))
  refine discreteTopology_iff_isOpen_singleton_one.2
    (isOpen_induced_iff.2 ⟨V, hVo, Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩)
  · obtain ⟨g, hg⟩ := x.2
    have hx' := hVsub hx
    by_contra hne
    exact hx'.2 ⟨⟨g, show ρ g ∈ K from hg.symm ▸ hx'.1, hg⟩, fun e => hne (Subtype.ext e)⟩
  · rintro rfl
    exact h1V

/-- The model group is finitely generated when `H` is. -/
theorem fg_modelGroup (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (himg : φ '' upperSphere = U) (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U)
    (hfg : H.FG) : ∃ S : Set (modelGroup φ H), S.Finite ∧ Subgroup.closure S = ⊤ := by
  obtain ⟨T, hT, hTfin⟩ := Subgroup.fg_iff _ |>.1 hfg
  have hTH : T ⊆ H := hT ▸ Subgroup.subset_closure
  choose a ha using fun b : T => exists_mem_modelGroup hd hi hφ himg hinv (hTH b.2)
  have := hTfin.to_subtype
  refine ⟨range (fun b : T => (⟨(a b, b.1), ha b⟩ : modelGroup φ H)) ∪
    {p | modelRight φ H p = 1}, (finite_range _).union (finite_ker_modelRight hi hφ), ?_⟩
  refine eq_top_iff.2 fun p _ => ?_
  set S := range (fun b : T => (⟨(a b, b.1), ha b⟩ : modelGroup φ H)) ∪ {p | modelRight φ H p = 1}
  have hmap : H ≤ (Subgroup.closure S).map (modelRight φ H) :=
    hT.ge.trans ((Subgroup.closure_le _).2
      fun b hb => ⟨_, Subgroup.subset_closure (Or.inl ⟨⟨b, hb⟩, rfl⟩), rfl⟩)
  obtain ⟨q, hq, e⟩ := hmap p.2.1
  have hker : q⁻¹ * p ∈ Subgroup.closure S := Subgroup.subset_closure (Or.inr (by
    show modelRight φ H (q⁻¹ * p) = 1
    rw [map_mul, map_inv, e, modelRight_apply, inv_mul_cancel]))
  simpa using mul_mem hq hker

end Kleinian.Jordan

end
