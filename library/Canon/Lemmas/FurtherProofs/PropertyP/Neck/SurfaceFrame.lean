/-
A frame of the product of a circle and a double torus which is flat on the upper sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceCover
import Mathlib.Analysis.Normed.Group.AddCircle

/-!
# The frame of the neck of genus two

The product of a circle and a double torus has a frame which is the standard one in the coordinates
of the upper sheet, off squares about the holes.  On the lower sheet it is the standard frame,
reflected in a plane which turns round the holes.

## Main definitions

* `FurtherProofs.PropertyP.widePlane`: the part of the upper sheet where the frame is standard.
* `FurtherProofs.PropertyP.sheetBasis`: the standard frame.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_frame`
-/

open scoped ContDiff Manifold Topology ComplexConjugate
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### The reflected frame -/

/-- A periodic function which is the identity about the holes. -/
def holeOffset (z : ℂ) : ℂ := z - ⟨turns z.re, turns z.im⟩

theorem holeOffset_add (z : ℂ) (m n : ℤ) : holeOffset (z + ⟨m, n⟩) = holeOffset z := by
  simp only [holeOffset, Complex.add_re, Complex.add_im, turns_add_int]
  apply Complex.ext <;> simp

theorem holeOffset_eq {z : ℂ} (h1 : |z.re| ≤ 3 / 8) (h2 : |z.im| ≤ 3 / 8) : holeOffset z = z := by
  rw [holeOffset, turns_eq_zero h1, turns_eq_zero h2]
  exact sub_zero z

/-- The direction of the mirror. -/
def mirrorAxis (z : ℂ) : ℝ × ℂ :=
  (smoothTransition (1 - 64 * Complex.normSq (holeOffset z)), holeOffset z)

/-- The square of the length. -/
def axisSize (n : ℝ × ℂ) : ℝ := n.1 ^ 2 + Complex.normSq n.2

theorem axisSize_pos (z : ℂ) : 0 < axisSize (mirrorAxis z) := by
  rcases eq_or_ne (holeOffset z) 0 with h | h
  · simp [axisSize, mirrorAxis, h]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.2 h)

/-- The reflection in the plane orthogonal to `n`. -/
def mirror (n : ℝ × ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ where
  toFun x := x - (2 * (n.1 * x.1 + (conj n.2 * x.2).re) / axisSize n) • n
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, mul_add, Complex.add_re]
    module
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul_comm, Complex.smul_re,
      RingHom.id_apply]
    module

theorem mirror_mirror {n : ℝ × ℂ} (hn : 0 < axisSize n) (x : ℝ × ℂ) :
    mirror n (mirror n x) = x := by
  have h : ∀ c b : ℝ, c * axisSize n = 2 * b → n.1 * x.1 + (conj n.2 * x.2).re = b →
      n.1 * (x - c • n).1 + (conj n.2 * (x - c • n).2).re = -b := fun c b h1 h2 => by
    have h3 : (conj n.2 * (x.2 - c • n.2)).re = (conj n.2 * x.2).re - c * Complex.normSq n.2 := by
      simp [mul_sub, Complex.normSq_apply]
      ring
    rw [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, h3, smul_eq_mul]
    rw [axisSize] at h1
    linear_combination h2 - h1
  have h1 := h _ _ (div_mul_cancel₀ (2 * (n.1 * x.1 + (conj n.2 * x.2).re)) hn.ne') rfl
  have h2 : ∀ c : ℝ, c = 2 * (n.1 * x.1 + (conj n.2 * x.2).re) / axisSize n →
      x - c • n - (2 * -(n.1 * x.1 + (conj n.2 * x.2).re) / axisSize n) • n = x := fun c hc => by
    rw [mul_neg, neg_div, ← hc]
    module
  exact (congrArg (fun b => _ - (2 * b / axisSize n) • n) h1).trans (h2 _ rfl)

/-- The standard frame. -/
def sheetBasis : Fin 3 → ℝ × ℂ := ![(1, 0), (0, 1), (0, Complex.I)]

theorem linearIndependent_sheetBasis : LinearIndependent ℝ sheetBasis := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 : g 0 • ((1 : ℝ), (0 : ℂ)) + g 1 • ((0 : ℝ), (1 : ℂ)) + g 2 • ((0 : ℝ), Complex.I) =
      0 := by
    simpa [Fin.sum_univ_three, sheetBasis] using hg
  have h2 := congrArg Prod.fst h1
  have h3 := congrArg (fun x : ℝ × ℂ => x.2.re) h1
  have h4 := congrArg (fun x : ℝ × ℂ => x.2.im) h1
  simp at h2 h3 h4
  intro i
  fin_cases i <;> assumption

/-- The reflected frame on the lower sheet. -/
def lowerField (z : ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
  mirror (mirrorAxis z) ∘ₗ LinearMap.prodMap LinearMap.id
    ((16 * axisSize (mirrorAxis z)) • LinearMap.id)

theorem injective_lowerField (z : ℂ) : Injective (lowerField z) := by
  have h1 : Injective (mirror (mirrorAxis z)) :=
    LeftInverse.injective (mirror_mirror (axisSize_pos z))
  have h2 : (16 * axisSize (mirrorAxis z)) ≠ 0 := (mul_pos (by norm_num) (axisSize_pos z)).ne'
  exact h1.comp (injective_id.prodMap (smul_right_injective ℂ h2))

theorem contDiff_holeOffset : ContDiff ℝ ∞ holeOffset := by
  have h : holeOffset = fun z : ℂ => z - (turns z.re + turns z.im * Complex.I) :=
    funext fun z => by rw [holeOffset, Complex.mk_eq_add_mul_I]
  rw [h]
  exact contDiff_id.sub ((Complex.ofRealCLM.contDiff.comp (contDiff_turns.comp
    Complex.reCLM.contDiff)).add ((Complex.ofRealCLM.contDiff.comp (contDiff_turns.comp
      Complex.imCLM.contDiff)).mul contDiff_const))

theorem contDiff_lowerField (v : ℝ × ℂ) : ContDiff ℝ ∞ fun x : ℝ × ℂ => lowerField x.2 v := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
    exact contDiff_norm_sq ℝ
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => mirrorAxis x.2 := by
    have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => holeOffset x.2 := contDiff_holeOffset.comp contDiff_snd
    exact (smoothTransition.contDiff.comp (contDiff_const.sub
      (contDiff_const.mul (hn.comp h2)))).prodMk h2
  have h2 : ContDiff ℝ ∞ fun x : ℝ × ℂ => axisSize (mirrorAxis x.2) :=
    ((contDiff_fst.comp h1).pow 2).add (hn.comp (contDiff_snd.comp h1))
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℂ => (v.1, (16 * axisSize (mirrorAxis x.2)) • v.2) :=
    contDiff_const.prodMk ((contDiff_const.mul h2).smul contDiff_const)
  have h4 : ContDiff ℝ ∞ fun x : ℝ × ℂ => (conj (mirrorAxis x.2).2 *
      ((16 * axisSize (mirrorAxis x.2)) • v.2)).re :=
    Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (contDiff_snd.comp h1)).mul
      (contDiff_snd.comp h3))
  exact h3.sub (((contDiff_const.mul (((contDiff_fst.comp h1).mul contDiff_const).add h4)).div h2
    fun x => (axisSize_pos _).ne').smul h1)

theorem lowerField_add (z : ℂ) (m n : ℤ) : lowerField (z + ⟨m, n⟩) = lowerField z := by
  rw [lowerField, lowerField, mirrorAxis, mirrorAxis, holeOffset_add]

theorem lowerField_eq {z : ℂ} (h1 : |z.re| ≤ 3 / 8) (h2 : |z.im| ≤ 3 / 8)
    (hz : 1 / 64 < Complex.normSq z) (v : ℝ × ℂ) :
    lowerField z v = (v.1, -(16 * z ^ 2 * conj v.2)) := by
  have h3 : mirrorAxis z = (0, z) := by
    rw [mirrorAxis, holeOffset_eq h1 h2, smoothTransition.zero_of_nonpos (by linarith)]
  have h4 : axisSize (0, z) = Complex.normSq z := by simp [axisSize]
  have h5 : Complex.normSq z ≠ 0 := by linarith
  have h6 : lowerField z v = (v.1, (16 * Complex.normSq z) • v.2) -
      (2 * (0 * v.1 + (conj z * ((16 * Complex.normSq z) • v.2)).re) / Complex.normSq z) •
        ((0 : ℝ), z) := by
    show mirror (mirrorAxis z) (v.1, (16 * axisSize (mirrorAxis z)) • v.2) = _
    rw [h3, ← h4]
    rfl
  have h7 : 2 * (0 * v.1 + (conj z * ((16 * Complex.normSq z) • v.2)).re) / Complex.normSq z =
      32 * (conj z * v.2).re := by
    rw [mul_smul_comm, Complex.smul_re, smul_eq_mul]
    field_simp
    ring
  rw [h6, h7]
  refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;>
    simp [Complex.normSq_apply, pow_two] <;> ring

/-! ### The frame -/

/-- The plane without the closed squares of side `2/5` about the Gaussian integers. -/
def widePlane : Set ℂ := {z | ∀ m n : ℤ, 1 / 5 < |z.re - m| ∨ 1 / 5 < |z.im - n|}

theorem isOpen_widePlane : IsOpen widePlane := by
  have h : widePlane =
      {z | 1 / 5 < ‖(z.re : UnitAddCircle)‖ ∨ 1 / 5 < ‖(z.im : UnitAddCircle)‖} := by
    ext z
    simp only [widePlane, mem_ofPred_eq, UnitAddCircle.norm_eq]
    exact ⟨fun hz => hz _ _, fun hz m n =>
      hz.imp (fun h => h.trans_le (round_le _ m)) fun h => h.trans_le (round_le _ n)⟩
  rw [h]
  exact (isOpen_lt continuous_const (continuous_norm.comp
    ((AddCircle.continuous_mk' 1).comp Complex.continuous_re))).union (isOpen_lt continuous_const
      (continuous_norm.comp ((AddCircle.continuous_mk' 1).comp Complex.continuous_im)))

theorem widePlane_subset : widePlane ⊆ holedPlane := fun z hz m n =>
  (hz m n).imp (lt_trans (by norm_num)) (lt_trans (by norm_num))

/-- The derivative of the gluing map where the frame is standard. -/
theorem fderiv_ringMap {w : ℂ} (hw : w ∈ gluingRing) (hw' : 1 / 5 < max |w.re| |w.im|) (t : ℝ)
    (v : ℝ × ℂ) : fderiv ℝ ringMap (t, w) v = lowerField (ringInversion w) v := by
  have h1 := ringInversion_mem hw
  have h2 : max |(ringInversion w).re| |(ringInversion w).im| ≤ 3 / 8 := by
    have := sq_max_le_normSq w
    have := normSq_pos_of_mem_gluingRing hw
    rw [max_ringInversion, inv_mul_le_iff₀ (by positivity)]
    nlinarith
  have h3 : 1 / 64 < Complex.normSq (ringInversion w) := by
    have := sq_max_le_normSq (ringInversion w)
    nlinarith [h1.1]
  rw [lowerField_eq (le_of_max_le_left h2) (le_of_max_le_right h2) h3]
  have h4 : ringInversion = fun z : ℂ => (16 * conj z)⁻¹ := funext fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [ringInversion]
    · rw [ringInversion, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.normSq_eq_conj_mul_self, ← mul_assoc, mul_inv, mul_assoc, inv_mul_cancel₀ hz]
      simp
  have h5 : (16 * conj w : ℂ) ≠ 0 := mul_ne_zero (by norm_num) fun h => by
    have := normSq_pos_of_mem_gluingRing hw
    rw [← Complex.normSq_conj, h, map_zero] at this
    exact lt_irrefl _ this
  have h6 : HasFDerivAt (fun z : ℂ => (16 * conj z)⁻¹) _ w :=
    ((hasDerivAt_inv h5).hasFDerivAt.restrictScalars ℝ).comp w
      (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.const_mul (16 : ℂ))
  rw [← h4] at h6
  have h7 : HasFDerivAt (ringInversion ∘ Prod.snd) _ ((t, w) : ℝ × ℂ) :=
    HasFDerivAt.comp (t, w) h6 (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have h8 : HasFDerivAt ringMap _ (t, w) := hasFDerivAt_fst.prodMk h7
  rw [h8.fderiv, h4]
  refine Prod.ext rfl ?_
  simp
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]

/-- The derivatives of a sheet at the points of a fibre. -/
theorem mfderiv_productSheet_eq {σ : R → Circle} (hσ : ContMDiff J (𝓡 1) ∞ σ) {p : ℂ → R}
    (hp : IsHoledTorus J p) {x y : ℝ × ℂ} (hx : x ∈ sheet) (hy : y ∈ sheet) {m n k : ℤ}
    (hxy : y = x + latticeVector m n k) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod J) (productSheet σ p) x v : EuclideanSpace ℝ (Fin 1) × E) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod J) (productSheet σ p) y v := by
  subst hxy
  have h1 : productSheet σ p =ᶠ[𝓝 x] fun z => productSheet σ p (z + latticeVector m n k) := by
    filter_upwards [isOpen_sheet.mem_nhds hx] with z hz
    exact productSheet_eq_iff.2 ⟨⟨m, rfl⟩, (hp.add_eq hz n k).symm⟩
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z => z + latticeVector m n k) x
      (ContinuousLinearMap.id ℝ (ℝ × ℂ)) :=
    ((hasFDerivAt_id x).add_const _).hasMFDerivAt
  have h3 := ((isLocalDiffeomorphAt_productSheet hσ hp hy).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x h2
  rw [h1.mfderiv_eq]
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × E => L v) h3.mfderiv

/-- The derivatives of the two sheets where the frame is standard. -/
theorem IsDoubleTorus.mfderiv_up_eq {up low : ℂ → R} (h : IsDoubleTorus J up low) {σ : R → Circle}
    (hσ : ContMDiff J (𝓡 1) ∞ σ) {x y : ℝ × ℂ} (hx : x.2 ∈ widePlane) (hy : y ∈ sheet)
    (hxy : productSheet σ up x = productSheet σ low y) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod J) (productSheet σ up) x v : EuclideanSpace ℝ (Fin 1) × E) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod J) (productSheet σ low) y (lowerField y.2 v) := by
  have hx' : x ∈ sheet := widePlane_subset hx
  obtain ⟨⟨b, hb⟩, h1⟩ := productSheet_eq_iff.1 hxy
  obtain ⟨w, hw, m, n, m', n', h2, h3⟩ := (h.eq_iff _ _ hx' hy).1 h1
  have hw1 : (x.1, w) ∈ sheet := mem_sheet_of_mem_gluingRing hw _
  have hw2 : ringMap (x.1, w) ∈ sheet := mem_sheet_of_mem_gluingRing (ringInversion_mem hw) _
  have hw3 : 1 / 5 < max |w.re| |w.im| := by
    have := hx m n
    rw [h2] at this
    simpa using this
  have h4 : productSheet σ up =ᶠ[𝓝 (x.1, w)] productSheet σ low ∘ ringMap := by
    filter_upwards [(isOpen_gluingRing.preimage continuous_snd).mem_nhds hw] with z hz
    exact productSheet_eq_iff.2 ⟨⟨0, by simp [ringMap]⟩, h.up_eq hz⟩
  have h5 := ((isLocalDiffeomorphAt_productSheet hσ h.isHoledTorus_low
    hw2).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp (x.1, w)
      ((contDiffAt_ringMap hw).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  rw [← mfderiv_productSheet_eq hσ h.isHoledTorus_up hw1 hx' (m := 0) (n := m) (k := n)
    (Prod.ext (by simp [latticeVector]) h2),
    ← mfderiv_productSheet_eq hσ h.isHoledTorus_low hw2 hy (m := b) (n := m') (k := n')
      (Prod.ext hb h3), h4.mfderiv_eq, h3, lowerField_add, ← fderiv_ringMap hw hw3 x.1]
  exact congrArg (fun L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 1) × E => L v) h5.mfderiv

/-- Every point lies on the lower sheet, or on the upper one where the frame is standard. -/
theorem IsDoubleTorus.exists_productSheet_eq_or {up low : ℂ → R} (h : IsDoubleTorus J up low)
    (σ : R → Circle) (w : Circle × R) : (∃ x : ℝ × ℂ, x.2 ∈ widePlane ∧ productSheet σ up x = w) ∨
      ∃ x ∈ sheet, productSheet σ low x = w := by
  obtain ⟨z, hz, h1 | h1⟩ := h.exists_eq w.2
  · by_cases h2 : z ∈ widePlane
    · obtain ⟨t, ht⟩ := exists_productSheet_eq σ h1
      exact Or.inl ⟨(t, z), h2, ht⟩
    · simp only [widePlane, mem_ofPred_eq, not_forall, not_or, not_lt] at h2
      obtain ⟨m, n, h2, h3⟩ := h2
      let v : ℂ := z + ⟨(-m : ℤ), (-n : ℤ)⟩
      have hv : v ∈ holedPlane := add_mem_holedPlane hz _ _
      have hv1 : v.re = z.re - m := by simp [v, sub_eq_add_neg]
      have hv2 : v.im = z.im - n := by simp [v, sub_eq_add_neg]
      have h4 := lt_max_of_mem_holedPlane hv
      have h5 : max |v.re| |v.im| ≤ 1 / 5 := max_le (hv1 ▸ h2) (hv2 ▸ h3)
      have h6 : Complex.normSq v ≤ 2 * max |v.re| |v.im| ^ 2 := by
        have h7 := (sq_abs v.re).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_left |v.re| |v.im|) 2)
        have h8 := (sq_abs v.im).symm.trans_le
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right |v.re| |v.im|) 2)
        rw [Complex.normSq_apply]
        linarith
      have h7 : v ∈ gluingRing := ⟨h4, by nlinarith⟩
      have h8 : low (ringInversion v) = w.2 := by
        rw [← h.up_eq h7, ← h1]
        exact h.isHoledTorus_up.add_eq hz _ _
      obtain ⟨t, ht⟩ := exists_productSheet_eq σ h8
      exact Or.inr ⟨(t, ringInversion v), mem_sheet_of_mem_gluingRing (ringInversion_mem h7) t, ht⟩
  · obtain ⟨t, ht⟩ := exists_productSheet_eq σ h1
    exact Or.inr ⟨(t, z), hz, ht⟩

variable [IsManifold J ∞ R]

/-- **The frame of the product of a circle and a double torus.** -/
theorem IsDoubleTorus.exists_frame {up low : ℂ → R} (h : IsDoubleTorus J up low) {σ : R → Circle}
    (hσ : ContMDiff J (𝓡 1) ∞ σ) :
    ∃ f : Fin 3 → (w : Circle × R) → TangentSpace ((𝓡 1).prod J) w,
      IsLocalFrameOn ((𝓡 1).prod J) (EuclideanSpace ℝ (Fin 1) × E) ∞ f univ ∧
      ∀ i, ∀ x : ℝ × ℂ, x.2 ∈ widePlane → f i (productSheet σ up x) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod J) (productSheet σ up) x (sheetBasis i) := by
  classical
  let K := (𝓡 1).prod J
  let S : Set (ℝ × ℂ) := {x | x.2 ∈ widePlane}
  have hS : IsOpen S := isOpen_widePlane.preimage continuous_snd
  have hSs : S ⊆ sheet := fun x hx => widePlane_subset hx
  have hup := fun x (hx : x ∈ S) =>
    isLocalDiffeomorphAt_productSheet hσ h.isHoledTorus_up (hSs hx)
  have hlow := fun x (hx : x ∈ sheet) => isLocalDiffeomorphAt_productSheet hσ h.isHoledTorus_low hx
  have key : ∀ i, ∃ f : (w : Circle × R) → TangentSpace K w,
      (∀ x ∈ S, f (productSheet σ up x) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) K (productSheet σ up) x (sheetBasis i)) ∧
      (∀ x ∈ sheet, f (productSheet σ low x) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) K (productSheet σ low) x (lowerField x.2 (sheetBasis i))) ∧
      ContMDiff K (K.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × E)) ∞
        fun w => (⟨w, f w⟩ : TangentBundle K (Circle × R)) := fun i => by
    obtain ⟨f₁, h1, h2⟩ := exists_descend_field hS hup
      (v := fun _ => sheetBasis i) (contMDiff_vectorSpace_iff_contDiff.2 contDiff_const)
      fun x hx y hy hxy => by
        obtain ⟨m, n, k, hτ⟩ := (h.isHoledTorus_up.productSheet_eq_iff (hSs hx) (hSs hy)).1 hxy
        exact mfderiv_productSheet_eq hσ h.isHoledTorus_up (hSs hx) (hSs hy) hτ _
    obtain ⟨f₂, h3, h4⟩ := exists_descend_field isOpen_sheet hlow
      (v := fun x => lowerField x.2 (sheetBasis i))
      (contMDiff_vectorSpace_iff_contDiff.2 (contDiff_lowerField _))
      fun x hx y hy hxy => by
        obtain ⟨m, n, k, rfl⟩ := (h.isHoledTorus_low.productSheet_eq_iff hx hy).1 hxy
        rw [Prod.snd_add, latticeVector, lowerField_add]
        exact mfderiv_productSheet_eq hσ h.isHoledTorus_low hx hy rfl _
    let f : (w : Circle × R) → TangentSpace K w := fun w =>
      if w ∈ productSheet σ low '' sheet then f₂ w else f₁ w
    have h5 : ∀ x ∈ S, f (productSheet σ up x) = f₁ (productSheet σ up x) := fun x hx => by
      by_cases hxy : productSheet σ up x ∈ productSheet σ low '' sheet
      · obtain ⟨y, hy, hxy'⟩ := hxy
        have h6 : ∀ w, w = productSheet σ low y → (f₂ w : EuclideanSpace ℝ (Fin 1) × E) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) K (productSheet σ low) y (lowerField y.2 (sheetBasis i)) := by
          rintro _ rfl
          exact h3 y hy
        refine (if_pos ⟨y, hy, hxy'⟩).trans ((h6 _ hxy'.symm).trans ?_)
        rw [h1 x hx]
        exact (h.mfderiv_up_eq hσ hx hy hxy'.symm _).symm
      · exact if_neg hxy
    have h6 : ∀ x ∈ sheet, f (productSheet σ low x) = f₂ (productSheet σ low x) := fun x hx =>
      if_pos ⟨x, hx, rfl⟩
    refine ⟨f, fun x hx => (h5 x hx).trans (h1 x hx), fun x hx => (h6 x hx).trans (h3 x hx),
      fun w => ?_⟩
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := h.exists_productSheet_eq_or σ w
    · refine (h2 x hx).congr_of_eventuallyEq ?_
      filter_upwards [image_mem_nhds hS hup hx]
      rintro _ ⟨y, hy, rfl⟩
      rw [h5 y hy]
    · refine (h4 x hx).congr_of_eventuallyEq ?_
      filter_upwards [image_mem_nhds isOpen_sheet hlow hx]
      rintro _ ⟨y, hy, rfl⟩
      rw [h6 y hy]
  choose f hf1 hf2 hf3 using key
  have hL : ∀ w, ∃ L : (ℝ × ℂ) ≃ₗ[ℝ] TangentSpace K w, ∀ i, f i w = L (sheetBasis i) := fun w => by
    obtain ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ := h.exists_productSheet_eq_or σ w
    · exact ⟨((hup x hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv,
        fun i => hf1 i x hx⟩
    · exact ⟨(LinearEquiv.ofInjectiveEndo (lowerField x.2) (injective_lowerField x.2)).trans
        ((hlow x hx).mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv,
        fun i => hf2 i x hx⟩
  refine ⟨f, ⟨fun {w} _ => ?_, fun {w} _ => ?_, fun i => (hf3 i).contMDiffOn⟩, hf1⟩
  · obtain ⟨L, hL⟩ := hL w
    rw [show (f · w) = L ∘ sheetBasis from funext hL]
    exact linearIndependent_sheetBasis.map' _ L.ker
  · obtain ⟨L, hL⟩ := hL w
    rw [show (f · w) = L ∘ sheetBasis from funext hL, range_comp, ← LinearEquiv.coe_coe,
      ← Submodule.map_span, linearIndependent_sheetBasis.span_eq_top_of_card_eq_finrank' (by simp),
      Submodule.map_top, L.range]

end FurtherProofs.PropertyP
