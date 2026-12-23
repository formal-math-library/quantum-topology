/-
Smooth spheres of a three-dimensional space are round up to a diffeomorphism.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.GermCorrection
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.PlaneSetFlatten
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Basic
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Hypersurface
import Canon.Lemmas.Surface.SphereType
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth spheres are round

A smooth sphere of `ℂ × ℝ` is flat near one of its points after a diffeomorphism of space.  The
inversion at this point turns the rest of it into a plane that is horizontal outside a ball, and
such a plane is the image of the horizontal plane under a diffeomorphism with compact support.
Inverted back, this becomes a diffeomorphism that carries the unit sphere to the given one.

## Main results

* `FurtherNotions.AnnularCobordism.exists_window_sphere`: the diffeomorphism.
-/

open Set Function Filter Topology Metric Module
open Manifold (IsSubmersiveLevelSet)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.AnnularCobordism

/-! ### Inversion -/

/-- The squared Euclidean norm of a point of space. -/
def normSq (q : ℂ × ℝ) : ℝ := ‖q.1‖ ^ 2 + q.2 ^ 2

/-- The squared norm is nonnegative. -/
theorem normSq_nonneg (q : ℂ × ℝ) : 0 ≤ normSq q := by
  unfold normSq
  positivity

/-- Only the origin has the squared norm `0`. -/
theorem normSq_eq_zero {q : ℂ × ℝ} : normSq q = 0 ↔ q = 0 := by
  rw [normSq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
    sq_eq_zero_iff, norm_eq_zero, Prod.ext_iff]
  rfl

/-- Off the origin the squared norm is positive. -/
theorem normSq_pos {q : ℂ × ℝ} (hq : q ≠ 0) : 0 < normSq q :=
  lt_of_le_of_ne (normSq_nonneg q) fun h => hq (normSq_eq_zero.1 h.symm)

/-- Scaling a point by `c` multiplies its squared norm by `c ^ 2`. -/
theorem normSq_smul (c : ℝ) (q : ℂ × ℝ) : normSq (c • q) = c ^ 2 * normSq q := by
  simp only [normSq, Prod.smul_fst, Prod.smul_snd, norm_smul, smul_eq_mul, mul_pow,
    Real.norm_eq_abs, sq_abs, mul_add]

/-- The squared norm is a smooth function. -/
theorem contDiff_normSq : ContDiff ℝ ∞ normSq :=
  ((contDiff_norm_sq ℝ).comp contDiff_fst).add (contDiff_snd.pow 2)

/-- The inversion at the unit sphere, with value `0` at `0`. -/
def invert (q : ℂ × ℝ) : ℂ × ℝ := (normSq q)⁻¹ • q

/-- The inversion fixes the origin. -/
theorem invert_zero : invert 0 = 0 := smul_zero _

/-- The inversion inverts the squared norm. -/
theorem normSq_invert (q : ℂ × ℝ) : normSq (invert q) = (normSq q)⁻¹ := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [invert_zero, normSq_eq_zero.2 rfl, inv_zero]
  · rw [invert, normSq_smul]
    have := (normSq_pos hq).ne'
    field_simp

/-- The inversion is its own inverse. -/
theorem invert_invert (q : ℂ × ℝ) : invert (invert q) = q := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [invert_zero, invert_zero]
  · rw [invert, normSq_invert, inv_inv, invert, smul_inv_smul₀ (normSq_pos hq).ne']

/-- Only the origin is inverted to the origin. -/
theorem invert_eq_zero {q : ℂ × ℝ} : invert q = 0 ↔ q = 0 := by
  rw [← normSq_eq_zero, normSq_invert, inv_eq_zero, normSq_eq_zero]

/-- Off the origin the inversion is smooth. -/
theorem contDiffAt_invert {q : ℂ × ℝ} (hq : q ≠ 0) : ContDiffAt ℝ ∞ invert q :=
  (contDiff_normSq.contDiffAt.inv (normSq_pos hq).ne').smul contDiffAt_id

/-- The points of a compact set have bounded Euclidean norm. -/
theorem exists_normSq_lt {K : Set (ℂ × ℝ)} (hK : IsCompact K) : ∃ C > 0, ∀ q ∈ K, normSq q < C := by
  obtain ⟨C, hC⟩ := (hK.image contDiff_normSq.continuous).bddAbove
  exact ⟨max C 0 + 1, by positivity, fun q hq => (hC (mem_image_of_mem _ hq)).trans_lt
    (lt_add_of_le_of_pos (le_max_left _ _) one_pos)⟩

/-- **Conjugation with the inversion.**  A smooth injective map that fixes the origin and is a
similarity with scalar linear part outside a compact set stays smooth. -/
theorem contDiff_conj_invert {H : ℂ × ℝ → ℂ × ℝ} (hH : ContDiff ℝ ∞ H) (h0 : ∀ x, H x = 0 ↔ x = 0)
    {b : ℂ × ℝ} {r : ℝ} (hr : r ≠ 0) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hHK : ∀ x ∉ K, H x = b + r • x) : ContDiff ℝ ∞ fun x => invert (H (invert x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · -- near the origin the map is a quotient of polynomials
    set B : ℂ × ℝ → ℝ := fun z => b.1.re * z.1.re + b.1.im * z.1.im + b.2 * z.2 with hB
    set D : ℂ × ℝ → ℝ := fun z => normSq z * normSq b + r ^ 2 + 2 * r * B z with hD
    have hBs : ContDiff ℝ ∞ B :=
      ((contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)).add
        (contDiff_const.mul (Complex.imCLM.contDiff.comp contDiff_fst))).add
          (contDiff_const.mul contDiff_snd)
    have hDs : ContDiff ℝ ∞ D :=
      ((contDiff_normSq.mul contDiff_const).add contDiff_const).add (contDiff_const.mul hBs)
    have hD0 : D 0 = r ^ 2 := by simp [hD, hB, normSq]
    have hnum : ContDiff ℝ ∞ fun z : ℂ × ℝ => normSq z • b + r • z :=
      (contDiff_normSq.smul contDiff_const).add (contDiff_const_smul r)
    have hden : D 0 ≠ 0 := hD0 ▸ pow_ne_zero 2 hr
    refine ((hDs.contDiffAt.inv hden).smul hnum.contDiffAt).congr_of_eventuallyEq ?_
    obtain ⟨C, hC, hCK⟩ := exists_normSq_lt hK
    have h1 : ∀ᶠ z : ℂ × ℝ in 𝓝 0, normSq z < C⁻¹ :=
      (contDiff_normSq.continuous.tendsto' 0 0 (normSq_eq_zero.2 rfl)).eventually_lt_const
        (inv_pos.2 hC)
    filter_upwards [h1] with z hz
    change invert (H (invert z)) = (D z)⁻¹ • (normSq z • b + r • z)
    rcases eq_or_ne z 0 with rfl | hz0
    · rw [invert_zero, (h0 0).2 rfl, invert_zero, normSq_eq_zero.2 rfl, zero_smul, smul_zero,
        add_zero, smul_zero]
    · have hs := normSq_pos hz0
      have h2 : H (invert z) = b + r • invert z := hHK _ fun h => by
        have := hCK _ h
        rw [normSq_invert] at this
        exact this.not_ge ((le_inv_comm₀ hC hs).2 hz.le)
      have h3 : b + r • invert z = (normSq z)⁻¹ • (normSq z • b + r • z) := by
        rw [smul_add, inv_smul_smul₀ hs.ne', invert, smul_comm]
      have h4 : normSq (normSq z • b + r • z) = normSq z * D z := by
        have key : ∀ s : ℝ, normSq (s • b + r • z) =
            s ^ 2 * normSq b + r ^ 2 * normSq z + 2 * r * s * B z := fun s => by
          simp only [normSq, Complex.sq_norm, Complex.normSq_apply, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, Complex.add_re, Complex.add_im, Complex.smul_re,
            Complex.smul_im, smul_eq_mul, hB]
          ring
        rw [key]
        simp only [hD]
        ring
      rw [h2, h3, invert, normSq_smul, h4, smul_smul]
      congr 1
      field_simp
  · have h1 : H (invert x) ≠ 0 := fun h => hx (invert_eq_zero.1 ((h0 _).1 h))
    exact (contDiffAt_invert h1).comp x (hH.contDiffAt.comp x (contDiffAt_invert hx))

/-- **From planes to spheres.**  Let the inversion turn the points of `S` other than the origin
into the image of the horizontal plane under a diffeomorphism with compact support.  Then `S` is
the image of the unit sphere under a diffeomorphism. -/
theorem exists_window_of_plane {S : Set (ℂ × ℝ)} (h0 : (0 : ℂ × ℝ) ∈ S)
    (G : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (hG : ∀ x, G x ≠ 0 → (invert (G x) ∈ S ↔ x.2 = 0))
    (hG0 : ∀ x, G x = 0 → x.2 ≠ 0) {K : Set (ℂ × ℝ)} (hK : IsCompact K)
    (hGK : ∀ x ∉ K, G x = x) : ∃ e e' : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e' ∧
      (∀ x, e' (e x) = x) ∧ (∀ x, e (e' x) = x) ∧ e ⁻¹' S = sphere := by
  -- the pole `q` goes to the origin
  set q := G.symm 0 with hq
  have hq0 : G q = 0 := G.apply_symm_apply 0
  have hr : q.2 ≠ 0 := hG0 q hq0
  have hr2 : 2 * q.2 ≠ 0 := mul_ne_zero two_ne_zero hr
  let T : ℂ × ℝ → ℂ × ℝ := fun y => q + (2 * q.2) • y
  let T' : ℂ × ℝ → ℂ × ℝ := fun y => (2 * q.2)⁻¹ • (y - q)
  have hTT' : ∀ y, T (T' y) = y := fun y => by
    simp only [T, T', smul_inv_smul₀ hr2, add_sub_cancel]
  have hT'T : ∀ y, T' (T y) = y := fun y => by
    simp only [T, T', add_sub_cancel_left, inv_smul_smul₀ hr2]
  have hT : ContDiff ℝ ∞ T := contDiff_const.add (contDiff_const_smul _)
  have hT' : ContDiff ℝ ∞ T' := (contDiff_id.sub contDiff_const).const_smul _
  have hH : ContDiff ℝ ∞ fun x => invert (G (T (invert x))) := by
    refine contDiff_conj_invert (H := fun x => G (T x)) (G.contDiff.comp hT) (fun x => ?_) hr2
      (hK.image hT'.continuous) (b := q) fun x hx => hGK _ fun h => hx ⟨_, h, hT'T x⟩
    constructor
    · intro h
      have h1 : T x = q := G.injective (h.trans hq0.symm)
      simpa [T, hr] using h1
    · rintro rfl
      simp only [T, smul_zero, add_zero, hq0]
  have hH' : ContDiff ℝ ∞ fun x => invert (T' (G.symm (invert x))) := by
    refine contDiff_conj_invert (H := fun x => T' (G.symm x)) (hT'.comp G.symm.contDiff)
      (fun x => ?_) (inv_ne_zero hr2) hK (b := -(2 * q.2)⁻¹ • q) fun x hx => ?_
    · constructor
      · intro h
        have h1 : G.symm x = T 0 := by rw [← hTT' (G.symm x), h]
        simp only [T, smul_zero, add_zero] at h1
        rw [← G.apply_symm_apply x, h1, hq0]
      · rintro rfl
        simp only [T', ← hq, sub_self, smul_zero]
    · have h1 : G.symm x = x := by
        conv_lhs => rw [← hGK x hx]
        exact G.symm_apply_apply x
      simp only [h1, T', smul_sub, neg_smul]
      abel
  -- the unit sphere is tangent to the horizontal plane through its pole
  set a : ℂ × ℝ := (0, 1) with ha
  refine ⟨fun x => invert (G (T (invert (x - a)))), fun x => a + invert (T' (G.symm (invert x))),
    hH.comp (contDiff_id.sub contDiff_const), contDiff_const.add hH', fun x => ?_, fun x => ?_, ?_⟩
  · simp only [invert_invert, G.symm_apply_apply, hT'T, add_sub_cancel]
  · simp only [invert_invert, add_sub_cancel_left, hTT', G.apply_symm_apply]
  · ext x
    rw [mem_preimage]
    rcases eq_or_ne x a with rfl | hx
    · simp only [sub_self, invert_zero, T, smul_zero, add_zero, hq0]
      exact iff_of_true h0 (by simp [sphere, ha])
    · have h1 : x - a ≠ 0 := sub_ne_zero.2 hx
      have h2 : G (T (invert (x - a))) ≠ 0 := fun h => h1 (invert_eq_zero.1 (by
        have h3 : T (invert (x - a)) = q := G.injective (h.trans hq0.symm)
        simpa [T, hr] using h3))
      have h3 := normSq_pos h1
      have h4 : (T (invert (x - a))).2 = q.2 * (normSq (x - a))⁻¹ *
          (normSq (x - a) + 2 * (x.2 - 1)) := by
        have h5 : (x - a).2 = x.2 - 1 := rfl
        simp only [T, invert, Prod.snd_add, Prod.smul_snd, smul_eq_mul, h5]
        field_simp
      rw [hG _ h2, h4, mul_eq_zero, or_iff_right (mul_ne_zero hr (inv_ne_zero h3.ne'))]
      simp only [normSq, sphere, ha, Prod.fst_sub, Prod.snd_sub, sub_zero, mem_ofPred_eq]
      constructor <;> intro h <;> linarith

/-- **From spheres to planes.**  The inversion at a point near which a smooth sphere is horizontal
turns the rest of the sphere into a plane that is horizontal far out. -/
theorem exists_isFlatPlane {S : Set (ℂ × ℝ)} {G : ℂ × ℝ → ℝ} (hS : IsCompact S)
    (hG : IsSubmersiveLevelSet S G) (h0 : (0 : ℂ × ℝ) ∈ S) (hG0 : ∀ᶠ x in 𝓝 0, G x = x.2)
    (h : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ c R, FloerLinks.GrigsbyNi.IsFlatPlane {x | x ≠ 0 ∧ invert x ∈ S} {0}ᶜ
      (fun x => normSq x * G (invert x)) c R := by
  obtain ⟨ε, hε, hεG⟩ := Metric.eventually_nhds_iff.1 hG0
  set δ : ℝ := ε ^ 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hnear : ∀ x, normSq x < δ → G x = x.2 := fun x hx => hεG (by
    rw [dist_zero_right, Prod.norm_def, max_lt_iff]
    have h1 : normSq x = ‖x.1‖ ^ 2 + x.2 ^ 2 := rfl
    constructor
    · exact lt_of_pow_lt_pow_left₀ 2 hε.le (by nlinarith [sq_nonneg x.2])
    · rw [Real.norm_eq_abs]
      exact abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg ‖x.1‖]) hε.le)
  have hfar : ∀ x, δ⁻¹ < normSq x → x ≠ 0 ∧ normSq x * G (invert x) = x.2 := fun x hx => by
    have h1 : 0 < normSq x := (inv_pos.2 hδ0).trans hx
    refine ⟨fun h => h1.ne' (normSq_eq_zero.2 h), ?_⟩
    rw [hnear _ (by rwa [normSq_invert, inv_lt_comm₀ h1 hδ0]), invert, Prod.smul_snd, smul_eq_mul,
      mul_inv_cancel_left₀ h1.ne']
  set R : ℝ := δ⁻¹ + 1 with hR
  have hR1 : δ⁻¹ < R ^ 2 := by
    have := inv_pos.2 hδ0
    nlinarith
  have hR0 : 0 < R := by positivity
  -- the parametrisation
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set v := h ⟨0, h0⟩ with hv
  set σ := stereographic' 2 v with hσ
  have hsrc : σ.source = {v}ᶜ := stereographic'_source v
  have htgt : ∀ z, z ∈ σ.target := fun z => by
    rw [hσ, stereographic'_target]
    exact mem_univ z
  let ℓ : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let κ : ℂ → S := fun z => h.symm (σ.symm (ℓ z))
  have hκ : Continuous κ := h.symm.continuous.comp
    ((continuousOn_univ.1 (σ.continuousOn_symm.mono fun z _ => htgt z)).comp ℓ.continuous)
  have hκ0 : ∀ z, (κ z : ℂ × ℝ) ≠ 0 := fun z hz => by
    have h1 : κ z = ⟨0, h0⟩ := Subtype.ext hz
    have h2 : σ.symm (ℓ z) = v := by rw [hv, ← h1, h.apply_symm_apply]
    have h3 := σ.map_target (htgt (ℓ z))
    rw [hsrc, h2] at h3
    exact h3 rfl
  have hκs : ∀ s : S, (s : ℂ × ℝ) ≠ 0 → κ (ℓ.symm (σ (h s))) = s := fun s hs => by
    have h1 : h s ∈ σ.source := by
      rw [hsrc]
      exact fun h2 => hs (congrArg Subtype.val (h.injective h2))
    simp only [κ, ℓ.apply_symm_apply, σ.left_inv h1, h.symm_apply_apply]
  have hinv : Injective invert := LeftInverse.injective invert_invert
  refine ⟨fun z => invert (κ z), R, isOpen_compl_singleton, fun x hx => hx.1, fun x hx => ?_,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hxR => ?_, ?_, fun z z' hz => ?_, ?_,
    ?_⟩
  · exact (contDiff_normSq.contDiffAt.mul
      (hG.contDiff.contDiffAt.comp x (contDiffAt_invert hx))).contDiffWithinAt
  · rw [mul_eq_zero, or_iff_right (normSq_pos hx).ne', ← hG.mem_iff]
    exact and_iff_right hx
  · -- the function is regular, since the inversion gives back the function of the sphere
    intro hd
    have hx0 := invert_eq_zero.not.2 hx.1
    have hGx : G (invert x) = 0 := (hG.mem_iff _).1 hx.2
    have h1 : HasFDerivAt (fun x => normSq x * G (invert x)) (0 : ℂ × ℝ →L[ℝ] ℝ)
        (invert (invert x)) := by
      rw [invert_invert, ← hd]
      exact ((contDiff_normSq.contDiffAt.mul (hG.contDiff.contDiffAt.comp x
        (contDiffAt_invert hx.1))).differentiableAt (by simp)).hasFDerivAt
    have h5 : HasFDerivAt normSq (fderiv ℝ normSq (invert x)) (invert x) :=
      (contDiff_normSq.differentiable (by simp) _).hasFDerivAt
    have h6 : HasFDerivAt invert (fderiv ℝ invert (invert x)) (invert x) :=
      ((contDiffAt_invert hx0).differentiableAt (by simp)).hasFDerivAt
    have h2 := h5.mul (h1.comp (invert x) h6)
    have h3 : (fun y => normSq y * (((fun x => normSq x * G (invert x)) ∘ invert) y))
        =ᶠ[𝓝 (invert x)] G := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with y hy
      simp only [comp_apply, invert_invert, normSq_invert]
      rw [mul_inv_cancel_left₀ (normSq_pos hy).ne']
    have h4 := (h2.congr_of_eventuallyEq h3.symm).fderiv
    obtain ⟨w, hw⟩ := hG.surjective_fderiv _ hx.2 1
    rw [h4] at hw
    simp [invert_invert, hGx] at hw
  · refine hfar x (hR1.trans_le ?_)
    have h1 := pow_le_pow_left₀ hR0.le hx 2
    have h2 := sq_nonneg x.2
    unfold normSq
    linarith
  · by_contra! h1
    have h2 := pow_lt_pow_left₀ h1 hR0.le two_ne_zero
    rw [sq_abs] at h2
    have h3 : δ⁻¹ < normSq x := by
      have := sq_nonneg ‖x.1‖
      unfold normSq
      linarith
    have h4 := (hfar x h3).2
    rw [(hG.mem_iff _).1 hx.2, mul_zero] at h4
    rw [← h4, abs_zero] at h1
    exact h1.not_gt hR0
  · exact continuous_iff_continuousAt.2 fun z => ContinuousAt.comp (g := invert)
      (contDiffAt_invert (hκ0 z)).continuousAt (continuous_subtype_val.comp hκ).continuousAt
  · have h1 := h.symm.injective (Subtype.ext (hinv hz))
    exact ℓ.injective (σ.symm.injOn (htgt _) (htgt _) h1)
  · ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨fun h1 => hκ0 z (invert_eq_zero.1 h1), ?_⟩
      rw [invert_invert]
      exact (κ z).2
    · rintro ⟨h1, h2⟩
      refine ⟨ℓ.symm (σ (h ⟨invert x, h2⟩)), ?_⟩
      simp only [hκs ⟨invert x, h2⟩ (invert_eq_zero.not.2 h1), invert_invert]
  · refine (hasBasis_cocompact.tendsto_iff hasBasis_cocompact).2 fun K hK => ?_
    obtain ⟨C, hC, hCK⟩ := exists_normSq_lt hK
    have : CompactSpace S := isCompact_iff_compactSpace.1 hS
    have hA : IsCompact {s : S | C⁻¹ ≤ normSq s} := (isClosed_le continuous_const
      (contDiff_normSq.continuous.comp continuous_subtype_val)).isCompact
    refine ⟨(fun s : S => ℓ.symm (σ (h s))) '' {s : S | C⁻¹ ≤ normSq s},
      hA.image_of_continuousOn ?_, fun z hz hzK => hz ⟨κ z, ?_, ?_⟩⟩
    · refine ℓ.symm.continuous.comp_continuousOn (σ.continuousOn.comp h.continuous.continuousOn ?_)
      intro s hs
      rw [hsrc]
      intro h1
      rw [mem_ofPred_eq, h.injective h1, normSq_eq_zero.2 rfl] at hs
      exact hs.not_gt (inv_pos.2 hC)
    · have h1 := hCK _ hzK
      have h2 := normSq_pos (hκ0 z)
      rw [normSq_invert] at h1
      exact ((inv_lt_comm₀ h2 hC).1 h1).le
    · simp only [κ, h.apply_symm_apply, σ.right_inv (htgt _), ℓ.symm_apply_apply]

/-- A local diffeomorphism is near a point the restriction of a diffeomorphism of space. -/
theorem exists_extension {f : ℂ × ℝ → ℂ × ℝ} (hf : ContDiff ℝ ∞ f) {p : ℂ × ℝ}
    (hd : Injective (fderiv ℝ f p)) : ∃ Y Y' : ℂ × ℝ → ℂ × ℝ, ContDiff ℝ ∞ Y ∧ ContDiff ℝ ∞ Y' ∧
      (∀ x, Y' (Y x) = x) ∧ (∀ x, Y (Y' x) = x) ∧ ∀ᶠ x in 𝓝 p, Y x = f x := by
  let L : WithLp 2 (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ
  let A : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ := (LinearEquiv.ofInjectiveEndo
    (fderiv ℝ f p).toLinearMap hd).toContinuousLinearEquiv
  have hA : (A : ℂ × ℝ →L[ℝ] ℂ × ℝ) = fderiv ℝ f p := by
    ext v <;> rfl
  -- the affine approximation
  let X : WithLp 2 (ℂ × ℝ) → WithLp 2 (ℂ × ℝ) := fun x => L.symm (f p + A (L x - p))
  let X' : WithLp 2 (ℂ × ℝ) → WithLp 2 (ℂ × ℝ) := fun x => L.symm (p + A.symm (L x - f p))
  have hX : ContDiff ℝ ∞ X := L.symm.contDiff.comp (contDiff_const.add
    (A.contDiff.comp (L.contDiff.sub contDiff_const)))
  have hX' : ContDiff ℝ ∞ X' := L.symm.contDiff.comp (contDiff_const.add
    (A.symm.contDiff.comp (L.contDiff.sub contDiff_const)))
  have hfd : HasFDerivAt f (fderiv ℝ f p) (L (L.symm p)) := by
    rw [L.apply_symm_apply]
    exact (hf.differentiable (by simp) p).hasFDerivAt
  have h1 : HasFDerivAt (fun x => L.symm (f (L x)))
      ((L.symm : ℂ × ℝ →L[ℝ] _).comp ((fderiv ℝ f p).comp (L : _ →L[ℝ] ℂ × ℝ))) (L.symm p) :=
    L.symm.hasFDerivAt.comp (L.symm p) (hfd.comp (L.symm p) L.hasFDerivAt)
  have h2 : HasFDerivAt X
      ((L.symm : ℂ × ℝ →L[ℝ] _).comp ((fderiv ℝ f p).comp (L : _ →L[ℝ] ℂ × ℝ))) (L.symm p) := by
    rw [← hA]
    exact L.symm.hasFDerivAt.comp (L.symm p) ((A.hasFDerivAt.comp (L.symm p)
      (L.hasFDerivAt.sub_const p)).const_add (f p))
  obtain ⟨Y, Y', hY, hY', hl, hr, hYf, -⟩ := FarFloer.HaydenSundberg.exists_diffeomorph_eq_near
    (ψ := fun x => L.symm (f (L x))) (isCompact_singleton (x := L.symm p)) isOpen_univ
    (subset_univ _) hX hX' (fun x => by simp [X, X']) (fun x => by simp [X, X'])
    (L.symm.contDiff.comp (hf.comp L.contDiff)).contDiffOn
    (fun x hx => by
      rw [mem_singleton_iff.1 hx]
      simp [X]) fun s _ x hx => by
        rw [mem_singleton_iff.1 hx, h2.fderiv, h1.fderiv, ← add_smul, sub_add_cancel, one_smul]
        exact L.symm.injective.comp (hd.comp L.injective)
  refine ⟨fun x => L (Y (L.symm x)), fun x => L (Y' (L.symm x)),
    L.contDiff.comp (hY.comp L.symm.contDiff), L.contDiff.comp (hY'.comp L.symm.contDiff),
    fun x => by simp [hl], fun x => by simp [hr], ?_⟩
  rw [nhdsSet_singleton] at hYf
  filter_upwards [L.symm.continuous.continuousAt.eventually hYf] with x hx
  rw [hx]
  simp

/-- The differential of a map with a smooth inverse is bijective. -/
theorem bijective_fderiv_of_inverse {Y Y' : ℂ × ℝ → ℂ × ℝ} (hY : ContDiff ℝ ∞ Y)
    (hY' : ContDiff ℝ ∞ Y') (hl : ∀ x, Y' (Y x) = x) (x : ℂ × ℝ) : Bijective (fderiv ℝ Y x) := by
  have h1 := ((hY'.differentiable (by simp) (Y x)).hasFDerivAt).comp x
    (hY.differentiable (by simp) x).hasFDerivAt
  rw [show Y' ∘ Y = id from funext hl] at h1
  have h2 : Injective (fderiv ℝ Y x) := LeftInverse.injective (g := fderiv ℝ Y' (Y x)) fun v =>
    congrArg (fun A : ℂ × ℝ →L[ℝ] ℂ × ℝ => A v) (h1.unique (hasFDerivAt_id x))
  exact ⟨h2, LinearMap.surjective_of_injective (f := (fderiv ℝ Y x).toLinearMap) h2⟩

/-- **Smooth spheres are round**: a closed surface of genus `0` in space is the image of the unit
sphere under a diffeomorphism. -/
theorem exists_window_sphere {S : Set (ℂ × ℝ)} (hc : IsCompact S) (hS : IsHypersurface S)
    (h0 : Surface.IsOfType S 0 0 0) :
    ∃ e : ℂ × ℝ → ℂ × ℝ, IsWindow univ e ∧ Surjective e ∧ e ⁻¹' S = sphere := by
  obtain ⟨G, hG⟩ := hS.exists_isSubmersiveLevelSet hc.isClosed
  obtain ⟨h⟩ := h0.nonempty_homeomorph_sphere
  obtain ⟨p, hp⟩ : S.Nonempty := by
    have : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨q, hq⟩ := this
    exact ⟨_, (h.symm ⟨q, hq⟩).2⟩
  -- coordinates in which the function of the sphere is the height near `p`
  have hE : finrank ℝ (ℂ × ℝ) = 2 + finrank ℝ ℝ := by simp [Complex.finrank_real_complex]
  obtain ⟨π, T, hT⟩ := Manifold.exists_continuousLinearEquiv_prod_of_surjective hE
    (hG.surjective_fderiv p hp)
  let ℓ : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  let f : ℂ × ℝ → ℂ × ℝ := fun x => (ℓ.symm (π (x - p)), G x)
  have hf : ContDiff ℝ ∞ f := (ℓ.symm.contDiff.comp
    (π.contDiff.comp (contDiff_id.sub contDiff_const))).prodMk hG.contDiff
  have hfp : f p = 0 := by simp [f, (hG.mem_iff p).1 hp]
  have hfd : HasFDerivAt f (((ℓ.symm : _ →L[ℝ] ℂ).comp π).prod (fderiv ℝ G p)) p :=
    (ℓ.symm.hasFDerivAt.comp p (π.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p))).prodMk
      (hG.contDiff.differentiable (by simp) p).hasFDerivAt
  obtain ⟨Y, Y', hY, hY', hl, hr, hYf⟩ := exists_extension hf (p := p) (by
    rw [hfd.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => T.injective ?_
    have h1 : ℓ.symm (π v) = 0 := congrArg Prod.fst hv
    have h2 : fderiv ℝ G p v = 0 := congrArg Prod.snd hv
    rw [map_zero, ← ContinuousLinearEquiv.coe_coe, hT]
    exact Prod.ext (ℓ.symm.injective (h1.trans (map_zero _).symm)) h2)
  have hYp : Y' 0 = p := by rw [← hfp, ← hYf.self_of_nhds, hl]
  have hmem : ∀ x, x ∈ Y' ⁻¹' S ↔ G (Y' x) = 0 := fun x => hG.mem_iff _
  have hG' : IsSubmersiveLevelSet (Y' ⁻¹' S) (G ∘ Y') := ⟨hmem, hG.contDiff.comp hY', fun x hx => by
    rw [fderiv_comp x (hG.contDiff.differentiable (by simp) _) (hY'.differentiable (by simp) x)]
    exact (hG.surjective_fderiv _ hx).comp (bijective_fderiv_of_inverse hY' hY hr x).2⟩
  have himg : Y' ⁻¹' S = Y '' S := congrFun (image_eq_preimage_of_inverse hl hr).symm S
  let e₀ : (ℂ × ℝ) ≃ₜ ℂ × ℝ := ⟨⟨Y', Y, hr, hl⟩, hY'.continuous, hY.continuous⟩
  have h0' : (0 : ℂ × ℝ) ∈ Y' ⁻¹' S := by rwa [mem_preimage, hYp]
  obtain ⟨c, R, hP⟩ := exists_isFlatPlane (himg ▸ hc.image hY.continuous) hG' h0' (by
      have h1 : ∀ᶠ x in 𝓝 0, Y (Y' x) = f (Y' x) :=
        (hY'.continuous.tendsto' 0 p hYp).eventually hYf
      filter_upwards [h1] with x hx
      rw [hr] at hx
      exact (congrArg Prod.snd hx).symm)
    ((e₀.subtype (p := (· ∈ Y' ⁻¹' S)) (q := (· ∈ S)) fun x => Iff.rfl).trans h)
  obtain ⟨H, hH, K, hK, hHK⟩ := hP.exists_diffeomorph
  have hHx : ∀ x, (H x ≠ 0 ∧ invert (H x) ∈ Y' ⁻¹' S) ↔ x.2 = 0 := fun x => by
    change H x ∈ {x | x ≠ 0 ∧ invert x ∈ Y' ⁻¹' S} ↔ _
    rw [← hH, (EquivLike.injective H).mem_set_image]
    simp
  obtain ⟨m, m', hm, hm', hml, hmr, hmS⟩ := exists_window_of_plane h0' H
    (fun x hx => by rw [← hHx, and_iff_right hx]) (fun x hx h1 => ((hHx x).2 h1).1 hx) hK hHK
  refine ⟨Y' ∘ m, ⟨hY'.comp hm, (LeftInverse.injective hr).comp (LeftInverse.injective hml),
    bijective_fderiv_of_inverse (Y' := m' ∘ Y) (hY'.comp hm) (hm'.comp hY) fun x => by
      simp only [comp_apply, hr, hml], subset_univ _⟩, ?_, hmS⟩
  exact (RightInverse.surjective hl).comp (RightInverse.surjective hmr)

end FurtherNotions.AnnularCobordism
