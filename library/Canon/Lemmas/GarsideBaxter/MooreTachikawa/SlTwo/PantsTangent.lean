/-
Vectors tangent to the fibres of the quadratic map of three copies of `ℂ²`.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.PantsPairPoint

/-!
# Tangent vectors to the fibres of the moment map of `ℂ² ⊗ ℂ² ⊗ ℂ²`

The kernel of the differential of the quadratic map `sliceMoments` at a point `m` is spanned by
the vectors `n` in it whose image is a multiple of that of `m`; the conic through `m` with
tangent `n` then lies in the fibre of `m`.  If the two slices of `m` are independent the whole
kernel consists of such vectors; if they are proportional to `w` it is spanned by those made of
vectors orthogonal to `w`, which, for `w` isotropic, are sums of two isotropic ones.

## Main definitions

* `GarsideBaxter.MooreTachikawa.sliceMoments m`: the three moment matrices.

## Main results

* `GarsideBaxter.MooreTachikawa.sliceMoments_smul_add`: the values along the plane of two points.
* `GarsideBaxter.MooreTachikawa.mem_of_sliceMoments_add`: the kernel of the differential.
-/

open Matrix

namespace GarsideBaxter.MooreTachikawa

/-- The moment matrices of the three indices of a point given by its slices along the last. -/
def sliceMoments (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![sliceMoment₁ m, sliceMoment₂ m, sliceGram m]

/-- The values on the plane of two points. -/
theorem sliceMoments_smul_add (m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (c s : ℂ) :
    sliceMoments (c • m + s • n) = c ^ 2 • sliceMoments m + s ^ 2 • sliceMoments n +
      (c * s) • (sliceMoments (m + n) - sliceMoments m - sliceMoments n) := by
  ext k i j
  fin_cases k <;> simp [sliceMoments, sliceMoment₁, sliceMoment₂, sliceGram, detPolar,
    planeForm, mul_apply, Fin.sum_univ_two] <;> ring

/-- A minor of two slices from the moment matrices of the first two indices. -/
theorem sub_mul_eq_sliceMoment (m : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (i j k l : Fin 2) :
    m 0 i j * m 1 k l - m 0 k l * m 1 i j =
      (planeForm j l * sliceMoment₁ m i k + planeForm i k * sliceMoment₂ m j l) /
        2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [sliceMoment₁, sliceMoment₂, planeForm, mul_apply, Fin.sum_univ_two] <;> ring

/-- The values at proportional slices. -/
theorem sliceMoments_smul_pair (u : Matrix (Fin 2) (Fin 2) ℂ) (α β : ℂ) :
    sliceMoments ![α • u, β • u] =
      ![0, 0, detPolar u u • vecMulVec ![α, β] ![α, β]] := by
  ext r i j
  fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [sliceMoments, sliceMoment₁, sliceMoment₂,
    sliceGram, detPolar, planeForm, mul_apply] <;> ring

/-- A vector orthogonal to an isotropic one is the sum of two isotropic ones orthogonal to it. -/
theorem exists_isotropic_add {w u : Matrix (Fin 2) (Fin 2) ℂ} (hw : w ≠ 0) (hdet : w.det = 0)
    (hu : detPolar w u = 0) :
    ∃ u₁ u₂, u = u₁ + u₂ ∧ (u₁.det = 0 ∧ detPolar w u₁ = 0) ∧
      (u₂.det = 0 ∧ detPolar w u₂ = 0) := by
  obtain ⟨i, j, hij⟩ : ∃ i j, w i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (Matrix.ext h)
  let K : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single j i (w i j)⁻¹
  have hwKw : w * K * w = w := by
    rw [det_fin_two] at hdet
    ext a b
    simp only [K, mul_apply, Fin.sum_univ_two, Matrix.single_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp_all <;> field_simp <;>
        first | linear_combination hdet | linear_combination -hdet
  have hpolar : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, detPolar w (w * M) = 0 := fun M ↦ by
    rw [det_fin_two] at hdet
    simp only [detPolar, mul_apply, Fin.sum_univ_two]
    linear_combination (M 0 0 + M 1 1) * hdet
  refine ⟨w * (K * u), u - w * (K * u), (add_sub_cancel _ _).symm,
    ⟨by rw [det_mul, hdet, zero_mul], hpolar _⟩, ⟨?_, ?_⟩⟩
  · by_contra h
    have h0 : w * K * (u - w * (K * u)) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc (w * K) w, hwKw, Matrix.mul_assoc, sub_self]
    have hwK : w * K = 0 := by
      rw [← mul_nonsing_inv_cancel_right _ (w * K) (Ne.isUnit h), h0, Matrix.zero_mul]
    exact hw (by rw [← hwKw, hwK, Matrix.zero_mul])
  · have := hpolar (K * u)
    simp only [detPolar, Matrix.sub_apply] at this hu ⊢
    linear_combination hu - this

/-- The kernel of the differential of the moment matrices is spanned by tangents of conics in
the fibre. -/
theorem mem_of_sliceMoments_add {T : Submodule ℂ (Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)}
    {m n : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ}
    (hT : ∀ n, sliceMoments (m + n) = sliceMoments m + sliceMoments n →
      (∃ τ : ℂ, sliceMoments n = τ • sliceMoments m) → n ∈ T)
    (h : sliceMoments (m + n) = sliceMoments m + sliceMoments n) : n ∈ T := by
  have hminor : ∀ i j k l, m 0 i j * n 1 k l - m 0 k l * n 1 i j +
      (n 0 i j * m 1 k l - n 0 k l * m 1 i j) = 0 := fun i j k l ↦ by
    have h0 : sliceMoment₁ (m + n) = sliceMoment₁ m + sliceMoment₁ n := congrFun h 0
    have h1 : sliceMoment₂ (m + n) = sliceMoment₂ m + sliceMoment₂ n := congrFun h 1
    have e := sub_mul_eq_sliceMoment (m + n) i j k l
    rw [h0, h1] at e
    simp only [Pi.add_apply, Matrix.add_apply] at e
    linear_combination e - sub_mul_eq_sliceMoment m i j k l - sub_mul_eq_sliceMoment n i j k l
  have hgram : ∀ a b, detPolar (m a) (n b) + detPolar (n a) (m b) = 0 := fun a b ↦ by
    have e := congrFun (congrFun (congrFun h 2) a) b
    simp [sliceMoments, sliceGram, detPolar] at e ⊢
    linear_combination e
  by_cases hind : ∃ i j k l, m 0 i j * m 1 k l - m 0 k l * m 1 i j ≠ 0
  · -- independent slices: `n` is a traceless mixture of the slices of `m`
    obtain ⟨i, j, k, l, hδ⟩ := hind
    set δ := m 0 i j * m 1 k l - m 0 k l * m 1 i j
    let Z : Fin 2 → Fin 2 → ℂ := fun a b ↦
      ![n a i j * m 1 k l - n a k l * m 1 i j, m 0 i j * n a k l - m 0 k l * n a i j] b / δ
    have hn : n = mixSlices (Matrix.of Z) m := by
      refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> ext p q <;> simp [mixSlices, Z] <;>
        field_simp
      · linear_combination (m 0 k l) * hminor i j p q - (m 0 i j) * hminor k l p q -
          (m 0 p q) * hminor i j k l
      · linear_combination (m 1 k l) * hminor i j p q - (m 1 i j) * hminor k l p q -
          (m 1 p q) * hminor i j k l
    have htr : Z 1 1 = -Z 0 0 := by
      simp [Z]
      field_simp
      linear_combination hminor i j k l
    have h00 := hgram 0 0
    have h11 := hgram 1 1
    have h01 := hgram 0 1
    rw [hn] at h00 h11 h01
    simp [mixSlices, detPolar] at h00 h11 h01
    refine hT n h ⟨Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0, funext fun r ↦ Matrix.ext fun a b ↦ ?_⟩
    rw [hn]
    fin_cases r
    · simp [sliceMoments, sliceMoment₁, mixSlices, planeForm, mul_apply]
      ring
    · simp [sliceMoments, sliceMoment₂, mixSlices, planeForm, mul_apply]
      ring
    · have e00 : Z 0 0 * detPolar (m 0) (m 0) + Z 0 1 * detPolar (m 0) (m 1) = 0 := by
        simp only [detPolar]
        linear_combination h00 / 2
      have e11 : Z 1 0 * detPolar (m 0) (m 1) + Z 1 1 * detPolar (m 1) (m 1) = 0 := by
        simp only [detPolar]
        linear_combination h11 / 2
      have e01 : Z 1 0 * detPolar (m 0) (m 0) + Z 0 1 * detPolar (m 1) (m 1) = 0 := by
        rw [htr] at h01
        simp only [detPolar]
        linear_combination h01
      change sliceGram (mixSlices (Matrix.of Z) m) a b =
        (Z 0 0 * Z 1 1 - Z 0 1 * Z 1 0) * sliceGram m a b
      rw [sliceGram_mixSlices]
      fin_cases a <;> fin_cases b <;>
        simp [sliceGram, mul_apply, Fin.sum_univ_two, detPolar_comm (m 1) (m 0),
          htr] at e00 e11 e01 ⊢
      · linear_combination 2 * Z 0 0 * e00 + Z 0 1 * e01
      · linear_combination Z 1 0 * e00 + Z 0 1 * e11
      · linear_combination Z 1 0 * e00 + Z 0 1 * e11
      · linear_combination (-2 * Z 0 0) * e11 + Z 1 0 * e01
  · push Not at hind
    have hzero : sliceMoments 0 = 0 := by simpa using sliceMoments_smul_add 0 0 0 0
    rcases eq_or_ne m 0 with rfl | hm
    · -- at the origin the coordinate vectors are null
      rw [← Finset.univ_sum_single n]
      refine T.sum_mem fun a _ ↦ ?_
      change LinearMap.single ℂ (fun _ : Fin 2 ↦ Matrix (Fin 2) (Fin 2) ℂ) a (n a) ∈ T
      rw [Matrix.matrix_eq_sum_single (n a), map_sum]
      refine T.sum_mem fun i _ ↦ ?_
      rw [map_sum]
      refine T.sum_mem fun j _ ↦ hT _ (by rw [zero_add, hzero, zero_add]) ⟨0, ?_⟩
      ext r p q
      fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases p <;>
        fin_cases q <;> simp [sliceMoments, sliceMoment₁, sliceMoment₂, sliceGram, detPolar,
          planeForm]
    -- proportional slices
    obtain ⟨w, α, β, α', β', hone, hw, hm0, hm1⟩ : ∃ (w : Matrix (Fin 2) (Fin 2) ℂ)
        (α β α' β' : ℂ), α * β' - β * α' = 1 ∧ w ≠ 0 ∧ m 0 = α • w ∧ m 1 = β • w := by
      rcases eq_or_ne (m 0) 0 with h0 | h0
      · refine ⟨m 1, 0, 1, -1, 0, by ring, fun h1 ↦ hm (funext fun a ↦ ?_), by simp [h0], by simp⟩
        fin_cases a <;> simpa
      · obtain ⟨i, j, hij⟩ : ∃ i j, m 0 i j ≠ 0 := by
          by_contra h
          push Not at h
          exact h0 (Matrix.ext h)
        refine ⟨m 0, 1, m 1 i j / m 0 i j, 0, 1, by ring, h0, (one_smul _ _).symm,
          Matrix.ext fun k l ↦ ?_⟩
        simp only [Matrix.smul_apply, smul_eq_mul]
        field_simp
        linear_combination hind i j k l
    obtain ⟨i, j, hij⟩ : ∃ i j, w i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hw (Matrix.ext h)
    set u : Matrix (Fin 2) (Fin 2) ℂ := β' • n 0 - α' • n 1
    set lam : ℂ := (α * n 1 i j - β * n 0 i j) / w i j
    have hz : α • n 1 - β • n 0 = lam • w := by
      ext k l
      have := hminor i j k l
      simp only [hm0, hm1, Matrix.smul_apply, smul_eq_mul] at this
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, lam]
      field_simp
      linear_combination this
    have hn : n = ![α • u, β • u] + lam • ![α' • w, β' • w] := by
      ext a k l
      have := congrFun (congrFun hz k) l
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      fin_cases a <;> simp [u]
      · linear_combination α' * this - n 0 k l * hone
      · linear_combination β' * this - n 1 k l * hone
    set g := detPolar w w
    set hu := detPolar w u
    obtain ⟨huw, hlam⟩ : hu = 0 ∧ lam * g = 0 := by
      have h00 := hgram 0 0
      have h11 := hgram 1 1
      have h01 := hgram 0 1
      rw [hn, hm0] at h00
      rw [hn, hm1] at h11
      rw [hn, hm0, hm1] at h01
      simp [detPolar] at h00 h11 h01
      simp only [hu, g, detPolar]
      refine ⟨?_, ?_⟩
      · linear_combination (β' ^ 2 / 2) * h00 + (α' ^ 2 / 2) * h11 - α' * β' * h01 -
          ((α * β' - β * α' + 1) *
            (w 0 0 * u 1 1 + w 1 1 * u 0 0 - w 0 1 * u 1 0 - w 1 0 * u 0 1)) * hone
      · linear_combination (-β * β') * h00 - α * α' * h11 + (α * β' + β * α') * h01 -
          ((α * β' - β * α' + 1) * lam *
            (w 0 0 * w 1 1 + w 1 1 * w 0 0 - w 0 1 * w 1 0 - w 1 0 * w 0 1)) * hone
    have hmw : m = ![α • w, β • w] := funext fun a ↦ by fin_cases a <;> simpa
    have hmom : sliceMoments m = ![0, 0, g • vecMulVec ![α, β] ![α, β]] := by
      rw [hmw, sliceMoments_smul_pair]
    -- a vector orthogonal to `w`, in the direction of the slices
    have hline : ∀ u', detPolar w u' = 0 → sliceMoments (m + ![α • u', β • u']) =
        sliceMoments m + sliceMoments ![α • u', β • u'] := fun u' hu' ↦ by
      have hadd : detPolar (w + u') (w + u') = g + detPolar u' u' := by
        simp only [g, detPolar, Matrix.add_apply] at hu' ⊢
        linear_combination 2 * hu'
      rw [hmom, sliceMoments_smul_pair, show m + ![α • u', β • u'] = ![α • (w + u'), β • (w + u')]
        from funext fun a ↦ by fin_cases a <;> simp [hm0, hm1], sliceMoments_smul_pair, hadd]
      ext r a b
      fin_cases r <;> simp [add_mul]
    rw [hn]
    rcases eq_or_ne g 0 with hg | hg
    · refine T.add_mem ?_ (T.smul_mem _ (hT _ ?_ ⟨0, ?_⟩))
      · obtain ⟨u₁, u₂, hu12, ⟨hd1, hp1⟩, hd2, hp2⟩ := exists_isotropic_add hw
          ((mul_eq_zero.mp ((detPolar_self w).symm.trans hg)).resolve_left two_ne_zero) huw
        rw [hu12, show ![α • (u₁ + u₂), β • (u₁ + u₂)] = ![α • u₁, β • u₁] + ![α • u₂, β • u₂]
          from funext fun a ↦ by fin_cases a <;> simp]
        refine T.add_mem (hT _ (hline u₁ hp1) ⟨0, ?_⟩) (hT _ (hline u₂ hp2) ⟨0, ?_⟩) <;>
          simp [sliceMoments_smul_pair, detPolar_self, hd1, hd2]
      · rw [show m + ![α' • w, β' • w] = ![(α + α') • w, (β + β') • w]
          from funext fun a ↦ by fin_cases a <;> simp [hm0, hm1, add_smul], hmom,
          sliceMoments_smul_pair, sliceMoments_smul_pair]
        simp [g, show detPolar w w = 0 from hg]
      · simp [sliceMoments_smul_pair, show detPolar w w = 0 from hg]
    · rw [(mul_eq_zero.mp hlam).resolve_right hg, zero_smul, add_zero]
      refine hT _ (hline u huw) ⟨detPolar u u / g, ?_⟩
      rw [sliceMoments_smul_pair, hmom]
      ext r a b
      fin_cases r <;> simp
      field_simp

end GarsideBaxter.MooreTachikawa
