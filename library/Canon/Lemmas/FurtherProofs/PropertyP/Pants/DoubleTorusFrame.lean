/-
A stable frame of a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.RingAngle
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SurfaceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.ProductFrame

/-!
# The stable frame of a double torus

The sum of a trivial line bundle and the tangent bundle of a double torus has an orthonormal frame
which is the standard one in the coordinates of the upper torus, off squares about the holes.  On
the lower torus it is the standard frame, reflected in a plane which turns round the hole.

## Main definitions

* `FurtherProofs.PropertyP.stableField`: the reflected frame on the lower torus.

## Main results

* `FurtherProofs.PropertyP.IsDoubleTorus.exists_isStableFrame`
-/

open scoped ContDiff Manifold Topology ComplexConjugate
open Set Function Real

noncomputable section

namespace FurtherProofs.PropertyP

/-- The reflected frame on the lower torus, stretched in the directions of the torus. -/
def stableField (z : ℂ) : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ :=
  LinearMap.prodMap LinearMap.id ((16 * axisSize (mirrorAxis z)) • LinearMap.id) ∘ₗ
    mirror (mirrorAxis z)

theorem stableField_apply (z : ℂ) (v : ℝ × ℂ) : stableField z v =
    ((mirror (mirrorAxis z) v).1, (16 * axisSize (mirrorAxis z)) • (mirror (mirrorAxis z) v).2) :=
  rfl

theorem injective_stableField (z : ℂ) : Injective (stableField z) := by
  have h1 : Injective (mirror (mirrorAxis z)) :=
    LeftInverse.injective (mirror_mirror (axisSize_pos z))
  have h2 : (16 * axisSize (mirrorAxis z)) ≠ 0 := (mul_pos (by norm_num) (axisSize_pos z)).ne'
  exact (injective_id.prodMap (smul_right_injective ℂ h2)).comp h1

theorem sum_smul_sheetBasis (c : Fin 3 → ℝ) : ∑ i, c i • sheetBasis i = (c 0, ⟨c 1, c 2⟩) := by
  simp [Fin.sum_univ_three, sheetBasis, Complex.ext_iff, Prod.ext_iff]

theorem sum_stableField (z : ℂ) :
    stableField z (∑ i, (stableField z (sheetBasis i)).1 • sheetBasis i) = (1, 0) := by
  have h1 : ∑ i, (stableField z (sheetBasis i)).1 • sheetBasis i =
      mirror (mirrorAxis z) (1, 0) := by
    rw [sum_smul_sheetBasis]
    simp only [stableField_apply]
    generalize mirrorAxis z = a
    have h : ∀ v : ℝ × ℂ, mirror a v =
        v - (2 * (a.1 * v.1 + (conj a.2 * v.2).re) / axisSize a) • a := fun v => rfl
    simp only [h]
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [sheetBasis] <;> ring
  rw [h1, stableField_apply, mirror_mirror (axisSize_pos z), smul_zero]

/-- Where the plane of the reflection contains the direction of the time. -/
theorem stableField_eq {z : ℂ} (h1 : |z.re| ≤ 3 / 8) (h2 : |z.im| ≤ 3 / 8)
    (hz : 1 / 64 < Complex.normSq z) (v : ℝ × ℂ) : stableField z v = lowerField z v := by
  have h3 : mirrorAxis z = (0, z) := by
    rw [mirrorAxis, holeOffset_eq h1 h2, smoothTransition.zero_of_nonpos (by linarith)]
  show _ = mirror (mirrorAxis z) (v.1, (16 * axisSize (mirrorAxis z)) • v.2)
  rw [stableField_apply, h3]
  have h : ∀ v : ℝ × ℂ, mirror (0, z) v =
      v - (2 * (0 * v.1 + (conj z * v.2).re) / axisSize (0, z)) • ((0 : ℝ), z) := fun v => rfl
  simp only [h]
  generalize axisSize (0, z) = s
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp <;> ring

theorem contDiff_mirrorAxis : ContDiff ℝ ∞ mirrorAxis := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
    exact contDiff_norm_sq ℝ
  exact (smoothTransition.contDiff.comp (contDiff_const.sub
    (contDiff_const.mul (hn.comp contDiff_holeOffset)))).prodMk contDiff_holeOffset

theorem contDiff_stableField (v : ℝ × ℂ) : ContDiff ℝ ∞ fun z => stableField z v := by
  have hn : ContDiff ℝ ∞ Complex.normSq := by
    rw [show (Complex.normSq : ℂ → ℝ) = fun z => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
    exact contDiff_norm_sq ℝ
  have h1 := contDiff_mirrorAxis
  have h2 : ContDiff ℝ ∞ fun z => axisSize (mirrorAxis z) :=
    ((contDiff_fst.comp h1).pow 2).add (hn.comp (contDiff_snd.comp h1))
  have h3 : ContDiff ℝ ∞ fun z => (conj (mirrorAxis z).2 * v.2).re :=
    Complex.reCLM.contDiff.comp ((Complex.conjCLE.contDiff.comp (contDiff_snd.comp h1)).mul
      contDiff_const)
  have h4 : ContDiff ℝ ∞ fun z => mirror (mirrorAxis z) v :=
    contDiff_const.sub (((contDiff_const.mul (((contDiff_fst.comp h1).mul contDiff_const).add
      h3)).div h2 fun z => (axisSize_pos z).ne').smul h1)
  exact (contDiff_fst.comp h4).prodMk ((contDiff_const.mul h2).smul (contDiff_snd.comp h4))

theorem stableField_add (z : ℂ) (m n : ℤ) : stableField (z + ⟨m, n⟩) = stableField z := by
  rw [stableField, stableField, mirrorAxis, mirrorAxis, holeOffset_add]

/-- The derivative of the gluing map of the two tori. -/
theorem fderiv_ringInversion {w : ℂ} (hw : w ∈ gluingRing) (hw' : 1 / 5 < max |w.re| |w.im|)
    (v : ℝ × ℂ) : (v.1, fderiv ℝ ringInversion w v.2) = stableField (ringInversion w) v := by
  have h0 := contDiffAt_ringInversion (Complex.normSq_pos.1 (normSq_pos_of_mem_gluingRing hw))
  have h1 : HasFDerivAt (ringInversion ∘ Prod.snd) _ ((0, w) : ℝ × ℂ) :=
    HasFDerivAt.comp (0, w) (h0.differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  have h2 : HasFDerivAt ringMap _ (0, w) := hasFDerivAt_fst.prodMk h1
  obtain ⟨h3, h4⟩ := abs_ringInversion_le hw hw'
  have h5 : 1 / 64 < Complex.normSq (ringInversion w) := by
    have := sq_max_le_normSq (ringInversion w)
    nlinarith [(ringInversion_mem hw).1]
  rw [stableField_eq h3 h4 h5, ← fderiv_ringMap hw hw' 0, h2.fderiv]
  rfl

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {R : Type*} [TopologicalSpace R] [ChartedSpace H R]
  {up low : ℂ → R}

/-- The derivatives of the coordinates of a torus at the points of a fibre. -/
theorem IsHoledTorus.mfderiv_add {p : ℂ → R} (hp : IsHoledTorus J p) {z : ℂ} (hz : z ∈ holedPlane)
    (m n : ℤ) (v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) J p (z + ⟨m, n⟩) v : E) = mfderiv 𝓘(ℝ, ℂ) J p z v := by
  have h1 : p =ᶠ[𝓝 z] fun z => p (z + ⟨m, n⟩) := by
    filter_upwards [isOpen_holedPlane.mem_nhds hz] with w hw
    exact (hp.add_eq hw m n).symm
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => z + ⟨m, n⟩) z
      (ContinuousLinearMap.id ℝ ℂ) := ((hasFDerivAt_id z).add_const _).hasMFDerivAt
  have h3 := ((hp.isLocalDiffeomorphAt _ (add_mem_holedPlane hz m n)).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp z h2
  rw [h1.mfderiv_eq]
  exact (congrArg (fun L : ℂ →L[ℝ] E => L v) h3.mfderiv).symm

/-- The derivatives of the coordinates of the two tori. -/
theorem IsDoubleTorus.mfderiv_up (h : IsDoubleTorus J up low) {w : ℂ} (hw : w ∈ gluingRing)
    (hw' : 1 / 5 < max |w.re| |w.im|) (v : ℝ × ℂ) : (mfderiv 𝓘(ℝ, ℂ) J up w v.2 : E) =
      mfderiv 𝓘(ℝ, ℂ) J low (ringInversion w) (stableField (ringInversion w) v).2 := by
  have h1 : up =ᶠ[𝓝 w] low ∘ ringInversion := by
    filter_upwards [isOpen_gluingRing.mem_nhds hw] with z hz using h.up_eq hz
  have h0 := contDiffAt_ringInversion (Complex.normSq_pos.1 (normSq_pos_of_mem_gluingRing hw))
  have h2 := ((h.isHoledTorus_low.isLocalDiffeomorphAt _ (gluingRing_subset_holedPlane
    (ringInversion_mem hw))).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp w
      (h0.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  rw [h1.mfderiv_eq, ← fderiv_ringInversion hw hw' v]
  exact congrArg (fun L : ℂ →L[ℝ] E => L v.2) h2.mfderiv

variable [IsManifold J ∞ R]

/-- A field in coordinates. -/
theorem contMDiffOn_mfderiv {p : ℂ → R} {S : Set ℂ} (hS : IsOpen S)
    (hp : ContMDiffOn 𝓘(ℝ, ℂ) J ∞ p S) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) :
    ContMDiffOn 𝓘(ℝ, ℂ) J.tangent ∞
      (fun z => (⟨p z, mfderiv 𝓘(ℝ, ℂ) J p z (v z)⟩ : TangentBundle J R)) S := by
  have : IsManifold J 1 R := IsManifold.of_le (n := ∞) (by simp)
  have h1 := hp.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS.uniqueMDiffOn
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ).tangent ∞ fun z : ℂ =>
      (⟨z, v z⟩ : TangentBundle 𝓘(ℝ, ℂ) ℂ) := contMDiff_vectorSpace_iff_contDiff.2 hv
  refine (h1.comp h2.contMDiffOn fun p hp => hp).congr fun z hz => ?_
  show _ = (⟨p z, mfderivWithin 𝓘(ℝ, ℂ) J p S z (v z)⟩ : TangentBundle J R)
  rw [mfderivWithin_of_isOpen hS hz]

/-- A frame of the sum of a trivial line and the tangent space, from an isomorphism with a product
which takes the normal to the first vector. -/
theorem isStableFrame_of_equiv {n : Fin 3 → R → ℝ} {u : Fin 3 → (r : R) → TangentSpace J r}
    (hn : ∀ i, ContMDiff J 𝓘(ℝ) ∞ (n i))
    (hu : ∀ i, ContMDiff J J.tangent ∞ fun r => (⟨r, u i r⟩ : TangentBundle J R))
    (hT : ∀ r, ∃ T : ℝ × ℂ →ₗ[ℝ] ℝ × TangentSpace J r, Bijective T ∧
      (∀ i, T (sheetBasis i) = (n i r, u i r)) ∧ T (∑ i, n i r • sheetBasis i) = (1, 0)) :
    IsStableFrame J n u := by
  have key : ∀ r, ∃ T : ℝ × ℂ →ₗ[ℝ] ℝ × TangentSpace J r, Bijective T ∧
      (∀ c : Fin 3 → ℝ, T (∑ i, c i • sheetBasis i) = (∑ i, c i * n i r, ∑ i, c i • u i r)) ∧
        T (∑ i, n i r • sheetBasis i) = (1, 0) := fun r => by
    obtain ⟨T, h1, h2, h3⟩ := hT r
    refine ⟨T, h1, fun c => ?_, h3⟩
    simp only [map_sum, map_smul, h2]
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])
  refine ⟨hn, hu, fun r => ?_, fun r => ?_, fun r c h4 h5 => ?_, fun r v => ?_⟩ <;>
    obtain ⟨T, h1, h2, h3⟩ := key r
  · exact (congrArg Prod.fst ((h2 _).symm.trans h3))
  · exact (congrArg Prod.snd ((h2 _).symm.trans h3))
  · have h6 : ∑ i, c i • sheetBasis i = 0 := h1.1 ((h2 c).trans ((Prod.ext h4 h5).trans
      (map_zero T).symm))
    exact funext (Fintype.linearIndependent_iff.1 linearIndependent_sheetBasis c h6)
  · obtain ⟨x, hx⟩ := h1.2 (0, v)
    refine ⟨![x.1, x.2.re, x.2.im], (congrArg Prod.snd ((h2 _).symm.trans ?_)).trans
      (rfl : (((0, v) : ℝ × TangentSpace J r)).2 = v)⟩
    rw [← hx, sum_smul_sheetBasis]
    rfl

/-- **The stable frame of a double torus**, standard on the upper torus off squares about the
holes. -/
theorem IsDoubleTorus.exists_isStableFrame (h : IsDoubleTorus J up low) :
    ∃ (n : Fin 3 → R → ℝ) (u : Fin 3 → (r : R) → TangentSpace J r), IsStableFrame J n u ∧
      ∀ z ∈ widePlane, ∀ i, n i (up z) = (sheetBasis i).1 ∧
        u i (up z) = mfderiv 𝓘(ℝ, ℂ) J up z (sheetBasis i).2 := by
  have hup : ContMDiffOn 𝓘(ℝ, ℂ) J ∞ up widePlane := fun z hz =>
    (h.isHoledTorus_up.isLocalDiffeomorphAt z (widePlane_subset hz)).contMDiffAt.contMDiffWithinAt
  have hlow : ContMDiffOn 𝓘(ℝ, ℂ) J ∞ low holedPlane := fun z hz =>
    (h.isHoledTorus_low.isLocalDiffeomorphAt z hz).contMDiffAt.contMDiffWithinAt
  have h1 : ∀ i, ∃ n : R → ℝ, ContMDiff J 𝓘(ℝ) ∞ n ∧ (∀ z ∈ widePlane, n (up z) = (sheetBasis i).1)
      ∧ ∀ z ∈ holedPlane, n (low z) = (stableField z (sheetBasis i)).1 := fun i => by
    refine h.exists_map contMDiffOn_const (fun _ _ _ _ => rfl)
      (contDiff_fst.comp (contDiff_stableField _)).contMDiff.contMDiffOn
      (fun z _ m n => by rw [stableField_add]) fun w hw hw' => ?_
    exact (Prod.ext_iff.1 (fderiv_ringInversion hw hw' (sheetBasis i))).1
  have h2 : ∀ {r r' : R} {a b : E}, r = r' → a = b →
      (⟨r, a⟩ : TangentBundle J R) = ⟨r', b⟩ := by
    rintro r _ a _ rfl rfl
    rfl
  have h3 : ∀ i, ∃ f : R → TangentBundle J R, ContMDiff J J.tangent ∞ f ∧
      (∀ z ∈ widePlane, f (up z) = ⟨up z, mfderiv 𝓘(ℝ, ℂ) J up z (sheetBasis i).2⟩) ∧
      ∀ z ∈ holedPlane, f (low z) =
        ⟨low z, mfderiv 𝓘(ℝ, ℂ) J low z (stableField z (sheetBasis i)).2⟩ := fun i => by
    refine h.exists_map (contMDiffOn_mfderiv isOpen_widePlane hup contDiff_const)
      (fun z hz m n => h2 (h.isHoledTorus_up.add_eq (widePlane_subset hz) m n)
        (h.isHoledTorus_up.mfderiv_add (widePlane_subset hz) m n _))
      (contMDiffOn_mfderiv isOpen_holedPlane hlow
        (contDiff_snd.comp (contDiff_stableField (sheetBasis i))))
      (fun z hz m n => h2 (h.isHoledTorus_low.add_eq hz m n) ?_)
      fun w hw hw' => h2 (h.up_eq hw) (h.mfderiv_up hw hw' _)
    rw [stableField_add]
    exact h.isHoledTorus_low.mfderiv_add hz m n _
  choose n hn1 hn2 hn3 using h1
  choose f hf1 hf2 hf3 using h3
  let u : Fin 3 → (r : R) → TangentSpace J r := fun i r => ((f i r).2 : E)
  have hu1 : ∀ i, ∀ z ∈ widePlane, (u i (up z) : E) = mfderiv 𝓘(ℝ, ℂ) J up z (sheetBasis i).2 :=
    fun i z hz => by
      show ((f i (up z)).2 : E) = _
      rw [hf2 i z hz]
  have hu2 : ∀ i, ∀ z ∈ holedPlane, (u i (low z) : E) =
      mfderiv 𝓘(ℝ, ℂ) J low z (stableField z (sheetBasis i)).2 := fun i z hz => by
    show ((f i (low z)).2 : E) = _
    rw [hf3 i z hz]
  have hu : ∀ i r, f i r = ⟨r, u i r⟩ := fun i r => by
    rcases h.exists_eq_or r with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact (hf2 i z hz).trans (h2 rfl (hu1 i z hz).symm)
    · exact (hf3 i z hz).trans (h2 rfl (hu2 i z hz).symm)
  refine ⟨n, u, isStableFrame_of_equiv hn1 (fun i => (hf1 i).congr fun r => (hu i r).symm)
    fun r => ?_, fun z hz i => ⟨hn2 i z hz, hu1 i z hz⟩⟩
  rcases h.exists_eq_or r with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
  · have hb := ((h.isHoledTorus_up.isLocalDiffeomorphAt z
      (widePlane_subset hz)).mfderivToContinuousLinearEquiv (by simp)).bijective
    refine ⟨LinearMap.prodMap LinearMap.id (mfderiv 𝓘(ℝ, ℂ) J up z).toLinearMap,
      bijective_id.prodMap hb, fun i => ?_, ?_⟩
    · exact Prod.ext (hn2 i z hz).symm (hu1 i z hz).symm
    · simp only [hn2 _ z hz]
      have h4 : ∑ i, (sheetBasis i).1 • sheetBasis i = (1, 0) := by
        rw [sum_smul_sheetBasis]
        exact Prod.ext rfl (Complex.ext rfl rfl)
      exact (congrArg (LinearMap.prodMap LinearMap.id (mfderiv 𝓘(ℝ, ℂ) J up z).toLinearMap)
        h4).trans (Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, ℂ) J up z)))
  · have hb := ((h.isHoledTorus_low.isLocalDiffeomorphAt z
      hz).mfderivToContinuousLinearEquiv (by simp)).bijective
    refine ⟨LinearMap.prodMap LinearMap.id (mfderiv 𝓘(ℝ, ℂ) J low z).toLinearMap ∘ₗ stableField z,
      (bijective_id.prodMap hb).comp ⟨injective_stableField z,
        LinearMap.injective_iff_surjective.1 (injective_stableField z)⟩, fun i => ?_, ?_⟩
    · exact Prod.ext (hn3 i z hz).symm (hu2 i z hz).symm
    · simp only [hn3 _ z hz]
      exact (congrArg (LinearMap.prodMap LinearMap.id (mfderiv 𝓘(ℝ, ℂ) J low z).toLinearMap)
        (sum_stableField z)).trans (Prod.ext rfl (map_zero (mfderiv 𝓘(ℝ, ℂ) J low z)))

end Surface

end FurtherProofs.PropertyP
