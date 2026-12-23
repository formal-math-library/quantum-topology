/-
The neck around a fibre of a map of a framed three-manifold to the circle.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SurfaceNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Necks around fibres

Let `J` be a collar of the fibre over `1` of a map `E` to the circle.  In the metric of a frame of
the three-manifold the unit normal of the fibre and the projections of the fields to its tangent
planes form a stable frame of the surface.  So the fibre has a neck.

## Main definitions

* `FurtherProofs.PropertyP.collarField`: the fields of a frame in the coordinates of a collar.
* `FurtherProofs.PropertyP.collarNormal`, `FurtherProofs.PropertyP.collarTangent`: the stable
  frame.
* `FurtherProofs.PropertyP.IsCollar.neck`: the neck.
-/

open scoped Manifold ContDiff
open Set Manifold VectorField AlgebraicTopology

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  (J : S × ℝ → N) (f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y)

/-- The fields of the frame along the fibre, in the coordinates of the collar. -/
def collarField (i : Fin 3) (s : S) : EuclideanSpace ℝ (Fin 2) × ℝ :=
  mpullback ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (f i) (s, 0)

/-- The length of the differential of the angle, in the metric of the frame. -/
def collarLength (s : S) : ℝ := √(∑ i, (collarField J f i s).2 ^ 2)

/-- The normal parts of the fields. -/
def collarNormal (i : Fin 3) (s : S) : ℝ := (collarField J f i s).2 / collarLength J f s

/-- The tangent parts of the fields. -/
def collarTangent (i : Fin 3) (s : S) : TangentSpace (𝓡 2) s :=
  ((collarField J f i s).1 - collarNormal J f i s • ∑ k, collarNormal J f k s •
    (collarField J f k s).1 : EuclideanSpace ℝ (Fin 2))

namespace IsCollar

variable {J f} {a b E : N → ℂ} {ρ : ℝ} (hJ : IsCollar E J ρ)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)

include hJ

omit [IsManifold (𝓡 3) ∞ N] in
/-- The collar is regular along the fibre. -/
theorem isInvertible_mfderiv (s : S) :
    (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0)).IsInvertible :=
  ⟨(hJ.isLocalDiffeomorphAt s 0 ⟨neg_lt_zero.2 hJ.pos, hJ.pos⟩).mfderivToContinuousLinearEquiv
    (by simp), rfl⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- The fields of the frame are the images of those in the coordinates. -/
theorem mfderiv_collarField (i : Fin 3) (s : S) :
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0) (collarField J f i s) = f i (J (s, 0)) := by
  rw [collarField, mpullback_apply]
  exact (hJ.isInvertible_mfderiv s).self_apply_inverse _

include hf

/-- The fields in the coordinates are independent. -/
theorem eq_zero_of_collarField (s : S) {c : Fin 3 → ℝ} (h : ∑ i, c i • collarField J f i s = 0) :
    c = 0 := by
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0)
  have h1 : ∀ i, D (collarField J f i s) = f i (J (s, 0)) := fun i => hJ.mfderiv_collarField i s
  have h2 : ∑ i, c i • D (collarField J f i s) = 0 := by
    rw [← map_zero D, ← h, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul D _ _).symm
  simp only [h1] at h2
  exact funext (Fintype.linearIndependent_iff.1 (hf.linearIndependent (mem_univ _)) c h2)

/-- The fields in the coordinates generate. -/
theorem exists_sum_collarField (s : S) (v : EuclideanSpace ℝ (Fin 2) × ℝ) :
    ∃ c : Fin 3 → ℝ, ∑ i, c i • collarField J f i s = v := by
  let D : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) J (s, 0)
  have h1 : ∀ i, D (collarField J f i s) = f i (J (s, 0)) := fun i => hJ.mfderiv_collarField i s
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (hf.generating (mem_univ (J (s, 0))) (Submodule.mem_top (x := D v)))
  refine ⟨c, (hJ.isInvertible_mfderiv s).injective (Eq.trans ?_ hc)⟩
  exact (map_sum D _ _).trans (Finset.sum_congr rfl fun i _ =>
    (map_smul D _ _).trans (congrArg (c i • ·) (h1 i)))

/-- The differential of the angle does not vanish. -/
theorem collarLength_pos (s : S) : 0 < collarLength J f s := by
  refine Real.sqrt_pos.2 ((Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne' fun h => ?_)
  obtain ⟨c, hc⟩ := hJ.exists_sum_collarField hf s (0, 1)
  have h1 := congrArg Prod.snd hc
  rw [Prod.snd_sum] at h1
  refine zero_ne_one ((Finset.sum_eq_zero fun i _ => ?_).symm.trans h1)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  rw [Prod.smul_snd, pow_eq_zero_iff two_ne_zero |>.1 h2, smul_zero]

/-- The second coordinates are multiples of the normal parts. -/
theorem collarField_snd (i : Fin 3) (s : S) :
    (collarField J f i s).2 = collarLength J f s * collarNormal J f i s :=
  (mul_div_cancel₀ _ (hJ.collarLength_pos hf s).ne').symm

/-- The fields in the coordinates are smooth along the fibre. -/
theorem contMDiff_collarField [IsManifold (𝓡 2) ∞ S] (i : Fin 3) :
    ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun s => (⟨s, (collarField J f i s).1⟩ : TangentBundle (𝓡 2) S)) ∧
      ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => (collarField J f i s).2 := by
  have h1 : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞ fun s =>
      (⟨(s, 0), collarField J f i s⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (S × ℝ)) := fun s =>
    ContMDiffAt.comp s (ContMDiffAt.mpullback_vectorField_preimage (n := ∞)
      ((contMDiffOn_univ.1 (hf.contMDiffOn i)) (J (s, 0))) (hJ.contMDiff (s, 0))
      (hJ.isInvertible_mfderiv s) le_rfl) (contMDiffAt_id.prodMk contMDiffAt_const)
  have h2 := contMDiff_equivTangentBundleProd.comp h1
  exact ⟨contMDiff_fst.comp h2,
    (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp (contMDiff_snd.comp h2)⟩

/-- **The stable frame of a fibre.** -/
theorem isStableFrame [IsManifold (𝓡 2) ∞ S] :
    IsStableFrame (𝓡 2) (collarNormal J f) (collarTangent J f) := by
  have hpos := hJ.collarLength_pos hf
  have hn : ∀ i, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ (collarNormal J f i) := fun i => by
    have h1 : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => ∑ i, (collarField J f i s).2 ^ 2 :=
      ContMDiff.sum fun k _ => (hJ.contMDiff_collarField hf k).2.pow 2
    intro s
    exact ((hJ.contMDiff_collarField hf i).2 s).div₀ ((contDiffAt_id.sqrt
      (Real.sqrt_pos.1 (hpos s)).ne').contMDiffAt.comp s (h1 s)) (hpos s).ne'
  have h1 : ∀ s, ∑ i, collarNormal J f i s * collarNormal J f i s = 1 := fun s => by
    have h2 : ∀ i, collarNormal J f i s * collarNormal J f i s =
        (collarField J f i s).2 ^ 2 / collarLength J f s ^ 2 := fun i => by
      rw [collarNormal, div_mul_div_comm, sq, sq]
    simp only [h2, ← Finset.sum_div]
    rw [collarLength, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact div_self (Real.sqrt_pos.1 (hpos s)).ne'
  let u : Fin 3 → S → EuclideanSpace ℝ (Fin 2) := fun i s => (collarField J f i s).1
  let m : S → EuclideanSpace ℝ (Fin 2) := fun s => ∑ k, collarNormal J f k s • u k s
  have hsum : ∀ s (c : Fin 3 → ℝ), (∑ i, c i • collarTangent J f i s : EuclideanSpace ℝ (Fin 2)) =
      ∑ i, c i • u i s - (∑ i, c i * collarNormal J f i s) • m s := fun s c => by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul, ← smul_sub]; rfl
  have hfield : ∀ s (c : Fin 3 → ℝ), ∑ i, c i • collarField J f i s =
      (∑ i, c i • u i s, collarLength J f s * ∑ i, c i * collarNormal J f i s) := fun s c => by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sum]
      rfl
    · rw [Prod.snd_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (Finset.mul_sum _ _ _).symm
      rw [Prod.smul_snd, hJ.collarField_snd hf, smul_eq_mul, mul_left_comm]
  refine ⟨hn, fun i => ?_, h1, fun s => ?_, fun s c h0 h2 => ?_, fun s v => ?_⟩
  · have h2 : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        fun s => (⟨s, m s⟩ : TangentBundle (𝓡 2) S) := ContMDiff.sum_section fun k _ =>
      (hn k).smul_section (hJ.contMDiff_collarField hf k).1
    exact (hJ.contMDiff_collarField hf i).1.sub_section ((hn i).smul_section h2)
  · refine (hsum s fun i => collarNormal J f i s).trans ?_
    rw [h1, one_smul]
    exact sub_self _
  · refine hJ.eq_zero_of_collarField hf s ((hfield s c).trans ?_)
    have h3 := (hsum s c).symm.trans h2
    rw [h0, zero_smul, sub_zero] at h3
    rw [h0, h3, mul_zero]
    rfl
  · obtain ⟨c, hc⟩ := hJ.exists_sum_collarField hf s (v, 0)
    rw [hfield] at hc
    refine ⟨c, (hsum s c).trans ?_⟩
    rw [(mul_eq_zero.1 (congrArg Prod.snd hc)).resolve_left (hpos s).ne', zero_smul, sub_zero]
    exact congrArg Prod.fst hc

/-- **The neck around a fibre** of a map of a framed three-manifold to the circle. -/
def neck [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    (ha : IsCircleMap a) (hb : IsCircleMap b) (h : ∃ (o : Manifold.Orientation (𝓡 2) S) (u : S → ℂ)
      (m : ℤ), ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ u ∧ (∀ s, ‖u s‖ = 1) ∧ Odd m ∧
        circlePairing o u (fun s => b (J (s, 0))) = m) : SurfaceNeck where
  carrier := S
  normal := collarNormal J f
  tangent := collarTangent J f
  isStableFrame := hJ.isStableFrame hf
  left s := a (J (s, 0))
  right s := b (J (s, 0))
  contMDiff_left := ha.contMDiff.comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  contMDiff_right := hb.contMDiff.comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
  norm_left _ := ha.norm_eq_one _
  norm_right _ := hb.norm_eq_one _
  exists_odd := h

end FurtherProofs.PropertyP.IsCollar
