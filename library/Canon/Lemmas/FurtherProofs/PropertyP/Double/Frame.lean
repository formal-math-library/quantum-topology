/-
A frame of the double of a framed three-manifold.
-/
import Canon.Lemmas.Manifold.FrameIdentification.Embedding
import Canon.Lemmas.FurtherProofs.PropertyP.Double.FramePath
import Canon.Lemmas.FurtherProofs.PropertyP.Double.Sheets
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The frame of a double

Let `e` be a frame of a three-manifold, and let the points `(x, t)` with `t ^ 2 = φ x` form a
double.  At such a point the vectors `t e i + (dφ × e) i / 2`, with the vector product of the frame,
are the images of the fields of a frame of the double.  On the upper sheet it is joined to the
frame `e` by a path of frames.

## Main results

* `Manifold.RegularZero.exists_frame`
* `Manifold.RegularZero.carriesFrame_of_height_pos`
* `FurtherProofs.PropertyP.IsFold.exists_frame`
-/

noncomputable section

open Set Filter Topology Bundle Manifold FurtherProofs.PropertyP
open scoped Manifold ContDiff

namespace Manifold.RegularZero

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {φ : N → ℝ} (H : RegularZero 3 φ)

/-- A vector that is a multiple of its product with another one. -/
private theorem eq_zero_of_cross_of_ne {t : ℝ} {c d : Fin 3 → ℝ} (ht : t ≠ 0)
    (h1 : ∀ i, t * c i = c (i + 1) * d (i + 2) - c (i + 2) * d (i + 1)) : c = 0 := by
  have e0 : t * c 0 = c 1 * d 2 - c 2 * d 1 := h1 0
  have e1 : t * c 1 = c 2 * d 0 - c 0 * d 2 := h1 1
  have e2 : t * c 2 = c 0 * d 1 - c 1 * d 0 := h1 2
  refine dotProduct_self_eq_zero.1 (?_ : ∑ i, c i * c i = 0)
  refine (mul_eq_zero.1 (?_ : t * ∑ i, c i * c i = 0)).resolve_left ht
  simp only [Fin.sum_univ_three]
  linear_combination c 0 * e0 + c 1 * e1 + c 2 * e2

/-- A vector that is a multiple of its product with another one, to which it is orthogonal. -/
private theorem eq_zero_of_cross {t : ℝ} {c d : Fin 3 → ℝ} (hd : t = 0 → d ≠ 0)
    (h0 : ∑ i, c i * d i = 0) (h1 : ∀ i, t * c i = c (i + 1) * d (i + 2) - c (i + 2) * d (i + 1)) :
    c = 0 := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine dotProduct_self_eq_zero.1 (?_ : ∑ i, c i * c i = 0)
    refine (mul_eq_zero.1 (?_ : (∑ i, c i * c i) * (∑ i, d i * d i) = 0)).resolve_right fun h3 =>
      hd rfl (dotProduct_self_eq_zero.1 h3)
    have e0 : 0 * c 0 = c 1 * d 2 - c 2 * d 1 := h1 0
    have e1 : 0 * c 1 = c 2 * d 0 - c 0 * d 2 := h1 1
    have e2 : 0 * c 2 = c 0 * d 1 - c 1 * d 0 := h1 2
    simp only [zero_mul] at e0 e1 e2
    simp only [Fin.sum_univ_three] at h0 ⊢
    linear_combination (c 0 * d 0 + c 1 * d 1 + c 2 * d 2) * h0 -
      (c 1 * d 2 - c 2 * d 1) * e0 - (c 2 * d 0 - c 0 * d 2) * e1 -
      (c 0 * d 1 - c 1 * d 0) * e2
  · exact eq_zero_of_cross_of_ne ht h1

/-- A relation between the vectors `κ u i + μ (d × u) i / 2` in terms of coordinates. -/
private theorem cross_of_sum_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {u : Fin 3 → V}
    (hu : LinearIndependent ℝ u) {c d : Fin 3 → ℝ} {κ μ : ℝ}
    (h : ∑ i, c i • (κ • u i + μ • ((d (i + 2) / 2) • u (i + 1) - (d (i + 1) / 2) • u (i + 2))) = 0)
    (i : Fin 3) :
    2 * κ * c i = c (i + 1) * (μ * d (i + 2)) - c (i + 2) * (μ * d (i + 1)) := by
  have h2 := Fintype.linearIndependent_iff.1 hu (fun i => κ * c i -
    μ * (c (i + 1) * d (i + 2) - c (i + 2) * d (i + 1)) / 2) (by
      rw [← h, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, zero_add]
      module) i
  linear_combination 2 * h2

/-- The images in the manifold of the fields of the frame of the double. -/
def frameImage (e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x) (i : Fin 3) (p : H.Double) :
    TangentSpace (𝓡 3) (H.proj p) :=
  H.height p • e i (H.proj p) +
    ((mvfderiv (𝓡 3) φ (H.proj p) (e (i + 2) (H.proj p)) / 2) • e (i + 1) (H.proj p) -
      (mvfderiv (𝓡 3) φ (H.proj p) (e (i + 1) (H.proj p)) / 2) • e (i + 2) (H.proj p))

/-- **The double of a framed three-manifold is framed.** -/
theorem exists_frame {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ F : Fin 3 → (p : H.Double) → TangentSpace (𝓡 3) p,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ ∧ ∀ i p,
        mfderiv (𝓡 3) (𝓡 3) H.proj p (F i p) = H.frameImage e i p := by
  let d : Fin 3 → N → ℝ := fun i x => mvfderiv (𝓡 3) φ x (e i x)
  have hs : ∀ i, ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, e i x⟩ : TangentBundle (𝓡 3) N) := fun i =>
    contMDiffOn_univ.1 (he.contMDiffOn i)
  have hd : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (d i) := fun i => contMDiffOn_univ.1
    (contMDiffOn_mfderiv_apply_field H.contMDiff (he.contMDiffOn i))
  choose F hF hFp using fun i => H.exists_field (hs i)
    ((((hd (i + 2)).div_const 2).smul_section (hs (i + 1))).sub_section
      (((hd (i + 1)).div_const 2).smul_section (hs (i + 2)))) fun x => by
        have h1 : ∀ (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (u v : EuclideanSpace ℝ (Fin 3)),
            L ((L v / 2) • u - (L u / 2) • v) = 0 := fun L u v => by
          rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          ring
        exact h1 (mvfderiv (𝓡 3) φ x) (e (i + 1) x) (e (i + 2) x)
  have hli : ∀ p, LinearIndependent ℝ fun i => F i p := fun p => by
    have key : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
        (L D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (u v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (t : ℝ),
        LinearIndependent ℝ u → (t = 0 → (fun i => D (u i)) ≠ 0) →
        (∀ i, A (v i) = t • u i + ((D (u (i + 2)) / 2) • u (i + 1) -
          (D (u (i + 1)) / 2) • u (i + 2)) ∧ L (v i) = D (u i) / 2) →
        LinearIndependent ℝ v := by
      intro A L D u v t hu hD hv
      refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (eq_zero_of_cross
        (t := 2 * t) (d := fun i => 1 * D (u i)) (fun h0 => ?_) ?_
        (cross_of_sum_eq_zero hu (d := fun i => D (u i)) (μ := 1) ?_))
      · simp only [one_mul]
        exact hD (by linarith)
      · have h1 := congrArg L hc
        rw [map_sum, map_zero, Fin.sum_univ_three] at h1
        simp only [map_smul, (hv _).2, smul_eq_mul] at h1
        rw [Fin.sum_univ_three]
        linear_combination 2 * h1
      · have h1 := congrArg A hc
        rw [map_sum, map_zero] at h1
        simp only [map_smul, (hv _).1] at h1
        simpa only [one_smul] using h1
    refine key (mfderiv (𝓡 3) (𝓡 3) H.proj p) (mvfderiv (𝓡 3) H.height p)
      (mvfderiv (𝓡 3) φ (H.proj p)) (fun i => e i (H.proj p)) (fun i => F i p) (H.height p)
      (he.linearIndependent (mem_univ _)) (fun h0 h1 => ?_) fun i => hFp i p
    refine H.mvfderiv_ne_zero (H.proj p) ?_ ?_
    · rw [← H.height_sq, h0]
      ring
    · exact ContinuousLinearMap.coe_injective (LinearMap.ext_on_range
        (eq_top_iff.2 (he.generating (mem_univ (H.proj p)))) fun i => congrFun h1 i)
  refine ⟨F, ⟨fun {p} _ => hli p, fun {p} _ => ?_, fun i => (hF i).contMDiffOn⟩,
    fun i p => (hFp i p).1⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 3) p) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
  exact ((hli p).span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin]; exact (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).ge

variable {H}
  {e : Fin 3 → (x : N) → TangentSpace (𝓡 3) x} {F : Fin 3 → (p : H.Double) → TangentSpace (𝓡 3) p}

/-- **The frame on the upper sheet.**  A map to the sheet where the height is positive carries the
frames over that of the manifold to the frame of the double, up to a path. -/
theorem carriesFrame_of_height_pos (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
    (hFp : ∀ i p, mfderiv (𝓡 3) (𝓡 3) H.proj p (F i p) = H.frameImage e i p)
    {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
    [IsManifold (𝓡 3) ∞ W] {f : Fin 3 → (w : W) → TangentSpace (𝓡 3) w}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) {g : W → H.Double}
    (hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g) (hpos : ∀ w, 0 < H.height (g w))
    (hgf : ∀ i w, mfderiv (𝓡 3) (𝓡 3) (H.proj ∘ g) w (f i w) = e i (H.proj (g w))) :
    CarriesFrame g f F := by
  refine .of_segment hf hF hg fun w t ht c hc => ?_
  have key : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (d : Fin 3 → ℝ)
      (u v z : Fin 3 → EuclideanSpace ℝ (Fin 3)) (k : ℝ), LinearIndependent ℝ u → 0 < k →
      (∀ i, A (v i) = k • u i + ((d (i + 2) / 2) • u (i + 1) - (d (i + 1) / 2) • u (i + 2))) →
      (∀ i, A (z i) = u i) → ∑ i, c i • ((1 - t) • v i + t • z i) = 0 → c = 0 := by
    intro A d u v z k hu hk hv hz h0
    have h1 : 0 < (1 - t) * k + t := by
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · simpa using hk
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) hk.le) h1
    refine eq_zero_of_cross_of_ne (d := fun i => (1 - t) * d i) (mul_pos two_pos h1).ne'
      (cross_of_sum_eq_zero hu (d := d) ?_)
    have h2 := congrArg A h0
    rw [map_sum, map_zero] at h2
    simp only [map_smul, map_add, hv, hz] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by module
  refine key (mfderiv (𝓡 3) (𝓡 3) H.proj (g w))
    (fun i => mvfderiv (𝓡 3) φ (H.proj (g w)) (e i (H.proj (g w)))) (fun i => e i (H.proj (g w)))
    (fun i => F i (g w)) (fun i => mfderiv (𝓡 3) (𝓡 3) g w (f i w)) (H.height (g w))
    (he.linearIndependent (mem_univ _)) (hpos w) (fun i => hFp i (g w)) (fun i => ?_) hc
  rw [← hgf]
  exact (mfderiv_comp_apply w (H.contMDiff_proj.mdifferentiableAt (by simp) :
    MDifferentiableAt (𝓡 3) (𝓡 3) H.proj (g w)) (hg.mdifferentiableAt (by simp)) (f i w)).symm

end Manifold.RegularZero

namespace FurtherProofs.PropertyP.IsFold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} {r : ℝ} (H : IsFold 3 E r)

/-- **The double of a framed three-manifold.** -/
theorem exists_frame {f : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ F : Fin 3 → (p : H.Double) → TangentSpace (𝓡 3) p,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ ∧
      ∀ {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) W]
        [IsManifold (𝓡 3) ∞ W] {f' : Fin 3 → (w : W) → TangentSpace (𝓡 3) w}
        {ψ : ℝ × W → N} (h : ∀ w, |Complex.arg (-E (ψ (1, w)))| < r),
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f' univ →
        ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ ψ →
        (∀ t w, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun w => ψ (t, w)) w)) →
        (∀ i w, mfderiv (𝓡 3) (𝓡 3) (fun w => ψ (0, w)) w (f' i w) = f i (ψ (0, w))) →
        CarriesFrame (H.lift h) f' F := by
  obtain ⟨F, hF, hFp⟩ := H.regularZero.exists_frame hf
  refine ⟨F, hF, fun {W} _ _ _ f' ψ h hf' hψ hinj h0 => ?_⟩
  have hψ1 : ContMDiff (𝓡 3) (𝓡 3) ∞ fun w => ψ (1, w) :=
    hψ.comp (contMDiff_const.prodMk contMDiff_id)
  have hbij : ∀ w, Function.Bijective (mfderiv (𝓡 3) (𝓡 3) (fun w => ψ (1, w)) w) := fun w => by
    let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (fun w => ψ (1, w)) w
    exact ⟨hinj 1 w, LinearMap.injective_iff_surjective (f := A.toLinearMap).1 (hinj 1 w)⟩
  have hpull : ∀ i w, mfderiv (𝓡 3) (𝓡 3) (fun w => ψ (1, w)) w
      (VectorField.mpullback (𝓡 3) (𝓡 3) (fun w => ψ (1, w)) (f i) w) = f i (ψ (1, w)) :=
    fun i w => mfderiv_mpullback_of_bijective (hbij w) (f i)
  have hf'' := isLocalFrameOn_mpullback_of_bijective hf hψ1 hbij
  have h1 : CarriesFrame id f' fun i => VectorField.mpullback (𝓡 3) (𝓡 3) (fun w => ψ (1, w))
      (f i) := by
    obtain ⟨B, hB, hB', hB0, hB1⟩ := CarriesFrame.of_isotopy hf' hf hψ h0 hinj
    refine ⟨B, hB, hB', hB0, fun i w => hinj 1 w ?_⟩
    rw [mfderiv_id, map_sum]
    refine (hB1 i w).trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [map_smul]
    exact congrArg _ (hpull j w).symm
  refine CarriesFrame.comp (Manifold.RegularZero.carriesFrame_of_height_pos hf hF hFp hf''
    (H.contMDiff_lift h hψ1) (H.height_lift_pos h) hpull) h1 (H.contMDiff_lift h hψ1) contMDiff_id

end FurtherProofs.PropertyP.IsFold
