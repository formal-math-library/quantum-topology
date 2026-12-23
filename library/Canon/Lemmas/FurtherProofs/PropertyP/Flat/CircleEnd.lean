/-
Parallel frames for actions of the circle on torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.InvariantFrame

/-!
# Parallel frames on torus ends

If the line moves a torus end along one coordinate, then the parallel frame differs there from the
frame of the manifold by a rotation which does not depend on the time.

## Main definition

* `FurtherProofs.PropertyP.TorusEnd.field`: the coordinate fields of a torus end.

## Main result

* `FurtherProofs.PropertyP.TorusEnd.IsCircleEnd.exists_frameMatrix_eq`: the rotation.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

namespace TorusEnd

variable (Φ : TorusEnd e G)

/-- The coordinate fields, divided by their lengths. -/
def field (z : ℝ × (Fin 3 → ℝ)) (i : Fin 4) : TangentSpace I (Φ.toFun z) :=
  ∑ j, Φ.turn z.2 i j • e j (Φ.toFun z)

theorem mdifferentiableAt_toFun {z : ℝ × (Fin 3 → ℝ)} (hz : 0 < z.1) :
    MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun z :=
  (Φ.contMDiffOn_toFun.contMDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds hz)
    ).mdifferentiableAt (by simp)

/-- The frame of the manifold from the coordinate fields. -/
theorem sum_turn_smul_field (z : ℝ × (Fin 3 → ℝ)) (j : Fin 4) :
    ∑ i, Φ.turn z.2 i j • Φ.field z i = e j (Φ.toFun z) := by
  have h1 := (Matrix.mem_orthogonalGroup_iff' _ _).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem z.2)).1
  have h2 : ∀ k, ∑ i, Φ.turn z.2 i j * Φ.turn z.2 i k = (1 : Matrix (Fin 4) (Fin 4) ℝ) j k :=
    fun k => by rw [← h1, Matrix.mul_apply]; rfl
  simp only [field, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h2, Matrix.one_apply]

private theorem cons_ne_zero (i : Fin 4) : (Fin.cons 1 Φ.length : Fin 4 → ℝ) i ≠ 0 := by
  induction i using Fin.cases with
  | zero => exact one_ne_zero
  | succ i => exact (Φ.length_pos i).ne'

/-- The derivatives of the coordinate map. -/
theorem mfderiv_toFun_eq {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) (i : Fin 4) :
    mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (t, y) (endBasis i) =
      (Fin.cons 1 Φ.length : Fin 4 → ℝ) i • Φ.field (t, y) i := Φ.mfderiv_toFun t y i ht

variable {Φ} {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ} (h : IsCircleAction I g Θ ζ) {k : Fin 3} {a : ℝ}
  (hΘ : ∀ s t y, 0 < t → Θ s (Φ.toFun (t, y)) = Φ.toFun (t, y + Pi.single k (s * a)))
include h hΘ

/-- The motion preserves the coordinate fields. -/
theorem mfderiv_field (s : ℝ) {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) (i : Fin 4) :
    mfderiv I I (Θ s) (Φ.toFun (t, y)) (Φ.field (t, y) i) =
      (Φ.field (t, y + Pi.single k (s * a)) i : E) := by
  let τ (z : ℝ × (Fin 3 → ℝ)) : ℝ × (Fin 3 → ℝ) := (z.1, z.2 + Pi.single k (s * a))
  have h1 : Θ s ∘ Φ.toFun =ᶠ[𝓝 (t, y)] Φ.toFun ∘ τ := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (0 : ℝ) < (t, y).1 from ht)] with z hz
    exact hΘ s z.1 z.2 hz
  have h2 : HasFDerivAt τ ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).prod
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))) (t, y) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const _)
  have h3 := (Φ.mdifferentiableAt_toFun (z := τ (t, y)) ht).hasMFDerivAt.comp (t, y) h2.hasMFDerivAt
  have h4 := (((h.contMDiff_apply s).mdifferentiable (by simp) _).hasMFDerivAt).comp (t, y)
    (Φ.mdifferentiableAt_toFun (z := (t, y)) ht).hasMFDerivAt
  have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h4 (h3.congr_of_eventuallyEq h1)) (endBasis i)
  refine smul_right_injective E (Φ.cons_ne_zero i) ((map_smul _ _ _).symm.trans ((congrArg _
    (Φ.mfderiv_toFun_eq ht y i).symm).trans (h5.trans (Φ.mfderiv_toFun_eq ht _ i))))

omit h in
/-- The velocity is a multiple of one of them. -/
theorem motionVelocity_toFun {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) :
    motionVelocity I Θ (Φ.toFun (t, y)) = (a * Φ.length k) • Φ.field (t, y) k.succ := by
  let γ (s : ℝ) : ℝ × (Fin 3 → ℝ) := (t, y + Pi.single k (s * a))
  have h1 : HasDerivAt γ (a • endBasis k.succ) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) t).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k a : Fin 3 → ℝ)).const_add y)
    have h2 : ∀ s, (Pi.single k (s * a) : Fin 3 → ℝ) = s • Pi.single k a := fun s => by
      rw [← Pi.single_smul, smul_eq_mul]
    convert h1 using 1
    · exact funext fun s => by simp only [γ, h2, id]
    · simp [endBasis, ← Pi.single_smul]
  have h2 : γ 0 = (t, y) := by simp [γ]
  have h3 := (Φ.mdifferentiableAt_toFun (z := γ 0) ht).hasMFDerivAt.comp 0
    h1.hasFDerivAt.hasMFDerivAt
  have h4 : (fun s => Θ s (Φ.toFun (t, y))) = Φ.toFun ∘ γ := funext fun s => hΘ s t y ht
  have h5 : (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (γ 0) (a • endBasis k.succ) : E) =
      (a * Φ.length k) • Φ.field (t, y) k.succ := by
    rw [h2]
    exact (map_smul _ _ _).trans ((congrArg (a • ·) (Φ.mfderiv_toFun_eq ht y k.succ)).trans
      (smul_smul a (Φ.length k) _))
  rw [motionVelocity, h4, h3.mfderiv]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I Φ.toFun (γ 0)) (one_smul ℝ _)).trans h5

variable (hζ : ∀ t t' y y', 0 < t → 0 < t' → y k = y' k → ζ (Φ.toFun (t, y)) = ζ (Φ.toFun (t', y')))

omit hΘ in
include hζ in
/-- The angle does not change along the other fields. -/
theorem mfderiv_angle_field {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) {i : Fin 4} (hi : i ≠ k.succ) :
    mfderiv I 𝓘(ℝ, ℂ) ζ (Φ.toFun (t, y)) (Φ.field (t, y) i) = (0 : ℂ) := by
  have h1 := hasMFDerivAt_iff_hasFDerivAt.1 ((h.contMDiff_angle.mdifferentiable (by simp)
    _).hasMFDerivAt.comp (t, y) (Φ.mdifferentiableAt_toFun (z := (t, y)) ht).hasMFDerivAt)
  have h2 : (fun r : ℝ => (ζ ∘ Φ.toFun) ((t, y) + r • endBasis i)) =ᶠ[𝓝 0]
      fun _ => ζ (Φ.toFun (t, y)) := by
    have h2 : ContinuousAt (fun r : ℝ => ((t, y) + r • endBasis i).1) 0 := by fun_prop
    filter_upwards [h2.eventually_const_lt (u := 0) (by simpa using ht)] with r hr
    refine hζ _ _ _ _ hr ht ?_
    have h3 : (endBasis i).2 k = 0 := by
      induction i using Fin.cases with
      | zero => rfl
      | succ i => simp [endBasis, show k ≠ i from fun h => hi (h ▸ rfl)]
    simp [h3]
  have h3 := (h1.hasLineDerivAt (endBasis i)).unique
    ((hasDerivAt_const (0 : ℝ) (ζ (Φ.toFun (t, y)))).congr_of_eventuallyEq h2)
  exact (smul_eq_zero.1 ((map_smul _ _ _).symm.trans ((congrArg _
    (Φ.mfderiv_toFun_eq ht y i).symm).trans h3))).resolve_left (Φ.cons_ne_zero i)

end TorusEnd

namespace TorusEnd.IsCircleEnd

variable {Φ : TorusEnd e G} {g : G} {Θ : ℝ → M → M} {ζ : M → ℂ} {ℓ : ℝ}

/-- **Parallel frames on torus ends** differ from the frame of the manifold by rotations which do
not depend on the time. -/
theorem exists_frameMatrix_eq [IsManifold I ∞ M] (hΦ : Φ.IsCircleEnd Θ ζ ℓ)
    (h : IsCircleAction I g Θ ζ) (hℓ : 0 < ℓ) (he : IsLocalFrameOn I E ∞ e univ)
    {f : Fin 4 → (x : M) → TangentSpace I x}
    (hf : ∀ s i x, mfderiv I I (Θ s) x (f i x) = f i (Θ s x))
    (hfe : ∀ x, ζ x = 1 → frameMatrix he f x =
      circleMatrix ℓ (fun j => he.coeff j x (motionVelocity I Θ x)) (angleGradient e ζ x))
    (y : Fin 3 → ℝ) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ t, 0 < t →
      frameMatrix he f (Φ.toFun (t, y)) = R := by
  obtain ⟨k, a, hk, hΘ, hζ⟩ := hΦ
  set c := a * Φ.length k
  have hc : |c| = ℓ := by rw [← hk, abs_mul, abs_of_pos (Φ.length_pos k)]
  have hc0 : c ≠ 0 := abs_pos.1 (hc ▸ hℓ)
  have h1 {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) (j : Fin 4) : he.coeff j (Φ.toFun (t, y))
      (motionVelocity I Θ (Φ.toFun (t, y))) = c * Φ.turn y k.succ j := by
    rw [motionVelocity_toFun hΘ ht y, map_smul, smul_eq_mul]
    exact congrArg (c * ·) (he.coeff_sum_smul (mem_univ _) _ j)
  have h2 {t : ℝ} (ht : 0 < t) (y : Fin 3 → ℝ) (j : Fin 4) :
      angleGradient e ζ (Φ.toFun (t, y)) j = c⁻¹ * Φ.turn y k.succ j := by
    set x := Φ.toFun (t, y)
    have h2 := h.mfderiv_angle_motionVelocity x
    rw [motionVelocity_toFun hΘ ht y, map_smul] at h2
    have h3 : frameDeriv e j ζ x =
        Φ.turn y k.succ j • mfderiv I 𝓘(ℝ, ℂ) ζ x (Φ.field (t, y) k.succ) := by
      rw [frameDeriv, ← Φ.sum_turn_smul_field (t, y) j, map_sum]
      refine (Finset.sum_eq_single k.succ (fun i _ hi => ?_) fun hk =>
        absurd (Finset.mem_univ _) hk).trans (map_smul _ _ _)
      exact (map_smul _ _ _).trans ((congrArg _ (mfderiv_angle_field h hζ ht y hi)).trans
        (smul_zero _))
    have h4 : ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ) ≠ 0 := by
      have h4 : ζ x ≠ 0 := norm_ne_zero_iff.1 (by simp [h.norm_angle])
      simp [h4, Real.pi_ne_zero]
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    refine smul_left_injective ℝ h4 ?_
    calc (c * angleGradient e ζ x j) • ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ)
        = c • frameDeriv e j ζ x := by
          rw [h.frameDeriv_angle, mul_smul]
          congr 1
          rw [Complex.real_smul]
          push_cast
          ring
      _ = Φ.turn y k.succ j • ((2 * Real.pi : ℝ) * Complex.I * ζ x : ℂ) := by
          have h5 : ∀ {D u : ℂ} (r : ℝ), c • D = u → c • r • D = r • u := fun r h5 => by
            rw [← h5, smul_comm]
          rw [h3]
          exact h5 _ h2
  obtain ⟨s, x, hx, hxy⟩ := h.exists_apply_eq (Φ.toFun (1, y))
  obtain ⟨y, rfl⟩ : ∃ y₀, y₀ + Pi.single k (s * a) = y :=
    ⟨y - Pi.single k (s * a), sub_add_cancel _ _⟩
  set C := circleMatrix ℓ (fun j => c * Φ.turn y k.succ j) fun j => c⁻¹ * Φ.turn y k.succ j
  have h3 := Matrix.mem_specialOrthogonalGroup_iff.1 (Φ.turn_mem y)
  have hC : C ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine circleMatrix_mem hℓ ?_ fun j => ?_
    · have h4 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 h3.1) k.succ) k.succ
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h4
      simp only [Matrix.transpose_apply, ← sq] at h4
      simp only [mul_pow, ← Finset.mul_sum, h4, mul_one, ← hc, sq_abs]
    · rw [← hc, inv_pow, sq_abs]
      field_simp
  have hT : (Φ.turn y)ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
    · rw [Matrix.transpose_transpose]
      exact (Matrix.mem_orthogonalGroup_iff' _ _).1 h3.1
    · rw [Matrix.det_transpose, h3.2]
  refine ⟨C * ((Φ.turn y)ᵀ * Φ.turn (y + Pi.single k (s * a))), mul_mem hC (mul_mem hT
    (Φ.turn_mem _)), fun t ht => frameMatrix_eq he fun i => ?_⟩
  have h4 : ζ (Φ.toFun (t, y)) = 1 := by
    have h4 := h.angle_apply s (Φ.toFun (t, y))
    rw [hΘ s t y ht, hζ t 1 _ _ ht one_pos rfl, ← hxy, h.angle_apply, hx] at h4
    exact (mul_left_cancel₀ (Complex.exp_ne_zero _) h4).symm
  have h5 : frameMatrix he f (Φ.toFun (t, y)) = C := by
    rw [hfe _ h4]
    exact congrArg₂ (circleMatrix ℓ) (funext (h1 ht y)) (funext (h2 ht y))
  have h6 := hf s i (Φ.toFun (t, y))
  rw [← sum_frameMatrix_smul he f i (Φ.toFun (t, y)), h5, map_sum, hΘ s t y ht] at h6
  refine h6.symm.trans (Eq.trans (Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
    (congrArg (C i j • ·) ?_)) (sum_smul_sum_smul (V := E) C _ _ i))
  refine (congrArg _ (Φ.sum_turn_smul_field (t, y) j).symm).trans ((map_sum _ _ _).trans
    ((Finset.sum_congr rfl fun l _ => ?_).trans (sum_smul_sum_smul (V := E) (Φ.turn y)ᵀ _ _ j)))
  exact (map_smul _ _ _).trans (congrArg (Φ.turn y l j • ·) (mfderiv_field h hΘ s ht y l))

end TorusEnd.IsCircleEnd

end FurtherProofs.PropertyP
