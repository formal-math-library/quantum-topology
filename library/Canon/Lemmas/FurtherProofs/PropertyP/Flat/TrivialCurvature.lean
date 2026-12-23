/-
Connections which are trivial up to sign are flat.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation

/-!
# The curvature of a trivialised connection

Rotations of the quaternions which carry the covariant derivatives of a connection to derivatives
show that its curvature commutes with all quaternions.  So a connection with imaginary values which
has a trivialisation is flat.

## Main result

* `FurtherProofs.PropertyP.IsTrivialisation.curvature_eq_zero`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- Imaginary quaternions which commute with all quaternions vanish. -/
theorem eq_zero_of_lie_eq_zero {v : ℍ[ℝ]} (hv : v.re = 0) (h : ∀ w : ℍ[ℝ], ⁅v, w⁆ = 0) :
    v = 0 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin 2 → ℍ[ℝ], ∀ c, (u c).re = 0 ∧ (u c).imI = ![1, 0] c ∧
      (u c).imJ = ![0, 1] c ∧ (u c).imK = 0 :=
    ⟨![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩], fun c => by fin_cases c <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩
  have h1 := congrArg (fun w : ℍ[ℝ] => w.imJ) (h (u 0))
  have h2 := congrArg (fun w : ℍ[ℝ] => w.imK) (h (u 0))
  have h3 := congrArg (fun w : ℍ[ℝ] => w.imK) (h (u 1))
  simp [Ring.lie_def, hu] at h1 h2 h3
  exact Quaternion.ext _ _ hv (by rw [Quaternion.imI_zero]; linarith)
    (by rw [Quaternion.imJ_zero]; linarith) (by rw [Quaternion.imK_zero]; linarith)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {G : Type*} [CommGroup G] [MulAction G M] {q : G → ℍ[ℝ]}
  {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **Connections with a trivialisation are flat.** -/
theorem IsTrivialisation.curvature_eq_zero (h : IsTrivialisation I e q A univ T)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))
    (hA0 : ∀ i x, (A i x).re = 0) (i j : ι) (x : M) : curvature he A i j x = 0 := by
  have hT := contMDiffOn_univ.1 h.contMDiffOn
  have hd : ∀ i, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (A i) x := fun i =>
    (hA i x).mdifferentiableAt (by simp)
  have hr : ∀ k l, realPart (frameDeriv e k (A l) x) = 0 := fun k l => by
    rw [← frameDeriv_clm_apply e k realPart (hd l)]
    simp only [realPart_apply, hA0, frameDeriv_fun_const]
  have h0 : realPart (curvature he A i j x) = 0 := by
    rw [curvature, extDeriv, map_add, map_sub, map_sub, map_sum, hr, hr, Ring.lie_def, map_sub]
    simp only [map_smul, realPart_apply, hA0, re_mul_comm (A i x), smul_zero, Finset.sum_const_zero,
      sub_self, add_zero]
  refine eq_zero_of_lie_eq_zero h0 fun v => ?_
  -- the bracket with a quaternion on the right
  let D : ℍ[ℝ] → ℍ[ℝ] →L[ℝ] ℍ[ℝ] := fun v =>
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip v - ContinuousLinearMap.mul ℝ ℍ[ℝ] v
  have hD : ∀ v b, D v b = ⁅b, v⁆ := fun v b => rfl
  have h1 : ∀ l, frameDeriv e l (fun y => T y v) = fun y => T y (D v (A l y)) := fun l =>
    funext fun y => h.frameDeriv_eq l y (mem_univ y) v
  have h2 : ∀ k l, frameDeriv e k (fun y => T y (D v (A l y))) x =
      T x (⁅A k x, ⁅A l x, v⁆⁆ + ⁅frameDeriv e k (A l) x, v⁆) := fun k l => by
    have h3 := frameDeriv_fun_bilin e k (ContinuousLinearMap.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ]))
      (F := T) (G := fun y => D v (A l y)) ((hT x).mdifferentiableAt (by simp))
        (((D v).contMDiff.comp (hA l) x).mdifferentiableAt (by simp))
    have h4 : frameDeriv e k T x (D v (A l x)) = T x ⁅A k x, D v (A l x)⁆ := by
      rw [← h.frameDeriv_eq k x (mem_univ x)]
      exact (frameDeriv_clm_apply e k (ContinuousLinearMap.apply ℝ ℍ[ℝ] (D v (A l x)))
        ((hT x).mdifferentiableAt (by simp))).symm
    refine h3.trans ?_
    rw [frameDeriv_clm_apply e k (D v) (hd l), map_add]
    exact congrArg (· + _) h4
  have h3 := frameDeriv_frameDeriv_sub he i j
    ((ContinuousLinearMap.apply ℝ ℍ[ℝ] v).contMDiff.comp hT) x
  have h4 : ContinuousLinearMap.apply ℝ ℍ[ℝ] v ∘ T = fun y => T y v := rfl
  obtain ⟨p, hp, hpT⟩ := h.exists_eq x (mem_univ x)
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by simp [hp])
  have h5 : Function.Injective (T x) := (injective_iff_map_eq_zero _).2 fun w hw => by
    rw [hpT] at hw
    simpa [hp0] using hw
  refine h5 ?_
  simp only [h4, h1, h2] at h3
  have h6 : ⁅curvature he A i j x, v⁆ = (⁅A i x, ⁅A j x, v⁆⁆ + ⁅frameDeriv e i (A j) x, v⁆) -
      (⁅A j x, ⁅A i x, v⁆⁆ + ⁅frameDeriv e j (A i) x, v⁆) -
        ∑ k, structureFunction he i j k x • D v (A k x) := by
    have h7 : ⁅⁅A i x, A j x⁆, v⁆ = ⁅A i x, ⁅A j x, v⁆⁆ - ⁅A j x, ⁅A i x, v⁆⁆ := by
      simp only [Ring.lie_def]
      noncomm_ring
    rw [← hD, curvature, extDeriv, map_add, map_sub, map_sub, map_sum, hD, hD, hD, h7]
    simp only [map_smul]
    abel
  rw [h6, map_sub, map_sub, h3, map_sum, map_zero, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm

end FurtherProofs.PropertyP
