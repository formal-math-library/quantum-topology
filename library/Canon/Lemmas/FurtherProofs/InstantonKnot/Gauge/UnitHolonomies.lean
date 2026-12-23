/-
Holonomies of parallel frames in unit frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.UnitFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy

/-!
# Holonomies in unit frames

The parallel frames of a connection along closed curves with one start have holonomies, which are
unit quaternions up to sign.  Unit frames over the curves choose the signs.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames.IsHolonomy`: the holonomies.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames.IsHolonomy.map`: holonomies under
  isomorphisms of bundles.
* `FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames.IsHolonomy.exists_conj`: holonomies in
  two systems of unit frames.
-/

open scoped Manifold ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {κ ι : Type*}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The unit quaternions `m` are the holonomies of the connection `A` around the closed curves `c`
with one start, in parallel frames `V` with one start.  For the curves in `s` they are those in the
unit frames `G`. -/
structure IsHolonomy (G : UnitFrames F κ) (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (c : ι → ℝ → M)
    (s : Set ι) (V : ι → ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (m : ι → ℍ[ℝ]) : Prop where
  contMDiff (k : ι) : ContMDiff 𝓘(ℝ) I ∞ (c k)
  apply_two_pi (k : ι) : c k (2 * Real.pi) = c k 0
  apply_zero (j k : ι) : c j 0 = c k 0
  isFormAt (k : ι) {t : ℝ} : t ∈ Icc 0 (2 * Real.pi) → F.IsFormAt A (c k) (V k) t 0
  map_mul (k : ι) (t : ℝ) (u v : ℍ[ℝ]) : V k t (u * v) = V k t u * V k t v
  frame_zero (j k : ι) : V j 0 = V k 0
  norm_eq_one (k : ι) : ‖m k‖ = 1
  frame_two_pi (k : ι) (u : ℍ[ℝ]) : V k (2 * Real.pi) u = V k 0 (m k * u * star (m k))
  isMonodromy {k : ι} : k ∈ s → G.IsMonodromy (c k) (V k) (m k)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {c : ι → ℝ → N} {s : Set ι}
  {V V' : ι → ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {m m' : ι → ℍ[ℝ]}

/-- **Holonomies under an isomorphism of bundles.** -/
theorem IsHolonomy.map {G : UnitFrames F' κ} (h : F'.IsBundleMap F j U B b) (hj : T'.IsPositive T j)
    (hs : j.source = univ) (ht : j.symm.source = univ)
    (hV : G.IsHolonomy (fun y => formMap (B y) (U y).symm (A (j y)) + b y) c s V m) :
    (G.comap (h.symm hj) ht).IsHolonomy A (fun k => j ∘ c k) s
      (fun k t => (V k t).trans (U (c k t))) m where
  contMDiff k t := (h.contMDiffAt (hs ▸ mem_univ _)).comp t (hV.contMDiff k t)
  apply_two_pi k := congrArg j (hV.apply_two_pi k)
  apply_zero i k := congrArg j (hV.apply_zero i k)
  isFormAt k t ht := (hV.isFormAt k ht).map h (hs ▸ mem_univ _)
    ((hV.contMDiff k t).mdifferentiableAt (by simp))
  map_mul k t u v := by simp [hV.map_mul, h.map_mul]
  frame_zero i k := by rw [hV.frame_zero i k, hV.apply_zero i k]
  norm_eq_one := hV.norm_eq_one
  frame_two_pi k u := by
    rw [hV.apply_two_pi, LinearIsometryEquiv.trans_apply, hV.frame_two_pi]
    rfl
  isMonodromy {k} hk := by
    refine isMonodromy_comap ?_
    have h1 (t : ℝ) : j.symm (j (c k t)) = c k t := j.left_inv (hs ▸ mem_univ _)
    have h2 : j.symm ∘ (j ∘ c k) = c k := funext h1
    have h3 : (fun t => ((V k t).trans (U (c k t))).trans (U (j.symm ((j ∘ c k) t))).symm) =
        V k := by
      refine funext fun t => LinearIsometryEquiv.ext fun u => ?_
      rw [Function.comp_apply, h1]
      exact (U (c k t)).symm_apply_apply _
    rw [h2, h3]
    exact hV.isMonodromy hk

/-- **Holonomies in two systems of frames** differ by the conjugation with one quaternion, up to the
monodromies in the frames. -/
theorem IsHolonomy.exists_conj {κ' : Type*} {G : UnitFrames F κ} {G' : UnitFrames F' κ'}
    (h : F'.IsBundleMap F j U B b) (hs : j.source = univ)
    (hV' : G'.IsHolonomy (fun y => formMap (B y) (U y).symm (A (j y)) + b y) c s V' m')
    (hV : G.IsHolonomy A (fun k => j ∘ c k) s V m) : ∃ q : ℍ[ℝ], ‖q‖ = 1 ∧ ∀ k,
      (∀ u, m' k * u * star (m' k) = q * m k * star q * u * star (q * m k * star q)) ∧
        (k ∈ s → (G.comap h hs).IsMonodromy (c k) (V' k) (q * m k * star q)) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact ⟨1, norm_one, isEmptyElim⟩
  let W (k : ι) (t : ℝ) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (V' k t).trans (U (c k t))
  have hWm (k : ι) (t : ℝ) (u v : ℍ[ℝ]) : W k t (u * v) = W k t u * W k t v := by
    simp [W, hV'.map_mul, h.map_mul]
  obtain ⟨q, -, hq⟩ := exists_conj_of_map_mul (P := ℝ) isOpen_univ convex_univ
    (τ := fun _ => (V i 0).trans (W i 0).symm) (fun _ u v => (W i 0).injective (by
      simp [hWm, hV.map_mul])) fun _ => contDiffOn_const
  obtain ⟨hq1, hq2⟩ := hq 0 (mem_univ 0)
  set p := q 0
  have hp : p⁻¹ = star p := by
    rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq1]
    simp
  rw [hp] at hq2
  have hpp : p * star p = 1 := by
    rw [← hp, mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [hq1]))]
  have h1 (k : ι) (u : ℍ[ℝ]) : V k 0 u = W k 0 (p * u * star p) := by
    rw [← hq2, hV.frame_zero k i, show W k 0 = W i 0 by
      simp only [W, hV'.frame_zero k i, hV'.apply_zero k i]]
    exact ((W i 0).apply_symm_apply _).symm
  have h2 (k : ι) {t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) (u : ℍ[ℝ]) :
      V k t u = W k t (p * u * star p) :=
    apply_eq_of_isFormAt (fun t ht => hV.isFormAt k ht) (fun t ht => (hV'.isFormAt k ht).map h
      (hs ▸ mem_univ _) ((hV'.contMDiff k t).mdifferentiableAt (by simp))) (h1 k) ht u
  have h3 (u : ℍ[ℝ]) : p * (star p * u * p) * star p = u := by
    simp only [mul_assoc, hpp, mul_one]
    rw [← mul_assoc, hpp, one_mul]
  refine ⟨p, hq1, fun k => ⟨fun u => ?_, fun hk => isMonodromy_comap ?_⟩⟩
  · have h4 (u : ℍ[ℝ]) : W k (2 * Real.pi) u = W k 0 (m' k * u * star (m' k)) := by
      simp only [W, LinearIsometryEquiv.trans_apply, hV'.frame_two_pi, hV'.apply_two_pi]
    have h5 := h2 k ⟨Real.two_pi_pos.le, le_rfl⟩ (star p * u * p)
    rw [h3, h4, hV.frame_two_pi, h1] at h5
    rw [← (W k 0).injective h5]
    simp only [star_mul, star_star, mul_assoc]
  · have h4 := (hV.isMonodromy hk).conj (V' := W k) (q := star p) (by rwa [norm_star])
      fun t ht u => by rw [h2 k ht, star_star, h3]
    rwa [star_star] at h4

end FurtherProofs.InstantonKnot.QuaternionBundle.UnitFrames
