/-
The deformation operator of a flat connection on a manifold covered by a product.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.OddTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Trivialisation
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Conjugation
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndCoercive

/-!
# The deformation operator of a trivialised connection

Rotations which trivialise a connection on an open set carry the forms with support in the set to
such forms, twisted ones to twisted ones, and the deformation operator to that of the trivial
connection.  So lower bounds for the latter hold for the former on these forms.

## Main results

* `FurtherProofs.PropertyP.IsTrivialisation.deformationAt_mapForm`: the operator.
* `FurtherProofs.PropertyP.IsTrivialisation.isCarried_mapForm`: twisted forms.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [CommGroup G] [MulAction G M]
  {q : G → ℍ[ℝ]} {O : Set M} {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {w : M → FormSpace} {x : M}

namespace IsTrivialisation

section Forms

variable {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  (h : IsTrivialisation I e q A O T)

include h

/-- The rotations preserve the norm. -/
theorem norm_mapForm (hx : x ∈ O) (a : FormSpace) : ‖mapForm (T x) a‖ = ‖a‖ := by
  obtain ⟨p, hp, hT⟩ := h.exists_eq x hx
  have h1 : mapForm (T x) a = twistForm (fun _ : M => p) x a := by
    ext i : 1
    exact hT _
  rw [h1, norm_twistForm_apply hp]

theorem mdifferentiableAt (hO : IsOpen O) (hx : x ∈ O) :
    MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) T x :=
  (h.contMDiffOn.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)

/-- **The rotations carry covariant derivatives to derivatives.** -/
theorem frameDeriv_apply (hO : IsOpen O) (hx : x ∈ O) {f : M → ℍ[ℝ]}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f x) (i : ι) :
    frameDeriv e i (fun y => T y (f y)) x = T x (covDeriv e A f i x) := by
  have hT := h.mdifferentiableAt hO hx
  have h1 := frameDeriv_fun_bilin e i (.id ℝ (ℍ[ℝ] →L[ℝ] ℍ[ℝ])) hT hf
  have h2 := frameDeriv_clm_apply e i (ContinuousLinearMap.apply ℝ ℍ[ℝ] (f x)) hT
  refine h1.trans ?_
  rw [covDeriv, map_add, ← h.frameDeriv_eq i x hx (f x), add_comm]
  exact congrArg (_ + ·) h2.symm

/-- The rotations of a twisted form with support in the set are a twisted form. -/
theorem isCarried_mapForm (hw : IsCarried (twistForm q) imaginaryForms w)
    (hwO : ∀ x ∉ O, w x = 0) :
    IsCarried (twistForm q) imaginaryForms fun y => mapForm (T y) (w y) where
  mem x := by
    by_cases hx : x ∈ O
    · obtain ⟨p, hp, hT⟩ := h.exists_eq x hx
      have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
      exact fun i => by
        rw [mapForm_apply, hT, re_mul_comm, ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
        exact hw.mem x i
    · rw [hwO x hx, map_zero]
      exact zero_mem _
  smul g x := by
    by_cases hx : x ∈ O
    · ext i : 1
      rw [hw.smul]
      exact h.smul_eq g x hx _
    · rw [hw.smul, hwO x hx, map_zero, map_zero, map_zero, map_zero]

theorem contMDiffAt_mapForm (hO : IsOpen O) (hx : x ∈ O)
    (hw : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ w x) :
    ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ (fun y => mapForm (T y) (w y)) x := by
  have h1 : ContDiff ℝ ∞ mapForm := isBoundedLinearMap_mapForm.contDiff
  exact (ContDiffAt.comp_contMDiffAt (f := T) h1.contDiffAt
    (h.contMDiffOn.contMDiffAt (hO.mem_nhds hx))).clm_apply hw

/-- The rotations of a smooth form with support in the set are smooth. -/
theorem contMDiff_mapForm (hO : IsOpen O) (hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w)
    (hwO : tsupport w ⊆ O) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ fun y => mapForm (T y) (w y) := by
  have h1 : Function.support (fun y => mapForm (T y) (w y)) ⊆ Function.support w :=
    fun y hy hy' => hy (by simp only [hy', map_zero])
  exact contMDiff_of_tsupport fun x hx =>
    h.contMDiffAt_mapForm hO (hwO (closure_mono h1 hx)) (hw x)

end Forms

/-- **The rotations carry the deformation operator** of the connection to that of the trivial
connection. -/
theorem deformationAt_mapForm [IsManifold I ∞ M] {e : Fin 4 → (x : M) → TangentSpace I x}
    {A : Fin 4 → M → ℍ[ℝ]} (h : IsTrivialisation I e q A O T) (he : IsLocalFrameOn I E ∞ e univ)
    (hO : IsOpen O) (hx : x ∈ O) (hw : ContMDiffAt I 𝓘(ℝ, FormSpace) ∞ w x) :
    deformationAt he 0 (fun y => mapForm (T y) (w y)) x =
      mapForm (T x) (deformationAt he A w x) := by
  have h1 : ∀ k, frameDeriv e k (fun y => mapForm (T y) (w y)) x =
      mapForm (T x) (frameDeriv e k w x + mapForm (bracketWith (A k x)) (w x)) := fun k => by
    ext i : 1
    have h2 := frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      ((h.contMDiffAt_mapForm hO hx hw).mdifferentiableAt (by simp))
    have h3 := frameDeriv_clm_apply e k (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (hw.mdifferentiableAt (by simp))
    have h4 := h.frameDeriv_apply hO hx (f := fun y => w y i)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).mdifferentiableAt.comp x
        (hw.mdifferentiableAt (by simp))) k
    refine h2.symm.trans (h4.trans ?_)
    rw [covDeriv, mapForm_apply]
    exact congrArg (fun v => T x (v + ⁅A k x, w x i⁆)) h3
  rw [deformationAt, deformationAt, deformationPotential_eq he A, _root_.add_apply,
    formBracket_eq_sum, deformationPotential_zero_mapForm]
  simp only [h1, deformationSymbol_mapForm, map_add, map_sum, Finset.sum_add_distrib]
  abel

end IsTrivialisation

end FurtherProofs.PropertyP
