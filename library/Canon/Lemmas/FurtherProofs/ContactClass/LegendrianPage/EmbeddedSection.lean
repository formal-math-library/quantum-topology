/-
The open book of a section on an embedded contact manifold.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.LegendrianPage.ContactEmbedding
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.SupportingBook

/-!
# Open books from sections on the ambient space

A function near an embedded contact manifold whose differential is positive on the contact planes
where it is small, and whose argument the Reeb field turns forward where it is not, gives an open
book to which a multiple of the contact form is adapted.

## Main result

* `FurtherProofs.ContactClass.IsContactEmbedding.exists_isAdapted`: the open book.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Function ContactOpenBook

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : ℕ} {A : Ambient N}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {ι : M → Space N} {r : Space N → M}

namespace IsContactEmbedding

variable (h : IsContactEmbedding A α ι r)

include h

/-- The image of a point. -/
theorem mem_carrier (x : M) : ι x ∈ A.carrier := h.range_eq ▸ mem_range_self x

/-- The differential of the restriction of a function. -/
theorem mfderiv_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {S : Space N → F} {x : M}
    (hS : DifferentiableAt ℝ S (ι x)) (v : TangentSpace (𝓡 3) x) :
    (show F from mfderiv (𝓡 3) 𝓘(ℝ, F) (S ∘ ι) x v) = fderiv ℝ S (ι x) (spaceDeriv ι x v) := by
  rw [mfderiv_comp_apply x hS.mdifferentiableAt ((h.contMDiff x).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  rfl

/-- The area form of a covector is positive on every positive frame of the contact plane. -/
theorem im_pos_of_pairing {x : M} {l : Space N →L[ℝ] ℂ} (hl : 0 < A.pairing (ι x) l)
    {u v : TangentSpace (𝓡 3) x} (hu : α x ![u] = 0) (hv : α x ![v] = 0)
    (huv : 0 < Manifold.extDeriv (𝓡 3) α x ![u, v]) :
    0 < (conj (l (spaceDeriv ι x u)) * l (spaceDeriv ι x v)).im := by
  obtain ⟨e₁, e₂, he⟩ := (A.exists_frame (h.mem_carrier x)).1
  rw [he.pairing_eq] at hl
  rw [← h.form_apply] at huv
  have hexp : ∀ u : TangentSpace (𝓡 3) x, α x ![u] = 0 → spaceDeriv ι x u =
      A.form (ι x) (spaceDeriv ι x u) e₂ • e₁ + A.form (ι x) e₁ (spaceDeriv ι x u) • e₂ := by
    intro u hu
    have h1 := he.expand (spaceDeriv ι x u)
    rwa [h.T_apply, h.a_apply, hu, zero_smul, zero_add] at h1
  have hp := hexp u hu
  have hq := hexp v hv
  set P := spaceDeriv ι x u
  set Q := spaceDeriv ι x v
  set p₁ := A.form (ι x) P e₂
  set p₂ := A.form (ι x) e₁ P
  set q₁ := A.form (ι x) Q e₂
  set q₂ := A.form (ι x) e₁ Q
  have h1 : A.form (ι x) P Q = p₁ * q₂ - p₂ * q₁ := by
    rw [hp]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    rw [A.form_swap (ι x) Q e₂]
    ring
  have h2 : (conj (l P) * l Q).im = (p₁ * q₂ - p₂ * q₁) * (conj (l e₁) * l e₂).im := by
    rw [hp, hq]
    simp only [map_add, map_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    simp [Complex.mul_im]
    ring
  rw [h2, ← h1]
  exact mul_pos huv hl

/-- A vector that the differential of the form annihilates is a multiple of the Reeb vector. -/
theorem spaceDeriv_eq_smul_reeb {x : M} {v : TangentSpace (𝓡 3) x}
    (hv : ∀ u, Manifold.extDeriv (𝓡 3) α x ![v, u] = 0) :
    spaceDeriv ι x v = α x ![v] • A.reeb (ι x) := by
  obtain ⟨e₁, e₂, he⟩ := (A.exists_frame (h.mem_carrier x)).1
  have h0 : ∀ e, A.T (ι x) e = e → A.form (ι x) (spaceDeriv ι x v) e = 0 := fun e he => by
    obtain ⟨u, hu⟩ := h.exists_eq x e
    rw [← he, ← hu, h.form_apply, hv]
  have h1 := he.expand (spaceDeriv ι x v)
  rwa [h.T_apply, h.a_apply, h0 _ he.T_right, A.form_swap (ι x) (spaceDeriv ι x v) e₁,
    h0 _ he.T_left, neg_zero, zero_smul, zero_smul, add_zero, add_zero] at h1

/-- **The open book of a section on the ambient space.** -/
theorem exists_isAdapted [T2Space M] [CompactSpace M] [Nonempty M]
    {o : Manifold.Orientation (𝓡 3) M} (hα : Manifold3.IsContactForm o α) {S : Space N → ℂ}
    (hS : ∀ y ∈ A.carrier, ContDiffAt ℝ ∞ S y)
    {ε : ℝ} (hε : 0 < ε) (hpair : ∀ y ∈ A.carrier, ‖S y‖ < ε → 0 < A.pairing y (fderiv ℝ S y))
    (hturn : ∀ y ∈ A.carrier, ε / 2 ≤ ‖S y‖ → 0 < (conj (S y) * fderiv ℝ S y (A.reeb y)).im) :
    ∃ (B : Manifold3.OpenBook o) (H : M → ℝ), B.binding.carrier = {x | S (ι x) = 0} ∧
      B.proj = (fun x => S (ι x) / (‖S (ι x)‖ : ℂ)) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, 0 < H x) ∧
      Manifold3.IsSupportingOpenBook.IsAdapted o B.binding B.proj fun y => (H y)⁻¹ • α y := by
  have hd : ∀ x, DifferentiableAt ℝ S (ι x) := fun x =>
    (hS _ (h.mem_carrier x)).differentiableAt (by simp)
  refine exists_isAdapted_of_section hα (s := S ∘ ι) (fun x =>
    (hS _ (h.mem_carrier x)).contMDiffAt.comp x (h.contMDiff x)) hε (fun x hx u v hu hv huv => ?_)
    fun x hx v hv hv' => ?_
  · rw [h.mfderiv_comp (hd x), h.mfderiv_comp (hd x)]
    exact h.im_pos_of_pairing (hpair _ (h.mem_carrier x) hx) hu hv huv
  · rw [h.mfderiv_comp (hd x), h.spaceDeriv_eq_smul_reeb hv', map_smul, mul_smul_comm,
      Complex.smul_im]
    exact mul_pos hv (hturn _ (h.mem_carrier x) hx)

end IsContactEmbedding

end FurtherProofs.ContactClass
