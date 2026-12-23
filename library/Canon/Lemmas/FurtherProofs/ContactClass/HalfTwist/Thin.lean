/-
Strips in a page, and thinner strips in them.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Thin strips

The strips in the page of an open book lie in the closed page.  Each can be replaced by a thinner
strip about the same arc, with shorter straight ends.

## Main results

* `FarFloer.Contact.IsStripSystem.mem_closedPage`: the strips lie in the closed page.
* `FarFloer.Contact.IsStripSystem.thin`: the thinner strip.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact.IsStripSystem

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {κ : Type*} {π : M → ℂ} {T : Knot.Tube L} {δ : ℝ} {F : κ → ℝ × ℝ → M}

/-- The strips lie in the closed page. -/
theorem mem_closedPage (h : IsStripSystem π T δ F) (i : κ) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : F i p ∈ L.carrier ∨ π (F i p) = -1 := by
  obtain ⟨s, u⟩ := p
  rcases hp.1.1.eq_or_lt with rfl | h0
  · obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_zero i
    rw [he 0 ⟨le_rfl, h.pos.le⟩ u hp.2]
    left
    rw [mul_zero, neg_zero, Complex.ofReal_zero, T.core]
    exact mem_iUnion.2 ⟨j, _, rfl⟩
  rcases hp.1.2.eq_or_lt with rfl | h1
  · obtain ⟨j, t, c, k, -, -, -, he⟩ := h.exists_end_one i
    rw [he 1 ⟨by linarith [h.pos], le_rfl⟩ u hp.2]
    left
    rw [sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T.core]
    exact mem_iUnion.2 ⟨j, _, rfl⟩
  · exact Or.inr (h.mem_page i (s, u) ⟨⟨h0, h1⟩, hp.2⟩).1

/-- **A thinner strip.** -/
theorem thin (h : IsStripSystem π T δ F) (i : κ) {δ' r : ℝ} (hδ' : 0 < δ') (hδ : δ' ≤ δ)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    IsStripSystem π T δ' fun (_ : Unit) z => F i (z.1, r * z.2) := by
  have hI : ∀ z ∈ Icc (-1 : ℝ) 1, r * z ∈ Icc (-1 : ℝ) 1 := fun z hz =>
    ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  have hO : ∀ z ∈ Ioo (-1 : ℝ) 1, r * z ∈ Ioo (-1 : ℝ) 1 := fun z hz =>
    ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
  let e : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (r • ContinuousLinearMap.snd ℝ ℝ ℝ)
  refine ⟨hδ', hδ.trans h.le_quarter, fun _ => ?_, fun _ => ?_, fun i j hij => absurd rfl hij,
    fun _ p hp => h.mem_page i _ ⟨hp.1, hI _ hp.2⟩, fun _ => ?_, fun _ p hp => ?_, fun _ => ?_,
    fun _ => ?_⟩
  · exact (h.continuousOn i).comp e.continuous.continuousOn fun z hz => ⟨hz.1, hI _ hz.2⟩
  · intro z hz w hw he
    have h1 := Prod.ext_iff.1 (h.injOn i (x₁ := e z) (x₂ := e w) ⟨hz.1, hI _ hz.2⟩
      ⟨hw.1, hI _ hw.2⟩ he)
    exact Prod.ext h1.1 (mul_left_cancel₀ hr.ne' h1.2)
  · exact (h.contMDiffOn i).comp e.contDiff.contMDiff.contMDiffOn fun z hz => ⟨hz.1, hO _ hz.2⟩
  · have hep : e p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := ⟨hp.1, hO _ hp.2⟩
    have h1 := mfderiv_comp p (g := F i) (f := e)
      (((h.contMDiffOn i).contMDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
        hep)).mdifferentiableAt (by simp))
      e.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, e.fderiv] at h1
    show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (F i ∘ e) p)
    rw [h1]
    refine (h.mfderiv_injective i _ hep).comp fun v w hvw => ?_
    have h2 := Prod.ext_iff.1 hvw
    exact Prod.ext h2.1 (mul_left_cancel₀ hr.ne' h2.2)
  · obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := h.exists_end_one i
    refine ⟨j, t, c * r, k, mul_pos hc hr, hk, hk1, fun s hs u hu => ?_⟩
    rw [he s ⟨by linarith [hs.1], hs.2⟩ _ (hI u hu), mul_assoc]
  · obtain ⟨j, t, c, k, hc, hk, hk1, he⟩ := h.exists_end_zero i
    refine ⟨j, t, c * r, k, mul_pos hc hr, hk, hk1, fun s hs u hu => ?_⟩
    rw [he s ⟨hs.1, hs.2.trans hδ⟩ _ (hI u hu), mul_assoc]

end FarFloer.Contact.IsStripSystem
