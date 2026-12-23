/-
Gradient-like fields of a diagram of an open book cross the page of angle `0` forwards.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.LevelPositive
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.AdaptedForms
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.BookField

/-!
# Crossing a page

Let the lower body of a gradient-like field be the half of an open book with angles from `π` to
`2 π`.  Then the field crosses the page of angle `0` in the direction of the growing angle, and the
segments from fields across the pages to it have no zeros on the closed page.

## Main results

* `FurtherProofs.ContactClass.angularSpeed_pos_of_lowerFlow`: the direction.
* `FurtherProofs.ContactClass.segment_ne_zero_of_lowerFlow`: the segments.
-/

open Set Function Filter ComplexConjugate FloerAnalysis.SpinClass Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {θ : M → ℂ} {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)
  (hB : IsSupportingOpenBook.IsOpenBook o L θ)
  (hbelow : F.below = {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im ≤ 0})
  (hlevel : F.level = {q | q ∈ ⋃ i, range (L i) ∨ (θ q).im = 0})

include hB hbelow hlevel in
/-- **The field crosses the page of angle `0` forwards.** -/
theorem angularSpeed_pos_of_lowerFlow {q : M} (hq : q ∉ ⋃ i, range (L i)) (hq1 : θ q = 1) :
    0 < angularSpeed θ q (w q) := by
  have hnear : ∀ᶠ x in 𝓝 q, x ∉ ⋃ i, range (L i) := L.isClosed_carrier.isOpen_compl.mem_nhds hq
  have hd := (hB.1 q hq).1.mdifferentiableAt (by simp)
  have him : ∀ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun x => (θ x).im) q v = angularSpeed θ q v := fun v => by
    have h := mfderiv_comp_apply (g := Complex.imCLM) (f := θ) q
      Complex.imCLM.mdifferentiableAt hd v
    rw [Complex.imCLM.mfderiv_eq] at h
    have h1 : ∀ z : ℂ, (conj (θ q) * z).im = z.im := fun z => by rw [hq1, map_one, one_mul]
    exact h.trans (h1 _).symm
  rw [← him]
  refine FloerTheory.NegativeDefinite.mfderiv_pos_of_sides F (h := fun x => (θ x).im) (c := 0)
    (hlevel.ge (Or.inr (by rw [hq1, Complex.one_im])))
    (Complex.imCLM.mdifferentiableAt.comp q hd) ?_ ?_ fun h => (hB.1 q hq).2.2 <|
      ContinuousLinearMap.ext fun v => _root_.ContactClass.dC_eq_zero_of_im_eq_zero hB hq
        ((him v).symm.trans (by rw [h]; rfl))
  · filter_upwards [hnear] with x hx hxl
    exact (hlevel.le hxl).resolve_left hx
  · filter_upwards [hnear] with x hx hxl
    exact le_of_not_ge fun h => hxl.not_ge (hbelow.ge (Or.inr h))

include hB hbelow hlevel in
/-- **The segments from a field across the pages** have no zeros on the closed page. -/
theorem segment_ne_zero_of_lowerFlow {u : ∀ q : M, TangentSpace (𝓡 3) q} (hu : IsBookField L θ u)
    {q : M} (hq : q ∈ (⋃ i, range (L i)) ∪ {q | θ q = 1}) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • u q + t • w q ≠ 0 := by
  intro e
  by_cases hqB : q ∈ ⋃ i, range (L i)
  · obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hqB
    obtain ⟨a, ha, ha'⟩ := hu.core i r
    have hl : ∀ r, L i r ∈ F.level := fun r => hlevel.ge (Or.inl (mem_iUnion.2 ⟨i, r, rfl⟩))
    let D : TangentSpace (𝓡 3) (L i r) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F.f (L i r)
    have h1 : D (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) r (1 : ℝ)) = 0 := by
      have h := mfderiv_comp_apply (g := F.f) (f := L i) r (F.mdifferentiable_f _)
        ((L.contMDiff i).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [show F.f ∘ L i = fun _ => F.c from funext hl, mfderiv_const] at h
      exact h.symm
    have h2 : 0 < D (w (L i r)) := F.increasing _ (F.ne_zero_of_level (hl r))
    have h3 := congrArg D e
    rw [ha', map_add, map_smul, map_smul, map_smul, map_zero, h1, smul_zero, smul_zero,
      zero_add] at h3
    have h4 : t = 0 := (smul_eq_zero.1 h3).resolve_right h2.ne'
    rw [h4, sub_zero, one_smul, zero_smul, add_zero, ha'] at e
    exact L.mfderiv_ne_zero i r
      (ContinuousLinearMap.ext_ring ((smul_eq_zero.1 e).resolve_left ha.ne'))
  · have h := congrArg (angularSpeed θ q) e
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at h
    have h1 := mul_nonneg (sub_nonneg.2 ht.2) (hu.pos q hqB).le
    have h3 := angularSpeed_pos_of_lowerFlow F hB hbelow hlevel hqB (hq.resolve_left hqB)
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2] at h
      linarith [hu.pos q hqB]
    · linarith [mul_pos h2 h3]

end FurtherProofs.ContactClass
