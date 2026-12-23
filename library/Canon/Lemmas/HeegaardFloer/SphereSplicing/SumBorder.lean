/-
The border of a sphere sum and the border it comes from.
-/
import Canon.Lemmas.HeegaardFloer.SphereSplicing.SumFraming

/-!
# The border of a sphere sum

A field that carries one operator to another, and is invertible off finitely many points, makes a
border of the second operator out of one of the first.  If the new border frames the second
operator, the old one frames the first, as soon as the solutions that vanish on the cokernels come
through the field.

## Main results

* `HeegaardFloer.SphereSplicing.isFraming_of_isFraming_sphereSumBorder`: the old border is a
  framing if the new one is.
-/

open Set Filter SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped ContDiff Topology

noncomputable section

namespace HeegaardFloer.SphereSplicing

variable {d n : ℕ} {D D' : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
  {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin n → ℝ × ℝ}
  {v : Fin n → (Fin d → ℂ) →L[ℝ] ℂ}

/-- The field of a zero map is injective on sections that are continuous at the points. -/
theorem eq_of_fieldMul_eq (h : IsZeroMap D D' M p v) {f g : ℝ × ℝ → Fin d → ℂ}
    (hf : ∀ q ∉ strip, f q = 0) (hg : ∀ q ∉ strip, g q = 0) (hfc : ∀ k, ContinuousAt f (p k))
    (hgc : ∀ k, ContinuousAt g (p k)) (hfg : fieldMul M f = fieldMul M g) : f = g := by
  funext q
  have hoff : ∀ x ∉ range p, f x = g x := fun x hp => by
    by_cases hx : x ∈ strip
    · exact (h.bijective x hx hp).1 (congrFun hfg x)
    · rw [hf x hx, hg x hx]
  by_cases hp : q ∈ range p
  · obtain ⟨k, rfl⟩ := hp
    by_contra hne
    obtain ⟨x, hx, hxs⟩ := ((finite_range p).countable.dense_compl ℝ).inter_nhds_nonempty
      (((hfc k).prodMk (hgc k)).eventually ((isClosed_diagonal.isOpen_compl).mem_nhds hne))
    exact hxs (hoff x hx)
  · exact hoff q hp

/-- Decaying sections are continuous at the points of a zero map. -/
theorem continuousAt_of_mem_stripTargets (h : IsZeroMap D D' M p v) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : f ∈ stripTargets d) (k : Fin n) : ContinuousAt f (p k) :=
  (hf.2.1.contDiffAt (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds (h.interior k))
    fun _ hx => ⟨Ioo_subset_Icc_self hx.1, mem_univ _⟩)).continuousAt

/-- **A border frames the first operator of a zero map** when its sum frames the second one, and
the sections that vanish on the cokernels come through the field. -/
theorem isFraming_of_isFraming_sphereSumBorder (h : IsZeroMap D D' M p v)
    (hdiv : ∀ η ∈ stripSections d, ∀ g ∈ stripTargets d, D' η = fieldMul M g →
      (∀ k, v k (η (p k)) = 0) → ∃ ξ ∈ stripSections d, fieldMul M ξ = η)
    (hD0 : ∀ ξ ∈ stripSections d, ∀ q ∉ strip, D ξ q = 0)
    (hD : ∀ ξ ∈ stripSections d, ∀ k, ContinuousAt (D ξ) (p k)) {f : StripBorder d}
    (hψ : ∀ j, f.ψ j ∈ stripTargets d) (hQf : ∀ i, (fun u => f.Q u i) ∈ stripForms d)
    {Q : (ℝ × ℝ → Fin d → ℂ) → Fin f.n → ℝ}
    (hQ : ∀ ξ ∈ stripSections d, Q (fun q => M q (ξ q)) = f.Q ξ)
    (hF : (StripRep.sphereSumBorder f M Q p v).IsFraming D' (stripSections d) (stripTargets d)
      (stripForms d)) :
    f.IsFraming D (stripSections d) (stripTargets d) (stripForms d) := by
  refine ⟨hψ, hQf, fun u _ w _ => funext fun i => ?_, fun t u _ => funext fun i => ?_,
    fun w hw y => ?_⟩
  · obtain ⟨q, ℓ, -, hi⟩ := hQf i
    exact (congrFun hi _).trans ((map_add ℓ _ _).trans
      (congrArg₂ (· + ·) (congrFun hi u).symm (congrFun hi w).symm))
  · obtain ⟨q, ℓ, -, hi⟩ := hQf i
    exact (congrFun hi _).trans ((map_smul ℓ _ _).trans (congrArg (t • ·) (congrFun hi u).symm))
  obtain ⟨⟨η, x : Fin f.m → ℝ⟩, ⟨hη, hx⟩, huniq⟩ := hF.2.2.2.2 (fieldMul M w)
    (h.mapsTo_targets w hw) (Fin.append y 0 : Fin (f.n + n * 2) → ℝ)
  have hext (η w : ℝ × ℝ → Fin d → ℂ) (x : Fin f.m → ℝ) := (extend_sphereSumBorder_iff (D' := D')
    (M := M) (Q := Q) (p := p) (v := v) η x w (Fin.append y 0 : Fin (f.n + n * 2) → ℝ))
  simp only [Fin.append_left, Fin.append_right] at hext
  obtain ⟨h1, h2, h3⟩ := (hext _ _ _).1 hx
  have hsum : ∑ j, x j • f.ψ j ∈ targetSubmodule d := sum_mem fun j _ =>
    (targetSubmodule d).smul_mem _ (hψ j)
  have hMsum (x : Fin f.m → ℝ) : ∑ j, x j • fieldMul M (f.ψ j) = fieldMul M (∑ j, x j • f.ψ j) := by
    simp [map_sum]
  obtain ⟨ξ, hξ, rfl⟩ := hdiv η hη (w - ∑ j, x j • f.ψ j) ((targetSubmodule d).sub_mem hw hsum)
    (by rw [map_sub, ← h1, hMsum, add_sub_cancel_right]) h3
  refine ⟨(ξ, x), ⟨hξ, Prod.ext ?_ ?_⟩, fun ⟨ξ', x'⟩ ⟨hξ', hx'⟩ => ?_⟩
  · have h4 : D ξ = w - ∑ j, x j • f.ψ j := eq_of_fieldMul_eq h (hD0 ξ hξ)
      ((targetSubmodule d).sub_mem hw hsum).1 (hD ξ hξ)
      (continuousAt_of_mem_stripTargets h ((targetSubmodule d).sub_mem hw hsum))
      (by rw [← h.operator_comp ξ hξ, map_sub, ← h1, hMsum, add_sub_cancel_right])
    exact (congrArg (· + _) h4).trans (sub_add_cancel _ _)
  · exact (congrArg (· + _) (hQ ξ hξ).symm).trans h2
  · obtain ⟨h4, h5⟩ := Prod.mk_inj.1 hx'
    have h6 := huniq (fieldMul M ξ', x') ⟨h.mapsTo_sections ξ' hξ', (hext _ _ _).2 ⟨?_, ?_, fun k =>
        (h.eq_zero_iff k _).2 ⟨ξ' (p k), rfl⟩⟩⟩
    · obtain ⟨h7, h8⟩ := Prod.mk_inj.1 h6
      exact Prod.ext (eq_of_fieldMul_eq h hξ'.1.1 hξ.1.1 (continuousAt_of_mem_stripTargets h hξ'.1)
        (continuousAt_of_mem_stripTargets h hξ.1) h7) h8
    · rw [h.operator_comp ξ' hξ', hMsum, ← map_add]
      exact congrArg (fieldMul M) h4
    · exact (congrArg (· + _) (hQ ξ' hξ')).trans h5

end HeegaardFloer.SphereSplicing
