import Canon.Kontsevich.StringLink
import Canon.Jacobi.TreeMap
import Canon.Algebra.Lie.BracketKernel
import Canon.Lemmas.Jacobi.Forest.HumpCycles
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.TreeMapValues
import Canon.Lemmas.Jacobi.TreeKernel
import Canon.Lemmas.RingTheory.GradedCompletionLogIdeal

/-!
# From the integral without framing to the logarithm

The analysis and the algebra of the proof of Habegger and Masbaum's theorem are about the terms
`Z'_n` of the integral before the correction for the framing and the normalisation at the maxima.
This file carries the conclusions to the framed, normalised Kontsevich integral `Z(T)` of a string
link `T` with the zero framing and to its logarithm. Modulo the diagrams with a cycle,

* the term of degree `n` of `Z(T)` is `Z'_n`: the factors of the normalisation are trivial
  modulo cycles, and the zero framing changes nothing;
* if `Z'_n` is a combination of diagrams with a cycle for `0 < n < k`, then so is the term of
  degree `n < k` of `log Z(T)`, and its term of degree `k` is `Z'_k`: the diagrams with a cycle
  span an ideal for the stacking product.

## Main results

* `Kontsevich.component_log_stringLinkIntegral_mem_cyclePart`: the terms below degree `k`.
* `Kontsevich.component_log_stringLinkIntegral_sub_mem_cyclePart`: the term of degree `k`.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

section Stack

variable {k : Type*} [CommRing k] {S : Type} {κ : S → SiteKind}

/-- Stacking a diagram before a diagram that has a cycle gives a diagram that has a cycle. -/
theorem hasCycle_stack_right (D : TangleDiagram S) {E : TangleDiagram S}
    (h : E.graph.HasCycle) : (D.stack E).graph.HasCycle :=
  Diagram.HasCycle.of_injective (fun x => Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr x))
    (fun x y hxy => Sum.inr_injective ((Diagram.sumEquiv _ _ _ _).injective hxy))
    (fun x => stack_pair_inr D E x)
    (by
      rintro (⟨v, i⟩ | l) (⟨w, j⟩ | m) h <;>
        simp_all [Diagram.vertexOf, Diagram.sumEquiv]) h

/-- The span of the diagrams with a cycle absorbs the stacking product on the left: the product
of any element with a combination of diagrams with a cycle is such a combination. -/
theorem stack_mem_cyclePart_right (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (y : TangleSpace k κ) {x : TangleSpace k κ} (hx : x ∈ cyclePart k κ) :
    stack k κ hκ y x ∈ cyclePart k κ := by
  induction y using induction_on with
  | h0 =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | hof D =>
    refine Submodule.span_induction
      (p := fun x _ => stack k κ hκ (of k κ D) x ∈ cyclePart k κ) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨E, hE, rfl⟩
      rw [stack_of_of]
      exact Submodule.subset_span ⟨_, hasCycle_stack_right D hE, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro a b _ _ ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    · intro r a _ ha
      rw [map_smul]
      exact Submodule.smul_mem _ r ha
  | hadd a b ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ ha hb
  | hsmul r a ha =>
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r ha

end Stack

section Symmetrization

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {l : List S}
  {κ κ' : S → SiteKind}

/-- The symmetrization map along a list of colours keeps the degree. -/
theorem symmetrization_mem_degreePart (hl : l.Nodup)
    (h : ∀ s ∈ l, κ s = SiteKind.asterisk ∧ κ' s = SiteKind.interval)
    (hκ : ∀ t, t ∉ l → κ' t = κ t) {n : ℕ} {x : TangleSpace k κ} (hx : x ∈ degreePart k κ n) :
    symmetrization k l κ κ' hl h hκ x ∈ degreePart k κ' n := by
  refine Submodule.span_induction
    (p := fun x _ => symmetrization k l κ κ' hl h hκ x ∈ degreePart k κ' n) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨D, hD, rfl⟩
    have h1 : symmetrization k l κ κ' hl h hκ (of k κ D) =
        reorderingSum κ' l (fun n => (n.factorial : k)⁻¹) D := lift_of _ _ _ _ _ _ D
    rw [h1, ← hD]
    exact reorderingSum_mem_degreePart _ D
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

end Symmetrization

end TangleSpace

end Jacobi

namespace Kontsevich

open Jacobi TangleSpace stringLinkIntegral

variable {m : ℕ}

/-- The term of degree `d` of the Kontsevich integral of a framed string link. -/
theorem component_stringLinkIntegral (T : TangleB m 0) (w : Fin m → ℤ) (d : ℕ) :
    GradedCompletion.component _ d (stringLinkIntegral T w) = term T w d :=
  PowerSeries.coeff_mk d _

/-- On the strands the span of the diagrams with a cycle absorbs the product on the left. -/
theorem mul_mem_cyclePart (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))
    {x : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (hx : x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) :
    y * x ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) :=
  stack_mem_cyclePart_right (fun _ => Or.inl rfl) y hx

/-- If the terms of degree `0 < n < k` of the integral without framing are combinations of
diagrams with a cycle, then so are the terms of degree `0 < n < k` of the Kontsevich integral
with the zero framing. -/
theorem component_stringLinkIntegral_mem_cyclePart {T : TangleB m 0} {k : ℕ}
    (hlow : ∀ n, 0 < n → n < k →
      unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    {n : ℕ} (hn0 : 0 < n) (hn : n < k) :
    GradedCompletion.component _ n (stringLinkIntegral T 0) ∈
      cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  rw [component_stringLinkIntegral]
  have h := Submodule.add_mem _ (term_zero_sub_unframedTerm_mem_cyclePart T n) (hlow n hn0 hn)
  rwa [sub_add_cancel] at h

/-- If the terms of degree `0 < n < k` of the integral without framing are combinations of
diagrams with a cycle, then so are the terms of degree `n < k` of the logarithm of the
Kontsevich integral with the zero framing. -/
theorem component_log_stringLinkIntegral_mem_cyclePart {T : TangleB m 0} {k : ℕ}
    (hlow : ∀ n, 0 < n → n < k →
      unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval))
    {n : ℕ} (hn : n < k) :
    GradedCompletion.component _ n (GradedCompletion.log (stringLinkIntegral T 0)) ∈
      cyclePart ℂ (fun _ : Fin m => SiteKind.interval) :=
  GradedCompletion.component_log_mem (fun y _ hx => mul_mem_cyclePart y hx)
    ((component_stringLinkIntegral T 0 0).trans (term_zero T 0))
    (fun _ hi0 hi => component_stringLinkIntegral_mem_cyclePart hlow hi0 hi) hn

/-- If the terms of degree `0 < n < k` of the integral without framing are combinations of
diagrams with a cycle, then the term of degree `k` of the logarithm of the Kontsevich integral
with the zero framing is the term of degree `k` of the integral without framing, up to a
combination of diagrams with a cycle. -/
theorem component_log_stringLinkIntegral_sub_mem_cyclePart {T : TangleB m 0} {k : ℕ}
    (hk : 0 < k)
    (hlow : ∀ n, 0 < n → n < k →
      unframedTerm T n ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval)) :
    GradedCompletion.component _ k (GradedCompletion.log (stringLinkIntegral T 0)) -
        unframedTerm T k ∈ cyclePart ℂ (fun _ : Fin m => SiteKind.interval) := by
  have h1 := GradedCompletion.component_log_sub_mem (fun y _ hx => mul_mem_cyclePart y hx)
    ((component_stringLinkIntegral T 0 0).trans (term_zero T 0)) hk
    (fun _ hi0 hi => component_stringLinkIntegral_mem_cyclePart hlow hi0 hi)
  rw [component_stringLinkIntegral] at h1
  have h := Submodule.add_mem _ h1 (term_zero_sub_unframedTerm_mem_cyclePart T k)
  rwa [sub_add_sub_cancel] at h

end Kontsevich

end
