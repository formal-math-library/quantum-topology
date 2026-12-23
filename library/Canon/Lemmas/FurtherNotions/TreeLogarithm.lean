import Canon.Lemmas.Kontsevich.Bracketed.FirstTree
import Canon.Lemmas.FurtherNotions.BracketedIntegral

/-!
# The logarithm of the tree reduction of the integral of a string link

The tree reduction of the Kontsevich integral of a string link is given by series of diagrams with
coloured legs. These have the constant term `1`, and their logarithms, for disjoint union, have no
trees in low degrees exactly when the first Milnor invariants vanish. The same holds for the tree
reduction of the logarithm of the integral, for stacking.

## Main results

* `FurtherNotions.exists_mk_component_eq_treeReduction`: a tree reduction is given by a series.
* `FurtherNotions.component_zero_eq_one_of_mk_eq_treeReduction`: the constant term.
* `FurtherNotions.forall_component_log_mem_cyclePart_iff`: the logarithm and the Milnor invariants.
* `FurtherNotions.forall_treeReduction_log_eq_zero_iff`: the same for the tree reduction of the
  logarithm.
-/

open GradedCompletion Jacobi Jacobi.TangleSpace Kontsevich
open FurtherNotions.BracketedIntegral

namespace FurtherNotions

/-- A series with the constant term `1` and its logarithm have their terms of the degrees from `1`
to `k - 1` in a two-sided ideal `N` at the same time. -/
private theorem forall_pos_component_log_mem_iff {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A]
    [Algebra R A] {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] {N : Submodule R A}
    (hl : ∀ y, ∀ x ∈ N, y * x ∈ N) (hr : ∀ y, ∀ x ∈ N, x * y ∈ N) {g : GradedCompletion 𝒜}
    (hg : component 𝒜 0 g = 1) {k : ℕ} :
    (∀ d, 1 ≤ d → d < k → component 𝒜 d (log g) ∈ N) ↔
      ∀ d, 1 ≤ d → d < k → component 𝒜 d g ∈ N := by
  refine .trans ⟨fun h n hn => ?_, fun h d _ hd => h d hd⟩ <| (forall_component_log_mem_iff hl hr
    hg).trans ⟨fun h d h1 hd => h d hd h1, fun h n hn h1 => h n h1 hn⟩
  obtain rfl | h0 := n.eq_zero_or_pos
  · rw [component_zero_log]
    exact zero_mem _
  · exact h n h0 hn

variable {K : Type*} [Field K] {m : ℕ}

/-- The tree reduction of a series of diagrams on the strands is given by a series of diagrams with
coloured legs. -/
theorem exists_mk_component_eq_treeReduction [CharZero K]
    (z : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))) :
    ∃ x : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.asterisk)),
      ∀ n, Submodule.Quotient.mk (component _ n x) = treeReduction z n :=
  ⟨⟨PowerSeries.mk fun n => (Forest.strandSymm K m).symm (component _ n z), fun n => by
      rw [PowerSeries.coeff_mk]
      exact strandSymm_symm_mem_degreePart (component_mem n z)⟩, fun n => by
    rw [component_apply, PowerSeries.coeff_mk, treeReduction_eq_mkQ, Submodule.mkQ_apply]⟩

variable {x : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.asterisk))}

/-- A series of diagrams with coloured legs that gives the tree reduction of a series with the
constant term `1` has itself the constant term `1`. -/
theorem component_zero_eq_one_of_mk_eq_treeReduction [CharZero K]
    {z : GradedCompletion (degreePart K (fun _ : Fin m => SiteKind.interval))}
    (hz : component _ 0 z = 1)
    (hx : Submodule.Quotient.mk (component _ 0 x) = treeReduction z 0) : component _ 0 x = 1 := by
  rw [treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  have h := eq_smul_of_empty_of_mem_degreePart_zero K _ (sub_mem (component_mem 0 x)
    (strandSymm_symm_mem_degreePart (component_mem 0 z)))
  rw [legCount_eq_zero_of_mem_cyclePart K _ _ hx, zero_smul, sub_eq_zero, hz] at h
  exact h.trans <| (LinearEquiv.symm_apply_eq _).2 (symmetrization_of_of_numLegs_le_one K _ _ _
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩) (fun t ht => absurd (List.mem_finRange t) ht)
    (TangleDiagram.empty (Fin m)) fun _ _ => Nat.zero_le 1).symm

variable [iK : Algebra ℚ K] {φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
  {hφ : Associator.IsDrinfeldAssociator (1 : K) φ} {p : Fin m → ℝ} {T : TangleB m 0}
  {hT : T.IsStringLink p} {b : NonAssocWord Unit} {hb : b.length = m}

/-- The constant term of the integral of a string link is `1`. -/
theorem component_zero_bracketedIntegral {w : Fin m → ℤ} :
    component _ 0 (bracketedIntegral hφ hT hb w) = 1 := by
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb w
  rw [bracketedIntegral_eq_diagramIntegral hφ hT hb hD]
  exact component_zero_diagramIntegral (isGroupLike_associatorOfSeries hφ.groupLike) D

/-- **The tree logarithm and the Milnor invariants.** A series that gives the tree reduction of the
integral of a string link has a logarithm, for disjoint union, without trees in the degrees from `1`
to `k - 1` exactly when the Milnor invariants of length at most `k` vanish. -/
theorem forall_component_log_mem_cyclePart_iff [CharZero K]
    (hx : ∀ n, Submodule.Quotient.mk (component _ n x) =
      treeReduction (bracketedIntegral hφ hT hb 0) n) {k : ℕ} :
    (∀ d, 1 ≤ d → d < k → component _ d (log x) ∈ cyclePart K _) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
        hT.IsMilnorInvariant I j 0 := by
  have h0 := component_zero_eq_one_of_mk_eq_treeReduction component_zero_bracketedIntegral (hx 0)
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb 0
  rw [← forall_component_diagramIntegral_mem_cyclePart_iff hφ hT hD,
    ← bracketedIntegral_eq_diagramIntegral hφ hT hb hD, forall_pos_component_log_mem_iff
      (fun y _ h => stack_mem_cyclePart_right (fun _ => Or.inr rfl) y h)
      (fun y _ h => stack_mem_cyclePart_left (fun _ => Or.inr rfl) h y) h0]
  exact forall₃_congr fun d _ _ => by
    rw [← Submodule.Quotient.mk_eq_zero, hx d, treeReduction_eq_zero_iff]

variable (hφ hT hb) in
/-- **The tree part of the logarithm and the Milnor invariants.** The tree reduction of the
logarithm of the integral of a string link vanishes in the degrees from `1` to `k - 1` exactly when
the Milnor invariants of length at most `k` vanish. -/
theorem forall_treeReduction_log_eq_zero_iff [CharZero K] {k : ℕ} :
    (∀ d, 1 ≤ d → d < k → treeReduction (log (bracketedIntegral hφ hT hb 0)) d = 0) ↔
      ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
        hT.IsMilnorInvariant I j 0 := by
  obtain rfl : iK = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb 0
  simp only [treeReduction_eq_zero_iff]
  rw [forall_pos_component_log_mem_iff
      (fun y _ h => stack_mem_cyclePart_right (fun _ => Or.inl rfl) y h)
      (fun y _ h => stack_mem_cyclePart_left (fun _ => Or.inl rfl) h y)
      component_zero_bracketedIntegral, bracketedIntegral_eq_diagramIntegral hφ hT hb hD]
  exact forall_component_diagramIntegral_mem_cyclePart_iff hφ hT hD

end FurtherNotions
