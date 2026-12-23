import Canon.Lemmas.Jacobi.Wheeling.ContractKirchhoff
import Canon.Lemmas.Jacobi.Wheeling.LegsOnly

/-!
# The contraction of link relators against several colours

The statement of `ContractKirchhoff.lean` for a factor with legs at any number of colours. Let
`U` have legs at the colour `t` and at the colours of a finite set `P` only. The contraction of
`y` and `t` carries the product of a link relator at `y`, without further legs at these colours,
and `U` into the span of the link relators at the colours of `P`.

The projection onto the diagrams without legs at finitely many colours turns the link relators
at a colour `y` into relators without further legs at these colours.

## Main statements

* `Jacobi.TangleSpace.contract_mul_mem_biSup_linkRelators`: the contraction of link relators.
* `Jacobi.TangleSpace.exists_proj_linkRelatorsAvoiding`: the projection.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [Field k] {S : Type} (κ : S → SiteKind)

/-- The Kirchhoff law on the second factor of a product, for finitely many colours. Let the only
possible leg of `D` at the colours of `P` be `ℓ`, and let all legs of `U` lie at these colours.
Then the link relators of `ℓ` at these colours in the product of `D` and `U` have sum zero. -/
theorem sum_linkRelator_stack_eq_zero [CharZero k] (P : Finset S) (D U : TangleDiagram S)
    (ℓ : D.L) (hD : ∀ c ∈ P, ∀ l ∈ D.legs c, l = ℓ)
    (hU : ∀ l : U.L, ∃ c ∈ P, l ∈ U.legs c) :
    ∑ c ∈ P, linkRelator κ c (D.stack U) (Sum.inl ℓ) = (0 : TangleSpace k κ) := by
  classical
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  unfold linkRelator
  rw [Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (sum_fuse_stack_right_eq_zero κ D U (Sum.inl ℓ))
  obtain ⟨v | u, hv⟩ := v
  · refine Eq.trans (Finset.sum_eq_zero fun c hc => if_neg fun h => ?_) (if_neg ?_).symm
    · exact hv (congrArg Sum.inl (hD c hc v ((inl_mem_stack_legs D U c v).mp h)))
    · rintro ⟨u, hu⟩
      exact Sum.inl_ne_inr hu
  · obtain ⟨c₀, hc₀, hu⟩ := hU u
    refine Eq.trans (Finset.sum_eq_single c₀ (fun c _ hc => if_neg fun h => ?_)
      fun h => absurd hc₀ h) ?_
    · exact U.legs_disjoint c c₀ hc ((inr_mem_stack_legs D U c u).mp h) hu
    · refine (if_pos ((inr_mem_stack_legs D U c₀ u).mpr hu)).trans (if_pos ?_).symm
      exact ⟨u, rfl⟩

variable [CharZero k] [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- **The contraction of link relators against several colours.** -/
theorem contract_mul_mem_biSup_linkRelators {y t : S} (hy : κ y = SiteKind.asterisk)
    (ht : κ t = SiteKind.asterisk) (hyt : y ≠ t) {P : Finset S} (hyP : y ∉ P) (htP : t ∉ P)
    {R : TangleSpace k κ} (hR : R ∈ linkRelatorsAvoiding (k := k) κ y (insert t (↑P : Set S)))
    {U : TangleSpace k κ} (hU : U ∈ legsOnly k κ (insert t (↑P : Set S))) :
    contract κ y t hy ht (R * U) ∈ ⨆ p ∈ P, linkRelators (k := k) κ p := by
  classical
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  refine map_mem_of_mem_legSpan (contract κ y t hy ht ∘ₗ LinearMap.mulLeft k R)
    (⨆ p ∈ P, linkRelators κ p)
    (fun W hW => ?_) hU
  have key : linkRelatorsAvoiding (k := k) κ y (insert t ↑P)
      ≤ (⨆ p ∈ P, linkRelators (k := k) κ p).comap
          (contract κ y t hy ht ∘ₗ LinearMap.mulRight k (of k κ W)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t', ℓ, ht', hℓ, hD, rfl⟩
    change contract κ y t hy ht (linkRelator κ y D ℓ * of k κ W) ∈ ⨆ p ∈ P, linkRelators (k := k) κ p
    have hWy : W.legs y = [] := List.length_eq_zero_iff.mp (hW y fun h =>
      (Set.mem_insert_iff.mp h).elim hyt (fun h' => hyP (Finset.mem_coe.mp h')))
    have hWl : ∀ l : W.L, ∃ c ∈ insert t P, l ∈ W.legs c := fun l => by
      obtain ⟨c, hc, hl⟩ := exists_mem_legs_of_forall_numLegs_eq_zero hW l
      exact ⟨c, by simpa using hc, hl⟩
    have hsum := congrArg (contract κ y t hy ht) (sum_linkRelator_stack_eq_zero (k := k) κ
      (insert t P) D W ℓ (fun c hc => hD c (by simpa using hc)) hWl)
    rw [map_sum, Finset.sum_insert htP, map_zero] at hsum
    have hAS := contract_linkRelator_add (k := k) κ y t hy ht hyt (D.stack W) (Sum.inl ℓ)
    rw [linkRelator_mul_of κ D W ℓ hWy,
      (eq_neg_of_add_eq_zero_left hAS).trans (eq_neg_of_add_eq_zero_right hsum).symm]
    refine Submodule.sum_mem _ fun p hp => Submodule.mem_iSup_of_mem p
      (Submodule.mem_iSup_of_mem hp ?_)
    exact contract_linkRelator_mem κ y t p hy ht (fun h => hyP (h ▸ hp)) (fun h => htP (h ▸ hp))
      (D.stack W) (Sum.inl ℓ) ht' ((inl_mem_stack_legs D W t' ℓ).mpr hℓ)
  exact key hR

omit [CharZero k] in
/-- For finitely many plain colours, a linear map that sends, for every colour `y`, the link
relators at `y` to relators without further legs at these colours and fixes what the projections
onto the diagrams without legs at each of these colours fix. -/
theorem exists_proj_linkRelatorsAvoiding (F : Finset S) (hF : ∀ s ∈ F, κ s = SiteKind.asterisk) :
    ∃ π : TangleSpace k κ →ₗ[k] TangleSpace k κ,
      (∀ y, ∀ R ∈ linkRelators (k := k) κ y, π R ∈ linkRelatorsAvoiding κ y ↑F) ∧
        ∀ f, (∀ s (hs : s ∈ F), legFree κ s (Or.inl (hF s hs)) f = f) → π f = f := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨LinearMap.id, fun y R hR => ?_, fun f _ => rfl⟩
    rw [Finset.coe_empty]
    exact linkRelators_le_linkRelatorsAvoiding_empty κ y hR
  | insert a F ha ih =>
    obtain ⟨π, h1, h2⟩ := ih fun s hs => hF s (Finset.mem_insert_of_mem hs)
    refine ⟨legFree κ a (Or.inl (hF a (Finset.mem_insert_self a F))) ∘ₗ π, fun y R hR => ?_,
      fun f hf => ?_⟩
    · rw [Finset.coe_insert]
      exact legFree_mem_linkRelatorsAvoiding κ (Or.inl (hF a (Finset.mem_insert_self a F)))
        (h1 y R hR)
    · rw [LinearMap.comp_apply, h2 f fun s hs => hf s (Finset.mem_insert_of_mem hs)]
      exact hf a (Finset.mem_insert_self a F)

omit [CharZero k] hκ in
/-- Link relators without further legs at a set of colours are so for every smaller set. -/
theorem linkRelatorsAvoiding_anti (y : S) {T T' : Set S} (h : T ⊆ T') :
    linkRelatorsAvoiding (k := k) κ y T' ≤ linkRelatorsAvoiding κ y T :=
  Submodule.span_mono fun _ ⟨D, t, ℓ, ht, hℓ, hD, hx⟩ =>
    ⟨D, t, ℓ, ht, hℓ, fun c hc => hD c (h hc), hx⟩

end TangleSpace

end Jacobi

end
