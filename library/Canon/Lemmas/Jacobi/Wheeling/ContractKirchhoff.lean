import Canon.Lemmas.Jacobi.Wheeling.ContractAntisymm
import Canon.Lemmas.Jacobi.Wheeling.ContractLinkMem
import Canon.Lemmas.Jacobi.Wheeling.Locality
import Canon.Lemmas.Jacobi.Wheeling.SiteEmb

/-!
# The contraction of link relators

Let `y`, `t` and `p` be plain colours, let `D` be a diagram whose only possible leg of the
colours `t` and `p` is a free leg `ℓ`, and let `U` be a diagram all of whose legs have the
colours `t` and `p`. In the product of `D` and `U`, merging `ℓ` into the legs of colour `t` and
merging it into the legs of colour `p` give opposite results: this is the Kirchhoff law on the
factor `U`. The contraction of the colours `y` and `t` is antisymmetric on the link relators at
`y` and `t` and keeps the link relators at `p`. Hence the contraction carries the product of the
link relator of `ℓ` at `y` in `D` and of `U` into the span of the link relators at `p`.

## Main statements

* `Jacobi.TangleSpace.linkRelator_stack_add_linkRelator_stack`: the Kirchhoff law on the second
  factor of a product, for two colours.
* `Jacobi.TangleSpace.contract_linkRelator_mul_of_mem`: the contraction of a link relator times
  a diagram.
* `Jacobi.TangleSpace.contract_legFree_legFree_mul_embedSites_mem`: the contraction of a link
  relator at `y` without legs at `t` and `p`, times a diagram with legs at `t` and `p` only.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V W L M : Type*}

/-- No edge of a disjoint union of two graphs leaves the second graph. -/
theorem adj_sum_of_mem_range_inr (D : Diagram V L) (E : Diagram W M)
    (a b : (V ⊕ W) ⊕ (L ⊕ M)) (h : (D.sum E).Adj a b)
    (ha : a ∈ Set.range (Sum.map Sum.inr Sum.inr : W ⊕ M → (V ⊕ W) ⊕ (L ⊕ M))) :
    b ∈ Set.range (Sum.map Sum.inr Sum.inr : W ⊕ M → (V ⊕ W) ⊕ (L ⊕ M)) := by
  obtain ⟨x, rfl, rfl⟩ := h
  obtain ⟨z, rfl⟩ := (sumEquiv V W L M).surjective x
  rcases z with y | w
  · exfalso
    obtain ⟨c, hc⟩ := ha
    have h2 := hc.trans (vertexOf_sumEquiv_inl (W := W) (M := M) y)
    generalize vertexOf y = u at h2
    rcases c with c | c <;> rcases u with u | u
    · exact Sum.inr_ne_inl (Sum.inl_injective h2)
    · exact Sum.inl_ne_inr h2
    · exact Sum.inr_ne_inl h2
    · exact Sum.inr_ne_inl (Sum.inr_injective h2)
  · refine ⟨vertexOf (E.pair w), ?_⟩
    rw [← vertexOf_sumEquiv_inr]
    exact congrArg vertexOf (sum_pair_inr D E w).symm

end Diagram

namespace TangleSpace

open TangleDiagram Diagram

variable {k : Type*} [CommRing k] {S : Type} (κ : S → SiteKind)

open Classical in
/-- The Kirchhoff law on the second factor of a product: the diagrams in which a leg `ℓ` of the
product of `D` and `U` is merged into the other legs of `U` have classes with sum zero. -/
theorem sum_fuse_stack_right_eq_zero [Invertible (2 : k)] (D U : TangleDiagram S)
    (ℓ : (D.stack U).L) :
    ∑ v : {v : (D.stack U).L // v ≠ ℓ},
      (if ∃ u : U.L, v.1 = Sum.inr u then of k κ ((D.stack U).fuse v.1 ℓ v.2) else 0) = 0 := by
  have h := sum_fuse_eq_zero (k := k) (κ := κ) (D.stack U) ℓ
    (Set.range (Sum.map Sum.inr Sum.inr : U.V ⊕ U.L → (D.V ⊕ U.V) ⊕ (D.L ⊕ U.L)))
    (adj_sum_of_mem_range_inr D.graph U.graph)
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) h
  refine if_congr ⟨?_, ?_⟩ rfl rfl
  · rintro ⟨u, hu⟩
    exact ⟨Sum.inr u, congrArg Sum.inr hu.symm⟩
  · rintro ⟨c | c, hc⟩
    · exact absurd hc (by simp)
    · exact ⟨c, (Sum.inr_injective hc).symm⟩

open Classical in
/-- The Kirchhoff law on the second factor of a product, for two colours. Let the only possible
leg of `D` of the colours `t` and `p` be `ℓ`, and let all legs of `U` have the colours `t` and
`p`. Then, in the product of `D` and `U`, the link relator of `ℓ` at `t` and its link relator at
`p` have sum zero. -/
theorem linkRelator_stack_add_linkRelator_stack [Invertible (2 : k)] {t p : S} (htp : t ≠ p)
    (D U : TangleDiagram S) (ℓ : D.L) (hDt : ∀ l ∈ D.legs t, l = ℓ)
    (hDp : ∀ l ∈ D.legs p, l = ℓ) (hU : ∀ l : U.L, l ∈ U.legs t ∨ l ∈ U.legs p) :
    linkRelator κ t (D.stack U) (Sum.inl ℓ) + linkRelator κ p (D.stack U) (Sum.inl ℓ)
      = (0 : TangleSpace k κ) := by
  unfold linkRelator
  rw [← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_)
    (sum_fuse_stack_right_eq_zero κ D U (Sum.inl ℓ))
  obtain ⟨v | u, hv⟩ := v
  · have h1 : (Sum.inl v : D.L ⊕ U.L) ∉ (D.stack U).legs t := fun h =>
      hv (congrArg Sum.inl (hDt v ((inl_mem_stack_legs_iff D U t v).mp h)))
    have h2 : (Sum.inl v : D.L ⊕ U.L) ∉ (D.stack U).legs p := fun h =>
      hv (congrArg Sum.inl (hDp v ((inl_mem_stack_legs_iff D U p v).mp h)))
    have h3 : ¬ ∃ u : U.L, (Sum.inl v : D.L ⊕ U.L) = Sum.inr u := by
      rintro ⟨u, hu⟩
      exact Sum.inl_ne_inr hu
    exact (congrArg₂ (· + ·) (if_neg h1) (if_neg h2)).trans
      ((add_zero (0 : TangleSpace k κ)).trans (if_neg h3).symm)
  · have h3 : ∃ u' : U.L, (Sum.inr u : D.L ⊕ U.L) = Sum.inr u' := ⟨u, rfl⟩
    rcases hU u with h | h
    · have h1 : (Sum.inr u : D.L ⊕ U.L) ∈ (D.stack U).legs t :=
        (inr_mem_stack_legs_iff D U t u).mpr h
      have h2 : (Sum.inr u : D.L ⊕ U.L) ∉ (D.stack U).legs p := fun h' =>
        (D.stack U).legs_disjoint t p htp h1 h'
      exact (congrArg₂ (· + ·) (if_pos h1) (if_neg h2)).trans
        ((add_zero _).trans (if_pos h3).symm)
    · have h1 : (Sum.inr u : D.L ⊕ U.L) ∈ (D.stack U).legs p :=
        (inr_mem_stack_legs_iff D U p u).mpr h
      have h2 : (Sum.inr u : D.L ⊕ U.L) ∉ (D.stack U).legs t := fun h' =>
        (D.stack U).legs_disjoint t p htp h' h1
      exact (congrArg₂ (· + ·) (if_neg h2) (if_pos h1)).trans
        ((zero_add _).trans (if_pos h3).symm)

section contract

variable {k : Type*} [Field k] [CharZero k] {S : Type} (κ : S → SiteKind)
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)] {y t p : S}
  (hy : κ y = SiteKind.asterisk) (ht : κ t = SiteKind.asterisk)

/-- The contraction of a link relator times a diagram. Let `y`, `t`, `p` be distinct plain
colours, let the only possible leg of `D` of the colours `t` and `p` be the free leg `ℓ`, and
let all legs of `U` have the colours `t` and `p`. Then the contraction of the colours `y` and
`t`, applied to the product of the link relator of `ℓ` at `y` in `D` and of `U`, lies in the
span of the link relators at `p`. -/
theorem contract_linkRelator_mul_of_mem (hyt : y ≠ t) (hyp : y ≠ p) (htp : t ≠ p)
    (D U : TangleDiagram S) (ℓ : D.L) {t' : S}
    (ht' : κ t' = SiteKind.asterisk ∨ κ t' = SiteKind.circledAsterisk) (hℓ : ℓ ∈ D.legs t')
    (hDt : ∀ l ∈ D.legs t, l = ℓ) (hDp : ∀ l ∈ D.legs p, l = ℓ)
    (hU : ∀ l : U.L, l ∈ U.legs t ∨ l ∈ U.legs p) :
    contract κ y t hy ht (linkRelator κ y D ℓ * of k κ U) ∈ linkRelators κ p := by
  have : Invertible (2 : k) := invertibleOfNonzero two_ne_zero
  have hUy : U.legs y = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
    rcases hU a with h | h
    · exact U.legs_disjoint y t hyt ha h
    · exact U.legs_disjoint y p hyp ha h
  rw [linkRelator_mul_of κ D U ℓ hUy]
  have hAS := contract_linkRelator_add (k := k) κ y t hy ht hyt (D.stack U) (Sum.inl ℓ)
  have hKir := congrArg (contract κ y t hy ht)
    (linkRelator_stack_add_linkRelator_stack (k := k) κ htp D U ℓ hDt hDp hU)
  rw [map_add, map_zero] at hKir
  have hLNK := contract_linkRelator_mem (k := k) κ y t p hy ht (Ne.symm hyp) (Ne.symm htp)
    (D.stack U) (Sum.inl ℓ) ht' ((inl_mem_stack_legs_iff D U t' ℓ).mpr hℓ)
  rw [(eq_neg_of_add_eq_zero_left hAS).trans (eq_neg_of_add_eq_zero_right hKir).symm]
  exact hLNK

/-- The contraction of the colours `y` and `t` carries the product of a combination of link
relators at `y` of diagrams without further legs at `t` and `p` and of a diagram all of whose
legs have the colours `t` and `p` into the span of the link relators at `p`. -/
theorem contract_mul_of_mem_linkRelators (hyt : y ≠ t) (hyp : y ≠ p) (htp : t ≠ p)
    {R : TangleSpace k κ} (hR : R ∈ linkRelatorsAvoiding κ y (insert t (insert p ∅)))
    (U : TangleDiagram S) (hU : ∀ l : U.L, l ∈ U.legs t ∨ l ∈ U.legs p) :
    contract κ y t hy ht (R * of k κ U) ∈ linkRelators κ p := by
  have key : linkRelatorsAvoiding (k := k) κ y (insert t (insert p ∅)) ≤
      (linkRelators κ p).comap (contract κ y t hy ht ∘ₗ LinearMap.mulRight k (of k κ U)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, t', ℓ, ht', hℓ, hT, rfl⟩
    exact contract_linkRelator_mul_of_mem κ hy ht hyt hyp htp D U ℓ ht' hℓ
      (hT t (Set.mem_insert t _)) (hT p (Set.mem_insert_of_mem t (Set.mem_insert p ∅))) hU
  exact key hR

/-- **The contraction of link relators.** Let `y`, `t`, `p` be distinct plain colours and let
diagrams on a set of sites `T` be read with their legs at `t` and `p`. The contraction of the
colours `y` and `t` carries the product of the part without legs at `t` and `p` of a combination
of link relators at `y` and of a diagram on `T` into the span of the link relators at `p`. -/
theorem contract_legFree_legFree_mul_embedSites_mem (hp : κ p = SiteKind.asterisk)
    (hyt : y ≠ t) (hyp : y ≠ p) (htp : t ≠ p) {T : Type} (κT : T → SiteKind) {e : T → S}
    {r : S → Option T} (h : Function.IsPartialInv e r) (he : ∀ s, κ (e s) = κT s)
    (hrange : ∀ s, e s = t ∨ e s = p) {R : TangleSpace k κ} (hR : R ∈ linkRelators κ y)
    (w : TangleSpace k κT) :
    contract κ y t hy ht (legFree κ t (Or.inl ht) (legFree κ p (Or.inl hp) R) *
      embedSites k κT κ h he w) ∈ linkRelators κ p := by
  have hR' := legFree_mem_linkRelatorsAvoiding κ (Or.inl ht)
    (legFree_mem_linkRelatorsAvoiding κ (Or.inl hp)
      (linkRelators_le_linkRelatorsAvoiding_empty κ y hR))
  induction w using induction_on with
  | h0 =>
    rw [map_zero, mul_zero, map_zero]
    exact Submodule.zero_mem _
  | hof W =>
    rw [embedSites_of]
    refine contract_mul_of_mem_linkRelators κ hy ht hyt hyp htp hR' (W.embedSites h) fun l => ?_
    obtain ⟨s, hs⟩ := W.legs_cover l
    have hl : l ∈ (W.embedSites h).legs (e s) := by
      rw [embedSites_legs_apply]
      exact hs
    rcases hrange s with hes | hes
    · exact Or.inl (hes ▸ hl)
    · exact Or.inr (hes ▸ hl)
  | hadd a b ha hb =>
    rw [map_add, mul_add, map_add]
    exact Submodule.add_mem _ ha hb
  | hsmul c a ha =>
    rw [map_smul, mul_smul_comm, map_smul]
    exact Submodule.smul_mem _ c ha

end contract

end TangleSpace

end Jacobi

end
