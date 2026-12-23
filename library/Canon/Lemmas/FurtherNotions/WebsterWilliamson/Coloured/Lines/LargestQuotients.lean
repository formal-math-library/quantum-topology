import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenVanishing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.ClosedQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Closing.CommonZeros
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Flag.ZeroSection

/-!
# The largest quotient that vanishes on an open substack

The restriction of a sheaf to the complement of an open substack is its largest quotient that
vanishes there. So restrictions can be iterated, and they only depend on the points where the sheaf
does not vanish.

## Main results

* `FurtherNotions.WebsterWilliamson.isOpenQuotient_of_exists`: the universal property.
* `FurtherNotions.WebsterWilliamson.isOpenQuotient_comp`: the complement of a union.
* `FurtherNotions.WebsterWilliamson.isOpenQuotient_of_isZero`: sheaves that vanish somewhere.
-/

open CategoryTheory Opposite Limits

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open _root_.WebsterWilliamson QuotientStack Chart Charts
open _root_.StatementNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {U D D' : OpenPart S}
  {X Y Z N : WeilSheaf S F R} {s : X ⟶ Y}

section Quotient

variable (hs : IsOpenQuotient (openSubstack_of_hom F U) s)

include hs

/-- The restriction of a sheaf to the complement of an open substack vanishes on this substack. -/
theorem isZero_restriction_of_isOpenQuotient : IsZero ((Charts.restriction F R U).obj Y) := by
  have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
  have : PreservesFiniteColimits (Charts.restriction F R U) := inferInstance
  obtain ⟨e, -⟩ := (isOpenQuotient_cokernel_π U X).exists_iso hs
  exact (kernel_cokernel_counit (Charts.extensionByZeroAdjunction F R U) X).of_iso
    ((Charts.restriction F R U).mapIso e.symm)

/-- A map that vanishes on an open substack factors through the restriction to its complement. -/
theorem exists_comp_eq_of_isOpenQuotient {f : X ⟶ N}
    (hf : (Charts.restriction F R U).map f = 0) : ∃ g, s ≫ g = f := by
  let adj := Charts.extensionByZeroAdjunction F R U
  obtain ⟨e, he⟩ := hs.exists_iso (isOpenQuotient_cokernel_π U X)
  refine ⟨e.hom ≫ (isColimitCokernelApp adj.counit X).desc
    (CokernelCofork.ofπ f ((counit_comp_eq_zero_iff adj).2 hf)), ?_⟩
  rw [reassoc_of% he]
  exact (isColimitCokernelApp adj.counit X).fac _ .one

end Quotient

/-- A sheaf that vanishes on some open substacks vanishes on the substacks of their union. -/
theorem isZero_restriction_of_or {V : OpenPart S}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L),
      x ∈ V.1 L → x ∈ U.1 L ∨ x ∈ D.1 L) (hU : IsZero ((Charts.restriction F R U).obj X))
    (hD : IsZero ((Charts.restriction F R D).obj X)) :
    IsZero ((Charts.restriction F R V).obj X) :=
  isZero_restriction_of_cover (T := {U, D}) (fun L _ _ x hx ↦ by simpa using h L x hx)
    (by rintro V (rfl | rfl); exacts [hU, hD])

theorem isZero_restriction_of_quotient (f : X ⟶ Y) [Epi f]
    (hX : IsZero ((Charts.restriction F R U).obj X)) :
    IsZero ((Charts.restriction F R U).obj Y) := by
  have := (Charts.restrictionAdjunction F R U).leftAdjoint_preservesColimits
  exact .of_epi ((Charts.restriction F R U).map f) hX

/-- The restriction of a sheaf to the complement of an open substack is its largest quotient that
vanishes on this substack. -/
theorem isOpenQuotient_of_exists [Epi s] (hY : IsZero ((Charts.restriction F R U).obj Y))
    (h : ∀ (N : WeilSheaf S F R) (f : X ⟶ N) [Epi f], IsZero ((Charts.restriction F R U).obj N) →
      ∃ g, s ≫ g = f) : IsOpenQuotient (openSubstack_of_hom F U) s := by
  let t := (cokernel.π (Charts.extensionByZeroAdjunction F R U).counit).app X
  have ht : IsOpenQuotient (openSubstack_of_hom F U) t := isOpenQuotient_cokernel_π U X
  have := ht.epi
  obtain ⟨g, hg⟩ := h _ t (isZero_restriction_of_isOpenQuotient ht)
  obtain ⟨g', hg'⟩ := exists_comp_eq_of_isOpenQuotient ht (f := s) (hY.eq_of_tgt _ _)
  have : IsIso g' := ⟨g, (cancel_epi t).1 (by rw [reassoc_of% hg', hg, Category.comp_id]),
    (cancel_epi s).1 (by rw [reassoc_of% hg, hg', Category.comp_id])⟩
  rw [← hg']
  exact ht.comp (.of_isIso (P := fun _ ↦ False) (hP := fun _ _ _ ↦ id) (fun _ h ↦ h.elim) g')
    le_rfl (fun _ h ↦ h.elim) fun q hq ↦ ⟨⊤, (etaleTopology S F).top_mem q, fun _ f _ ↦
      .inl (openSubstack_of_hom F U f hq)⟩

/-- The restriction of sheaves to the complement of a union. -/
theorem isOpenQuotient_comp {t : Y ⟶ Z} (hs : IsOpenQuotient (openSubstack_of_hom F U) s)
    (ht : IsOpenQuotient (openSubstack_of_hom F D) t)
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L),
      x ∈ D'.1 L ↔ x ∈ U.1 L ∨ x ∈ D.1 L) :
    IsOpenQuotient (openSubstack_of_hom F D') (s ≫ t) := by
  have := hs.epi
  have := ht.epi
  refine isOpenQuotient_of_exists (isZero_restriction_of_or (fun L _ _ x ↦ (h L x).1)
    (isZero_restriction_of_quotient t (isZero_restriction_of_isOpenQuotient hs))
    (isZero_restriction_of_isOpenQuotient ht)) fun N f _ hN ↦ ?_
  obtain ⟨g, rfl⟩ := exists_comp_eq_of_isOpenQuotient hs (f := f) ((isZero_restriction_of_or
    (fun L _ _ x hx ↦ .inl ((h L x).2 (.inl hx))) hN hN).eq_of_tgt _ _)
  obtain ⟨g, rfl⟩ := exists_comp_eq_of_isOpenQuotient ht (f := g) ((isZero_restriction_of_or
    (fun L _ _ x hx ↦ .inl ((h L x).2 (.inr hx))) hN hN).eq_of_tgt _ _)
  exact ⟨g, Category.assoc ..⟩

/-- The restriction of a sheaf to the complement of an open substack only depends on the points
outside an open substack where the sheaf vanishes. -/
theorem isOpenQuotient_of_isZero (hs : IsOpenQuotient (openSubstack_of_hom F D) s)
    (hX : IsZero ((Charts.restriction F R U).obj X))
    (h : ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L), x ∉ U.1 L →
      (x ∈ D.1 L ↔ x ∈ D'.1 L)) :
    IsOpenQuotient (openSubstack_of_hom F D') s := by
  have := hs.epi
  refine isOpenQuotient_of_exists (isZero_restriction_of_or (fun L _ _ x hx ↦
    or_iff_not_imp_left.2 fun hx' ↦ (h L x hx').2 hx) (isZero_restriction_of_quotient s hX)
      (isZero_restriction_of_isOpenQuotient hs)) fun N f _ hN ↦ ?_
  have hN' := isZero_restriction_of_or (fun L _ _ x hx ↦ or_iff_not_imp_left.2 fun hx' ↦
    (h L x hx').1 hx) (isZero_restriction_of_quotient f hX) hN
  exact exists_comp_eq_of_isOpenQuotient hs (hN'.eq_of_tgt _ _)

end FurtherNotions.WebsterWilliamson
