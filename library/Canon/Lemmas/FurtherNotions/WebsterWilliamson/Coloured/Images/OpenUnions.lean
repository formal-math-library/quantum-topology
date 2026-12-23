import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.SupportPairs

/-!
# Unions of open parts

Two open parts of a quotient stack have a union. A map from the restriction of a complex to the
intersection of two closed parts can be computed from its restrictions.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isUnion`: the union of two open parts.
* `FurtherNotions.WebsterWilliamson.comp_toClosed_eq`: maps from intersections of closed parts.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

open Charts

section Union

variable {k : Type} [Field k] {S : QuotientStack k} {V₀ V V' : OpenPart S}

/-- Unions of open parts, in terms of the points with values in fields. -/
theorem isUnion_iff : IsUnion V₀ V V' ↔ ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L),
    x ∈ V₀.1 L ↔ x ∈ V.1 L ∨ x ∈ V'.1 L :=
  ⟨fun h L _ _ x ↦ ⟨h.mem_or_mem L x, fun hx ↦ hx.elim (h.left_le L _ _ ·) (h.right_le L _ _ ·)⟩,
    fun h ↦ ⟨fun _ _ _ _ hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦
        (h L _).2 (.inl (OpenPart.map f hx)),
      fun _ _ _ _ hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦
        (h L _).2 (.inr (OpenPart.map f hx)), fun L _ _ x ↦ (h L x).1⟩⟩

variable (V V') in
/-- Two open parts have a union. -/
theorem exists_isUnion : ∃ V₀, IsUnion V₀ V V' := by
  let P {A : Type} [CommRing A] [Algebra k A] (x : S.Points A) : Prop :=
    ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L),
      mapPoint f x ∈ V.1 L ∨ mapPoint f x ∈ V'.1 L
  refine ⟨⟨fun A _ _ ↦ ⟨{x | P x}, fun g x h L _ _ f ↦ ?_⟩, fun A _ _ x ↦ ?_⟩,
    isUnion_iff.2 fun L _ _ x ↦ ⟨fun h ↦ mapPoint_id x ▸ h L (.id k L), fun h M _ _ f ↦
      h.imp (OpenPart.map f ·) (OpenPart.map f ·)⟩⟩
  · rw [mapPoint_smul]
    exact (h L f).imp ((V.1 L).smul_mem _) ((V'.1 L).smul_mem _)
  obtain ⟨I, hI⟩ := V.2 A x
  obtain ⟨J, hJ⟩ := V'.2 A x
  refine ⟨I ⊔ J, fun B _ _ f ↦ ⟨fun h ↦ ?_, fun h L _ _ g ↦ ?_⟩⟩
  · by_contra hIJ
    obtain ⟨M, hM, hM'⟩ := Ideal.exists_le_maximal _ hIJ
    let := Ideal.Quotient.field M
    have h₁ : (I ⊔ J).map ((Ideal.Quotient.mkₐ k M).comp f) = ⊥ := by
      rw [← Ideal.map_mapₐ]
      exact (Ideal.map_eq_bot_iff_le_ker _).2 (hM'.trans (Ideal.Quotient.mkₐ_ker k M).ge)
    have h₂ := h (B ⧸ M) (Ideal.Quotient.mkₐ k M)
    rw [← mapPoint_comp, hI, hJ] at h₂
    rw [Ideal.map_sup, sup_eq_bot_iff] at h₁
    exact h₂.elim (bot_ne_top <| h₁.1.symm.trans ·) (bot_ne_top <| h₁.2.symm.trans ·)
  · rw [← mapPoint_comp, hI, hJ]
    have h₁ : I.map (g.comp f) ⊔ J.map (g.comp f) = ⊤ := by
      rw [← Ideal.map_sup, ← Ideal.map_mapₐ, h, Ideal.map_top]
    obtain h₂ | h₂ := Ideal.eq_bot_or_top (I.map (g.comp f))
    exacts [.inr (by rwa [h₂, bot_sup_eq] at h₁), .inl h₂]

end Union

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R] {K M M₁ M₂ : Plus (WeilSheaf S F R)}

/-- The restriction to an intersection of closed parts, one after the other. -/
theorem IsUnion.closedRestrict_comp_closedPair {V₀ V V' : OpenPart S} (h : IsUnion V₀ V V') :
    closedRestrict F R M h.right_le ≫ h.closedPair F R M =
      (toClosed F R V).app ((closedPart F R V' false).obj M) := by
  refine hom_ext_toClosed (isZero_extension_of_le h.right_le (h.isZero_closedPart_closedPart M)) ?_
  exact (toClosed_comp_closedRestrict_assoc h.right_le _).trans h.toClosed_comp_closedPair

/-- Let `x` and `y` be maps to the restrictions of a complex to two closed parts, which agree on the
intersection. Then the product of `x` with two maps can be computed from `y` on a closed part. -/
theorem comp_toClosed_eq {V V₁ V₂ E E₁ V' : OpenPart S} (hV : IsUnion V V₂ V₁)
    (hE : IsUnion E₁ E V₁) (hV' : IsUnion V' E V) (hle : E₁.1 ≤ V'.1)
    (t₁ : (closedPart F R V₁ false).obj M ⟶ M₁) (t₂ : (closedPart F R V₂ false).obj M₁ ⟶ M₂)
    {x : K ⟶ (closedPart F R V false).obj M} {y : K ⟶ (closedPart F R E₁ false).obj M}
    (h : x ≫ closedRestrict F R M hV'.right_le = y ≫ closedRestrict F R M hle) :
    (x ≫ hV.closedPair F R M ≫ (closedPart F R V₂ false).map t₁ ≫ t₂) ≫
        (toClosed F R E).app M₂ =
      y ≫ hE.closedPair F R M ≫ (closedPart F R E false).map
        (t₁ ≫ (toClosed F R V₂).app M₁ ≫ t₂) := by
  let t : (closedPart F R V false).obj M ⟶ M₂ :=
    hV.closedPair F R M ≫ (closedPart F R V₂ false).map t₁ ≫ t₂
  have h₁ : closedRestrict F R M hV.right_le ≫ t = t₁ ≫ (toClosed F R V₂).app M₁ ≫ t₂ := by
    have h₁ := (toClosed F R V₂).naturality_assoc t₁ t₂
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      hV.closedRestrict_comp_closedPair).trans ?_)
    exact h₁.symm
  have h₂ : closedRestrict F R M hle ≫ hV'.closedPair F R M =
      hE.closedPair F R M ≫ (closedPart F R E false).map (closedRestrict F R M hV.right_le) := by
    refine hom_ext_toClosed (isZero_extension_of_le hle (hV'.isZero_closedPart_closedPart M)) ?_
    have h₂ := (toClosed F R E).naturality (closedRestrict F R M hV.right_le)
    refine (toClosed_comp_closedRestrict_assoc hle _).trans (hV'.toClosed_comp_closedPair.trans ?_)
    refine Eq.trans ?_ (hE.toClosed_comp_closedPair_assoc _).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ ≫ ·) h₂)
    exact (toClosed_comp_closedRestrict_assoc hV.right_le _).symm
  have h₃ := (toClosed F R E).naturality t
  refine (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) h₃).trans ?_)
  rw [← hV'.closedRestrict_comp_closedPair, Category.assoc, reassoc_of% h, reassoc_of% h₂,
    ← Functor.map_comp, h₁]

/-- The inverse image of the restriction to a smaller closed part. -/
theorem map_closedRestrict {T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
    {V W : OpenPart T} {V' W' : OpenPart S} (h : V.1 ≤ W.1) (h' : V'.1 ≤ W'.1)
    (hV : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      φ.onPoints x ∈ V.1 A → x ∈ V'.1 A)
    (hW : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      φ.onPoints x ∈ W.1 A → x ∈ W'.1 A) {M : Plus (WeilSheaf T F R)} {M' : Plus (WeilSheaf S F R)}
    (m : (inverseImage hφ R).mapDerivedPlus.obj M ⟶ M') :
    (inverseImage hφ R).mapDerivedPlus.map (closedRestrict F R M h) ≫ mapClosed hφ hW m =
      mapClosed hφ hV m ≫ closedRestrict F R M' h' := by
  have hVW (A : Type) [CommRing A] [Algebra k A] (x : S.Points A) (hx : φ.onPoints x ∈ V.1 A) :
      x ∈ W'.1 A := h' A _ _ (hV A x hx)
  refine (eq_mapClosed hφ hVW (m := m) ?_).trans (eq_mapClosed hφ hVW (m := m) ?_).symm
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((Functor.map_comp _ _ _).symm.trans
      (congrArg (inverseImage hφ R).mapDerivedPlus.map (toClosed_comp_closedRestrict h)))).trans ?_)
    exact comp_mapClosed hφ hW m
  · refine (comp_mapClosed_assoc hφ hV m _).trans ?_
    exact congrArg (m ≫ ·) (toClosed_comp_closedRestrict h')

end FurtherNotions.WebsterWilliamson
