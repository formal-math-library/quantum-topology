import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenParts
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.LevelZero
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Coordinates
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Supports
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.WebPurity
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.InverseImage

/-!
# Semi-purity for coloured webs

The sections of a constant sheaf with support in a closed substack lie in degrees at least twice the
codimension. On the quotient stack of a web, the same holds for the constant sheaves on the zeros of
entries of the matrices.

## Main results

* `WebsterWilliamson.isZero_closedCohomology_of_isConnectedCover`: semi-purity.
* `WebsterWilliamson.Web.isZero_closedCohomology_nonzeroPart`: semi-purity for zeros of entries.
-/

open CategoryTheory DerivedCategory Limits StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack FurtherNotions.WebsterWilliamson

/-- The value of an exact functor at an object in degree zero. -/
theorem nonempty_mapDerivedPlus_single_iso {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B] (G : A ⥤ B) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] {X : A} {Y : B} (e : G.obj X ≅ Y) :
    Nonempty (G.mapDerivedPlus.obj ((Plus.singleFunctor A 0).obj X) ≅
      (Plus.singleFunctor B 0).obj Y) :=
  ⟨(singlePlusIso G).app X ≪≫ (Plus.singleFunctor B 0).mapIso e⟩

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type}
  [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ} (hq : (q : O) = Nat.card k) (u : Oˣ) {n : ℕ}

include hq

/-- **Semi-purity** for an open part of affine space. -/
theorem isZero_closedCohomology_of_trdeg_add_le {σ : Type} [Finite σ] {D : MvPolynomial σ k}
    {T : QuotientStack k} [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)]
    {x : T.Points (Localization.Away D)} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
      (y : T.Points B), ∃! f : Localization.Away D →ₐ[k] B, mapPoint f x = y) {U V : OpenPart T}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (f : Localization.Away D →ₐ[k] L),
      mapPoint f x ∈ V.1 L → mapPoint f x ∉ U.1 L → Algebra.trdeg k f.range + n ≤ Nat.card σ)
    {j : ℤ} (hj : j < 2 * n) : IsZero ((closedCohomology F O U V true j).obj
      ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))) := by
  have := IsLocalization.isNoetherianRing (.powers D) (Localization.Away D) inferInstance
  refine isZero_closedCohomology_of_forall (wellFounded_openPart fun L _ _ y ↦ (hx L y).exists)
    (fun U' hU' hVU' ↦ ?_) j hj
  obtain ⟨W, r, c, hW, hc, hc', L, _, _, f, hfV, hfU, hr⟩ := exists_haveFreeValues hx hVU'
  refine ⟨W, hW, fun i hi ↦ isZero_restriction_closedPart_of_haveFreeValues hc hq u hc'
    (hi.trans_le ?_)⟩
  have h₁ := h L f hfV fun h' ↦ hfU (hU' _ _ _ h')
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 ((self_le_add_right _ _).trans_lt
    (h₁.trans_lt Cardinal.natCast_lt_aleph0))
  rw [hm] at h₁ hr
  norm_cast at h₁ hr
  simp
  lia

/-- **Semi-purity** for a quotient stack with a connected group. -/
theorem isZero_closedCohomology_of_isConnectedCover {σ : Type} [Finite σ] {D : MvPolynomial σ k}
    {S : QuotientStack k} (hS : S.fromSpace.IsConnectedCover F) {x : S.Points (Localization.Away D)}
    (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Points B),
      ∃! f : Localization.Away D →ₐ[k] B, mapPoint f x = y) {U V : OpenPart S}
    (h : ∀ (L : Type) [Field L] [Algebra k L] (f : Localization.Away D →ₐ[k] L),
      mapPoint f x ∈ V.1 L → mapPoint f x ∉ U.1 L → Algebra.trdeg k f.range + n ≤ Nat.card σ)
    {j : ℤ} (hj : j < 2 * n) : IsZero ((closedCohomology F O U V true j).obj
      ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅))) := by
  refine isZero_restriction_closedPart_of_isConnectedCover hS ?_
  let r := locallyConstantPullback hS.isSmooth (Z := ∅) (Z' := ∅) (F := F) (fun _ h ↦ h.elim)
    (adicQuotients ℓ O) (scalarAut _ u)
  have : IsIso r := isIso_locallyConstantPullback _ _ _ (Set.empty_subset _)
  obtain ⟨e⟩ := nonempty_mapDerivedPlus_single_iso (A := Charts.WeilSheaf S F O)
    (B := Charts.WeilSheaf S.spaceStack F O) (inverseImage hS.isSmooth O) (asIso r)
  exact (isZero_closedCohomology_of_trdeg_add_le (T := S.spaceStack) hq u (x := x) hx h hj).of_iso
    ((closedCohomology F O _ _ true j).mapIso e)

open Web in
/-- **Semi-purity for zeros of entries.** Take the constant sheaf on the substack where `r` entries
are zero. If the points of this substack outside `U` have at least the codimension `n + r` in the
space, then the sections with support outside `U` lie in degrees at least `2 n`. -/
theorem Web.isZero_closedCohomology_nonzeroPart {N : ℕ} {W : Web N} [Fintype W.Vertex]
    [Finite W.Edge] {E : W.Vertex → Set (Fin N × Fin N)} (hE : W.IsBlockUnion E)
    (hv : ∀ a, ∀ p ∈ E a, W.vertex a p.1 = W.vertex a p.2) {U V : OpenPart (W.stack k)} {r : ℕ}
    (hr : Nat.card {p : W.Vertex × Fin N × Fin N // p.2 ∈ E p.1} ≤ r)
    (h : ∀ (L : Type) [Field L] [Algebra k L] (f : blockSubgroup.CoordinateRing W.vertex k →ₐ[k] L),
      mapPoint f (W.universalPoint k) ∈ V.1 L → mapPoint f (W.universalPoint k) ∉ U.1 L →
        mapPoint f (W.universalPoint k) ∉ (nonzeroPart hE k).1 L →
          Algebra.trdeg k f.range + (n + r : ℕ) ≤ Nat.card (blockSubgroup.Place W.vertex)) {j : ℤ}
    (hj : j < 2 * n) : IsZero ((closedCohomology F O U V true j).obj
      ((Charts.closedPart F O (nonzeroPart hE k) false).obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅)))) := by
  obtain ⟨s, hs⟩ : ∃ s, Nat.card {p : W.Vertex × Fin N × Fin N // p.2 ∈ E p.1} = s := ⟨_, rfl⟩
  have h₀ : W.IsBlockUnion fun _ ↦ ∅ := fun _ _ _ _ _ h ↦ h.elim
  let Y := (Plus.singleFunctor _ 0).obj
    (locallyConstantSheaf (S := W.stack k) F (adicQuotients ℓ O) (scalarAut _ ((q ^ s)⁻¹ * u)) ∅)
  obtain ⟨e₁⟩ := nonempty_closedPart_nonzeroPart_iso (F := F) (ℓ := ℓ) hE h₀
    (fun _ ↦ disjoint_bot_right) hv hq ((q ^ s)⁻¹ * u) hs
  obtain ⟨e₂⟩ := nonempty_closedPart_iso_id F O (U := nonzeroPart h₀ k)
    (fun L _ _ x (hx : entryIdeal _ x = ⊤) ↦ bot_ne_top (α := Ideal L) (by
      rw [← hx]
      simp [entryIdeal])) false
  simp only [Set.union_empty, mul_inv_cancel_left] at e₁
  obtain ⟨M, hM, hM'⟩ := OpenPart.exists_union {U, nonzeroPart hE k}
  obtain ⟨e₃⟩ := nonempty_closedPart_union_iso (hM _ (.inr rfl)) (hM _ (.inl rfl)) hM' Y
  obtain ⟨e₄⟩ := nonempty_closedCohomology_shift_iso (U := U) (V := V) true
    ((Charts.closedPart F O (nonzeroPart hE k) false).obj ((Plus.singleFunctor _ 0).obj
      (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) ∅)))
    (by ring : (0 - 2 * s : ℤ) + (j + 2 * s) = j)
  refine (isZero_closedCohomology_of_isConnectedCover hq ((q ^ s)⁻¹ * u) (n := n + s)
    (W.isConnectedCover_fromSpace k F) (fun _ _ _ ↦ W.existsUnique_mapPoint)
    (fun L _ _ f hV hf ↦ (add_le_add_right ?_ _).trans (h L f hV
      (fun h ↦ hf (hM _ (.inl rfl) _ _ _ h)) fun h ↦ hf (hM _ (.inr rfl) _ _ _ h)))
        (by push_cast; lia)).of_iso
        (e₄.symm ≪≫ (Plus.homologyFunctor _ (j + 2 * s) ⋙ Charts.restriction F O V).mapIso
          ((Charts.closedPart F O U true).mapIso (e₁.symm ≪≫
            (Charts.closedPart F O (nonzeroPart hE k) true).mapIso (e₂.app Y)) ≪≫ e₃.symm))
  exact_mod_cast Nat.add_le_add_left (hs.symm.trans_le hr) n

end WebsterWilliamson
