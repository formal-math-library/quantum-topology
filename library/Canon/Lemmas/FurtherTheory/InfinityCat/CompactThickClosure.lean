import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.CompactObjects.Components
import Canon.Lemmas.InfinityCat.Generation.CompactFactor
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryExact
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.StablePushouts

/-!
# Compact objects lie in the thick closure of the generators

Let a small set of compact objects of a cocomplete locally small stable quasicategory detect
invertible edges.  Every object is then a filtered colimit of finite colimits of objects of the set,
so every compact object is a retract of such a finite colimit.  Hence it lies in each class of
objects that contains the set and is closed under finite colimits and retracts, or that contains the
set and a zero object and is closed under cofibres, fibres and retracts.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `FurtherTheory.mem_of_isCardinalCompact_of_finiteColimits`: the closure under finite colimits.
* `FurtherTheory.mem_of_isCardinalCompact`: the thick closure.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open scoped Cardinal

namespace FurtherTheory

variable {C : SSet.{u}}

/-- A class of objects of a stable quasicategory closed under cofibres and fibres is closed under
finite colimits. -/
theorem mem_of_isColimitCocone (hC : IsStableCategory C) {Q : Set (C _⦋0⦌)}
    (h₀ : ∃ v ∈ Q, IsZeroVertex C v)
    (hiso : ∀ {x y : C _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ Q → y ∈ Q)
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Q → z.app _ (unitSquareVertex 1 0) ∈ Q →
      z.app _ (unitSquareVertex 1 1) ∈ Q)
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Q → z.app _ (unitSquareVertex 1 1) ∈ Q →
      z.app _ (unitSquareVertex 0 0) ∈ Q)
    {N : SSet.{u}} [N.Finite] {h : N ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x)
    (hv : ∀ k : N _⦋0⦌, (ι₀ ≫ h).app _ k ∈ Q) : x ∈ Q := by
  have := hC.quasicategory
  have hE := isStableCategory_fullSubcomplex hC h₀ hiso hcof hfib
  have := hE.quasicategory
  let p : N ⟶ (InfinityCat.fullSubcomplex C Q : SSet.{u}) :=
    Subcomplex.lift (ι₀ ≫ h) (range_le_fullSubcomplex _ hv)
  obtain ⟨h', y, hp, hy⟩ :=
    hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hE) N p
  have hy' := (isRightExact_iff_isColimitCocone _).1
    (isExact_fullSubcomplex_ι hC h₀ hiso hcof hfib).1 N h' y hy
  have hp' : ι₀ ≫ h' ≫ (InfinityCat.fullSubcomplex C Q).ι = ι₀ ≫ h :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (InfinityCat.fullSubcomplex C Q).ι) hp).trans (Subcomplex.lift_ι _ _))
  obtain ⟨e⟩ := hy'.nonempty_iso_of_isIso hh hp' rfl (Iso.refl _)
  exact hiso e ((vertex_mem_fullSubcomplex_iff _).1 y.2)

/-- **Compact objects lie in the closure of a detecting set of compact objects under finite colimits
and retracts.** -/
theorem mem_of_isCardinalCompact_of_finiteColimits [Quasicategory C] (hco : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s)
    (hdet : DetectsInvertible S) {Q : Set (C _⦋0⦌)} (hSQ : S ⊆ Q)
    (hfin : ∀ (N : SSet.{u}) [N.Finite] (h : N ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone h x →
      (∀ k, (ι₀ ≫ h).app _ k ∈ Q) → x ∈ Q)
    (hret : ∀ {x y : C _⦋0⦌}, Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q)
    {x : C _⦋0⦌} (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) : x ∈ Q := by
  have hfill : HasSmallFillers.{w} C := hasSmallFillers_of_locallySmall hloc
  have hcolim : ∀ K : SSet.{u}, (∀ d, Small.{w} (K.obj d)) → HasColimitsOfShape K C :=
    fun K hK => hasColimitsOfShape_of_isCocomplete hco hK
  have hκ := Cardinal.isRegular_aleph0.{w}
  obtain ⟨G, hGsmall, hSG, hG, hclosed⟩ := exists_small_colimitClosed hκ hfill hcolim
    {g | SSet.IsCardinalCompact.{w} ℵ₀ g ∧ g ∈ Q} (fun N hN h x hh hk => by
      have : _root_.Finite (Σ n, N.nonDegenerate n) := (hasCardinalLT_aleph0_iff _).1 hN
      have : N.Finite := ⟨_root_.Finite.of_surjective
        (fun s : Σ n, N.nonDegenerate n => SSet.N.mk s.2.1 s.2.2)
        fun s => ⟨⟨s.dim, s.simplex, s.nonDegenerate⟩, rfl⟩⟩
      exact ⟨hh.isCardinalCompact hκ hN fun k => (hk k).1, hfin N h x hh fun k => (hk k).2⟩)
    S fun s hs => ⟨hS s hs, hSQ hs⟩
  obtain ⟨K, hK, h, hfilt, hh, hk⟩ := exists_isColimitCocone_of_detecting hκ hfill hcolim G
    (fun g hg => (hG hg).1) hclosed (fun a b e he => hdet e fun s hs => he s (hSG hs)) x
  obtain ⟨k, g, l, -, hgl⟩ := hh.exists_factor_of_isCardinalCompact hx hK hfilt
    (IsCardinalFiltered.nonempty_vertex le_rfl hfilt) (Edge.id x)
  exact hret ⟨Truncated.HomotopyCategory.homMk g.toTruncated,
    Truncated.HomotopyCategory.homMk l.toTruncated,
    hgl.trans (Truncated.HomotopyCategory.homMk_id _)⟩ (hG (hk k)).2

/-- **Compact objects lie in the thick closure of a detecting set of compact objects.** -/
theorem mem_of_isCardinalCompact (hC : IsStableCategory C) (hco : SSet.IsCocomplete.{w} C)
    (hloc : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f)
    (S : Set (C _⦋0⦌)) [Small.{w} S] (hS : ∀ s ∈ S, SSet.IsCardinalCompact.{w} ℵ₀ s)
    (hdet : DetectsInvertible S) {Q : Set (C _⦋0⦌)} (hSQ : S ⊆ Q)
    (h₀ : ∃ v ∈ Q, IsZeroVertex C v)
    (hret : ∀ {x y : C _⦋0⦌}, Retract (hoObj y) (hoObj x) → x ∈ Q → y ∈ Q)
    (hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Q → z.app _ (unitSquareVertex 1 0) ∈ Q →
      z.app _ (unitSquareVertex 1 1) ∈ Q)
    (hfib : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C, IsZeroVertex C (z.app _ (unitSquareVertex 0 1)) →
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 1 0) ∈ Q → z.app _ (unitSquareVertex 1 1) ∈ Q →
      z.app _ (unitSquareVertex 0 0) ∈ Q)
    {x : C _⦋0⦌} (hx : SSet.IsCardinalCompact.{w} ℵ₀ x) : x ∈ Q :=
  have := hC.quasicategory
  mem_of_isCardinalCompact_of_finiteColimits hco hloc S hS hdet hSQ
    (fun _ _ _ _ => mem_of_isColimitCocone hC h₀ (fun e => hret (Retract.ofIso e.symm)) hcof hfib)
    hret hx

end FurtherTheory
