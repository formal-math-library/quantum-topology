/-
Cobordisms that act on the right factor of split products.
-/
import Canon.Lemmas.FloerLinks.Ball.MovieCore
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FurtherProofs.SplitProduct.HomologyProduct
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.UnionDrawing
import Canon.Lemmas.FurtherProofs.SplitProduct.Proofs.Movies.UnionEnds

/-!
# Cobordisms beside far still links

A cobordism between drawn links acts on the right factor when beside every link far enough to
the left the map of its union with that link is the product of the identity and its map.  This
passes along isotopies and stacks, and it is enough to know it for one choice of the drawings of
the unions.

## Main definitions

* `FurtherProofs.SplitProduct.Commutes`: the property.

## Main results

* `FurtherProofs.SplitProduct.Commutes.of_isotopicB`: along isotopies.
* `FurtherProofs.SplitProduct.Commutes.stack`: along stacks.
* `FurtherProofs.SplitProduct.commutes_of_model`: **one choice of drawings suffices.**
-/

open Set GlFoam FoamCat Knot FloerLinks Lasagna.GlTwo
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SplitProduct

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (N : ℕ) (k : Type) [CommRing k]

/-- The link of a drawn link, with its number of components. -/
abbrev linkOf (X : DrawnLink) : SpaceLink := ⟨X.numComponents, X.link⟩

/-- The cobordism `T` is the union of `R` and the cylinder over the still link. -/
abbrev IsStillUnion (X : DrawnLink) {A A' Z Z' : DrawnLink}
    (T : LinkCobordism Z.link Z'.link) (R : LinkCobordism A.link A'.link) : Prop :=
  IsUnionOf (L := linkOf X) (L' := linkOf X) (K := linkOf A) (K' := linkOf A') (U := linkOf Z)
    (U' := linkOf Z') T (LinkCobordism.cylinder X.link) R

/-- Beside every link far enough to the left, the map of the union is the identity on the left
factor of split products and the map of `R` on the right one. -/
def Commutes (A A' : DrawnLink) (R : LinkCobordism A.link A'.link) : Prop :=
  ∃ b : ℝ, (∀ p ∈ R.carrier, b < p.1 0) ∧
    ∀ (X Z Z' : DrawnLink), (∀ x ∈ X.link.carrier, x 0 < b) →
      ∀ (hZ : IsBeside X A Z) (hZ' : IsBeside X A' Z') (T : LinkCobordism Z.link Z'.link),
        IsStillUnion X T R → ∀ f g, IsMovieMap N k A A' R f → IsMovieMap N k Z Z' T g →
          ∀ x y, g (splitMul N k hZ.sideBySide x y) = splitMul N k hZ'.sideBySide x (f y)

variable {N k}

/-- The maps of movies of isotopic cobordisms are the same. -/
theorem isMovieMap_of_isotopicB {A B : DrawnLink} {S S' : LinkCobordism A.link B.link}
    (h : S'.IsotopicB S) {f} (hf : IsMovieMap N k A B S f) : IsMovieMap N k A B S' f := by
  cases hf with
  | event he hE => exact .event he (h.comp hE)
  | comp h₁ h₂ hE => exact .comp h₁ h₂ (h.comp hE)

/-- The levels of a stack are levels of the parts. -/
theorem stack_levels {L L' L'' : SpaceLink} {b : ℝ} {S : LinkCobordism L.2 L'.2}
    {S' : LinkCobordism L'.2 L''.2} (h : ∀ p ∈ S.carrier, b < p.1 0)
    (h' : ∀ p ∈ S'.carrier, b < p.1 0) : ∀ p ∈ (S.stack S').carrier, b < p.1 0 := by
  rintro p (⟨-, hp⟩ | ⟨-, hp⟩)
  exacts [(h _ hp :), (h' _ hp :)]

/-- A still drawing beside one right of the axis and of the plane. -/
theorem exists_middle {X M : DrawnLink} {b : ℝ} (hX : ∀ x ∈ X.link.carrier, x 0 < b)
    (hM : ∀ x ∈ M.link.carrier, b < x 0) (hXd : ∀ e, (X.diagram.tail e).1 < 0)
    (hMd : ∀ e, 0 < (M.diagram.tail e).1) :
    ∃ (h : IsSeparated (linkOf X) (linkOf M))
      (a : SameLink.Drawing (X.link.append M.link h.disjoint)), IsBeside X M a.toDrawnLink :=
  let h : IsSeparated (linkOf X) (linkOf M) := ⟨b, hX, hM⟩
  ⟨h, exists_isBeside ⟨b, .inl ⟨hX, hM⟩⟩ h.disjoint hXd hMd⟩

/-- **The property passes along isotopies.** -/
theorem Commutes.of_isotopicB {A A' : DrawnLink} {R R' : LinkCobordism A.link A'.link}
    (h : Commutes N k A A' R) (hiso : R.IsotopicB R') : Commutes N k A A' R' := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨b₁, hfar⟩ := exists_isotopicB_of_far (K := linkOf A) (K' := linkOf A') hiso
  obtain ⟨c, hc⟩ := exists_levels_bound (L := linkOf A) (L' := linkOf A') R'
  refine ⟨min (min b b₁) c, fun p hp => (min_le_right _ _).trans_lt (hc p hp),
    fun X Z Z' hX hZ hZ' T hT f g hf hg x y => ?_⟩
  have hXb : ∀ x ∈ X.link.carrier, x 0 < b ∧ x 0 < b₁ ∧ x 0 < c := fun x hx =>
    have := lt_min_iff.1 (hX x hx)
    ⟨(lt_min_iff.1 this.1).1, (lt_min_iff.1 this.1).2, this.2⟩
  obtain ⟨h₀, h₁⟩ := isJoinOf_ends (L := linkOf X) (b := c) hT (fun x hx => (hXb x hx).2.2) hc
  obtain ⟨T', hT'⟩ :=
    exists_union_between (L := linkOf X) (R := R) (fun x hx => (hXb x hx).1) hb h₀ h₁
  exact h X Z Z' (fun x hx => (hXb x hx).1) hZ hZ' T' hT' f g
    (isMovieMap_of_isotopicB hiso hf)
    (isMovieMap_of_isotopicB (hfar T' T (fun x hx => (hXb x hx).2.1) hT' hT) hg) x y

variable (hone : Ball.HasOneMovieMap N k)
include hone

/-- **The property passes to stacks**, through a middle drawing right of the axis. -/
theorem Commutes.stack {A M A' : DrawnLink} {R₁ : LinkCobordism A.link M.link}
    {R₂ : LinkCobordism M.link A'.link} (h₁ : Commutes N k A M R₁) (h₂ : Commutes N k M A' R₂)
    (hM : ∀ e, 0 < (M.diagram.tail e).1) : Commutes N k A A' (R₁.stack R₂) := by
  obtain ⟨b₁, hb₁, h₁⟩ := h₁
  obtain ⟨b₂, hb₂, h₂⟩ := h₂
  set b := min b₁ b₂
  have hR₁ : ∀ p ∈ R₁.carrier, b < p.1 0 := fun p hp => (min_le_left _ _).trans_lt (hb₁ p hp)
  have hR₂ : ∀ p ∈ R₂.carrier, b < p.1 0 := fun p hp => (min_le_right _ _).trans_lt (hb₂ p hp)
  refine ⟨b, stack_levels (L := linkOf A) (L' := linkOf M) (L'' := linkOf A') hR₁ hR₂,
    fun X Z Z' hX hZ hZ' T hT f g hf hg x y => ?_⟩
  obtain ⟨h, a, ha⟩ := exists_middle hX
    (ends_subset (L := linkOf A) (L' := linkOf M) (P := fun x => b < x 0) hR₁).2 hZ.sideBySide.1 hM
  obtain ⟨hU, hU'⟩ := isJoinOf_ends (L := linkOf X) hT hX
    (stack_levels (L := linkOf A) (L' := linkOf M) (L'' := linkOf A') hR₁ hR₂)
  obtain ⟨T₁, hT₁⟩ := exists_union_between (L := linkOf X) (K := linkOf A) (K' := linkOf M)
    (U' := linkOf a.toDrawnLink) hX hR₁ hU (isJoinOf_join h)
  obtain ⟨T₂, hT₂⟩ := exists_union_between (L := linkOf X) (K := linkOf M) (K' := linkOf A')
    (U := linkOf a.toDrawnLink) hX hR₂ (isJoinOf_join h) hU'
  have hs := isUnionOf_stack_still (L := linkOf X) (h := h) hX hR₁ hR₂ hT₁ hT₂
  obtain ⟨f₁, hf₁⟩ := (hone A M R₁).exists
  obtain ⟨f₂, hf₂⟩ := (hone M A' R₂).exists
  obtain ⟨g₁, hg₁⟩ := (hone Z a.toDrawnLink T₁).exists
  obtain ⟨g₂, hg₂⟩ := (hone a.toDrawnLink Z' T₂).exists
  have hTs : T.IsotopicB (T₁.stack T₂) :=
    isotopicB_of_cover (U := linkOf Z) (U' := linkOf Z') (hT.cover hs).1 (hT.cover hs).2
  obtain rfl : f = f₂.comp f₁ := (hone A A' _).unique hf
    (.comp hf₁ hf₂ (LinkCobordism.SameFrames.refl _).isotopicB)
  obtain rfl : g = g₂.comp g₁ := (hone Z Z' T).unique hg (.comp hg₁ hg₂ hTs)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    h₁ X Z a.toDrawnLink (fun x hx => (hX x hx).trans_le (min_le_left _ _)) hZ ha T₁ hT₁ f₁ g₁
      hf₁ hg₁,
    h₂ X a.toDrawnLink Z' (fun x hx => (hX x hx).trans_le (min_le_right _ _)) ha hZ' T₂ hT₂ f₂ g₂
      hf₂ hg₂]

/-- **One choice of drawings suffices**, redrawings being known to act on the right factor. -/
theorem commutes_of_model {A A' : DrawnLink} (hA : Commutes N k A A (LinkCobordism.cylinder A.link))
    (hA' : Commutes N k A' A' (LinkCobordism.cylinder A'.link))
    {R : LinkCobordism A.link A'.link} {b : ℝ} (hb : ∀ p ∈ R.carrier, b < p.1 0)
    (model : ∀ X : DrawnLink, (∀ x ∈ X.link.carrier, x 0 < b) →
      (∀ e, (X.diagram.tail e).1 < 0) →
        ∃ (hd : ∀ i j s t, X.link i s ≠ A.link j t) (hd' : ∀ i j s t, X.link i s ≠ A'.link j t)
          (a : SameLink.Drawing (X.link.append A.link hd))
          (a' : SameLink.Drawing (X.link.append A'.link hd'))
          (ha : IsBeside X A a.toDrawnLink) (ha' : IsBeside X A' a'.toDrawnLink)
          (T : LinkCobordism a.toDrawnLink.link a'.toDrawnLink.link),
          IsStillUnion X T R ∧ ∃ f g, IsMovieMap N k A A' R f ∧
            IsMovieMap N k a.toDrawnLink a'.toDrawnLink T g ∧
            ∀ x y, g (splitMul N k ha.sideBySide x y) = splitMul N k ha'.sideBySide x (f y)) :
    Commutes N k A A' R := by
  obtain ⟨b₀, hb₀, hA⟩ := hA
  obtain ⟨b₁, hb₁, hA'⟩ := hA'
  set C := ((LinkCobordism.cylinder A.link).stack R).stack (LinkCobordism.cylinder A'.link)
  have hiso : R.IsotopicB C :=
    (LinkCobordism.isotopic_cylinder_stack R).comp (LinkCobordism.isotopic_stack_cylinder _)
  obtain ⟨b₂, hfar⟩ := exists_isotopicB_of_far (K := linkOf A) (K' := linkOf A') hiso
  set c := min (min b b₂) (min b₀ b₁)
  have hcR : ∀ p ∈ R.carrier, c < p.1 0 := fun p hp =>
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (hb p hp)
  refine ⟨c, hcR, fun X Z Z' hX hZ hZ' T hT f g hf hg x y => ?_⟩
  have hXb : ∀ x ∈ X.link.carrier, (x 0 < b ∧ x 0 < b₂) ∧ x 0 < b₀ ∧ x 0 < b₁ := fun x hx =>
    have := lt_min_iff.1 (hX x hx)
    ⟨lt_min_iff.1 this.1, lt_min_iff.1 this.2⟩
  obtain ⟨hd, hd', a, a', ha, ha', T₀, hT₀, f₀, g₀, hf₀, hg₀, heq⟩ :=
    model X (fun x hx => (hXb x hx).1.1) hZ.sideBySide.1
  obtain ⟨hU, hU'⟩ := isJoinOf_ends (L := linkOf X) hT hX hcR
  obtain ⟨hAc, hA'c⟩ := ends_subset (L := linkOf A) (L' := linkOf A') (P := fun x => c < x 0) hcR
  have hs : IsSeparated (linkOf X) (linkOf A) := ⟨c, hX, hAc⟩
  have hs' : IsSeparated (linkOf X) (linkOf A') := ⟨c, hX, hA'c⟩
  obtain ⟨T₁, hT₁⟩ := exists_union_between (L := linkOf X) (K := linkOf A) (K' := linkOf A)
    (U' := linkOf a.toDrawnLink) (R := LinkCobordism.cylinder A.link) hX (fun p hp => hAc _ hp) hU
    (isJoinOf_join hs)
  obtain ⟨T₂, hT₂⟩ := exists_union_between (L := linkOf X) (K := linkOf A') (K' := linkOf A')
    (U := linkOf a'.toDrawnLink) (R := LinkCobordism.cylinder A'.link) hX (fun p hp => hA'c _ hp)
    (isJoinOf_join hs') hU'
  have h₁₀ := isUnionOf_stack_still (L := linkOf X) (h := hs) hX (fun p hp => hAc _ hp) hcR hT₁ hT₀
  have hC := isUnionOf_stack_still (L := linkOf X) (h := hs') hX
    (stack_levels (L := linkOf A) (L' := linkOf A) (L'' := linkOf A') (fun p hp => hAc _ hp) hcR)
    (fun p hp => hA'c _ hp) h₁₀ hT₂
  have hTC : T.IsotopicB ((T₁.stack T₀).stack T₂) :=
    hfar T _ (fun x hx => (hXb x hx).1.2) hT hC
  obtain ⟨g₁, hg₁⟩ := (hone Z a.toDrawnLink T₁).exists
  obtain ⟨g₂, hg₂⟩ := (hone a'.toDrawnLink Z' T₂).exists
  obtain rfl : f = f₀ := (hone A A' R).unique hf hf₀
  obtain rfl : g = g₂.comp (g₀.comp g₁) := (hone Z Z' T).unique hg
    (.comp (.comp hg₁ hg₀ (LinkCobordism.SameFrames.refl _).isotopicB) hg₂ hTC)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    hA X Z a.toDrawnLink (fun x hx => (hXb x hx).2.1) hZ ha T₁ hT₁ LinearMap.id g₁
      (isMovieMap_cylinder k A) hg₁, LinearMap.id_apply, heq,
    hA' X a'.toDrawnLink Z' (fun x hx => (hXb x hx).2.2) ha' hZ' T₂ hT₂ LinearMap.id g₂
      (isMovieMap_cylinder k A') hg₂, LinearMap.id_apply]

end FurtherProofs.SplitProduct

end
