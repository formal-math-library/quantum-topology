/-
The total signatures of the 2-cells of a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.HorizontalGood
import Canon.Lemmas.BordismPresentation.Signature.Model.GoodWeights
import Canon.Lemmas.BordismPresentation.Signature.Model.NaturalGood
import Canon.Lemmas.BordismPresentation.Signature.Model.SegmentCells
import Canon.Lemmas.BordismPresentation.Signature.Model.UnitorGood
import Canon.Lemmas.FurtherTheory.SignatureCircle.Weighting

/-!
# Total signatures of 2-cells

The bounding 4-manifold of a 2-cell of a componentwise-signature bordism bicategory has a
signature, which depends on the 2-cell alone.  Along ends which retract well these signatures add,
and the structure cells have signature zero, so the signature is a weighting of the bicategory.

## Main definitions

* `FurtherTheory.SignatureCircle.HasTotalSignature η n`.

## Main results

* `HasTotalSignature.comp`, `HasTotalSignature.hcomp`, `HasTotalSignature.tensor`: additivity.
* `FurtherTheory.SignatureCircle.isWeighting`: the signature is a weighting.
-/

open Set TopologicalSpace CategoryTheory Bicategory Bordism BordismB BordismB.CSig
open BordismPresentation.Signature
open scoped CategoryTheory.Prod Manifold

noncomputable section

namespace FurtherTheory.SignatureCircle

variable {B : ComponentwiseSignatureBordismBicategory}

/-- The 2-cell `η` is good at its target and the signature of its bounding 4-manifold is `n`. -/
def HasTotalSignature {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (η : f ⟶ g) (n : ℤ) : Prop :=
  IsTargetGoodCell (B := B) η ∧ ∃ x, TwoClass.mk x = B.hom₂ η ∧
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) n

namespace HasTotalSignature

variable {a b c : B.toSymMonBicat.carrier}

/-- The signature may be read off from every representative. -/
theorem isSignature {f g : a ⟶ b} {η : f ⟶ g} {n : ℤ} (h : HasTotalSignature (B := B) η n)
    {x : TwoHom (B.hom f) (B.hom g)} (hx : TwoClass.mk x = B.hom₂ η) :
    Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) n := by
  obtain ⟨-, y, hy, hs⟩ := h
  exact (TwoClass.isSignature_iff_of_mk_eq_mk (hx.trans hy.symm)).2 hs

/-- A 2-cell has one signature. -/
theorem unique {f g : a ⟶ b} {η : f ⟶ g} {m n : ℤ} (hm : HasTotalSignature (B := B) η m)
    (hn : HasTotalSignature (B := B) η n) : m = n := by
  obtain ⟨-, x, hx, hs⟩ := hm
  exact x.bounding.isSignature_restrictOpens_unique ⊤ isClosed_univ hs (hn.isSignature hx)

/-- A good 2-cell of signature weight zero has signature zero. -/
theorem of_hasZeroSignature {f g : a ⟶ b} {η : f ⟶ g} (h : (B.hom₂ η).HasZeroSignature)
    (hη : IsTargetGoodCell (B := B) η) : HasTotalSignature (B := B) η 0 := by
  obtain ⟨x, hx, h0⟩ := h
  exact ⟨hη, x, hx, h0 ⊤ isClosed_univ⟩

/-- The signature of a vertical composite is the sum. -/
theorem comp {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h} {m n : ℤ}
    (hη : HasTotalSignature (B := B) η m) (hθ : HasTotalSignature (B := B) θ n) :
    HasTotalSignature (B := B) (η ≫ θ) (m + n) := by
  refine ⟨hη.1.comp hθ.1, ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, κ₁, κ₂, -, hg, -⟩ :=
    B.bicategoryCells.isVComp η θ
  exact ⟨z, hz, isSignature_add_of_isTargetGood (hη.1 x hx) hg ⊤ isClosed_univ
    (hη.isSignature hx) (hθ.isSignature hy)⟩

/-- The signature of a horizontal composite is the sum. -/
theorem hcomp {f f' : a ⟶ b} {g g' : b ⟶ c} {η : f ⟶ f'} {θ : g ⟶ g'} {m n : ℤ}
    (hη : HasTotalSignature (B := B) η m) (hθ : HasTotalSignature (B := B) θ n) :
    HasTotalSignature (B := B) ((η ▷ g) ≫ (f' ◁ θ)) (m + n) := by
  refine ⟨hη.1.hcomp hθ.1, ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, j, j', i, i', -, hg, -⟩ := B.bicategoryCells.isHComp η θ
  exact ⟨z, hz, isSignature_add_of_isTargetGood_horizontal (hη.1 x hx) (hθ.1 y hy) hg ⊤
    isClosed_univ (hη.isSignature hx) (hθ.isSignature hy)⟩

/-- The signature of a tensor product is the sum. -/
theorem tensor {a a' b b' : B.toSymMonBicat.carrier} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    {η : f ⟶ f'} {θ : g ⟶ g'} {m n : ℤ} (hη : HasTotalSignature (B := B) η m)
    (hθ : HasTotalSignature (B := B) θ n) :
    HasTotalSignature (B := B)
      (B.toSymMonBicat.monoidal.tensor.map₂ (η ×ₘ θ : (f ×ₘ g) ⟶ (f' ×ₘ g'))) (m + n) := by
  refine ⟨hη.1.tensor hθ.1, ?_⟩
  obtain ⟨x, y, z, hx, hy, hz, j₁, j₂, i₁, i₂, hu⟩ := B.isTensorUnion.2 η θ
  refine ⟨z, hz, ?_⟩
  obtain ⟨⟨hi, hi'⟩, hc, ⟨hd, ho⟩, hd', ho'⟩ := hu.2.2.2.2.2.2.2.1
  have hd₀ := hd.contMDiff.continuous
  have hd₀' := hd'.contMDiff.continuous
  exact z.bounding.isSignature_add (U := ⟨range i₁, hd.isOpenMap.isOpen_range⟩)
    (V := ⟨range i₂, hd'.isOpenMap.isOpen_range⟩) (isCompact_range hd₀).isClosed
    (isCompact_range hd₀').isClosed hc.disjoint (T := ⊤) hc.sup_eq_top.symm
    (Bounding.isSignature_image i₁ hi hd ho (U := ⊤) isClosed_univ image_univ.symm
      (hη.isSignature hx))
    (Bounding.isSignature_image i₂ hi' hd' ho' (U := ⊤) isClosed_univ image_univ.symm
      (hθ.isSignature hy))

/-- The inverse of an invertible 2-cell has the opposite signature. -/
theorem inv {f g : a ⟶ b} {e : f ≅ g} {n : ℤ} (h : HasTotalSignature (B := B) e.hom n)
    (he : IsTargetGoodCell (B := B) e.inv) : HasTotalSignature (B := B) e.inv (-n) := by
  obtain ⟨x, hx⟩ := Quot.exists_rep (B.hom₂ e.inv)
  obtain ⟨s, hs⟩ := x.bounding.exists_isSignature_restrictOpens finrank_closedModel ⊤ isClosed_univ
  have hinv : HasTotalSignature (B := B) e.inv s := ⟨he, x, hx, hs⟩
  have h0 : HasTotalSignature (B := B) (𝟙 f) 0 := of_hasZeroSignature (B.bicategoryCells.hom₂_id f)
    ((isGoodCell_iff _).1 (isGoodCell_id f)).1
  have h1 := (h.comp hinv).unique (e.hom_inv_id.symm ▸ h0)
  obtain rfl : s = -n := by omega
  exact hinv

end HasTotalSignature

variable (B) in
/-- **The signature is a weighting** of a componentwise-signature bordism bicategory. -/
theorem isWeighting : IsWeighting B.toSymMonBicat (HasTotalSignature (B := B)) := by
  have hid : ∀ {a b : B.toSymMonBicat.carrier} (f : a ⟶ b), HasTotalSignature (B := B) (𝟙 f) 0 :=
    fun f => .of_hasZeroSignature (B.bicategoryCells.hom₂_id f)
      ((isGoodCell_iff _).1 (isGoodCell_id f)).1
  have both : ∀ {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} {e : f ≅ g},
      (B.hom₂ e.hom).HasZeroSignature → IsGoodCell (B := B) e.hom ∧ IsGoodCell (B := B) e.inv →
        HasTotalSignature (B := B) e.hom 0 ∧ HasTotalSignature (B := B) e.inv 0 :=
    fun hz hg =>
      have h := HasTotalSignature.of_hasZeroSignature hz ((isGoodCell_iff _).1 hg.1).1
      ⟨h, h.inv ((isGoodCell_iff _).1 hg.2).1⟩
  have wL : ∀ {a b c : B.toSymMonBicat.carrier} (f : a ⟶ b) {g h : b ⟶ c} {η : g ⟶ h} {n : ℤ},
      HasTotalSignature (B := B) η n → HasTotalSignature (B := B) (f ◁ η) n :=
    fun {_ _ _} f {_ _ _ _} hη => by simpa using (hid f).hcomp hη
  have wR : ∀ {a b c : B.toSymMonBicat.carrier} {f g : a ⟶ b} {η : f ⟶ g} (h : b ⟶ c) {n : ℤ},
      HasTotalSignature (B := B) η n → HasTotalSignature (B := B) (η ▷ h) n :=
    fun {_ _ _ _ _ _} h {_} hη => by simpa using hη.hcomp (hid h)
  obtain ⟨zId, zComp, zAN, zAU, zP, -, -, -, -, z2, zBN, zBU, zH, zS⟩ := B.zeroWeightCells
  exact {
    unique := HasTotalSignature.unique
    id := hid
    comp := HasTotalSignature.comp
    whiskerLeft := wL
    whiskerRight := wR
    tensor := HasTotalSignature.tensor
    associator := fun f g h => both (B.bicategoryCells.associator f g h)
      (isGoodCell_associator f g h)
    leftUnitor := fun f => both (B.bicategoryCells.leftUnitor f) (isGoodCell_leftUnitor f)
    rightUnitor := fun f => both (B.bicategoryCells.rightUnitor f) (isGoodCell_rightUnitor f)
    tensorId := fun a b => both (zId a b) (isGoodCell_tensorId a b)
    tensorComp := fun f f' g g' => both (zComp f f' g g') (isGoodCell_tensorComp f f' g g')
    assocNat := fun f g h => both (zAN f g h) (isGoodCell_assocNat f g h)
    pentagonator := fun a b c d => both (zP a b c d) (isGoodCell_pentagonator a b c d)
    middleUnitor := fun a b => both (z2 a b).2.1 (isGoodCell_twoUnitors a b).2.1
    braidingNat := fun f g => both (zBN f g) (isGoodCell_braidingNat f g)
    hexR := fun a b c => both (zH a b c).1 (isGoodCell_hexagonators a b c).1
    fullTwist := fun a b => by
      have h₁ := both (zS a b) (isGoodCell_syllepsis a b)
      have h₂ := both (zBU b a).2 (isGoodCell_braidingUnit b a).2
      exact ⟨(wR _ h₁.1).comp h₂.1, h₂.2.comp (wR _ h₁.2)⟩ }

end FurtherTheory.SignatureCircle
