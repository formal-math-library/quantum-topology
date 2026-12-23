/-
Over a commutative ring: products read in split pictures.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.PictureProduct
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.LinkTheory

/-!
# Over a commutative ring: products read in split pictures

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.PictureProduct`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, unchanged.

## Main definitions and results

* `evalEquiv`: a class of a link as its values at one picture.
* `pictureMul`: **The product read in split pictures.**
* `linkMap_pictureMul`: **The product is natural**, whatever split pictures are used at the ends.
-/

open FoamCat Knot GlFoam Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff

noncomputable section

open Lasagna FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {k : Type} [CommRing k] (μ : DiagramProduct N k)
  (hO : Ball.HasOneMovieMap N k) (hD : Ball.HasMovieDegree N k)
  {A A' B B' : SpaceLink} {h : IsSeparated A B} {h' : IsSeparated A' B'} {a b a' b' : ℝ}

/-- A class of a link as its values at one picture. -/
def evalEquiv {n : ℕ} {L : Link (𝓡 3) R3 n} (P : LinkPicture L) :
    LinkKhR N k L ≃ₗ[k] KhR N k P.target.diagram :=
  LinearEquiv.ofBijective (LinkKhR.eval P) (eval_bijective hO hD P)

/-- **The product read in split pictures.** -/
def pictureMul (P : SplitPictures h a b) :
    LinkKhR N k A.2 →ₗ[k] LinkKhR N k B.2 →ₗ[k] LinkKhR N k (A.join B h).2 :=
  ((μ P.isBeside.sideBySide).compl₁₂ (LinkKhR.eval P.left) (LinkKhR.eval P.right)).compr₂
    (evalEquiv hO hD P.whole).symm.toLinearMap

theorem eval_pictureMul (P : SplitPictures h a b) (x : LinkKhR N k A.2) (y : LinkKhR N k B.2) :
    LinkKhR.eval P.whole (pictureMul μ hO hD P x y) =
      μ P.isBeside.sideBySide (LinkKhR.eval P.left x) (LinkKhR.eval P.right y) := by
  rw [pictureMul, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply]
  exact LinearEquiv.apply_symm_apply (evalEquiv hO hD P.whole) _

/-- **The product is natural**, whatever split pictures are used at the ends. -/
theorem linkMap_pictureMul {μ : DiagramProduct N k} (hμ : IsMovieNatural μ)
    (hM : Ball.HasLinkMaps N k) (P : SplitPictures h a b) (Q : SplitPictures h' a' b') {c : ℝ}
    (ha : a ≤ c) (hb : c ≤ b) (ha' : a' ≤ c) (hb' : c ≤ b') {S : LinkCobordism A.2 A'.2}
    {S' : LinkCobordism B.2 B'.2} {T : LinkCobordism (A.join B h).2 (A'.join B' h').2}
    (hS : ∀ p ∈ S.carrier, p.1 0 < c) (hS' : ∀ p ∈ S'.carrier, c < p.1 0) (hT : IsUnionOf T S S')
    (x : LinkKhR N k A.2) (y : LinkKhR N k B.2) :
    linkMap hM T (pictureMul μ hO hD P x y) =
      pictureMul μ hO hD Q (linkMap hM S x) (linkMap hM S' y) := by
  obtain ⟨f, hf, -⟩ := hO _ _ (conj P.left S Q.left)
  obtain ⟨g, hg, -⟩ := hO _ _ (conj P.right S' Q.right)
  obtain ⟨m, hm, -⟩ := hO _ _ (conj P.whole T Q.whole)
  have hl : ∀ p ∈ P.left.track.carrier, p.1 0 < c := fun p hp => (P.lt_left p hp).trans_le ha
  have hr : ∀ p ∈ P.right.track.carrier, c < p.1 0 := fun p hp => hb.trans_lt (P.lt_right p hp)
  have hl' : ∀ p ∈ Q.left.track.carrier, p.1 0 < c := fun p hp => (Q.lt_left p hp).trans_le ha'
  have hr' : ∀ p ∈ Q.right.track.carrier, c < p.1 0 := fun p hp => hb'.trans_lt (Q.lt_right p hp)
  have hl₀ : ∀ p ∈ P.left.track.reverse.carrier, p.1 0 < c := fun p hp => hl (p.1, 1 - p.2) hp
  have hr₀ : ∀ p ∈ P.right.track.reverse.carrier, c < p.1 0 := fun p hp => hr (p.1, 1 - p.2) hp
  have hl₁ : ∀ p ∈ (P.left.track.reverse.stack S).carrier, p.1 0 < c := fun p hp =>
    hp.elim (fun e => (hl₀ _ e.2 :)) fun e => (hS _ e.2 :)
  have hr₁ : ∀ p ∈ (P.right.track.reverse.stack S').carrier, c < p.1 0 := fun p hp =>
    hp.elim (fun e => (hr₀ _ e.2 :)) fun e => (hS' _ e.2 :)
  have hl₂ : ∀ p ∈ (conj P.left S Q.left).carrier, p.1 0 < c := fun p hp =>
    hp.elim (fun e => (hl₁ _ e.2 :)) fun e => (hl' _ e.2 :)
  have hr₂ : ∀ p ∈ (conj P.right S' Q.right).carrier, c < p.1 0 := fun p hp =>
    hp.elim (fun e => (hr₁ _ e.2 :)) fun e => (hr' _ e.2 :)
  have hu : IsUnionOf (L := ⟨_, P.left.target.link⟩) (L' := ⟨_, Q.left.target.link⟩)
      (K := ⟨_, P.right.target.link⟩) (K' := ⟨_, Q.right.target.link⟩)
      (U := ⟨_, P.whole.target.link⟩) (U' := ⟨_, Q.whole.target.link⟩)
      (conj P.whole T Q.whole) (conj P.left S Q.left) (conj P.right S' Q.right) :=
    ((isUnionOf_reverse P.isUnionOf).stack hl₀ hS hr₀ hS' hT).stack hl₁ hl' hr₁ hr' Q.isUnionOf
  refine eval_injective hO Q.whole ?_
  rw [← isKhRMap_linkMap hM T _ P.whole Q.whole _ m hm (isotopicB_stack_conj _ _ _),
    eval_pictureMul, eval_pictureMul,
    ← isKhRMap_linkMap hM S _ P.left Q.left _ f hf (isotopicB_stack_conj _ _ _),
    ← isKhRMap_linkMap hM S' _ P.right Q.right _ g hg (isotopicB_stack_conj _ _ _)]
  exact hμ P.isBeside Q.isBeside hl₂ hr₂ hu hf hg hm _ _

end KhovanovStudies.RingMachine

end
