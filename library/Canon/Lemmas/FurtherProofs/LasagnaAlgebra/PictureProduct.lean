/-
The product of two classes read in split pictures.
-/
import Canon.Lemmas.FloerLinks.Ball.CoordChange.LinkTheory
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.Knot.Cobordism.Reverse
import Canon.Lemmas.Lasagna.GlTwo.Split.Surfaces
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.SplitPictures

/-!
# Products read in split pictures

A product on the homology of diagrams side by side that commutes with the maps of movies on the two
sides of a plane gives, read in split pictures, a product on the homology of separated links that
commutes with the maps of cobordisms on the two sides of a plane, whatever the pictures.

## Main definitions and results

* `FurtherProofs.LasagnaAlgebra.IsMovieNatural`: the hypothesis on the product of diagrams.
* `FurtherProofs.LasagnaAlgebra.pictureMul`: the product read in pictures.
* `FurtherProofs.LasagnaAlgebra.linkMap_pictureMul`: it is natural.
-/

open FoamCat Knot GlFoam Lasagna.GlTwo FloerLinks FloerLinks.Ball
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A union turned upside down is the union of the parts turned upside down. -/
theorem isUnionOf_reverse {L L' K K' U U' : SpaceLink} {T : LinkCobordism U.2 U'.2}
    {S : LinkCobordism L.2 L'.2} {S' : LinkCobordism K.2 K'.2} (h : IsUnionOf T S S') :
    IsUnionOf (L := L') (L' := L) (K := K') (K' := K) (U := U') (U' := U) T.reverse S.reverse
      S'.reverse := by
  have key : ∀ {M M' : SpaceLink} (R : LinkCobordism M.2 M'.2),
      (∀ V φ, IsPositiveChart R.carrier R.coframe V φ →
        IsPositiveChart T.carrier T.coframe V φ) →
      ∀ V φ, IsPositiveChart R.reverse.carrier R.reverse.coframe V φ →
        IsPositiveChart T.reverse.carrier T.reverse.coframe V φ := by
    intro M M' R hR V φ hφ
    have h1 := LinkCobordism.isPositiveChart_reverse hφ
    rw [LinkCobordism.reverse_reverse] at h1
    have h2 := LinkCobordism.isPositiveChart_reverse (hR _ _ h1)
    have e : ⇑timeFlip ∘ (⇑timeFlip ∘ φ ∘ Prod.swap) ∘ Prod.swap = φ := funext fun q => by
      simp [timeFlip_timeFlip]
    have e' : Prod.swap ⁻¹' (Prod.swap ⁻¹' V) = V := by
      simp [Set.preimage_preimage]
    rwa [e, e'] at h2
  exact ⟨Set.ext fun p => Set.ext_iff.1 h.1 _, key S h.2.1, key S' h.2.2⟩

/-- A product on the homology of diagrams side by side. -/
abbrev DiagramProduct (N : ℕ) (k : Type) [CommRing k] : Type :=
  ∀ {D D' D'' : DrawnDiagram}, IsSideBySide D D' D'' →
    KhR N k D →ₗ[k] KhR N k D' →ₗ[k] KhR N k D''

/-- The product commutes with the maps of movies on the two sides of a plane. -/
def IsMovieNatural {N : ℕ} {k : Type} [CommRing k] (μ : DiagramProduct N k) : Prop :=
  ∀ {X X' Y Y' Z Z' : DrawnLink} (hZ : SplitProduct.IsBeside X Y Z)
    (hZ' : SplitProduct.IsBeside X' Y' Z') {c : ℝ} {S : LinkCobordism X.link X'.link}
    {S' : LinkCobordism Y.link Y'.link} {T : LinkCobordism Z.link Z'.link},
    (∀ p ∈ S.carrier, p.1 0 < c) → (∀ p ∈ S'.carrier, c < p.1 0) →
    IsUnionOf (L := ⟨_, X.link⟩) (L' := ⟨_, X'.link⟩) (K := ⟨_, Y.link⟩) (K' := ⟨_, Y'.link⟩)
      (U := ⟨_, Z.link⟩) (U' := ⟨_, Z'.link⟩) T S S' →
    ∀ {f : KhR N k X.diagram →ₗ[k] KhR N k X'.diagram}
      {g : KhR N k Y.diagram →ₗ[k] KhR N k Y'.diagram}
      {h : KhR N k Z.diagram →ₗ[k] KhR N k Z'.diagram},
      IsMovieMap N k X X' S f → IsMovieMap N k Y Y' S' g → IsMovieMap N k Z Z' T h →
      ∀ (x : KhR N k X.diagram) (y : KhR N k Y.diagram),
        h (μ hZ.sideBySide x y) = μ hZ'.sideBySide (f x) (g y)

variable {N : ℕ} {k : Type} [Field k] (μ : DiagramProduct N k)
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

end FurtherProofs.LasagnaAlgebra

end
