import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Interface

/-!
# Schemes of framed families

A scheme of framed families of one twist and one rank: an algebra with finitely many functions
such that the points inverting these functions jointly are the framed families up to their unique
isomorphisms, the parts cut out by the functions being finitely presented.  It is the union of
these parts in the spectrum of the algebra, so it is quasi-affine.

Original citation: Faltings, Stable G-bundles and projective connections.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Section 4.1, Lemma 4.1.10 (after
Faltings, 1993); Hoskins, Moduli problems and geometric invariant theory, Remark 2.17; Gómez,
Algebraic stacks, arXiv:math/9911199, Definition 2.3.

## Main definitions

* `LanglandsSpectral.FrameScheme`: a scheme of framed families.
-/

noncomputable section

open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG ClassicalLanglands.BunG.TwoChartTorsor

universe u

namespace LanglandsSpectral

/-- **A scheme of framed families** of the twist `m` with `a` members: the points of `A` at which
the `f i` generate the unit ideal are the points of the framed families. -/
structure FrameScheme {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    (C : TwoChartCurve k) {n : ℕ} (c : Fin n → Fin n → H) (m : ℤ) (a : ℕ) where
  /-- The algebra of functions. -/
  A : Type u
  [commRingA : CommRing A]
  [algebraA : Algebra k A]
  /-- The index of the parts. -/
  ι : Type u
  [finite : Finite ι]
  /-- The functions cutting out the parts. -/
  f : ι → A
  /-- The parts are finitely presented. -/
  finitePresentation : ∀ i, Algebra.FinitePresentation k (Localization.Away (f i))
  /-- The map is the point of the family. -/
  IsPoint : ∀ {S : Type u} [CommRing S] [Algebra k S], (A →ₐ[k] S) →
    ∀ T : TwoChartTorsor H C S, (Fin a → T.P₀.rows c × T.P₁.rows c) → Prop
  /-- Points are natural. -/
  map : ∀ {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    {g : S →ₐ[k] S'} {x : A →ₐ[k] S} {T : TwoChartTorsor H C S}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} {T' : TwoChartTorsor H C S'} (h : Hom g T T'),
    IsPoint x T w → IsPoint (g.comp x) T' (h.mapPair ∘ w)
  /-- Framed families have unique points. -/
  existsUnique_point : ∀ {S : Type u} [CommRing S] [Algebra k S] {T : TwoChartTorsor H C S}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c}, Function.Surjective (T.cech c (m - 1)) →
    T.IsFrame c m w → ∃! x : A →ₐ[k] S, IsPoint x T w
  /-- The functions generate the unit ideal at the points of framed families. -/
  span_eq_top : ∀ {S : Type u} [CommRing S] [Algebra k S] {x : A →ₐ[k] S}
    {T : TwoChartTorsor H C S} {w : Fin a → T.P₀.rows c × T.P₁.rows c},
    Function.Surjective (T.cech c (m - 1)) → T.IsFrame c m w → IsPoint x T w →
    Ideal.span (Set.range (x ∘ f)) = ⊤
  /-- Such points are the points of framed families. -/
  exists_family : ∀ {S : Type u} [CommRing S] [Algebra k S] (x : A →ₐ[k] S),
    Ideal.span (Set.range (x ∘ f)) = ⊤ → ∃ (T : TwoChartTorsor H C S)
      (w : Fin a → T.P₀.rows c × T.P₁.rows c),
      Function.Surjective (T.cech c (m - 1)) ∧ T.IsFrame c m w ∧ IsPoint x T w
  /-- Families with compatible points map to each other, frames to frames. -/
  exists_hom : ∀ {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    (g : S →ₐ[k] S') {x : A →ₐ[k] S} {T : TwoChartTorsor H C S}
    {w : Fin a → T.P₀.rows c × T.P₁.rows c} {T' : TwoChartTorsor H C S'}
    {w' : Fin a → T'.P₀.rows c × T'.P₁.rows c}, Function.Surjective (T.cech c (m - 1)) →
    T.IsFrame c m w → IsPoint x T w → Function.Surjective (T'.cech c (m - 1)) →
    T'.IsFrame c m w' → IsPoint (g.comp x) T' w' →
    ∃ h : Hom g T T', ∀ l, h.mapPair (w l) = w' l
  /-- Maps of framed families are determined by the images of the frames. -/
  hom_eq : ∀ {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    {g : S →ₐ[k] S'} {T : TwoChartTorsor H C S} {w : Fin a → T.P₀.rows c × T.P₁.rows c}
    {T' : TwoChartTorsor H C S'}, Function.Surjective (T.cech c (m - 1)) → T.IsFrame c m w →
    ∀ h h' : Hom g T T', (∀ l, h.mapPair (w l) = h'.mapPair (w l)) → h = h'

namespace FrameScheme

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {n : ℕ} {c : Fin n → Fin n → H} {m : ℤ} {a : ℕ}

instance (Q : FrameScheme C c m a) : CommRing Q.A := Q.commRingA

instance (Q : FrameScheme C c m a) : Algebra k Q.A := Q.algebraA

instance (Q : FrameScheme C c m a) : Finite Q.ι := Q.finite

end FrameScheme

end LanglandsSpectral

end
