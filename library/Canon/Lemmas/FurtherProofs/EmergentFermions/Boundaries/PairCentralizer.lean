/-
Centralizers of odd pairs along 1-morphisms and monoidal equivalences.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NeutralHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NeutralImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.CentreHoms

/-!
# Centralizers of odd pairs

Simple odd pairs with a simple 1-morphism between them have the same centralizer, and the
centralizer of an image of an odd pair along a monoidal equivalence is the centralizer of the pair.

* `FurtherProofs.EmergentFermions.OddPair.Hom.exists_isCentralizer`
* `FurtherProofs.EmergentFermions.OddPair.exists_isCentralizer_of_isImage`
-/

universe w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions.OddPair

variable {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D} {L' : TensorLaws MD}
  {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD} [∀ a b : D, Preadditive (a ⟶ b)]
  {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]

/-- **Simple odd pairs with a simple 1-morphism between them have the same centralizer.** -/
theorem Hom.exists_isCentralizer [IsAlgClosed k] [CharZero k] (hD : IsFusionTwoCategory k MD)
    {X N : OddPair L'} (hX : X.IsSimple) (hN : N.IsSimple) (ψ : X.Hom N)
    (hψ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd)) {t : X.NeutralHomomorphism K}
    (ht : t.IsCentralizer) : ∃ t' : N.NeutralHomomorphism K, t'.IsCentralizer := by
  obtain ⟨t', h⟩ := t.exists_along hD hX hN.odd ψ hψ
  refine ⟨t', fun {W} u' => ?_, fun {b b'} g hg =>
    ht.exists_iso g (((h b).commutes_iff hD hX hN hψ (h b') g).2 hg), ht.bijective_map₂⟩
  obtain ⟨u, hu⟩ := u'.exists_along' hD hX.odd hN ψ hψ
  obtain ⟨b, g, hg, hc⟩ := ht.exists_equivalence u
  exact ⟨b, g, hg, ((h b).commutes_iff hD hX hN hψ hu g).1 hc⟩

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B} {L : TensorLaws MB}
  {X : OddPair L} {N : OddPair L'} {t : N.NeutralHomomorphism K} (ht : t.IsCentralizer)
include ht

omit [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear k (a ⟶ b)] in
/-- Lifts of centralizers are centralizers. -/
theorem NeutralHomomorphism.IsCentralizer.exists_lift
    {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
    [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] (hH : H.HTA1 MB MD)
    (hH' : H.HTA2 MB MD) (I : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id D))
    (J : Pseudofunctor.Ends H.toPseudofunctor
      K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor)
    (hN : X.cells.IsImage H N.cells) :
    ∃ t' : X.NeutralHomomorphism (liftCentralHomomorphism hH hH' J), t'.IsCentralizer := by
  obtain ⟨E, E', na, nm, nl, ha, hm, hl⟩ := hN
  obtain ⟨t', h⟩ := t.exists_under ha hm hl I hH hH' J
  refine ⟨t', fun {W} u => ?_, fun {b b'} g hg => ?_, fun {b b'} f f' => ?_⟩
  · have hy := Bicategory.IsEquivalence.id (H.obj W.obj)
    let W' : HalfBraided MD := ⟨_, pushHalfBraiding I hy W.braiding hH⟩
    have n : SquaresNatural (pushSquare I hy W.braiding) W.braiding.squares W'.braiding.squares :=
      squaresNatural_push I hy W.braiding
    have m : SquaresMonoidal (pushSquare I hy W.braiding) W.braiding.monoidality
      W'.braiding.monoidality := squaresMonoidal_push I hy W.braiding
    obtain ⟨u', hu⟩ := Neutral.exists_over (E := E) (E' := E') (W' := W') ha hm hl I hy n m u
    obtain ⟨b, g, hg, hc⟩ := ht.exists_equivalence u'
    obtain ⟨f, l, hf, he⟩ := exists_hom_under
      (X := (toHalfBraided (liftCentralHomomorphism hH hH' J)).obj b) (Z := (toHalfBraided K).obj b)
      (J.isEquivalence b) (squaresNatural_lift hH J b) (squaresMonoidal_lift hH J b) n m g
    exact ⟨b, f, he hy hg,
      ((h b).commutes_iff (f := f) (f' := g) (J.isEquivalence b) hy hf hu).1 hc⟩
  · obtain ⟨g', n, hn, -⟩ := exists_hom_over
      (X := (toHalfBraided (liftCentralHomomorphism hH hH' J)).obj b)
      (X' := (toHalfBraided (liftCentralHomomorphism hH hH' J)).obj b')
      (Z := (toHalfBraided K).obj b) (Z' := (toHalfBraided K).obj b')
      (fun z => ⟨I.obj z, I.app z, I.isEquivalence z⟩)
      (J.isEquivalence b') (squaresNatural_lift hH J b) (squaresMonoidal_lift hH J b)
      (squaresNatural_lift hH J b') (squaresMonoidal_lift hH J b') g
    obtain ⟨f, ⟨i⟩⟩ := ht.exists_iso g' (((h b).commutes_iff (f := g) (f' := g')
      (J.isEquivalence b) (J.isEquivalence b') hn (h b')).2 hg)
    exact ⟨f, nonempty_iso_of_cellsOver (J.isEquivalence b) (cellsOver_liftCell hH J f) hn i⟩
  · exact bijective_map₂_liftCentral hH hH' J I (ht.bijective_map₂ f f')

/-- **The centralizer of an image of an odd pair** along a monoidal equivalence is the centralizer
of the odd pair. -/
theorem exists_isCentralizer_of_isImage [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
    [LocallyLinear k D] {Φ : MonoidalHomomorphism MB MD}
    (hΦ : IsLinearBiequivalence k Φ.toPseudofunctor)
    (hN : X.cells.IsImage Φ.toMonoidalHomomorphismData N.cells)
    (hK : K.toPseudofunctor.IsLinear k) :
    ∃ (K' : CentralHomomorphism Br MB) (t' : X.NeutralHomomorphism K'),
      K'.toPseudofunctor.IsLinear k ∧ t'.IsCentralizer := by
  have hb : Φ.toMonoidalHomomorphismData.toPseudofunctor.IsBiequivalence :=
    hΦ.isEquivalence.isBiequivalence
  have := hb.2
  obtain ⟨J⟩ := Pseudofunctor.nonempty_ends hb
    K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor
  obtain ⟨I⟩ := Pseudofunctor.nonempty_ends hb (Pseudofunctor.id D)
  obtain ⟨t', ht'⟩ := ht.exists_lift (H := Φ.toMonoidalHomomorphismData) Φ.hta1 Φ.hta2 I J hN
  exact ⟨_, t', J.isLinear_lift k hΦ.isLinear hK, ht'⟩

end FurtherProofs.EmergentFermions.OddPair
