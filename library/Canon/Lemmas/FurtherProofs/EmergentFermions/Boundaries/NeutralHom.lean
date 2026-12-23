/-
Neutral objects along 1-morphisms between odd pairs.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Neutral
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TrivialisationRetract
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AbsorbedTrivialisation

/-!
# Neutral objects for two odd pairs

Let `ψ` be a 1-morphism between simple odd pairs in the centre of a fusion 2-category. The neutral
objects for one pair are those for the other one: the trivialisations belong to one another along
`ψ`, and they commute with the same 1-morphisms of the centre.

## Main definitions

* `FurtherProofs.EmergentFermions.OddPair.IsSimple`: simple odd pairs.
* `FurtherProofs.EmergentFermions.OddPair.Neutral.Along`: trivialisations that belong to one
  another.

## Main results

* `FurtherProofs.EmergentFermions.OddPair.Neutral.exists_along`,
  `FurtherProofs.EmergentFermions.OddPair.Neutral.exists_along'`
* `FurtherProofs.EmergentFermions.OddPair.Neutral.Along.commutes_iff`
* `FurtherProofs.EmergentFermions.OddPair.NeutralHomomorphism.exists_along`
-/

universe w₁ w v₁ v u₁ u

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {D : Type u} [Bicategory.{w, v} D]
  {F F' : M ⥤ᵖ D} {θ θ' : F ⟶ F'} {a b c : M}

/-- Let the identity be a retract of `g ≫ g'`. If `f ≫ g` and `g'` commute with 2-cells, then `f`
does. -/
theorem commutes_of_comp_retract {f : a ⟶ b} {g : b ⟶ c} {g' : c ⟶ b} (r : Retract (𝟙 b) (g ≫ g'))
    {A : θ.app a ⟶ θ'.app a} {B : θ.app b ⟶ θ'.app b} {C : θ.app c ⟶ θ'.app c}
    (hg : F.map g' ◁ B ≫ (θ'.naturality g').hom = (θ.naturality g').hom ≫ C ▷ F'.map g')
    (h : F.map (f ≫ g) ◁ C ≫ (θ'.naturality (f ≫ g)).hom =
      (θ.naturality (f ≫ g)).hom ≫ A ▷ F'.map (f ≫ g)) :
    F.map f ◁ B ≫ (θ'.naturality f).hom = (θ.naturality f).hom ≫ A ▷ F'.map f :=
  commutes_of_retract (((Retract.ofIso (ρ_ f).symm).trans (r.map (precomp b f))).trans
    (.ofIso (α_ f g g').symm)) (commutes_comp _ _ h hg)

end CategoryTheory.Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Squares

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {W X Y : HalfBraided C}
  {t : W.braiding.app X.obj ≫ X.braiding.app W.obj ⟶ 𝟙 _}

/-- The identity commutes with trivialisations. -/
theorem squareComm_squareAfter_id : SquareComm (squareAfter W (𝟙 X)) (idNat _) t t :=
  Pseudofunctor.StrongTrans.commutes_id (θ := braidingBack W ≫ braidingAt C W.obj) (θ' := 𝟙 _) t

/-- 1-morphisms that are isomorphic commute with the same trivialisations. -/
theorem squareComm_squareAfter_of_iso {f g : X ⟶ Y} (e : f ≅ g)
    {t' : W.braiding.app Y.obj ≫ Y.braiding.app W.obj ⟶ 𝟙 _}
    (h : SquareComm (squareAfter W f) (idNat _) t t') :
    SquareComm (squareAfter W g) (idNat _) t t' :=
  Pseudofunctor.StrongTrans.commutes_of_iso (θ := braidingBack W ≫ braidingAt C W.obj) (θ' := 𝟙 _) e
    h

end Squares

/-- **Products of trivialisations pass back along retracts.** Let `e ≫ p` be a retract of `f ⊗ g`
followed by `e'`. If trivialisations multiply along `e'`, then those which belong to them along `f`,
`g` and `p` multiply along `e`. -/
theorem Multiply.of_comp {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M}
    {X Y Z Y' Z' V V' : HalfBraided C} (L : TensorLaws C)
    {e : L.tensor.obj (Y, Z) ⟶ V} {e' : L.tensor.obj (Y', Z') ⟶ V'} {f : Y ⟶ Y'} {g : Z ⟶ Z'}
    {p : V ⟶ V'} {p' : V' ⟶ V} (s : Retract (𝟙 V) (p ≫ p'))
    (r : Retract (e ≫ p) (L.tensor.map (f ×ₘ g) ≫ e'))
    {t : X.braiding.app Y.obj ≫ Y.braiding.app X.obj ≅ 𝟙 _}
    {u : X.braiding.app Z.obj ≫ Z.braiding.app X.obj ≅ 𝟙 _}
    {q : X.braiding.app V.obj ≫ V.braiding.app X.obj ≅ 𝟙 _}
    {t' : X.braiding.app Y'.obj ≫ Y'.braiding.app X.obj ≅ 𝟙 _}
    {u' : X.braiding.app Z'.obj ≫ Z'.braiding.app X.obj ≅ 𝟙 _}
    {q' : X.braiding.app V'.obj ≫ V'.braiding.app X.obj ≅ 𝟙 _}
    (ht : SquareComm (squareAfter X f) (idNat _) t.hom t'.hom)
    (hu : SquareComm (squareAfter X g) (idNat _) u.hom u'.hom)
    (hq : SquareComm (squareAfter X p') (idNat _) q'.hom q.hom)
    (h : Multiply (X := X) (TwoHalfBraiding.Hom.cell e' X.obj) t' u' q') :
    Multiply (X := X) (TwoHalfBraiding.Hom.cell e X.obj) t u q := by
  obtain ⟨T', h₁, h₂⟩ := h
  obtain ⟨T, h'⟩ := exists_tensorCell_eq_factorsCell (X.braiding.monoidality Y.obj Z.obj)
    (hexagonCell Y.braiding.app Z.braiding.app X.obj) t u
  have k := Pseudofunctor.StrongTrans.commutes_comp (θ := braidingBack X ≫ braidingAt C X.obj)
    (θ' := 𝟙 _) (L.tensor.map (f ×ₘ g)) e' (A := T.hom) (B := T'.hom) (C := q'.hom)
    (squareComm_tensor_of_factors ht hu h' h₂) h₁
  have k' := Pseudofunctor.StrongTrans.commutes_of_retract
    (θ := braidingBack X ≫ braidingAt C X.obj) (θ' := 𝟙 _) r k
  exact ⟨T, Pseudofunctor.StrongTrans.commutes_of_comp_retract
    (θ := braidingBack X ≫ braidingAt C X.obj) (θ' := 𝟙 _) s hq k', h'⟩

end FurtherProofs.EmergentFermions

namespace FurtherProofs.EmergentFermions.OddPair

variable {M : Type u} [Bicategory.{w, v} M] {C : MonoidalBicategory M} {L : TensorLaws C}
  {N N' : OddPair L} {W W' : HalfBraided C}

/-- Trivialisations for two odd pairs **belong to one another** along a 1-morphism between the pairs
that commutes with them. -/
def Neutral.Along (ψ : N.Hom N') (t : N.Neutral W) (t' : N'.Neutral W) : Prop :=
  SquareComm (squareAfter W ψ.onUnit) (idNat _) t.unit.hom t'.unit.hom ∧
    SquareComm (squareAfter W ψ.onOdd) (idNat _) t.odd.hom t'.odd.hom

variable [∀ a b : M, Preadditive (a ⟶ b)]

/-- An odd pair is **simple** when its objects are and the identity and the fermion are the only
simple endomorphisms of the odd object. -/
structure IsSimple (N : OddPair L) : Prop where
  unit : Simple (𝟙 N.unit.obj)
  odd : Simple (𝟙 N.odd.obj)
  isEquivalence_loop : Bicategory.IsEquivalence N.loop
  iso_of_simple (S : N.odd.obj ⟶ N.odd.obj) (hS : Simple S) :
    Nonempty (S ≅ 𝟙 _) ∨ Nonempty (S ≅ TwoHalfBraiding.Hom.hom N.loop)

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] [∀ a b : M, Linear k (a ⟶ b)]

/-- **Neutral objects for a second odd pair.** -/
theorem Neutral.exists_along (hC : IsFusionTwoCategory k C) (hN : N.IsSimple)
    (hN' : Simple (𝟙 N'.odd.obj)) (ψ : N.Hom N') (hσ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd))
    (t : N.Neutral W) : ∃ t' : N'.Neutral W, t.Along ψ t' := by
  have L' := centreLaws_of_isFusionTwoCategory hC
  obtain ⟨u, hu, σ, i, q, e, e'⟩ := ψ
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hu
  let r : PointRetraction N.unit N'.unit := ⟨u, g, ε.inv, ε.hom, ε.inv_hom_id⟩
  obtain ⟨a, ha, hau⟩ := L'.exists_isCentralTrivialisation_of_point r t.central_unit
    (squareComm_squareAfter_of_iso η squareComm_squareAfter_id)
  obtain ⟨b, hb, hbo⟩ := exists_isCentralTrivialisation_of_absorbs hC hN' hN.iso_of_simple σ
    hσ e t.central_odd t.loop
  obtain ⟨s, rfl, -⟩ := exists_pointRetraction_centre hC hN' σ (Simple.not_isZero _)
  refine ⟨⟨a, b, ha, hb, ?_, ?_, ?_⟩, hau, hbo⟩
  · exact Multiply.of_retract L N.isEquivalence_act N'.isEquivalence_act s (.ofIso i) hau hbo hbo
      t.act
  · exact Multiply.of_retract L N.isEquivalence_mul N'.isEquivalence_mul r q hbo hbo hau t.mul
  · exact PointTrans.hom_ext_point s (Pseudofunctor.StrongTrans.whiskerLeft_eq_of_commutes_comp
      (θ := braidingBack W ≫ braidingAt _ W.obj) (θ' := 𝟙 _) hbo
        (squareComm_squareAfter_of_iso e'.symm hbo))

/-- **Neutral objects for the first of two odd pairs.** -/
theorem Neutral.exists_along' (hC : IsFusionTwoCategory k C) (hN : Simple (𝟙 N.odd.obj))
    (hN' : N'.IsSimple) (ψ : N.Hom N') (hσ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd))
    (t' : N'.Neutral W) : ∃ t : N.Neutral W, t.Along ψ t' := by
  have L' := centreLaws_of_isFusionTwoCategory hC
  obtain ⟨u, hu, σ, i, q, e, e'⟩ := ψ
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := id hu
  let r : PointRetraction N'.unit N.unit := ⟨g, u, η.hom, η.inv, η.hom_inv_id⟩
  have h₂ := squareComm_squareAfter_of_iso ε.symm (squareComm_squareAfter_id (t := t'.unit.hom))
  obtain ⟨a, ha, hga⟩ := L'.exists_isCentralTrivialisation_of_point r t'.central_unit h₂
  have hau : SquareComm (squareAfter W u) (idNat _) a.hom t'.unit.hom :=
    Pseudofunctor.StrongTrans.commutes_of_comp (θ := braidingBack W ≫ braidingAt _ W.obj)
      (θ' := 𝟙 _) ⟨u, ⟨ε.symm⟩, ⟨η.symm⟩⟩ u hga h₂
  obtain ⟨b, hb, hbo⟩ := exists_isCentralTrivialisation_of_absorbed hC hN hN'.odd
    hN'.isEquivalence_loop hN'.iso_of_simple σ hσ e' t'.central_odd t'.loop
  obtain ⟨⟨τ, ⟨adj⟩⟩, -⟩ := hasAdjoints_centre hC σ
  obtain ⟨s⟩ := nonempty_retract_centre hC hN adj (Simple.not_isZero _)
  have hτ := squareComm_squareAfter_of_adjunction adj hbo
  refine ⟨⟨a, b, ha, hb, ?_, ?_, ?_⟩, hau, hbo⟩
  · exact Multiply.of_comp L s (.ofIso i) hau hbo hτ t'.act
  · exact Multiply.of_comp L (.ofIso η) q hbo hbo hga t'.mul
  · exact Pseudofunctor.StrongTrans.commutes_of_comp_retract
      (θ := braidingBack W ≫ braidingAt _ W.obj) (θ' := 𝟙 _) s hτ
      (squareComm_squareAfter_of_iso e.symm hbo)

/-- Trivialisations that belong to one another commute with the same 1-morphisms. -/
theorem Neutral.Along.commutes_iff (hC : IsFusionTwoCategory k C) (hN : N.IsSimple)
    (hN' : N'.IsSimple) {ψ : N.Hom N'} (hσ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd))
    {t : N.Neutral W} {t' : N'.Neutral W} {u : N.Neutral W'} {u' : N'.Neutral W'}
    (h : t.Along ψ t') (h' : u.Along ψ u') (f : W ⟶ W') : t.Commutes u f ↔ t'.Commutes u' f := by
  have := hN'.unit
  have : Simple (TwoHalfBraiding.Hom.hom ψ.onUnit) :=
    simple_of_isEquivalence (D := M) (ψ.isEquivalence.map' (HalfBraided.forget C))
  exact and_congr (squareComm_doubleSquare_iff hC hN.unit hN'.unit ψ.onUnit (Simple.not_isZero _) f
      h.1 h'.1)
    (squareComm_doubleSquare_iff hC hN.odd hN'.odd ψ.onOdd (Simple.not_isZero _) f h.2 h'.2)

/-- **Neutral central homomorphisms for a second odd pair.** -/
theorem NeutralHomomorphism.exists_along {Z : Type u₁} [Bicategory.{w₁, v₁} Z]
    {MZ : MonoidalBicategory Z} {Br : BraidedMonoidalBicategory MZ.toTensorAssociator
      MZ.pentagonator MZ.associahedron MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br C}
    (hC : IsFusionTwoCategory k C) (hN : N.IsSimple) (hN' : Simple (𝟙 N'.odd.obj)) (ψ : N.Hom N')
    (hσ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd)) (t : N.NeutralHomomorphism K) :
    ∃ t' : N'.NeutralHomomorphism K, ∀ b, (t.neutral b).Along ψ (t'.neutral b) := by
  choose n h using fun b => (t.neutral b).exists_along hC hN hN' ψ hσ
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := ψ.isEquivalence
  obtain ⟨a, ha⟩ := t.unit.exists_iso_eq_of_point L ⟨ψ.onUnit, g, ε.inv, ε.hom, ε.inv_hom_id⟩
    (fun b => (n b).central_unit) fun b => (h b).1
  obtain ⟨s, hs, -⟩ := exists_pointRetraction_centre hC hN' ψ.onOdd (Simple.not_isZero _)
  obtain ⟨o, ho⟩ := t.odd.exists_iso_eq_of_point L s (fun b => (n b).central_odd)
    fun b => hs ▸ (h b).2
  refine ⟨⟨a, o, fun b => ?_, fun b => ?_, fun b => ?_⟩, fun b => ⟨?_, ?_⟩⟩
  · rw [ha, ho]
    exact (n b).act
  · rw [ha, ho]
    exact (n b).mul
  · rw [ho]
    exact (n b).loop
  · change SquareComm _ _ _ (a.iso b).hom
    rw [ha]
    exact (h b).1
  · change SquareComm _ _ _ (o.iso b).hom
    rw [ho]
    exact (h b).2

end FurtherProofs.EmergentFermions.OddPair
