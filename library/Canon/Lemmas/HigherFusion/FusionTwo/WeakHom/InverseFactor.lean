import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composite
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Factor

/-!
# Factoring through weak compatible monoidal equivalences

A monoidal 2-functor that is an equivalence of linear 2-categories has a monoidal right inverse, and
central endomorphisms can be compared along it.

## Main results

* `HigherFusion.IsLinearBiequivalence.exists_quasiInverse`: linear quasi-inverses.
* `HigherFusion.exists_monoidal_inverse`: monoidal right inverses.
* `HigherFusion.LinearGrayCat.Carries.of_comp_equivalence`: central endomorphisms along the second
  factor of a composite.
* `HigherFusion.IdentifiedMultifusion.WeakHom.exists_comp_eq_of_hom`: factors.
-/

universe w w₁ w₂ v₁ v₂ u u₁ u₂

open CategoryTheory Bicategory HigherFusion Limits FurtherProofs.EmergentFermions
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {S : TensorAssociator B} {S' : TensorAssociator D} {U : TensorUnit S} {U' : TensorUnit S'}
  {H : MonoidalHomomorphismData U U'} {P P' : D} {X X' : B} {e : P ⟶ H.obj X} {e' : P' ⟶ H.obj X'}
  {hA : BraidFamily S X} {hD : BraidFamily S' P} {hA' : BraidFamily S X'} {hD' : BraidFamily S' P'}
  {sq : BraidSquares H e hA hD} {sq' : BraidSquares H e' hA' hD'} {f : P ⟶ P'} {p : X ⟶ X'}
  {nf : f ≫ e' ≅ e ≫ H.map p} {nA : FamilySquares S hA} {nA' : FamilySquares S hA'}
  {nD : FamilySquares S' hD} {nD' : FamilySquares S' hD'}

/-- Natural cells lie over one another when every object is equivalent to one at whose value they
do so. -/
theorem cellsOver_of_equivalent (he' : Bicategory.IsEquivalence e') (hn : SquaresNatural sq nA nD)
    (hn' : SquaresNatural sq' nA' nD') {γ : CellOver S hA hA' p} {δ : CellOver S' hD hD' f}
    (hγ : CellNatural nA nA' γ) (hδ : CellNatural nD nD' δ)
    (h : ∀ y, ∃ (x : B) (g : y ⟶ x), Bicategory.IsEquivalence g ∧
      CellAtOver sq sq' nf (𝟙 (H.obj x)) (δ (H.obj x)) (γ x)) : CellsOver sq sq' nf γ δ := by
  intro z y i hi
  obtain ⟨x, g, hg, hx⟩ := h y
  obtain ⟨c, hc⟩ := exists_cellAtOver sq sq' nf he' hi (γ y)
  have h₁ : CellsCommute nD nD' (i ≫ H.map g) c (δ (H.obj x)) :=
    hc.cellsCommute he' hn hn' hi (.id _) (ρ_ _) hx (hγ g)
  have h₂ := (cancel_epi _).1 ((hδ (i ≫ H.map g)).symm.trans h₁)
  have h₃ := (SymBicatGeneral.isEquivalence_tensorHom S' (hi.comp
    (SymBicatGeneral.isEquivalence_pseudofunctor_map H.toPseudofunctor hg))
    (.id P')).whiskerRight_injective h₂
  exact h₃ ▸ hc

end FurtherProofs.EmergentFermions

namespace HigherFusion

section Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {k : Type w} [Field k]
  [∀ a b : A, Preadditive (a ⟶ b)] [∀ a b : A, Linear k (a ⟶ b)]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- An equivalence of linear 2-categories has a linear quasi-inverse. -/
theorem IsLinearBiequivalence.exists_quasiInverse [LocallyLinear k M] {P : A ⥤ᵖ M}
    (hP : IsLinearBiequivalence k P) : ∃ (Q : M ⥤ᵖ A) (τ : Pseudofunctor.id A ⟶ P.comp Q),
      IsLinearBiequivalence k Q ∧ ∀ a, Bicategory.IsEquivalence (τ.app a) := by
  obtain ⟨Q, ⟨e, e', ⟨i⟩, ⟨j⟩⟩, ⟨u, u', ⟨i'⟩, ⟨j'⟩⟩⟩ := hP.isEquivalence
  have hQ : (Q.comp P).IsLinear k := ((isLinearBiequivalence_refl k).of_strongTrans e' fun a =>
    ⟨e.app a, ⟨⟨j.inv.as.app a, j.hom.as.app a, congrArg (fun m => m.as.app a) j.inv_hom_id,
      congrArg (fun m => m.as.app a) j.hom_inv_id⟩⟩,
      ⟨⟨i.inv.as.app a, i.hom.as.app a, congrArg (fun m => m.as.app a) i.inv_hom_id,
      congrArg (fun m => m.as.app a) i.hom_inv_id⟩⟩⟩).isLinear
  have := hP.isEquivalence.isBiequivalence.2
  refine ⟨Q, u, ⟨⟨fun a b => ⟨fun {f g x y} => ?_⟩, fun a b => ⟨fun {f g} x r => ?_⟩⟩,
    P, ⟨u, u', ⟨i'⟩, ⟨j'⟩⟩, ⟨e, e', ⟨i⟩, ⟨j⟩⟩⟩, fun a => ⟨u'.app a,
      ⟨⟨i'.hom.as.app a, i'.inv.as.app a, congrArg (fun m => m.as.app a) i'.hom_inv_id,
        congrArg (fun m => m.as.app a) i'.inv_hom_id⟩⟩,
      ⟨⟨j'.hom.as.app a, j'.inv.as.app a, congrArg (fun m => m.as.app a) j'.hom_inv_id,
        congrArg (fun m => m.as.app a) j'.inv_hom_id⟩⟩⟩⟩
  · have h₁ : P.map₂ (Q.map₂ (x + y)) = P.map₂ (Q.map₂ x) + P.map₂ (Q.map₂ y) :=
      (hQ.additive a b).map_add
    have h₂ : P.map₂ (Q.map₂ x + Q.map₂ y) = P.map₂ (Q.map₂ x) + P.map₂ (Q.map₂ y) :=
      (hP.isLinear.additive _ _).map_add
    exact (P.mapFunctor _ _).map_injective (h₁.trans h₂.symm)
  · have h₁ : P.map₂ (Q.map₂ (r • x)) = r • P.map₂ (Q.map₂ x) := (hQ.linear a b).map_smul x r
    have h₂ : P.map₂ (r • Q.map₂ x) = r • P.map₂ (Q.map₂ x) :=
      (hP.isLinear.linear _ _).map_smul _ r
    exact (P.mapFunctor _ _).map_injective (h₁.trans h₂.symm)

/-- **Monoidal equivalences have monoidal right inverses**, up to a monoidal transformation with
equivalences as components. -/
theorem exists_monoidal_inverse {MA : MonoidalBicategory A} {MM : MonoidalBicategory M}
    (hMA : MA.IsLinear k) (hMM : MM.IsLinear k) (hA : ∀ a b : A, IsIdempotentComplete (a ⟶ b))
    [∀ a b : A, HasFiniteBiproducts (a ⟶ b)] {P : MonoidalHomomorphism MA MM}
    (hP : IsLinearBiequivalence k P.toPseudofunctor) :
    ∃ (L : MonoidalHomomorphism MM MA) (θ : MonoidalTransformation
      (.ofData (SymBicatId.monoidalId _) (SymBicatId.monoidalId_hta1 _)
        (SymBicatId.monoidalId_hta2 _) : MonoidalHomomorphism MA MA)
      (FurtherNotions.compHomomorphism P L)), IsLinearBiequivalence k L.toPseudofunctor ∧
        ∀ a, Bicategory.IsEquivalence (θ.app a) := by
  have := hMM.toLocallyLinear
  obtain ⟨G, τ, hG, hτ⟩ := hP.exists_quasiInverse
  have hb := hP.isEquivalence.isBiequivalence
  have := hb.2
  have := hG.isLinear.additive
  let K : MonoidalHomomorphism MA MA := .ofData (SymBicatId.monoidalId _)
    (SymBicatId.monoidalId_hta1 _) (SymBicatId.monoidalId_hta2 _)
  have : K.toPseudofunctor.IsLinear k := (isLinearBiequivalence_refl k).isLinear
  obtain ⟨L, rfl, θ, rfl⟩ := exists_monoidalTransformation_of_dense (k := k) P K G τ hτ
    (fun X => by
      obtain ⟨a, ⟨e⟩⟩ := hb.1 X
      exact ⟨⟨Unit, fun _ => a, fun _ => e.hom, fun _ => e.inv, fun _ => e.counit.inv,
        fun _ => e.counit.hom⟩, (Fintype.sum_unique _).trans (Iso.inv_hom_id _)⟩)
    (fun {a b} x => ⟨(P.toPseudofunctor.mapFunctor a b).objPreimage x,
      ⟨Retract.ofIso ((P.toPseudofunctor.mapFunctor a b).objObjPreimageIso x).symm⟩⟩)
    (isMultiplicative_of_localEquivalence P K G τ) hMM hMA hA
  exact ⟨L, θ, hG, hτ⟩

end Plain

namespace LinearGrayCat

variable {k : Type w} [Field k] {C D E : LinearGrayCat.{w, u} k (Fin 1)}
  {J : MonoidalHomomorphism (C.monoidalBicategory 0) (D.monoidalBicategory 0)}
  {K : MonoidalHomomorphism (D.monoidalBicategory 0) (E.monoidalBicategory 0)}

/-- If an equivalence `J` carries a central endomorphism to another one, `K` carries the latter
to a third one when the composite carries the first to the third one. -/
theorem Carries.of_comp_equivalence (hJ : IsLinearBiequivalence k J.toPseudofunctor)
    (hK : IsLinearBiequivalence k K.toPseudofunctor) {z : C.CentralEnd}
    {z' : D.CentralEnd} {z'' : E.CentralEnd} {i : (weakEndMap J).obj (z.app 0) ≅ z'.app 0}
    (hi : Carries J z z' i) {j : (weakEndMap K).obj (z'.app 0) ≅ z''.app 0}
    (h : Carries (FurtherNotions.compHomomorphism J K) z z''
      ((weakEndComp J K).app (z.app 0) ≪≫ (weakEndMap K).mapIso i ≪≫ j)) : Carries K z' z'' j :=
  have (a b : D.hom 0 0) :
      (K.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    hK.isEquivalence.isBiequivalence.2 a b
  cellsOver_of_equivalent ⟨K.ι.inv, ⟨K.ι.unit⟩, ⟨K.ι.counit⟩⟩ Supplements.squaresNatural_unit
    Supplements.squaresNatural_unit (cellNatural_ofHalfBraiding z')
    (cellNatural_ofHalfBraiding z'') fun y => by
      obtain ⟨x, ⟨e⟩⟩ := hJ.isEquivalence.isBiequivalence.1 y
      exact ⟨J.obj x, e.inv, ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩,
        (carries_comp_iff hJ hK hi).1 h x⟩

end LinearGrayCat

namespace IdentifiedMultifusion

open LinearGrayCat

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {W X Y : IdentifiedMultifusion.{w, u} (k := k) π}

/-- A weak compatible monoidal equivalence factors through another one when its monoidal 2-functor
does. -/
theorem WeakHom.exists_comp_eq_of_hom (G : WeakHom W X) (L : WeakHom W Y)
    {K : MonoidalHomomorphism (X.toCentralCat.toGrayCat.monoidalBicategory 0)
      (Y.toCentralCat.toGrayCat.monoidalBicategory 0)}
    (hK : IsLinearBiequivalence k K.toPseudofunctor)
    (hL : L.hom = FurtherNotions.compHomomorphism G.hom K) :
    ∃ H : WeakHom X Y, H.hom = K ∧ G.comp H = L := by
  obtain ⟨_, hL', α, hα, hα', β, hβ, h⟩ := L
  subst hL
  have := G.centralIso_isMonoidal
  have := G.centreIso_isMonoidal
  obtain ⟨α, rfl⟩ : ∃ α', α = weakEndCompIso G.hom K G.centralIso ≪≫ α' :=
    ⟨_, (Iso.self_symm_id_assoc _ _).symm⟩
  obtain ⟨β, rfl⟩ : ∃ β', β = weakEndCompIso G.hom K G.centreIso ≪≫ β' :=
    ⟨_, (Iso.self_symm_id_assoc _ _).symm⟩
  refine ⟨⟨K, hK, α, ?_, fun e => ?_, β, ?_, fun e => ?_⟩, rfl, rfl⟩
  · have := NatTrans.IsMonoidal.comp (weakEndCompIso G.hom K G.centralIso).inv
      (weakEndCompIso G.hom K G.centralIso ≪≫ α).hom
    rwa [Iso.trans_hom, Iso.inv_hom_id_assoc] at this
  · have := hα' e
    rw [weakEndCompIso_trans_app] at this
    exact (G.carries e).of_comp_equivalence G.isLinearBiequivalence hK this
  · have := NatTrans.IsMonoidal.comp (weakEndCompIso G.hom K G.centreIso).inv
      (weakEndCompIso G.hom K G.centreIso ≪≫ β).hom
    rwa [Iso.trans_hom, Iso.inv_hom_id_assoc] at this
  · have h₁ := map_comp_weakEndCompIso (K := K) (s := W.identification.square.hom.app e)
      (α' := G.centreIso) (G.square e)
    have h₂ := h e
    rw [Iso.trans_hom, Iso.trans_hom, NatTrans.comp_app, NatTrans.comp_app, Category.assoc] at h₂
    refine (cancel_epi ((weakEndCompIso G.hom K G.centralIso).hom.app e)).1 (Eq.trans ?_ h₂)
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (· ≫ _) h₁).symm.trans (Category.assoc _ _ _)

end IdentifiedMultifusion

end HigherFusion
