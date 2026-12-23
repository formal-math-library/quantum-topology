/-
Products of flux sectors and the isomorphisms of autoequivalences that they carry.
-/
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorData
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ObstructionClass

/-!
# Products of flux sectors

Let `S` be flux sectors of a family of braided autoequivalences.  A presentation of one sector as
the product of two others carries their isomorphisms `b ⊙ m ≅ F(b) ⊙ m` to those of the third
through exactly one isomorphism of the autoequivalences.

* `TensorCat.InducedAut.Carries s s' s'' c e`, `FurtherTheory.SectorFamily.Carries S c e`: the
  presentation `c` does so through `e`.
* `FurtherTheory.SectorFamily.existsUnique_carries`: there is exactly one such `e`.
* `FurtherTheory.SectorFamily.carries_assoc`: presentations with an associativity isomorphism give
  isomorphisms that associate.
-/

noncomputable section

namespace FurtherTheory

open TensorCat CategoryTheory MonoidalCategory FourthInvariant

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open SemisimpleModuleCat (TransportData)

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
  [inst : BraidedCategory C.carrier] [IsFusion k C.carrier] {J : Type t}
  {L : Discrete J ⥤ BraidedAutGroupoid k C.carrier} (S : SectorFamily L)

/-- The morphism of a triangle, for the reversed braiding. -/
def FourthInvariant.revTriangle {F F' F'' : BraidedAutGroupoid k C.carrier} (e : F ⊗ F' ⟶ F'') :
    revAut F ⊗ revAut F' ⟶ revAut F'' :=
  revAutMap e

/-- Let alpha-induction send `M` to `F`, `M'` to `F'` and `M''` to `F''`. A presentation of `M''` as
the product of `M` and `M'` carries the isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of `M` and `M'`, through the
morphism `e : F ∘ F' ⟶ F''`, to those of `M''`. -/
def _root_.TensorCat.InducedAut.Carries {M M' M'' : SemisimpleModuleCat k C}
    {F F' F'' : BraidedAutGroupoid k C.carrier} (s : InducedAut M F) (s' : InducedAut M' F')
    (s'' : InducedAut M'' F'')
    (c : FinBimodCat.Composite M.revBimod M'.revBimod M''.revBimod) (e : F ⊗ F' ⟶ F'') : Prop :=
  ∀ (b : C.carrier) (m : M.revBimod.carrier) (n : M'.revBimod.carrier),
    let T := c.functor.functor
    let b' := F'.of.obj.toFunctor.obj b
    (s''.twist b ((T.obj m).obj n)).hom =
      μₗ (T.flip.obj n) b m ≫ (c.functor.balancing m b n).hom ≫ (T.obj m).map (s'.twist b n).hom ≫
        (c.functor.balancing m b' n).inv ≫ (T.map (s.twist b' m).hom).app n ≫
          δₗ (T.flip.obj n) (F.of.obj.toFunctor.obj b') m ≫
            e.iso.hom.hom.hom.app b ⊵ₗ (T.obj m).obj n

namespace SectorFamily

/-- A presentation of a sector as the product of two sectors carries their isomorphisms
`b ⊙ m ≅ F(b) ⊙ m`, through the morphism `e` of autoequivalences, to those of the third. -/
abbrev Carries {i j l : J}
    (c : FinBimodCat.Composite (S.module i).revBimod (S.module j).revBimod (S.module l).revBimod)
    (e : L.obj ⟨i⟩ ⊗ L.obj ⟨j⟩ ⟶ L.obj ⟨l⟩) : Prop :=
  (S.alpha i).Carries (S.alpha j) (S.alpha l) c e

variable {S}
variable {i j l : J}
  {c : FinBimodCat.Composite (S.module i).revBimod (S.module j).revBimod (S.module l).revBimod}

/-- In terms of transport data. -/
theorem carries_iff (D : RevData S) (e : L.obj ⟨i⟩ ⊗ L.obj ⟨j⟩ ⟶ L.obj ⟨l⟩) {ν}
    (hν : @TransportData.Tensors k _ C (reverseBraiding C.carrier) _ _ _ (D.data i) (D.data j)
      (D.data l) c ν) :
    S.Carries c e ↔ ν ≫ D.hom l = (D.hom i ⊗ₘ D.hom j) ≫ revTriangle e := by
  have h := @TransportData.component_product_iff k _ C (reverseBraiding C.carrier) _ _ _ _ _
    _ _ _ _ _ (D.hom i) (D.hom j) (D.hom l) _ hν (revTriangle e)
  rw [show (fun x m => (@TransportData.component k _ C (reverseBraiding C.carrier) _ (D.data i) _
      (D.hom i) x m).hom) = fun x m => (S.twist i x m).hom from funext₂ (D.component_eq i),
    show (fun x m => (@TransportData.component k _ C (reverseBraiding C.carrier) _ (D.data j) _
      (D.hom j) x m).hom) = fun x m => (S.twist j x m).hom from funext₂ (D.component_eq j),
    show (fun x m => (@TransportData.component k _ C (reverseBraiding C.carrier) _ (D.data l) _
      (D.hom l) x m).hom) = fun x m => (S.twist l x m).hom from funext₂ (D.component_eq l)] at h
  exact h

/-- A product transported to other objects, seen from there. -/
theorem matching_symm {D : Type*} [Category D] [MonoidalCategory D] {a b x A B X : D} {fa : a ⟶ A}
    {fb : b ⟶ B} {fx : x ⟶ X} [IsIso fa] [IsIso fb] [IsIso fx] {ν : a ⊗ b ⟶ x} {T : A ⊗ B ⟶ X}
    (h : ν ≫ fx = (fa ⊗ₘ fb) ≫ T) : T ≫ inv fx = (inv fa ⊗ₘ inv fb) ≫ ν := by
  rw [IsIso.comp_inv_eq, Category.assoc, h, tensorHom_comp_tensorHom_assoc]
  simp

variable [IsAlgClosed k] [CharZero k]

variable (S c) in
/-- **A presentation carries the isomorphisms through exactly one isomorphism** of the
autoequivalences. -/
theorem existsUnique_carries : ∃! e, S.Carries c e := by
  obtain ⟨D⟩ := S.nonempty_revData
  obtain ⟨ν, hν⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i) (D.data j) (D.data l) c
  let f : revAut (L.obj ⟨i⟩) ⊗ revAut (L.obj ⟨j⟩) ⟶ revAut (L.obj ⟨l⟩) :=
    inv (D.hom i ⊗ₘ D.hom j) ≫ ν ≫ D.hom l
  obtain ⟨e, he⟩ := (reverseFunctor C).map_surjective (X := L.obj ⟨i⟩ ⊗ L.obj ⟨j⟩)
    (Y := L.obj ⟨l⟩) f
  have he' : revTriangle e = f := he
  refine ⟨e, (carries_iff D e hν).2 ?_, fun e' he' => ?_⟩
  · rw [he', IsIso.hom_inv_id_assoc]
  · have h := (carries_iff D e' hν).1 he'
    refine (reverseFunctor C).map_injective (Eq.trans ?_ he.symm)
    change revTriangle e' = _
    rw [← cancel_epi (D.hom i ⊗ₘ D.hom j), ← h, IsIso.hom_inv_id_assoc]

/-- **The isomorphisms associate** when the presentations have an associativity isomorphism. -/
theorem carries_assoc {i₁ i₂ i₃ i₁₂ i₂₃ m : J}
    {cP : FinBimodCat.Composite (S.module i₁).revBimod (S.module i₂).revBimod
      (S.module i₁₂).revBimod}
    {cX : FinBimodCat.Composite (S.module i₁₂).revBimod (S.module i₃).revBimod
      (S.module m).revBimod}
    {cQ : FinBimodCat.Composite (S.module i₂).revBimod (S.module i₃).revBimod
      (S.module i₂₃).revBimod}
    {cY : FinBimodCat.Composite (S.module i₁).revBimod (S.module i₂₃).revBimod
      (S.module m).revBimod}
    (hcP : @SemisimpleModuleCat.IsModuleComposite k _ C (reverseBraiding C.carrier) _ _ _ cP)
    (a : BimodClass.AssocIso cP cX cQ cY) {eP eX eQ eY} (hP : S.Carries cP eP)
    (hX : S.Carries cX eX) (hQ : S.Carries cQ eQ) (hY : S.Carries cY eY) :
    eP ▷ L.obj ⟨i₃⟩ ≫ eX = (α_ (L.obj ⟨i₁⟩) (L.obj ⟨i₂⟩) (L.obj ⟨i₃⟩)).hom ≫
      L.obj ⟨i₁⟩ ◁ eQ ≫ eY := by
  obtain ⟨D⟩ := S.nonempty_revData
  obtain ⟨νP, hνP⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₁) (D.data i₂) (D.data i₁₂) cP
  obtain ⟨νX, hνX⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₁₂) (D.data i₃) (D.data m) cX
  obtain ⟨νQ, hνQ⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₂) (D.data i₃) (D.data i₂₃) cQ
  obtain ⟨νY, hνY⟩ := @TransportData.exists_tensors k _ C (reverseBraiding C.carrier) _ _ _
    (D.data i₁) (D.data i₂₃) (D.data m) cY
  have hP' := (carries_iff D eP hνP).1 hP
  have hX' := (carries_iff D eX hνX).1 hX
  have hQ' := (carries_iff D eQ hνQ).1 hQ
  have hY' := (carries_iff D eY hνY).1 hY
  have ha : FinBimodCat.Composite.IsAssociator cP cX cQ cY (𝟙 (S.module m).revBimod) :=
    ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced, cQ.isBimoduleBalanced,
      cY.isBimoduleBalanced, a.iso, a.isAssociatorIso⟩
  have h := @TransportData.tensors_associativity k _ C (reverseBraiding C.carrier) _ _ _ _ _ _ _
    (D.data i₁) (D.data i₂) (D.data i₁₂) (D.data i₃) (D.data i₂₃) (D.data m) (D.data m) cP cX cQ cY
    _ hcP ha (inferInstanceAs (𝟭 _).IsEquivalence) _
    (@TransportData.names_id k _ C (reverseBraiding C.carrier) _ (D.data m)) _ _ _ _ hνP hνX hνQ hνY
  refine (reverseFunctor C).map_injective ?_
  change revAutMap _ = revAutMap _
  rw [revAutMap_comp, revAutMap_comp, revAutMap_comp, revAutMap_associator, revAutMap_whiskerLeft,
    revAutMap_whiskerRight]
  refine assoc_of_matching (matching_symm hP') (matching_symm hX') (matching_symm hQ')
    (matching_symm hY') ?_
  rw [← h, Category.comp_id]

end SectorFamily

end FurtherTheory

end
