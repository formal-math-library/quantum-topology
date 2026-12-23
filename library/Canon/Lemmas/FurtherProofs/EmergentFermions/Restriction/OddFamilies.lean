/-
Odd families from identified components at the unit.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.NaturalCocycle
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.PastedComponents

/-!
# Identified components at opposite marks

The components of a half-braiding past marked objects at the two marks of the unit are identified.
If the identification can be carried along the unitors to all pairs of opposite marks, on the left
and on the right to the same one, then the components at opposite marks are identified naturally and
compatibly with tensor products.

## Main results

* `FurtherProofs.EmergentFermions.MarkedBraiding.IsPasted.squareComm`: pasted 2-morphisms are
  natural.
* `FurtherProofs.EmergentFermions.MarkedBraiding.IsPasted.assoc`: pasting is associative.
* `FurtherProofs.EmergentFermions.MarkedBraiding.exists_oddFamily`
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

section Squares

variable {B : Type*} [Bicategory B] {a b c d : B}

/-- A 2-morphism between the ends of two squares passes to the other ends, if the leg there is an
equivalence. -/
theorem existsUnique_squareComm_left {u : a ⟶ c} {v : b ⟶ d} (hv : IsEquivalence v) {f g : a ⟶ b}
    {f' g' : c ⟶ d} (n : u ≫ f' ≅ f ≫ v) (m : u ≫ g' ≅ g ≫ v) (σ' : f' ⟶ g') :
    ∃! σ : f ⟶ g, SquareComm n m σ σ' := by
  obtain ⟨v', ⟨i⟩, ⟨j⟩⟩ := hv
  refine (existsUnique_congr fun σ => ?_).2 ((postcompEquivalenceOfIso i j a).fullyFaithfulFunctor
    |>.homEquiv.bijective.existsUnique (n.inv ≫ u ◁ σ' ≫ m.hom))
  exact (Iso.inv_comp_eq n).symm.trans eq_comm

/-- A 2-morphism between the ends of two squares passes to the other ends, if the leg there is an
equivalence. -/
theorem existsUnique_squareComm_right {u : a ⟶ c} {v : b ⟶ d} (hu : IsEquivalence u) {f g : a ⟶ b}
    {f' g' : c ⟶ d} (n : u ≫ f' ≅ f ≫ v) (m : u ≫ g' ≅ g ≫ v) (σ : f ⟶ g) :
    ∃! σ' : f' ⟶ g', SquareComm n m σ σ' := by
  obtain ⟨u', ⟨i⟩, ⟨j⟩⟩ := hu
  refine (existsUnique_congr fun σ' => ?_).2 ((precompEquivalenceOfIso i j d).fullyFaithfulFunctor
    |>.homEquiv.bijective.existsUnique ((n.hom ≫ σ ▷ v) ≫ m.inv))
  exact (Iso.eq_comp_inv m).symm

/-- Two squares pasted along a common end: if 2-morphisms between the ends commute with the pasting
and with the first square, whose leg is an equivalence, they commute with the second square. -/
theorem squareComm_of_sqVPaste {p q r p' q' r' : B} {u : p ⟶ q} (hu : IsEquivalence u) {v : q ⟶ r}
    {u' : p' ⟶ q'} {v' : q' ⟶ r'} {f g : p ⟶ p'} {f₁ g₁ : q ⟶ q'} {f₂ g₂ : r ⟶ r'}
    {n : u ≫ f₁ ≅ f ≫ u'} {n' : u ≫ g₁ ≅ g ≫ u'} {m : v ≫ f₂ ≅ f₁ ≫ v'} {m' : v ≫ g₂ ≅ g₁ ≫ v'}
    {η : f ⟶ g} {θ : f₁ ⟶ g₁} {ι : f₂ ⟶ g₂} (h : SquareComm n n' η θ)
    (h' : SquareComm (sqVPaste n m) (sqVPaste n' m') η ι) : SquareComm m m' θ ι := by
  refine hu.whiskerLeft_injective ?_
  unfold SquareComm at *
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom] at h'
  rw [← cancel_mono ((α_ u g₁ v').inv ≫ n'.hom ▷ v')]
  calc
    _ = (α_ u v f₂).inv ≫ ((u ≫ v) ◁ ι ≫ (α_ u v g₂).hom ≫ u ◁ m'.hom ≫ (α_ u g₁ v').inv ≫
          n'.hom ▷ v' ≫ (α_ g u' v').hom) ≫ (α_ g u' v').inv := by simp
    _ = u ◁ m.hom ≫ (α_ u f₁ v').inv ≫ (n.hom ≫ η ▷ u') ▷ v' := by rw [h']; simp
    _ = _ := by rw [← h]; simp

end Squares

namespace MarkedBraiding

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {a : M} {B : MarkedBraiding R a} {x y z : M} {r r' : R.Mark x} {s s' : R.Mark y} {t t' : R.Mark z}

/-- The monoidality cells are natural in pasted 2-morphisms. -/
theorem IsPasted.commSq {η : B.app s ⟶ B.app s'} {θ : B.app t ⟶ B.app t'}
    {ι : B.app (R.tensorMark s t) ⟶ B.app (R.tensorMark s' t')} (h : B.IsPasted η θ ι) :
    CommSq (B.monoidality s t).hom (hcomp₂ (𝟙 _) (hcomp₂ ι (𝟙 _)))
      (hcomp₂ (MC.tensor.map₂ (η ×ₘ 𝟙 _)) (hcomp₂ (𝟙 _) (MC.tensor.map₂ (𝟙 _ ×ₘ θ))))
      (B.monoidality s' t').hom :=
  ⟨by
    simp only [hcomp₂, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact h.symm⟩

/-- **Pasting is associative**: the associator commutes with the two pastings of three
2-morphisms. -/
theorem IsPasted.assoc {η : B.app r ⟶ B.app r'} {θ : B.app s ⟶ B.app s'} {ι : B.app t ⟶ B.app t'}
    {ηθ : B.app (R.tensorMark r s) ⟶ B.app (R.tensorMark r' s')}
    {θι : B.app (R.tensorMark s t) ⟶ B.app (R.tensorMark s' t')}
    {l : B.app (R.tensorMark (R.tensorMark r s) t) ⟶ B.app (R.tensorMark (R.tensorMark r' s') t')}
    {q : B.app (R.tensorMark r (R.tensorMark s t)) ⟶ B.app (R.tensorMark r' (R.tensorMark s' t'))}
    (h₁ : B.IsPasted η θ ηθ) (h₂ : B.IsPasted θ ι θι) (hl : B.IsPasted ηθ ι l)
    (hr : B.IsPasted η θι q) :
    SquareComm (B.square (R.assoc_mem r s t)) (B.square (R.assoc_mem r' s' t')) l q := by
  have hα (b c d : M) : IsEquivalence (MC.assocApp b c d) :=
    Bicategory.isEquivalence_app MC.associator ((b, c), d)
  have hw := SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator (hα x y z) (.id a)
  obtain ⟨l', hl', -⟩ := existsUnique_squareComm_left hw (B.square (R.assoc_mem r s t))
    (B.square (R.assoc_mem r' s' t')) q
  have c₁ := commSq_cocycleRight MC.pentagonator h₁.commSq h₂.commSq hl.commSq
  have c₂ := commSq_cocycleLeft MC.pentagonator (n := B.square (R.assoc_mem r s t))
    (n' := B.square (R.assoc_mem r' s' t')) (l := l') (k := q) (CommSq.horiz_inv ⟨by
      rw [SymBicatGeneral.tensor_map₂_prod_id, SymBicatGeneral.tensor_map₂_prod_id, hcomp₂, hcomp₂,
        whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
      exact hl'.symm⟩) hr.commSq
  rw [B.cocycle, B.cocycle] at c₂
  have : IsIso (cocycleRight MC.pentagonator (B.monoidality r' s') (B.monoidality s' t')
      (B.monoidality (R.tensorMark r' s') t')) := by
    unfold cocycleRight bicategoricalComp
    infer_instance
  have h := (cancel_mono _).1 (c₁.w.symm.trans c₂.w)
  suffices l = l' from this ▸ hl'
  rw [SymBicatGeneral.tensor_map₂_prod_id] at h
  simp only [hcomp₂, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  exact ((hα _ _ _).comp (hα _ _ _)).whiskerRight_injective ((hα _ _ _).whiskerLeft_injective
    ((SymBicatGeneral.isEquivalence_tensorHom _ (hα _ _ _) (.id z)).whiskerLeft_injective h))

/-- **Pasted 2-morphisms are natural**: they commute with the square at the tensor product of two
1-morphisms with whose squares the factors commute. -/
theorem IsPasted.squareComm {y₁ z₁ : M} {s₁ s₁' : R.Mark y₁} {t₁ t₁' : R.Mark z₁} {f : y ⟶ y₁}
    {g : z ⟶ z₁} {hf : R.Mem s s₁ f} {hf' : R.Mem s' s₁' f} {hg : R.Mem t t₁ g}
    {hg' : R.Mem t' t₁' g} {η : B.app s ⟶ B.app s'} {η₁ : B.app s₁ ⟶ B.app s₁'}
    {θ : B.app t ⟶ B.app t'} {θ₁ : B.app t₁ ⟶ B.app t₁'}
    {ι : B.app (R.tensorMark s t) ⟶ B.app (R.tensorMark s' t')}
    {ι₁ : B.app (R.tensorMark s₁ t₁) ⟶ B.app (R.tensorMark s₁' t₁')}
    (h : B.IsPasted η θ ι) (h₁ : B.IsPasted η₁ θ₁ ι₁)
    (hη : SquareComm (B.square hf) (B.square hf') η η₁)
    (hθ : SquareComm (B.square hg) (B.square hg') θ θ₁) :
    SquareComm (B.square (R.tensor_mem hf hg)) (B.square (R.tensor_mem hf' hg')) ι ι₁ := by
  have e := (B.monoidality_naturality hf hg).comp
    (((MC.tensorNat_squareComm hη (SquareComm.refl (idNat g))).whiskerRight
      (pasteNat (MC.assocNat f (𝟙 a) g) (MC.tensorNat (idNat f) (B.square hg)))).comp
    (((MC.tensorNat_squareComm (SquareComm.refl (idNat f)) hθ).whiskerLeft
      (MC.assocNat f (𝟙 a) g)).whiskerLeft (MC.tensorNat (B.square hf') (idNat g))))
  exact SquareComm.of_whiskerRight (MC.assocNat f g (𝟙 a)) (MC.assocUnitIso y₁ z₁ a).symm
    (SquareComm.of_whiskerLeft (MC.assocNat (𝟙 a) f g) (MC.assocCounitIso a y z)
      (SquareComm.of_comp_right (B.monoidality_naturality hf' hg') (h.symm ▸ h₁.symm ▸ e)))

/-- 2-morphisms that commute with two squares commute with that of the composite. -/
theorem squareComm_comp {f : x ⟶ y} {g : y ⟶ z} {hf : R.Mem r s f} {hf' : R.Mem r' s' f}
    {hg : R.Mem s t g} {hg' : R.Mem s' t' g} {η : B.app r ⟶ B.app r'} {θ : B.app s ⟶ B.app s'}
    {ι : B.app t ⟶ B.app t'} (h : SquareComm (B.square hf) (B.square hf') η θ)
    (h' : SquareComm (B.square hg) (B.square hg') θ ι) :
    SquareComm (B.square (R.comp_mem hf hg)) (B.square (R.comp_mem hf' hg')) η ι :=
  SquareComm.of_legsComm_iso (leftComp a f g).symm (rightComp f g a).symm (B.comp hf hg)
    (B.comp hf' hg') (h.sqVPaste h')

/-- 2-morphisms that commute with the squares at a 1-morphism commute with those at an isomorphic
one. -/
theorem squareComm_of_iso {f g : y ⟶ z} (e : f ≅ g) {hf : R.Mem s t f} {hf' : R.Mem s' t' f}
    {hg : R.Mem s t g} {hg' : R.Mem s' t' g} {η : B.app s ⟶ B.app s'} {θ : B.app t ⟶ B.app t'}
    (h : SquareComm (B.square hf) (B.square hf') η θ) :
    SquareComm (B.square hg) (B.square hg') η θ :=
  SquareComm.of_legsComm_iso ((tensorLeftBy MC.toTensorAssociator a).map₂Iso e)
    ((tensorRightBy MC.toTensorAssociator a).map₂Iso e) (B.naturality hf hg e.hom)
    (B.naturality hf' hg' e.hom) h

/-- If 2-morphisms commute with the square of a composite and with that of its first factor, an
equivalence, then they commute with that of the second factor. -/
theorem squareComm_of_comp {f : x ⟶ y} (he : IsEquivalence f) {g : y ⟶ z} {hf : R.Mem r s f}
    {hf' : R.Mem r' s' f} {hg : R.Mem s t g} {hg' : R.Mem s' t' g} {η : B.app r ⟶ B.app r'}
    {θ : B.app s ⟶ B.app s'} {ι : B.app t ⟶ B.app t'}
    (h : SquareComm (B.square hf) (B.square hf') η θ)
    (h' : SquareComm (B.square (R.comp_mem hf hg)) (B.square (R.comp_mem hf' hg')) η ι) :
    SquareComm (B.square hg) (B.square hg') θ ι :=
  squareComm_of_sqVPaste (SymBicatGeneral.isEquivalence_tensorHom _ (.id a) he) h
    (SquareComm.of_legsComm_iso (leftComp a f g) (rightComp f g a)
      ((B.comp hf hg).inv (leftComp a f g).symm (rightComp f g a).symm)
      ((B.comp hf' hg').inv (leftComp a f g).symm (rightComp f g a).symm) h')

/-- 2-morphisms at the target of an equivalence are determined by those at its source. -/
theorem squareComm_unique {f : y ⟶ z} (he : IsEquivalence f) {hf : R.Mem s t f}
    {hf' : R.Mem s' t' f} {η : B.app s ⟶ B.app s'} {θ θ' : B.app t ⟶ B.app t'}
    (h : SquareComm (B.square hf) (B.square hf') η θ)
    (h' : SquareComm (B.square hf) (B.square hf') η θ') : θ = θ' :=
  (existsUnique_squareComm_right (SymBicatGeneral.isEquivalence_tensorHom _ (.id a) he) _ _
    _).unique h h'

/-- Identities are pasted to identities. -/
theorem isPasted_id : B.IsPasted (𝟙 (B.app s)) (𝟙 (B.app t)) (𝟙 _) := by
  have h₁ : rightMap₂ (S := MC.toTensorAssociator) (𝟙 (B.app s)) z = 𝟙 _ :=
    (tensorRightBy MC.toTensorAssociator z).map₂_id _
  have h₂ : leftMap₂ (S := MC.toTensorAssociator) y (𝟙 (B.app t)) = 𝟙 _ :=
    (tensorLeftBy MC.toTensorAssociator y).map₂_id _
  simp [IsPasted, h₁, h₂]

/-- Composites of pasted 2-morphisms are pasted. -/
theorem IsPasted.comp {s'' : R.Mark y} {t'' : R.Mark z} {η : B.app s ⟶ B.app s'}
    {η' : B.app s' ⟶ B.app s''} {θ : B.app t ⟶ B.app t'} {θ' : B.app t' ⟶ B.app t''}
    {ι : B.app (R.tensorMark s t) ⟶ B.app (R.tensorMark s' t')}
    {ι' : B.app (R.tensorMark s' t') ⟶ B.app (R.tensorMark s'' t'')} (h : B.IsPasted η θ ι)
    (h' : B.IsPasted η' θ' ι') : B.IsPasted (η ≫ η') (θ ≫ θ') (ι ≫ ι') := by
  have h₁ : rightMap₂ (η ≫ η') z = rightMap₂ η z ≫ rightMap₂ η' z :=
    (tensorRightBy MC.toTensorAssociator z).map₂_comp η η'
  have h₂ : leftMap₂ y (θ ≫ θ') = leftMap₂ y θ ≫ leftMap₂ y θ' :=
    (tensorLeftBy MC.toTensorAssociator y).map₂_comp θ θ'
  unfold IsPasted at *
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, h', reassoc_of% h, h₁, h₂,
    whisker_exchange_assoc]

variable [∀ a b : M, Preadditive (a ⟶ b)] {P : R.Parity} {u : R.Mark MC.tensorUnit.unit}

/-- **Components identified at the unit are identified at all opposite marks**, naturally and
compatibly with tensor products, if the identification can be carried along both unitors to every
pair of opposite marks, to the same 2-morphism, and if it is inverse to the one carried back. -/
theorem exists_oddFamily (hu : P.Opposite R.unitMark u) (ν : B.app R.unitMark ≅ B.app u)
    (hc : ∀ {y : M} {s s' : R.Mark y} (h : P.Opposite s s'), ∃ e : B.app s ≅ B.app s',
      B.IsCarriedLeft hu ν.hom h e.hom ∧ B.IsCarriedRight hu ν.hom h e.hom)
    (hs : B.IsCarriedLeft hu ν.hom (P.symm hu) ν.inv) :
    ∃ ν' : B.OddFamily P, ∀ {y : M} {s s' : R.Mark y} (h : P.Opposite s s'),
      B.IsCarriedLeft hu ν.hom h (ν'.iso h).hom := by
  have hα (b c d : M) : IsEquivalence (MC.assocApp b c d) :=
    Bicategory.isEquivalence_app MC.associator ((b, c), d)
  choose e hl hr using fun (y : M) (s s' : R.Mark y) (h : P.Opposite s s') => hc h
  have hnat {y z : M} {s s' : R.Mark y} {t t' : R.Mark z} (hs : P.Opposite s s')
      (ht : P.Opposite t t') {f : y ⟶ z} (hf : R.Mem s t f) :
      SquareComm (B.square hf) (B.square (P.mem hs ht hf)) (e _ _ _ hs).hom (e _ _ _ ht).hom := by
    obtain ⟨l, h₁, h₂⟩ := hl _ _ _ hs
    obtain ⟨l', h₁', h₂'⟩ := hl _ _ _ ht
    exact squareComm_of_comp (Bicategory.isEquivalence_app MC.tensorUnit.leftUnitor y) h₂
      (squareComm_of_iso (MC.tensorUnit.lNat f) (squareComm_comp (h₁.squareComm h₁'
        (B.squareComm_id ν.hom) (SquareComm.refl (B.square hf))) h₂'))
  have hml {y z : M} {s s' : R.Mark y} (h : P.Opposite s s') (t : R.Mark z) :
      B.IsPasted (e _ _ _ h).hom (𝟙 (B.app t)) (e _ _ _ (P.tensor_left h t)).hom := by
    obtain ⟨l, h₁, h₂⟩ := hl _ _ _ h
    obtain ⟨k, k₁, k₂⟩ := hl _ _ _ (P.tensor_left h t)
    obtain ⟨w, hw, -⟩ := B.existsUnique_isPasted (e _ _ _ h).hom (𝟙 (B.app t))
    obtain ⟨j, hj, -⟩ := B.existsUnique_isPasted l (𝟙 (B.app t))
    have h₃ := hj.squareComm hw h₂ (B.squareComm_id (𝟙 (B.app t)))
    exact squareComm_unique
      ((hα _ _ _).comp (Bicategory.isEquivalence_app MC.tensorUnit.leftUnitor _))
      (squareComm_comp (IsPasted.assoc h₁ isPasted_id hj k₁) k₂)
      (squareComm_of_iso (MC.twoUnitors.lambda y z) h₃) ▸ hw
  have hmr {y z : M} (s : R.Mark y) {t t' : R.Mark z} (h : P.Opposite t t') :
      B.IsPasted (𝟙 (B.app s)) (e _ _ _ h).hom (e _ _ _ (P.tensor_right s h)).hom := by
    obtain ⟨l, h₁, h₂⟩ := hr _ _ _ h
    obtain ⟨k, k₁, k₂⟩ := hr _ _ _ (P.tensor_right s h)
    obtain ⟨w, hw, -⟩ := B.existsUnique_isPasted (𝟙 (B.app s)) (e _ _ _ h).hom
    obtain ⟨j, hj, -⟩ := B.existsUnique_isPasted (𝟙 (B.app s)) l
    have h₃ := hj.squareComm hw (B.squareComm_id (𝟙 (B.app s))) h₂
    exact squareComm_unique (Bicategory.isEquivalence_app MC.tensorUnit.rightUnitor _) k₂
      (squareComm_of_iso (MC.twoUnitors.rho y z).symm
        (squareComm_comp (IsPasted.assoc isPasted_id h₁ k₁ hj) h₃)) ▸ hw
  have hν : (e _ _ _ (P.symm hu)).hom = ν.inv := by
    obtain ⟨k, k₁, k₂⟩ := hl _ _ _ (P.symm hu)
    obtain ⟨k', k₁', k₂'⟩ := hs
    obtain rfl := (B.existsUnique_isPasted _ _).unique k₁ k₁'
    exact squareComm_unique (Bicategory.isEquivalence_app MC.tensorUnit.leftUnitor _) k₂ k₂'
  refine ⟨⟨fun h => e _ _ _ h, fun {y s s'} h => Iso.ext ?_, hnat, hml, hmr⟩, fun h => hl _ _ _ h⟩
  obtain ⟨l, h₁, h₂⟩ := hl _ _ _ h
  have h₃ := h₁.comp (hν ▸ hml (P.symm hu) s)
  rw [Iso.hom_inv_id, Category.comp_id] at h₃
  have h₄ := h₂.comp (hnat (P.tensor_left (P.symm hu) s) (P.symm h)
    (P.mem (P.tensor_left hu s) h (R.left_mem s)))
  rw [(B.existsUnique_isPasted _ _).unique h₃ isPasted_id] at h₄
  exact ((Iso.hom_comp_eq_id _).1 (squareComm_unique
    (Bicategory.isEquivalence_app MC.tensorUnit.leftUnitor _) h₄ (SquareComm.refl _))).symm

end MarkedBraiding

end FurtherProofs.EmergentFermions
