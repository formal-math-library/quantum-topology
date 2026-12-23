/-
Half-braidings past marked objects with all 1-morphisms are half-braidings.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.BraidingIsoHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.OddFamilies

/-!
# Half-braidings at chosen marks

A half-braiding past marked objects with all 1-morphisms between them does not depend on the marks,
up to isomorphism. So if every object has a mark, it comes from a half-braiding past all objects.

## Main definitions and results

* `FurtherProofs.EmergentFermions.MarkedBraiding.ChangeMarks`: the isomorphisms between the
  components at the marks of an object.
* `FurtherProofs.EmergentFermions.MarkedBraiding.ChangeMarks.halfBraiding`: the half-braiding.
* `FurtherProofs.EmergentFermions.exists_isEquivalence_restricted`
-/

universe x w v u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

namespace MarkedBraiding

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}
  {a : M} (B : MarkedBraiding R.full a)

/-- Isomorphisms between the components at any two marks of an object, naturally and compatibly with
tensor products. -/
structure ChangeMarks where
  /-- The isomorphisms. -/
  iso {y : M} (s s' : R.full.Mark y) : B.app s ≅ B.app s'
  comp {y : M} (s s' s'' : R.full.Mark y) : (iso s s').hom ≫ (iso s' s'').hom = (iso s s'').hom
  natural {y z : M} {s s' : R.full.Mark y} {t t' : R.full.Mark z} {f : y ⟶ z}
    (hf : R.full.Mem s t f) (hf' : R.full.Mem s' t' f) :
    SquareComm (B.square hf) (B.square hf') (iso s s').hom (iso t t').hom
  pasted {y z : M} (s s' : R.full.Mark y) (t t' : R.full.Mark z) : B.IsPasted (iso s s').hom
    (iso t t').hom (iso (R.full.tensorMark s t) (R.full.tensorMark s' t')).hom

/-- The components at two marks of an object are isomorphic, naturally and compatibly with tensor
products, if the squares are natural for all 1-morphisms. -/
theorem nonempty_changeMarks : Nonempty B.ChangeMarks := by
  have h {y z : M} (s : R.full.Mark y) (t : R.full.Mark z) (f : y ⟶ z) : R.full.Mem s t f := trivial
  have H {y : M} (s s' : R.full.Mark y) := existsUnique_squareComm_left
    (SymBicatGeneral.isEquivalence_tensorHom MC.toTensorAssociator (.id y) (.id a))
    (B.square (h s s (𝟙 y))) (B.square (h s' s (𝟙 y))) (𝟙 (B.app s))
  choose e he _ using fun {y : M} (s s' : R.full.Mark y) => H s s'
  have h₀ {y : M} (s : R.full.Mark y) : e s s = 𝟙 _ := (H s s).unique (he s s) (SquareComm.refl _)
  have h₁ {y z : M} (s s' : R.full.Mark y) (t : R.full.Mark z) (f : y ⟶ z) :
      SquareComm (B.square (h s t f)) (B.square (h s' t f)) (e s s') (𝟙 _) :=
    squareComm_of_iso (λ_ f) (squareComm_comp (he s s') (SquareComm.refl (B.square (h s t f))))
  have hee {y : M} (s s' s'' : R.full.Mark y) : e s s' ≫ e s' s'' = e s s'' :=
    (H s s'').unique (by simpa using (he s s').comp (h₁ s' s'' s (𝟙 y))) (he s s'')
  let ε {y : M} (s s' : R.full.Mark y) : B.app s ≅ B.app s' :=
    ⟨e s s', e s' s, (hee _ _ _).trans (h₀ s), (hee _ _ _).trans (h₀ s')⟩
  have h₂ {y : M} (t t' : R.full.Mark y) :
      SquareComm (B.square (h t t (𝟙 y))) (B.square (h t t' (𝟙 y))) (𝟙 _) (e t t') := by
    have h := (B.squareComm_id (e t t')).comp
      (SquareComm.inv (ε t t') (Iso.refl _) (h₁ t t' t' (𝟙 y)))
    rwa [show e t t' ≫ (ε t t').inv = 𝟙 _ from (ε t t').hom_inv_id, Iso.refl_inv,
      Category.comp_id] at h
  refine ⟨⟨ε, hee, fun {y z s s' t t' f} hf hf' => ?_, fun {y z} s s' t t' => ?_⟩⟩
  · simpa using (h₁ s s' t f).comp (squareComm_of_iso (ρ_ f)
      (squareComm_comp (SquareComm.refl (B.square (h s' t f))) (h₂ t t')))
  · obtain ⟨ι, hι, -⟩ := B.existsUnique_isPasted (e s s') (e t t')
    have h₄ := squareComm_of_iso (MC.tensorIdIso y z)
      (hι.squareComm isPasted_id (he s s') (he t t')) (hg := h _ _ (𝟙 _)) (hg' := h _ _ (𝟙 _))
    obtain rfl := (H _ _).unique h₄ (he _ _)
    exact hι

variable {B} (ε : B.ChangeMarks)

namespace ChangeMarks

theorem iso_self {y : M} (s : R.full.Mark y) : (ε.iso s s).hom = 𝟙 _ := by
  rw [← cancel_epi (ε.iso s s).hom, ε.comp, Category.comp_id]

/-- The monoidality cells with any mark of the tensor product. -/
def monoidality {y z : M} (r : R.full.Mark (MC.tensorObj y z)) (s : R.full.Mark y)
    (t : R.full.Mark z) : MC.assocApp a y z ≫ B.app r ≫ MC.assocApp y z a ≅
      MC.tensorHom (B.app s) (𝟙 z) ≫ MC.assocApp y a z ≫ MC.tensorHom (𝟙 y) (B.app t) :=
  whiskerLeftIso _ (whiskerRightIso (ε.iso r (R.full.tensorMark s t)) _) ≪≫ B.monoidality s t

theorem monoidality_tensorMark {y z : M} (s : R.full.Mark y) (t : R.full.Mark z) :
    ε.monoidality (R.full.tensorMark s t) s t = B.monoidality s t :=
  Iso.ext (by simp [monoidality, iso_self])

/-- The monoidality cells commute with the isomorphisms between the components. -/
theorem commSq_monoidality {y z : M} (r r' : R.full.Mark (MC.tensorObj y z)) (s s' : R.full.Mark y)
    (t t' : R.full.Mark z) : CommSq (ε.monoidality r s t).hom
      (hcomp₂ (𝟙 _) (hcomp₂ (ε.iso r r').hom (𝟙 _)))
      (hcomp₂ (MC.tensor.map₂ ((ε.iso s s').hom ×ₘ 𝟙 _))
        (hcomp₂ (𝟙 _) (MC.tensor.map₂ (𝟙 _ ×ₘ (ε.iso t t').hom))))
      (ε.monoidality r' s' t').hom := by
  have h := (ε.pasted s s' t t').commSq.w
  have e := ε.comp r (R.full.tensorMark s t) (R.full.tensorMark s' t')
  have e' := ε.comp r r' (R.full.tensorMark s' t')
  refine ⟨?_⟩
  simp only [monoidality, Iso.trans_hom, Category.assoc, h]
  simp only [hcomp₂, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight, e, e']

variable (m : ∀ y : M, R.full.Mark y)

/-- The squares at chosen marks. -/
def trans : tensorLeftBy MC.toTensorAssociator a ⟶ tensorRightBy MC.toTensorAssociator a :=
  have h {y z : M} (s : R.full.Mark y) (t : R.full.Mark z) (f : y ⟶ z) : R.full.Mem s t f := trivial
  transOfSquares (F := tensorLeftBy MC.toTensorAssociator a)
    (G := tensorRightBy MC.toTensorAssociator a) (fun y => B.app (m y))
    (fun f => B.square (h (m _) (m _) f)) (fun η => B.naturality _ _ η) (fun _ _ => B.comp _ _)

/-- **A half-braiding past marked objects with all 1-morphisms is one past all objects** when every
object has a mark. -/
def halfBraiding : TwoHalfBraiding MC a where
  braid := trans (B := B) m
  isEquivalence y := B.exists_equivalence (m y)
  monoidality y z := ε.monoidality (m (MC.tensorObj y z)) (m y) (m z)
  monoidality_naturality {y z y' z'} g g' :=
    (((ε.natural (s := m (MC.tensorObj y z)) (t := m (MC.tensorObj y' z')) (f := MC.tensorHom g g')
      (s' := R.full.tensorMark (m y) (m z)) (t' := R.full.tensorMark (m y') (m z')) trivial
      trivial).whiskerRight (MC.assocNat g g' (𝟙 a))).whiskerLeft (MC.assocNat (𝟙 a) g g')).comp
        (B.monoidality_naturality (f := g) (g := g') trivial trivial)
  cocycle x y z := by
    have h {y z : M} (s : R.full.Mark y) (t : R.full.Mark z) (f : y ⟶ z) : R.full.Mem s t f :=
      trivial
    have c₁ := commSq_cocycleLeft MC.pentagonator
      (n := B.square (h (m _) (m _) (MC.assocApp x y z)))
      (n' := B.square (R.full.assoc_mem (m x) (m y) (m z))) (l := (ε.iso _ _).hom)
      (k := (ε.iso _ _).hom) (CommSq.horiz_inv ⟨by
        rw [SymBicatGeneral.tensor_map₂_prod_id, SymBicatGeneral.tensor_map₂_prod_id, hcomp₂,
          hcomp₂, whiskerLeft_id, id_whiskerRight, Category.id_comp, Category.comp_id]
        exact (ε.natural _ _).symm⟩)
      (ε.commSq_monoidality (m (MC.tensorObj x (MC.tensorObj y z)))
        (R.full.tensorMark (m x) (R.full.tensorMark (m y) (m z))) (m x) (m x) (m (MC.tensorObj y z))
        (R.full.tensorMark (m y) (m z)))
    have c₂ := commSq_cocycleRight MC.pentagonator
      (ε.commSq_monoidality (m (MC.tensorObj x y)) (R.full.tensorMark (m x) (m y)) (m x) (m x) (m y)
        (m y))
      (ε.commSq_monoidality (m (MC.tensorObj y z)) (R.full.tensorMark (m y) (m z)) (m y) (m y) (m z)
        (m z))
      (ε.commSq_monoidality (m (MC.tensorObj (MC.tensorObj x y) z))
        (R.full.tensorMark (R.full.tensorMark (m x) (m y)) (m z)) (m (MC.tensorObj x y))
        (R.full.tensorMark (m x) (m y)) (m z) (m z))
    rw [monoidality_tensorMark, B.cocycle] at c₁
    rw [monoidality_tensorMark, monoidality_tensorMark, monoidality_tensorMark] at c₂
    have h₁ {a b : M} (f : a ⟶ b) : IsIso (𝟙 f) := inferInstance
    have h₂ {a b c d : M} {f f' : a ⟶ b} {g g' : c ⟶ d} {p : f ⟶ f'} {q : g ⟶ g'} (_ : IsIso p)
        (_ : IsIso q) : IsIso (MC.tensor.map₂ (p ×ₘ q : f ×ₘ g ⟶ f' ×ₘ g')) :=
      (MC.tensorHomIso (asIso p) (asIso q)).isIso_hom
    have h₃ {a b c : M} {f f' : a ⟶ b} {g g' : b ⟶ c} {p : f ⟶ f'} {q : g ⟶ g'} (_ : IsIso p)
        (_ : IsIso q) : IsIso (hcomp₂ p q) := by
      unfold hcomp₂
      infer_instance
    have := h₃ (h₂ (h₂ (ε.iso (m x) (m x)).isIso_hom (h₁ (𝟙 y))) (h₁ (𝟙 z)))
      (h₃ (h₂ (h₁ (MC.assocApp x a y)) (h₁ (𝟙 z))) (h₃ (h₁ (MC.assocApp x (MC.tensorObj a y) z))
        (h₃ (h₂ (h₁ (𝟙 x)) (h₁ (MC.assocApp a y z))) (h₃ (h₂ (h₁ (𝟙 x))
          (ε.iso (m (MC.tensorObj y z)) (R.full.tensorMark (m y) (m z))).isIso_hom)
            (h₂ (h₁ (𝟙 x)) (h₁ (MC.assocApp y z a)))))))
    exact (@cancel_mono _ _ _ _ _ _ (@IsIso.mono_of_iso _ _ _ _ _ this) _ _).1
      (c₁.w.trans c₂.w.symm)

end ChangeMarks

end MarkedBraiding

open MarkedBraiding

variable {M : Type u} [Bicategory.{w, v} M] {MC : MonoidalBicategory M} {R : Restriction.{x} MC}

/-- **Half-braided objects past marked objects with all 1-morphisms are restricted ones.** -/
theorem exists_isEquivalence_restricted (hm : ∀ y : M, Nonempty (R.Mark y))
    (H : HalfBraided R.full.monoidal) : ∃ (h : TwoHalfBraiding MC H.obj.obj)
      (f : (⟨H.obj, Restriction.halfBraiding h ⟨fun _ => trivial, fun _ _ _ => trivial⟩⟩ :
        HalfBraided R.full.monoidal) ⟶ H), Bicategory.IsEquivalence f := by
  let m (y : M) : R.full.Mark y := (hm y).some
  let B := ofHalfBraiding (R := R.full) H.braiding
  obtain ⟨ε⟩ := B.nonempty_changeMarks
  let α : BraidingIso (Restriction.halfBraiding (R := R.full) (a := H.obj) (ε.halfBraiding m)
      ⟨fun _ => trivial, fun _ _ _ => trivial⟩) H.braiding :=
    { app y := Restriction.iso (ε.iso (m y.obj) y.mark)
      natural {y z} g := Restriction.Cell.ext (ε.natural (s := m y.obj) (t := m z.obj)
        (s' := y.mark) (t' := z.mark) (f := Restriction.Hom.hom g) trivial trivial)
      monoidal y z := by
        have h := (ε.commSq_monoidality (m (MC.tensorObj y.obj z.obj))
          (R.full.tensorMark y.mark z.mark) (m y.obj) y.mark (m z.obj) z.mark).w
        rw [ε.monoidality_tensorMark] at h
        simp only [hcomp₂, id_whiskerRight, whiskerLeft_id, Category.id_comp,
          Category.comp_id] at h
        exact Restriction.Cell.ext h.symm }
  exact ⟨_, α.hom, α.isEquivalence_hom⟩

end FurtherProofs.EmergentFermions

end
