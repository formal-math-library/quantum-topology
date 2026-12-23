import Canon.Lemmas.LanglandsTheory.Hecke.UniversalStep
import Canon.Lemmas.LanglandsSpectral.HK.Family.UniversalTuple

/-!
# Base change of tensor products from one changed index

A family of changes satisfies base change of tensor products when all its indices but one have
pullbacks of sections that are equivalences and at that one universal arrows, pulled back along
the square, stay universal after tensoring with every pulled back colour: base change with the
projection formula.

## Main definitions and results

* `LanglandsTheory.Hecke.ChangeFamily.KeepsTensor`: base change with the projection formula.
* `LanglandsTheory.Hecke.ChangeFamily.isTensorBaseChange_of_one`
* `LanglandsTheory.Hecke.ChangeFamily.isTensorBaseChange_of_isEquivalence`
-/

universe w u u' v v'

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

/-- A pointed set isomorphic to the one of one point is that set. -/
theorem eq_of_one_of_iso {m : FinPtd.{w}} (e : m ≅ FinPtd.of 1) : m = FinPtd.of 1 := by
  obtain ⟨d⟩ := m
  have hi : ∀ i : Fin d, (e.hom i).bind e.inv = some i := congrFun e.hom_inv_id
  have h₀ : (e.inv (0 : Fin 1)).bind e.hom = some (0 : Fin 1) := congrFun e.inv_hom_id (0 : Fin 1)
  obtain ⟨i, hi', -⟩ := Option.bind_eq_some_iff.1 h₀
  have hall : ∀ j : Fin d, j = i := fun j => by
    obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 (hi j)
    rw [Subsingleton.elim (α := Fin 1) z (0 : Fin 1), hi'] at hz
    exact (Option.some_injective _ hz).symm
  refine congrArg ULift.up ?_
  have := Fintype.card_eq_one_iff.2 ⟨i, hall⟩
  rwa [Fintype.card_fin] at this

/-- Along an equivalence over pointed sets universal arrows of colours are invertible. -/
theorem isIso_of_isUniversalArrowTo {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}}
    {E' : Type u'} [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)
    (hQ : IsOperatorCategory Q) (R : OperatorMap Q P) [R.functor.IsEquivalence] {A : Colour P}
    {Z : Colour Q} {η : A ⟶ R.colour Z}
    (h : (colourFunctor hQ hP R).IsUniversalArrowTo (M := A) (N := Z) η) : IsIso η.1 := by
  let e : R.functor.obj (R.functor.objPreimage A.1) ≅ A.1 := R.functor.objObjPreimageIso A.1
  have hW : Q.obj (R.functor.objPreimage A.1) = FinPtd.of 1 :=
    eq_of_one_of_iso
      ((eqToIso (R.obj_eq _)).symm ≪≫ P.mapIso e ≪≫ eqToIso A.2)
  have he : ∀ {a b : E} (f : a ⟶ b) (ha : P.obj a = FinPtd.of 1) (hb : P.obj b = FinPtd.of 1),
      IsIso f → P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) f := fun {a b} f ha hb _ => by
    refine IsHomLift.of_fac' P _ f ha hb ?_
    have hone : ∀ k : FinPtd.of.{w} 1 ⟶ FinPtd.of 1, IsIso k → k = 𝟙 _ := fun k hk => by
      funext (i : Fin 1)
      obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.1 (congrFun (IsIso.hom_inv_id k) i)
      exact hz.trans (congrArg some (Subsingleton.elim (α := Fin 1) z i))
    have h₁ := hone (eqToHom ha.symm ≫ P.map f ≫ eqToHom hb) inferInstance
    have h₂ : P.map f = eqToHom ha ≫ (eqToHom ha.symm ≫ P.map f ≫ eqToHom hb) ≫
      eqToHom hb.symm := by simp
    rw [h₂, h₁]
  let W : Colour Q := ⟨_, hW⟩
  let i : A ⟶ R.colour W := ⟨e.inv, he _ A.2 (R.colour W).2 inferInstance⟩
  obtain ⟨φ, hφ⟩ := (h W).2 i
  obtain ⟨ψ, hψ⟩ := R.functor.map_surjective (e.hom ≫ η.1)
  have hψ' : Q.IsHomLift (𝟙 (FinPtd.of.{w} 1)) ψ := by
    refine IsHomLift.of_fac' Q _ ψ hW Z.2 ?_
    have hk : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) (R.functor.map ψ) := by
      have := he e.hom (R.colour W).2 A.2 inferInstance
      have : P.IsHomLift (𝟙 (FinPtd.of.{w} 1)) η.1 := η.2
      have : P.IsHomLift (𝟙 _ ≫ 𝟙 (FinPtd.of.{w} 1)) (e.hom ≫ η.1) := inferInstance
      rw [hψ]
      simpa using this
    rw [← cancel_epi (eqToHom (R.obj_eq _)), ← cancel_mono (eqToHom (R.obj_eq Z.1).symm),
      Category.assoc, ← R.map_eq, IsHomLift.fac' P (𝟙 (FinPtd.of.{w} 1)) (R.functor.map ψ)]
    simp
  have e₁ : η.1 ≫ R.functor.map φ.1 = e.inv :=
    congrArg (fun t : A ⟶ R.colour W => t.1) hφ
  have e₂ : R.functor.map (φ.1 ≫ ψ) = 𝟙 _ := by
    have hid : φ ≫ (⟨ψ, hψ'⟩ : W ⟶ Z) = 𝟙 Z := (h Z).1 (Subtype.ext (by
      change η.1 ≫ R.functor.map (φ.1 ≫ ψ) = η.1 ≫ R.functor.map (𝟙 Z.1)
      rw [R.functor.map_comp, ← Category.assoc, e₁, hψ, R.functor.map_id]
      simp))
    exact (congrArg (fun t : Z ⟶ Z => R.functor.map t.1) hid).trans (R.functor.map_id _)
  refine ⟨R.functor.map φ.1 ≫ e.hom, ?_, ?_⟩
  · rw [← Category.assoc, e₁, e.inv_hom_id]
  · rw [Category.assoc, ← hψ, ← R.functor.map_comp, e₂]

/-- A universal arrow followed by invertible ones is universal. -/
theorem isUniversalArrow_comp_isIso {E E' : Type*} [Category* E] [Category* E']
    {P : E ⥤ FinPtd.{w}} (L : E' ⥤ E) {a : E} {b b' : E'} {c : E} {π : a ⟶ L.obj b}
    (hπ : IsUniversalArrow P π) {f : b ⟶ b'} (hf : IsIso f) {g : L.obj b' ⟶ c} (hg : IsIso g)
    {θ : a ⟶ c} (h : θ = π ≫ L.map f ≫ g) : IsUniversalArrow P θ :=
  h ▸ hπ.comp (isUniversalArrow_of_isIso _)

/-- Arrows over one identity compose to one over it. -/
theorem isHomLift_comp_id {C D : Type*} [Category* C] [Category* D] (P : C ⥤ D) {d : D}
    {a b c : C} {f : a ⟶ b} {g : b ⟶ c} (hf : P.IsHomLift (𝟙 d) f)
    (hg : P.IsHomLift (𝟙 d) g) : P.IsHomLift (𝟙 d) (f ≫ g) := by
  infer_instance

variable {B K M E : SSet.{w}} {k : K ⟶ B} {m : M ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} [Quasicategory B]
  [Quasicategory (B ⊗ NFin.{w})]

/-- At an index of a family of changes universal arrows, pulled back along the square, stay
universal after tensoring: base change with the projection formula. -/
def ChangeFamily.KeepsTensor {n : ℕ} (F : ChangeFamily k m n) (hq : IsCoCartesianFamily p)
    (i : Fin n) : Prop :=
  ∀ (A : Colour (sectionsIndex p (F.srcBase i))) (Z : Colour (sectionsIndex p (F.tgtBase i)))
    (η : A ⟶ (sectionsOperatorMap hq (F.push i) (F.push_over i)).colour Z),
    (colourFunctor (isOperatorCategory_sectionsIndex hq (F.tgtBase i))
      (isOperatorCategory_sectionsIndex hq (F.srcBase i))
      (sectionsOperatorMap hq (F.push i) (F.push_over i))).IsUniversalArrowTo η →
    ∀ η' : (sectionsOperatorMap hq (F.left i) (F.left_over i)).colour A ⟶
        (sectionsOperatorMap hq F.base F.base_over).colour
          ((sectionsOperatorMap hq (F.right i) (F.right_over i)).colour Z),
      η'.1 = (sectionsFunctor p (F.left i) (F.left_over i)).map η.1 ≫ F.compare hq.1 i Z.1 →
      ∀ W, (colourFunctor (isOperatorCategory_sectionsIndex hq m)
          (isOperatorCategory_sectionsIndex hq k)
          (sectionsOperatorMap hq F.base F.base_over)).IsUniversalArrowTo
        (MonoidalCategoryStruct.whiskerRight
            (C := Colours (isOperatorCategory_sectionsIndex hq k)) η'
            ((colourFunctor (isOperatorCategory_sectionsIndex hq m)
              (isOperatorCategory_sectionsIndex hq k)
              (sectionsOperatorMap hq F.base F.base_over)).obj W) ≫
          Functor.LaxMonoidal.μ (colourFunctor (isOperatorCategory_sectionsIndex hq m)
            (isOperatorCategory_sectionsIndex hq k)
            (sectionsOperatorMap hq F.base F.base_over))
            ((sectionsOperatorMap hq (F.right i) (F.right_over i)).colour Z) W)

/-- **Base change of tensor products from one changed index**: it holds when all indices but one
have pullbacks that are equivalences and that one has base change with the projection formula. -/
theorem ChangeFamily.isTensorBaseChange_of_one {n : ℕ} {F : ChangeFamily k m n}
    {hq : IsCoCartesianFamily p} (i₀ : Fin n)
    (hothers : ∀ i, i ≠ i₀ → (sectionsFunctor p (F.push i) (F.push_over i)).IsEquivalence)
    (hkeep : F.KeepsTensor hq i₀) : F.IsTensorBaseChange hq := by
  obtain ⟨n, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by have := i₀.isLt; omega⟩
  intro A Z η hη a π y π' ha hπ hy hπ' θ hθ heq
  have hl : ∀ i, (sectionsIndex p k).IsHomLift (𝟙 (FinPtd.of.{w} 1))
      ((sectionsFunctor p (F.left i) (F.left_over i)).map (η i).1) := fun i =>
    LanglandsTheory.Hecke.isHomLift_map (sectionsFunctor_index p (F.left i) (F.left_over i))
      (η i).2
  refine isUniversalOver_of_components (isOperatorCategory_sectionsIndex hq k)
    (isOperatorCategory_sectionsIndex hq m) (sectionsOperatorMap hq F.base F.base_over)
    (z := fun i => (sectionsOperatorMap hq (F.right i) (F.right_over i)).colour (Z i)) (π := π')
    hπ' hy (fun _ => rfl) θ hθ i₀ (fun i hi => ?_)
    (X₁ := (sectionsOperatorMap hq (F.left i₀) (F.left_over i₀)).colour (A i₀)) (u₁ := π i₀)
    (hπ.isUniversalArrow i₀)
    ⟨_, isHomLift_comp_id (sectionsIndex p k) (hl i₀) (F.isHomLift_iso (hq := hq) i₀ (Z i₀))⟩
    (heq i₀).symm (hkeep (A i₀) (Z i₀) (η i₀) (hη i₀) _ rfl)
  have : (sectionsOperatorMap hq (F.push i) (F.push_over i)).functor.IsEquivalence := hothers i hi
  exact isUniversalArrow_comp_isIso (sectionsFunctor p (F.left i) (F.left_over i))
    (hπ.isUniversalArrow i)
    (isIso_of_isUniversalArrowTo (isOperatorCategory_sectionsIndex hq _)
      (isOperatorCategory_sectionsIndex hq _) (sectionsOperatorMap hq (F.push i) (F.push_over i))
      (hη i))
    ⟨(F.iso hq.1 i).inv.app _, (F.iso hq.1 i).hom_inv_id_app _, (F.iso hq.1 i).inv_hom_id_app _⟩
    (heq i)

/-- The image of a tuple is a tuple. -/
theorem isOperatorTuple_op {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {E' : Type u'}
    [Category.{v'} E'] {Q : E' ⥤ FinPtd.{w}} (R : OperatorMap Q P) {n : ℕ} {y : E'}
    {z : Fin n → Colour Q} {π : ∀ i, y ⟶ (z i).1} (hπ : IsOperatorTuple Q π)
    (hy : Q.obj y = FinPtd.of n) : IsOperatorTuple P fun i => R.op (π i) := fun i => by
  refine (R.preservesUniversal _ (hπ.isUniversalArrow i)).isStronglyCocartesian ?_
  have := (hπ i).toIsHomLift
  refine IsHomLift.of_fac' P _ _ ((R.obj_eq y).trans hy) ((R.obj_eq _).trans (z i).2) ?_
  rw [R.map_eq, IsHomLift.fac' Q (FinPtd.rho.{w} n i) (π i)]
  simp

/-- Changes all of whose pullbacks of sections are equivalences satisfy base change of tensor
products. -/
theorem ChangeFamily.isTensorBaseChange_of_isEquivalence {n : ℕ} {F : ChangeFamily k m n}
    {hq : IsCoCartesianFamily p} (hbase : (sectionsFunctor p F.base F.base_over).IsEquivalence)
    (hpush : ∀ i, (sectionsFunctor p (F.push i) (F.push_over i)).IsEquivalence) :
    F.IsTensorBaseChange hq := by
  intro A Z η hη a π y π' ha hπ hy hπ' θ hθ heq
  let R := sectionsOperatorMap hq F.base F.base_over
  have : R.functor.IsEquivalence := hbase
  refine isUniversalOver_of_full_faithful (R := R.functor) R.over_eq hθ
    ((isOperatorTuple_op R (z := fun i =>
      (sectionsOperatorMap hq (F.right i) (F.right_over i)).colour (Z i)) hπ'
      hy).isUniversalArrow_of_components (isOperatorCategory_sectionsIndex hq k)
      ((R.obj_eq y).trans hy) θ fun i => ?_)
  have : (sectionsOperatorMap hq (F.push i) (F.push_over i)).functor.IsEquivalence := hpush i
  exact isUniversalArrow_comp_isIso (sectionsFunctor p (F.left i) (F.left_over i))
    (hπ.isUniversalArrow i)
    (isIso_of_isUniversalArrowTo (isOperatorCategory_sectionsIndex hq _)
      (isOperatorCategory_sectionsIndex hq _) (sectionsOperatorMap hq (F.push i) (F.push_over i))
      (hη i))
    ⟨(F.iso hq.1 i).inv.app _, (F.iso hq.1 i).hom_inv_id_app _, (F.iso hq.1 i).inv_hom_id_app _⟩
    (heq i)

end LanglandsTheory.Hecke
