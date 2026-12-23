/-
The bimodule categories of two tensor functors are equivalent exactly when the functors differ by a
conjugation.
-/
import Canon.CategoryTheory.Monoidal.DavydovYetter
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.HomIntertwiner

/-!
# Inner autoequivalences

Conjugation by an invertible object `x` is the tensor autoequivalence `F_x : a ↦ (x ⊗ a) ⊗ x⁻¹`.

* `FurtherTheory.OuterTwist.twisted_isEquivalent_iff`: `M_F` and `M_G` are equivalent bimodule
  categories exactly when `F` is `G` followed by a conjugation.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat BimoduleCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

section Change

variable {A D M : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} M] [MonoidalLeftAction A M] [MonoidalRightAction D M]

variable {F F' : D ⥤ A} {x : M}

/-- An exchange along a functor gives one along every isomorphic functor. -/
def Exchange.trans (θ : Exchange F x) (i : F ≅ F') : Exchange F' x where
  iso d := θ.iso d ≪≫ ((MonoidalLeftAction.curriedAction A M).flip.obj x).mapIso (i.app d)
  naturality {d d'} f := by
    change x ⊴ᵣ f ≫ (θ.iso d').hom ≫ i.hom.app d' ⊵ₗ x =
      ((θ.iso d).hom ≫ i.hom.app d ⊵ₗ x) ≫ F'.map f ⊵ₗ x
    rw [reassoc_of% θ.naturality f, Category.assoc, ← MonoidalLeftAction.comp_actionHomLeft,
      ← MonoidalLeftAction.comp_actionHomLeft, i.hom.naturality]

/-- The changed exchange. -/
theorem Exchange.trans_iso_hom (θ : Exchange F x) (i : F ≅ F') (d : D) :
    ((θ.trans i).iso d).hom = (θ.iso d).hom ≫ i.hom.app d ⊵ₗ x := rfl

/-- Compatibility of a morphism `F' 𝟙 ⟶ 𝟙` with the changed exchange. -/
theorem Exchange.trans_isUnit_iff (θ : Exchange F x) (i : F ≅ F')
    {t : F.obj (𝟙_ D) ⟶ 𝟙_ A} {t' : F'.obj (𝟙_ D) ⟶ 𝟙_ A} (ht : θ.IsUnit t) :
    (θ.trans i).IsUnit t' ↔ (i.hom.app (𝟙_ D) ≫ t') ⊵ₗ x = t ⊵ₗ x := by
  rw [IsUnit, trans_iso_hom, ← ht, Category.assoc, cancel_epi, ← cancel_mono (λₗ x).hom]
  simp

variable [BimoduleCategory A D M]

/-- The changed lineator. -/
theorem Exchange.trans_lineator_hom (θ : Exchange F x) (i : F ≅ F') (a : A) (d : D) :
    ((θ.trans i).lineator a d).hom = (θ.lineator a d).hom ≫ (a ◁ i.hom.app d) ⊵ₗ x := by
  rw [lineator_hom, lineator_hom, trans_iso_hom]
  simp

/-- Compatibility of a morphism `F' (d ⊗ d') ⟶ F' d ⊗ F' d'` with the changed exchange. -/
theorem Exchange.trans_isTensor_iff (θ : Exchange F x) (i : F ≅ F') {d d' : D}
    {t : F.obj (d ⊗ d') ⟶ F.obj d ⊗ F.obj d'} {t' : F'.obj (d ⊗ d') ⟶ F'.obj d ⊗ F'.obj d'}
    (ht : θ.IsTensor t) : (θ.trans i).IsTensor t' ↔
      (i.hom.app (d ⊗ d') ≫ t') ⊵ₗ x = (t ≫ (i.hom.app d ⊗ₘ i.hom.app d')) ⊵ₗ x := by
  have h := θ.lineator_naturality_left (i.hom.app d) d'
  rw [IsTensor, trans_iso_hom, trans_iso_hom, trans_lineator_hom, ← cancel_epi (θ.iso _).hom,
    MonoidalCategory.tensorHom_def]
  simp only [MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc]
  rw [reassoc_of% h, reassoc_of% ht]

/-- Monoidal natural isomorphisms respect the inverse tensorators. -/
theorem tensor_δ [F.Monoidal] [F'.Monoidal] (i : F ≅ F') [NatTrans.IsMonoidal i.hom] (d d' : D) :
    i.hom.app (d ⊗ d') ≫ δ F' d d' = δ F d d' ≫ (i.hom.app d ⊗ₘ i.hom.app d') := by
  rw [← cancel_epi (μ F d d'), ← cancel_mono (μ F' d d')]
  simp

/-- Monoidal natural isomorphisms respect the inverse unitors. -/
theorem unit_η [F.Monoidal] [F'.Monoidal] (i : F ≅ F') [NatTrans.IsMonoidal i.hom] :
    i.hom.app (𝟙_ D) ≫ η F' = η F := by
  rw [← cancel_epi (ε F), ← Category.assoc, NatTrans.IsMonoidal.unit]
  simp

/-- An intertwiner along a monoidal functor gives one along every monoidally isomorphic functor. -/
def Intertwiner.trans [F.Monoidal] [F'.Monoidal] (θ : Intertwiner F x) (i : F ≅ F')
    (_ : NatTrans.IsMonoidal i.hom) : Intertwiner F' x where
  toExchange := θ.toExchange.trans i
  tensor d d' := (Exchange.trans_isTensor_iff _ i (θ.tensor d d')).2 (by rw [tensor_δ])
  unit := (Exchange.trans_isUnit_iff _ i θ.unit).2 (by rw [unit_η])

/-- Two monoidal functors with intertwiners on one object are monoidally isomorphic, if `A` acts
fully faithfully on the object. -/
theorem Intertwiner.exists_iso [F.Monoidal] [F'.Monoidal] (θ : Intertwiner F x)
    (θ' : Intertwiner F' x)
    (h : ((MonoidalLeftAction.curriedAction A M).flip.obj x).FullyFaithful) :
    ∃ i : F ≅ F', NatTrans.IsMonoidal i.hom := by
  let i (d : D) : F.obj d ≅ F'.obj d := h.preimageIso ((θ.iso d).symm ≪≫ θ'.iso d)
  have hi (d : D) : (i d).hom ⊵ₗ x = (θ.iso d).inv ≫ (θ'.iso d).hom := h.map_preimage _
  have ext {a b : A} {f g : a ⟶ b} (e : f ⊵ₗ x = g ⊵ₗ x) : f = g := h.map_injective e
  let j : F ≅ F' := NatIso.ofComponents i (fun {d d'} f => ext (by
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft, hi, hi,
      ← cancel_epi (θ.iso d).hom, ← reassoc_of% θ.naturality f]
    simp [θ'.naturality]))
  have hj : θ.toExchange.trans j = θ'.toExchange := Exchange.ext (funext fun d => Iso.ext (by
    change (θ.iso d).hom ≫ (i d).hom ⊵ₗ x = _
    rw [hi, Iso.hom_inv_id_assoc]))
  refine ⟨j, ⟨?_, fun d d' => ?_⟩⟩
  · have h₁ := ext ((Exchange.trans_isUnit_iff _ j θ.unit).1 (hj ▸ θ'.unit))
    rw [← cancel_mono (η F'), Category.assoc, h₁]
    simp
  · have h₁ := ext ((Exchange.trans_isTensor_iff _ j (θ.tensor d d')).1 (hj ▸ θ'.tensor d d'))
    rw [← cancel_mono (δ F' d d'), Category.assoc, h₁]
    simp

end Change

/-- Tensoring on the right with an invertible object is an equivalence. -/
theorem isEquivalence_tensorRight {A : Type u} [Category.{v} A] [MonoidalCategory A] {x y : A}
    (e₁ : x ⊗ y ≅ 𝟙_ A) (e₂ : y ⊗ x ≅ 𝟙_ A) : (tensorRight x).IsEquivalence :=
  Functor.IsEquivalence.mk' (tensorRight y)
    ((rightUnitorNatIso A).symm ≪≫ (tensoringRight A).mapIso e₁.symm ≪≫ tensorRightTensor x y)
    ((tensorRightTensor y x).symm ≪≫ (tensoringRight A).mapIso e₂ ≪≫ rightUnitorNatIso A)

section Conjugation

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (x y : A) [ExactPairing x y]
  [IsIso (ε_ x y)]

/-- Conjugation by an invertible object is an equivalence. -/
theorem isEquivalence_conjugation [IsIso (η_ x y)] : (conjugation x y).IsEquivalence :=
  @Functor.isEquivalence_trans _ _ _ _ _ _ (tensorLeft x) (tensorRight y)
    (isEquivalence_tensorLeft_of_tensorIso (asIso (η_ x y)).symm (asIso (ε_ x y)))
    (isEquivalence_tensorRight (asIso (ε_ x y)) (asIso (η_ x y)).symm)

omit [IsIso (ε_ x y)] in
/-- In a braided category a conjugation does not move the isomorphism class of an object. -/
theorem nonempty_conjugation_obj_iso [BraidedCategory A] [IsIso (η_ x y)] (a : A) :
    Nonempty ((conjugation x y).obj a ≅ a) :=
  ⟨whiskerRightIso (β_ x a) y ≪≫ α_ a x y ≪≫ whiskerLeftIso a (asIso (η_ x y)).symm ≪≫ ρ_ a⟩

/-- The isomorphism `x ⊗ a ≅ ((x ⊗ a) ⊗ y) ⊗ x` for an inverse `y` of `x`: it inserts the inverse
of the evaluation. -/
def insertPair (a : A) : x ⊗ a ≅ ((x ⊗ a) ⊗ y) ⊗ x :=
  (ρ_ (x ⊗ a)).symm ≪≫ whiskerLeftIso (x ⊗ a) (asIso (ε_ x y)).symm ≪≫ (α_ (x ⊗ a) y x).symm

/-- The insertion up to associators. -/
theorem insertPair_hom (a : A) : (insertPair x y a).hom =
    𝟙 _ ⊗≫ (x ⊗ a) ◁ inv (ε_ x y) ⊗≫ 𝟙 (((x ⊗ a) ⊗ y) ⊗ x) := by
  change (ρ_ (x ⊗ a)).inv ≫ (x ⊗ a) ◁ inv (ε_ x y) ≫ (α_ (x ⊗ a) y x).inv = _
  monoidal

/-- The insertion is natural. -/
theorem insertPair_naturality {a b : A} (f : a ⟶ b) :
    x ◁ f ≫ (insertPair x y b).hom = (insertPair x y a).hom ≫ ((x ◁ f) ▷ y) ▷ x := by
  rw [insertPair_hom, insertPair_hom]
  calc _ = 𝟙 _ ⊗≫ ((x ◁ f) ▷ 𝟙_ A ≫ (x ⊗ b) ◁ inv (ε_ x y)) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((x ⊗ a) ◁ inv (ε_ x y) ≫ (x ◁ f) ▷ (y ⊗ x)) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- The insertion is compatible with the tensor product. -/
theorem insertPair_tensor (a b : A) : (insertPair x y (a ⊗ b)).hom =
    ((α_ x a b).inv ≫ (insertPair x y a).hom ▷ b ≫ (α_ ((x ⊗ a) ⊗ y) x b).hom ≫
      ((x ⊗ a) ⊗ y) ◁ (insertPair x y b).hom ≫ (α_ ((x ⊗ a) ⊗ y) ((x ⊗ b) ⊗ y) x).inv) ≫
        conjugationμ x y a b ▷ x := by
  rw [insertPair_hom, insertPair_hom, insertPair_hom, conjugationμ]
  symm
  calc _ = 𝟙 _ ⊗≫ x ◁ a ◁ inv (ε_ x y) ▷ b ⊗≫
        (x ⊗ a) ◁ ((y ⊗ x) ◁ (b ◁ inv (ε_ x y)) ≫ ε_ x y ▷ (b ⊗ (y ⊗ x))) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ x ◁ a ◁ (inv (ε_ x y) ≫ ε_ x y) ▷ b ⊗≫
        (x ⊗ a) ◁ (b ◁ inv (ε_ x y)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [IsIso.inv_hom_id]
      monoidal

/-- The insertion is compatible with the unit. -/
theorem insertPair_unit : (insertPair x y (𝟙_ A)).hom =
    (ρ_ x).hom ≫ (λ_ x).inv ≫ conjugationε x y ▷ x := by
  rw [insertPair_hom, conjugationε]
  calc _ = 𝟙 _ ⊗≫ x ◁ inv (ε_ x y) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ x y ▷ x ⊗≫ x ◁ ε_ x y) ⊗≫ x ◁ inv (ε_ x y) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal
    _ = 𝟙 _ ⊗≫ η_ x y ▷ x ⊗≫ x ◁ (ε_ x y ≫ inv (ε_ x y)) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [IsIso.hom_inv_id]
      monoidal

/-- The insertions form an intertwiner for the conjugation by `x`. -/
def conjugationIntertwiner [IsIso (η_ x y)] : Intertwiner (conjugation x y) x where
  iso := insertPair x y
  naturality := insertPair_naturality x y
  tensor a b := by
    let d : (x ⊗ (a ⊗ b)) ⊗ y ⟶ ((x ⊗ a) ⊗ y) ⊗ ((x ⊗ b) ⊗ y) := δ (conjugation x y) a b
    have h : conjugationμ x y a b ≫ d = 𝟙 _ := Functor.Monoidal.μ_δ (conjugation x y) a b
    change (insertPair x y (a ⊗ b)).hom ≫ d ▷ x =
      (α_ x a b).inv ≫ (insertPair x y a).hom ▷ b ≫ (α_ ((x ⊗ a) ⊗ y) x b).hom ≫
        ((x ⊗ a) ⊗ y) ◁ (insertPair x y b).hom ≫ (α_ ((x ⊗ a) ⊗ y) ((x ⊗ b) ⊗ y) x).inv
    rw [insertPair_tensor, Category.assoc, ← comp_whiskerRight, h, id_whiskerRight,
      Category.comp_id]
  unit := by
    let e : (x ⊗ 𝟙_ A) ⊗ y ⟶ 𝟙_ A := η (conjugation x y)
    have h : conjugationε x y ≫ e = 𝟙 _ := Functor.Monoidal.ε_η (conjugation x y)
    change (insertPair x y (𝟙_ A)).hom ≫ e ▷ x ≫ (λ_ x).hom = (ρ_ x).hom
    rw [insertPair_unit, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc, h]
    simp

end Conjugation

variable {k : Type w} [Field k] {A D D' : FinTensorCat.{w, v, u} k}

/-- An intertwiner restricts along a monoidal functor. -/
def Intertwiner.restrict {F : D.carrier ⥤ A.carrier} [F.Monoidal] {M : FinBimodCat k A D}
    {x : M.carrier} (θ : Intertwiner F x) (G : D'.carrier ⥤ D.carrier) [G.Monoidal] :
    letI := restrictRightAction G M.carrier
    letI := restrictRightBimodule G M
    Intertwiner (G ⋙ F) x :=
  letI := restrictRightAction G M.carrier
  letI := restrictRightBimodule G M
  { iso := fun d => θ.iso (G.obj d)
    naturality := fun f => θ.naturality (G.map f)
    tensor := fun d d' => by
      have h₁ : _ = _ := θ.tensor (G.obj d) (G.obj d')
      have h₂ := θ.naturality (δ G d d')
      change (θ.iso (G.obj (d ⊗ d'))).hom ≫ δ (G ⋙ F) d d' ⊵ₗ x =
        (x ⊴ᵣ δ G d d' ≫ (αᵣ x (G.obj d) (G.obj d')).hom) ≫ (θ.iso (G.obj d)).hom ⊵ᵣ G.obj d' ≫
          (θ.lineator (F.obj (G.obj d)) (G.obj d')).hom
      rw [Functor.OplaxMonoidal.comp_δ, MonoidalLeftAction.comp_actionHomLeft, ← reassoc_of% h₂,
        h₁, Category.assoc]
    unit := by
      have h₁ : _ = _ := θ.unit
      have h₂ := θ.naturality (η G)
      change (θ.iso (G.obj (𝟙_ D'.carrier))).hom ≫ η (G ⋙ F) ⊵ₗ x ≫ (λₗ x).hom =
        x ⊴ᵣ η G ≫ (ρᵣ x).hom
      rw [Functor.OplaxMonoidal.comp_η, MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
        ← reassoc_of% h₂, h₁] }

/-- The functor underlying a bimodule functor out of `M_F` is the action on its value at `𝟙`. -/
def underlyingIso {F : D.carrier ⥤ A.carrier} [F.Monoidal] {hF : IsRightExactLinear k F}
    {M : FinBimodCat k A D} (Ψ : twisted F hF ⟶ M) : underlying Ψ ≅
      (MonoidalLeftAction.curriedAction A.carrier M.carrier).flip.obj
        ((underlying Ψ).obj (𝟙_ A.carrier)) :=
  NatIso.ofComponents (slide (underlying Ψ)) (slide_naturality (underlying Ψ))

/-- The bimodule categories `M_F` and `M_G` are equivalent exactly when `F` is monoidally isomorphic
to `G` followed by the conjugation with an invertible object. -/
theorem twisted_isEquivalent_iff (F G : D.carrier ⥤ A.carrier) [F.Monoidal] [G.Monoidal]
    (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G) :
    (twisted F hF).IsEquivalent (twisted G hG) ↔
      ∃ (x y : A.carrier) (_ : ExactPairing x y) (_ : IsIso (η_ x y)) (_ : IsIso (ε_ x y))
        (i : F ≅ G ⋙ conjugation x y), NatTrans.IsMonoidal i.hom := by
  constructor
  · rintro ⟨Ψ, hΨ⟩
    let U : A.carrier ⥤ A.carrier := underlying Ψ
    let x : A.carrier := U.obj (𝟙_ A.carrier)
    have hU : U.IsEquivalence := hΨ
    let e : U ≅ tensorRight x := underlyingIso Ψ
    have hx : (tensorRight x).IsEquivalence := Functor.isEquivalence_of_iso e
    let y : A.carrier := (tensorRight x).objPreimage (𝟙_ A.carrier)
    let e₂ : y ⊗ x ≅ 𝟙_ A.carrier := (tensorRight x).objObjPreimageIso _
    let e₁ : x ⊗ y ≅ 𝟙_ A.carrier :=
      (tensorRight x).preimageIso (α_ x y x ≪≫ whiskerLeftIso x e₂ ≪≫ ρ_ x ≪≫ (λ_ x).symm)
    obtain ⟨y, p, hε, hη⟩ := (exists_exactPairing_isIso_iff x).2 ⟨y, ⟨e₁⟩, ⟨e₂⟩⟩
    exact ⟨x, y, p, hη, hε, (twistedLinear Ψ).intertwiner.exists_iso
      ((conjugationIntertwiner (A := A.carrier) x y).restrict (M := FinBimodCat.regular A) G)
      (Functor.FullyFaithful.ofFullyFaithful (tensorRight x))⟩
  · rintro ⟨x, y, _, _, _, i, _⟩
    let θ : Intertwiner (M := (twisted G hG).carrier) (G ⋙ conjugation x y) x :=
      (conjugationIntertwiner (A := A.carrier) x y).restrict (M := FinBimodCat.regular A) G
    have h := isEquivalence_tensorRight (asIso (η_ x y)).symm (asIso (ε_ x y))
    exact ⟨(θ.trans i.symm (inferInstanceAs (NatTrans.IsMonoidal i.inv))).hom hF, h⟩

end FurtherTheory.OuterTwist
