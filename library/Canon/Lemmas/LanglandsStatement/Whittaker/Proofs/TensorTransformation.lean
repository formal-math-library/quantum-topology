import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.Exchange
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.LanglandsStatement.TensorWith

/-!
# Transformations between tensor products

Tensoring the values of a functor `π` with sheaves `a` and `b` gives two functors.  At an
object `o` with `π o` a unit, every morphism between their values is the component of a
transformation between them: it comes from a morphism `a ⟶ b`, tensoring with a unit being
equivalent to the identity.

See more: Lurie, *Higher algebra*, Remark 2.4.2.6.

## Main results

* `LanglandsStatement.IsTensorWith.areNaturallyEquivalent_lift`: through the tensor product.
* `LanglandsStatement.IsTensorWith.exists_transformation`: the transformations.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

attribute [local instance] TwoCells.homCategoryQCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k}

/-- The fold of a family of pairs of sheaves is the tensor product of its members. -/
theorem areNaturallyEquivalent_fold_lift (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    {T : (Prestack.QCoh Z : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, Prestack.qcohProj Z, hZ⟩ T)
    {A : SSet.{u + 1}} {W : A ⟶ fibre (Prestack.qcohProj Z) (NFin.pt 2)}
    {F G₀ G₁ : (fibre (Prestack.qcohProj Z) (NFin.pt 2) : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hF : IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.fold 2) F)
    (hG₀ : IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 0) G₀)
    (hG₁ : IsAssociatedFunctor (Prestack.qcohProj Z) (NFin.rho 2 1) G₁)
    {P Q : A ⟶ Prestack.QCoh Z} (hP : AreNaturallyEquivalent (W ≫ G₀) P)
    (hQ : AreNaturallyEquivalent (W ≫ G₁) Q) :
    AreNaturallyEquivalent (W ≫ F) (lift P Q ≫ T) := by
  have hp := hZ.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  have : Quasicategory ((Prestack.QCoh Z : SSet.{u + 1}) ⊗ Prestack.QCoh Z) :=
    quasicategory_tensorObj _ _
  obtain ⟨F', G, hF', hG, hFT⟩ := hT
  refine ((hF.areNaturallyEquivalent hp rfl hF').comp_left W).trans ((hFT.comp_left W).trans ?_)
  rw [← Category.assoc W, comp_lift]
  exact AreNaturallyEquivalent.comp_right
    ((((hG 0).areNaturallyEquivalent hp rfl hG₀).comp_left W |>.trans hP).lift_left _ |>.trans
      ((((hG 1).areNaturallyEquivalent hp rfl hG₁).comp_left W |>.trans hQ).lift _)) T

/-- A tensor product with a sheaf is computed by the tensor product of sheaves. -/
theorem IsTensorWith.areNaturallyEquivalent_lift (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    {T : (Prestack.QCoh Z : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, Prestack.qcohProj Z, hZ⟩ T)
    {A : SSet.{u + 1}} {x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} {Q U : A ⟶ Prestack.QCoh Z}
    (h : IsTensorWith x Q U) : AreNaturallyEquivalent U (lift Q (SSet.const x) ≫ T) := by
  have := hZ.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨W, F, G₀, G₁, hF, hG₀, hG₁, h₀, h₁, hU⟩ := h
  exact hU.symm.trans (areNaturallyEquivalent_fold_lift hZ hT hF hG₀ hG₁ h₀ h₁)

/-- Tensoring on the left with a unit does nothing. -/
theorem areNaturallyEquivalent_lift_const_unit (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z))
    {T : (Prestack.QCoh Z : SSet.{u + 1}) ⊗ (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z}
    (hT : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨_, Prestack.qcohProj Z, hZ⟩ T)
    {v : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hv : IsUnitVertex (Prestack.qcohProj Z) v.1) :
    AreNaturallyEquivalent (lift (SSet.const v) (𝟙 _) ≫ T) (𝟙 _) := by
  have hp := hZ.isCoCartesianFibration
  have := hp.1
  have : Quasicategory (Prestack.QCoh Z : SSet.{u + 1}) :=
    quasicategory_fibre (Prestack.qcohProj Z) _
  obtain ⟨F, G, hF, hG, -⟩ := id hT
  obtain ⟨W, hW⟩ := hZ.exists_family_of_members (G := G) hG
    ![(SSet.const v : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z), 𝟙 _]
  exact (areNaturallyEquivalent_fold_lift hZ hT hF (hG 0) (hG 1) (hW 0) (hW 1)).symm.trans
    (hZ.areNaturallyEquivalent_fold_unit_left hF (hG 0) (hG 1) hv (hW 0) (hW 1))

/-- Conjugation by two isomorphisms cancels. -/
private theorem conj_cancel {V : Type*} [Category* V] {w x y z : V} (f : w ⟶ x) (g : y ⟶ z)
    [IsIso f] [IsIso g] (φ : w ⟶ z) : f ≫ (inv f ≫ φ ≫ inv g) ≫ g = φ := by simp

/-- **At a unit value every morphism between two tensor products is the component of a
transformation.** -/
theorem IsTensorWith.exists_transformation [Quasicategory (Prestack.QCoh Z : SSet.{u + 1})]
    (hZ : IsSymmetricMonoidal (Prestack.qcohProj Z)) {P : SSet.QCat.{u + 1}}
    {π : P.obj ⟶ Prestack.QCoh Z} {a b : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {F G : P ⟶ ⟨(Prestack.QCoh Z : SSet.{u + 1}), ‹_›⟩}
    (hF : IsTensorWith a π F.hom) (hG : IsTensorWith b π G.hom) {o : P.obj _⦋0⦌}
    (ho : IsUnitVertex (Prestack.qcohProj Z) (π.app _ o).1)
    (φ : HomotopyCategory.mk (V := (truncation 2).obj (Prestack.QCoh Z : SSet.{u + 1}))
      (F.hom.app _ o) ⟶ HomotopyCategory.mk (G.hom.app _ o)) :
    ∃ (θ : P.obj ⊗ Δ[1] ⟶ Prestack.QCoh Z) (θ₀ : ι₀ ≫ θ = F.hom) (θ₁ : ι₁ ≫ θ = G.hom),
      HoCat.component θ θ₀ θ₁ o = φ := by
  let D : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z : SSet.{u + 1}), ‹_›⟩
  let C : SymmetricMonoidalInfinityCategory.{u + 1} := ⟨_, Prestack.qcohProj Z, hZ⟩
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := ‹_›
  obtain ⟨T, hT⟩ := InfinityCat.Operators.exists_tensorProduct C
  let M : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌ → (P ⟶ D) := fun x =>
    ObjectProperty.homMk (lift π (SSet.const x) ≫ T)
  obtain ⟨n, n₀, n₁, hn⟩ := hF.areNaturallyEquivalent_lift hZ hT
  obtain ⟨m, m₀, m₁, hm⟩ := (hG.areNaturallyEquivalent_lift hZ hT).symm
  have : IsIso (HoCat.component (f := F) (g := M a) n n₀ n₁ o) :=
    (TwoCells.isInvertibleTransformation_iff_isIso (f := F) (g := M a) n n₀ n₁).1 hn o
  have : IsIso (HoCat.component (f := M b) (g := G) m m₀ m₁ o) :=
    (TwoCells.isInvertibleTransformation_iff_isIso (f := M b) (g := G) m m₀ m₁).1 hm o
  let U : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ Prestack.QCoh Z :=
    lift (SSet.const (π.app _ o)) (𝟙 _) ≫ T
  obtain ⟨η⟩ := (areNaturallyEquivalent_lift_const_unit hZ hT ho).nonempty_iso_hoFunctor
  let U' : D ⟶ D := ObjectProperty.homMk U
  have hU : ∀ x, (M x).hom.app _ o = U'.hom.app _ x := fun x =>
    congrArg (T.app (op ⦋0⦌))
      (Prod.ext (SSet.const_app_vertex (π.app _ o) x).symm (SSet.const_app_vertex x o))
  have hUo : ∀ x, HomotopyCategory.mk (V := (truncation 2).obj D.obj) ((M x).hom.app _ o) =
      (HoCat.functor U').obj (HomotopyCategory.mk x) := fun x =>
    congrArg (HomotopyCategory.mk (V := (truncation 2).obj D.obj)) (hU x)
  have hid : (hoFunctor.map (𝟙 D.obj)).toFunctor.Full := by
    rw [CategoryTheory.Functor.map_id]
    exact inferInstanceAs (𝟭 (hoFunctor.obj D.obj)).Full
  have : (HoCat.functor U').Full :=
    @Functor.Full.of_iso _ _ _ _ _ _ hid η.symm
  obtain ⟨ε, hε⟩ := (HoCat.functor U').map_surjective
    (X := HomotopyCategory.mk (V := (truncation 2).obj D.obj) a) (Y := HomotopyCategory.mk b)
    (eqToHom (hUo a).symm ≫ inv (HoCat.component (f := F) (g := M a) n n₀ n₁ o) ≫ φ ≫
      inv (HoCat.component (f := M b) (g := G) m m₀ m₁ o) ≫ eqToHom (hUo b))
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq ε
  let θ : P.obj ⊗ Δ[1] ⟶ Prestack.QCoh Z :=
    lift (fst _ _ ≫ π) (snd _ _ ≫ SSet.yonedaEquiv.symm e.edge) ≫ T
  have θ₀ : ι₀ ≫ θ = (M a).hom := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) ?_)
    rw [comp_lift, ← Category.assoc ι₀, ι₀_fst, Category.id_comp, ← Category.assoc ι₀,
      SSet.ι₀_snd, const_comp, yonedaEquiv_symm_app_vertex_zero, e.src_eq]
  have θ₁ : ι₁ ≫ θ = (M b).hom := by
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) ?_)
    rw [comp_lift, ← Category.assoc ι₁, ι₁_fst, Category.id_comp, ← Category.assoc ι₁,
      SSet.ι₁_snd, const_comp, yonedaEquiv_symm_app_vertex_one, e.tgt_eq]
  let t : F ⟶ G := TwoCells.twoCell (f := F) (g := M a) n n₀ n₁ ≫
    TwoCells.twoCell (f := M a) (g := M b) θ θ₀ θ₁ ≫ TwoCells.twoCell (f := M b) (g := G) m m₀ m₁
  refine ⟨TwoCells.homotopyOf t, TwoCells.ι₀_homotopyOf t, TwoCells.ι₁_homotopyOf t, ?_⟩
  change (TwoCells.toHo.map t).app (HomotopyCategory.mk o) = φ
  refine (TwoCells.toHo_comp_app _ _ _).trans ?_
  refine (congrArg₂ (· ≫ ·) (TwoCells.toHo_twoCell_app (f := F) (g := M a) n n₀ n₁ o)
    ((TwoCells.toHo_comp_app _ _ _).trans (congrArg₂ (· ≫ ·)
      (TwoCells.toHo_twoCell_app (f := M a) (g := M b) θ θ₀ θ₁ o) (TwoCells.toHo_twoCell_app (f := M b) (g := G) m m₀ m₁ o)))).trans ?_
  have hcomp : lift (SSet.const o) (𝟙 Δ[1]) ≫ θ = SSet.yonedaEquiv.symm e.edge ≫ U := by
    simp [θ, U, comp_lift_assoc, const_comp, comp_const]
  have key : ∀ {p q p' q' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (d : Edge p q) (d' : Edge p' q')
      (hp : p = p') (hq : q = q'), d.edge = d'.edge →
      (HomotopyCategory.homMk d.toTruncated :
        HomotopyCategory.mk (V := (truncation 2).obj D.obj) p ⟶ HomotopyCategory.mk q) =
      eqToHom (congrArg _ hp) ≫ HomotopyCategory.homMk d'.toTruncated ≫
        eqToHom (congrArg _ hq.symm) := by
    rintro p q _ _ d d' rfl rfl h
    obtain rfl := Edge.ext h
    simp
  have hθ : HoCat.component (f := M a) (g := M b) θ θ₀ θ₁ o =
      eqToHom (hUo a) ≫ (HoCat.functor U').map (HomotopyCategory.homMk e.toTruncated) ≫
        eqToHom (hUo b).symm :=
    key (TwoCells.componentEdge (f := M a) (g := M b) θ θ₀ θ₁ o) (e.map U'.hom) (hU a) (hU b)
      ((congrArg SSet.yonedaEquiv hcomp).trans ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (U.app _) (Equiv.apply_symm_apply _ _))))
  rw [hθ, hε]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans, Category.comp_id]
  exact conj_cancel (HoCat.component (f := F) (g := M a) n n₀ n₁ o)
    (HoCat.component (f := M b) (g := G) m m₀ m₁ o) φ

end LanglandsStatement

end
