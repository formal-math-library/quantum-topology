/-
Small super vector spaces with labels.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.FiniteEssentiallySmall
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.SuperModels
import Canon.Lemmas.TensorCat.Finite.Morita
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall

/-!
# Small super vector spaces with labels

Small super vector spaces with labels in a set `L` form a category equivalent to `sVect`.  A map of
labels `a` and a sign `χ l` for every label `l` give an equivalence over `sVect`, which multiplies a
morphism from the label `l` to the label `m` by `χ l / χ m`.  This is strictly functorial in `a` and
`χ`, and a constant sign gives the identity functor: for the sign `-1` it is the parity.

## Main definitions

* `FurtherProofs.MultifusionClassification.Labelled k L`: the category.
* `FurtherProofs.MultifusionClassification.labelled k l`: the braided fusion category over `sVect`
  identified by the label `l`.
* `FurtherProofs.MultifusionClassification.relabelHom k a χ l l'`: the equivalence over `sVect`.

## Main results

* `FurtherProofs.MultifusionClassification.relabelHom_comp`: composites.
* `FurtherProofs.MultifusionClassification.relabelHom_parity`: the parity.
-/

universe u

open CategoryTheory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

/-! ### Signs -/

/-- The action of a sign on super vector spaces. -/
noncomputable abbrev signHom (s : Multiplicative (ZMod 2)) (X : (SuperVec k).1) : X ⟶ X :=
  (parity k).toIdInvolution.pow ⟨s⟩ X

theorem signHom_one (X : (SuperVec k).1) : signHom k 1 X = 𝟙 X :=
  (parity k).toIdInvolution.pow_one X

theorem signHom_neg (X : (SuperVec k).1) :
    signHom k (Multiplicative.ofAdd 1) X = (parity k).toIdInvolution.app X :=
  if_neg fun h => absurd (congrArg ULift.down h) (by decide)

theorem signHom_comp (s t : Multiplicative (ZMod 2)) (X : (SuperVec k).1) :
    signHom k s X ≫ signHom k t X = signHom k (s * t) X := by
  rw [mul_comm]
  exact ((parity k).toIdInvolution.pow_mul ⟨t⟩ ⟨s⟩ X).symm

@[reassoc]
theorem signHom_naturality (s : Multiplicative (ZMod 2)) {X Y : (SuperVec k).1} (f : X ⟶ Y) :
    f ≫ signHom k s Y = signHom k s X ≫ f :=
  (parity k).toIdInvolution.pow_naturality ⟨s⟩ f

/-- The action of a sign as an isomorphism. -/
noncomputable def signIso (s : Multiplicative (ZMod 2)) (X : (SuperVec k).1) : X ≅ X where
  hom := signHom k s X
  inv := signHom k s⁻¹ X
  hom_inv_id := by rw [signHom_comp, mul_inv_cancel, signHom_one]
  inv_hom_id := by rw [signHom_comp, inv_mul_cancel, signHom_one]

/-! ### Labels -/

instance : EssentiallySmall.{u} (SuperVec k).1 :=
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  essentiallySmall_of_isFiniteAbelian k _

/-- Small super vector spaces with labels in `L`. -/
abbrev Labelled (L : Type u) : Type u :=
  InducedCategory (SuperVec k).1 fun x : SmallModel.{u} (SuperVec k).1 × L =>
    (equivSmallModel.{u} (SuperVec k).1).inverse.obj x.1

variable {L L' L'' : Type u}

/-- Super vector spaces with the label `l`. -/
noncomputable def label (l : L) : (SuperVec k).1 ⥤ Labelled k L where
  obj X := ((equivSmallModel.{u} (SuperVec k).1).functor.obj X, l)
  map {X Y} f := InducedCategory.homMk (((equivSmallModel.{u} (SuperVec k).1).unitIso.app X).inv ≫
    f ≫ ((equivSmallModel.{u} (SuperVec k).1).unitIso.app Y).hom)

instance (l : L) : (label k l).Additive where
  map_add := InducedCategory.hom_ext (by
    simp [label]
    rfl)

instance (l : L) : (label k l).Linear k where
  map_smul _ _ := InducedCategory.hom_ext (by
    simp [label]
    rfl)

instance (l : L) : (label k l).IsEquivalence where
  faithful := ⟨fun h => (Iso.cancel_iso_hom_right _ _ _).1 ((Iso.cancel_iso_inv_left _ _ _).1
    (congrArg InducedCategory.Hom.hom h))⟩
  full := ⟨fun {X Y} f => ⟨((equivSmallModel.{u} (SuperVec k).1).unitIso.app X).hom ≫ f.hom ≫
    ((equivSmallModel.{u} (SuperVec k).1).unitIso.app Y).inv, InducedCategory.hom_ext (by
      simp [label])⟩⟩
  essSurj := ⟨fun x => ⟨(equivSmallModel.{u} (SuperVec k).1).inverse.obj x.1,
    ⟨InducedCategory.isoMk ((equivSmallModel.{u} (SuperVec k).1).unitIso.symm.app _)⟩⟩⟩

/-- The functor of a map of labels `a` and a sign for every label. -/
noncomputable def relabel (a : L → L') (χ : L → Multiplicative (ZMod 2)) :
    Labelled k L ⥤ Labelled k L' where
  obj x := (x.1, a x.2)
  map {x y} f := InducedCategory.homMk (f.hom ≫ signHom k (χ x.2 / χ y.2) _)
  map_id _ := InducedCategory.hom_ext (by
    rw [div_self']
    exact (Category.id_comp _).trans (signHom_one k _))
  map_comp {x y z} f g := InducedCategory.hom_ext (by
    rw [← div_mul_div_cancel (χ x.2) (χ y.2) (χ z.2), ← signHom_comp]
    refine (Category.assoc f.hom g.hom _).trans (Eq.trans ?_ (Category.assoc f.hom _ _).symm)
    exact congrArg (f.hom ≫ ·) (signHom_naturality_assoc k _ g.hom _))

theorem relabel_id (s : Multiplicative (ZMod 2)) :
    relabel k (id : L → L) (fun _ => s) = 𝟭 (Labelled k L) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => InducedCategory.hom_ext (by
    change f.hom ≫ signHom k (s / s) _ = 𝟙 _ ≫ f.hom ≫ 𝟙 _
    rw [div_self', signHom_one, Category.id_comp])

theorem relabel_comp (a : L → L') (χ : L → Multiplicative (ZMod 2)) (b : L' → L'')
    (ψ : L' → Multiplicative (ZMod 2)) :
    relabel k a χ ⋙ relabel k b ψ = relabel k (fun l => b (a l)) fun l => χ l * ψ (a l) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => InducedCategory.hom_ext (by
    change (f.hom ≫ signHom k _ _) ≫ signHom k _ _ = 𝟙 _ ≫ (f.hom ≫ signHom k _ _) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, Category.assoc, signHom_comp, mul_div_mul_comm]
    rfl)

/-- The sign of the label `l` compares the images of super vector spaces with this label to super
vector spaces with the label `l'`. -/
noncomputable def relabelIso (a : L → L') (χ : L → Multiplicative (ZMod 2)) (l : L) (l' : L') :
    label k l ⋙ relabel k a χ ≅ label k l' :=
  NatIso.ofComponents (fun _ => InducedCategory.isoMk (signIso k (χ l) _)) fun f =>
    InducedCategory.hom_ext (by
      change (((label k l).map f).hom ≫ signHom k (χ l / χ l) _) ≫ signHom k (χ l) _ =
        signHom k (χ l) _ ≫ ((label k l).map f).hom
      rw [div_self', signHom_one, Category.comp_id, signHom_naturality])

/-! ### Equivalences over `sVect` -/

/-- Small super vector spaces with labels, identified with `sVect` by the label `l`. -/
noncomputable def labelled (l : L) : SVectNondegenerate k := superModel (label k l)

instance (l : L) : (labelled k l).embedding.IsEquivalence :=
  inferInstanceAs (label k l).IsEquivalence

/-- The equivalence over `sVect` of a map of labels and a sign for every label. -/
noncomputable def relabelHom (a : L → L') (χ : L → Multiplicative (ZMod 2)) (l : L) (l' : L') :
    labelled k l ⟶ labelled k l' :=
  superHom (A := labelled k l) (B := labelled k l') (relabel k a χ) (relabelIso k a χ l l')

theorem relabelHom_id (l : L) : relabelHom k id (fun _ => 1) l l = 𝟙 (labelled k l) :=
  superHom_ext (relabel_id k 1) fun _ => heq_of_eq (InducedCategory.hom_ext (signHom_one k _))

theorem relabelHom_comp (a : L → L') (χ : L → Multiplicative (ZMod 2)) (l : L) (l' : L')
    (b : L' → L'') (ψ : L' → Multiplicative (ZMod 2)) (l'' : L'') :
    relabelHom k a χ l l' ≫ relabelHom k b ψ l' l'' =
      relabelHom k (fun l => b (a l)) (fun l => χ l * ψ (a l)) l l'' := by
  refine superHom_ext (relabel_comp k a χ b ψ) fun e => heq_of_eq (InducedCategory.hom_ext ?_)
  refine (congrArg InducedCategory.Hom.hom (SVectNondegenerate.Hom.comp_iso _ _ e)).trans ?_
  change (signHom k (χ l) _ ≫ signHom k (ψ (a l) / ψ l') _) ≫ signHom k (ψ l') _ =
    signHom k (χ l * ψ (a l)) _
  rw [signHom_comp, signHom_comp, mul_assoc, div_mul_cancel]

/-- The constant sign `-1` gives the parity. -/
theorem relabelHom_parity (l : L) : relabelHom k id (fun _ => Multiplicative.ofAdd 1) l l =
    SVectNondegenerate.parityAction.app (labelled k l) := by
  refine superHom_ext (relabel_id k _) fun e => heq_of_eq (InducedCategory.hom_ext ?_)
  refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
    (SVectNondegenerate.twist_app (labelled k l) e)).symm
  refine (signHom_neg k _).trans (((Iso.inv_comp_eq _).2 ?_).symm)
  exact ((parity k).toIdInvolution.naturality _).symm

end FurtherProofs.MultifusionClassification
