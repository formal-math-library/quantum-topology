/-
Adjoint morphisms in the category of a fusion theory.
-/
import Canon.Lemmas.FusionTheory.LinearCategory

/-!
# Adjoints in the category of a fusion theory

The conjugate transpose makes `T.Obj` a dagger category: associators, unitors and exchanges are
unitary, and the splitting vectors of a label are orthonormal.

## Main definitions

* `FusionTheory.adjointHom`: the adjoint of a morphism.
-/

open CategoryTheory MonoidalCategory
open scoped Kronecker

universe u

namespace FusionTheory

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The adjoint of a morphism: the conjugate transpose at each label. -/
noncomputable def adjointHom {X Y : T.Obj} (f : X ⟶ Y) : Y ⟶ X :=
  fun a => (f a).conjTranspose

/-- The adjoint of an identity morphism is that identity. -/
theorem adjointHom_id (X : T.Obj) : adjointHom (𝟙 X) = 𝟙 X :=
  funext fun _ => Matrix.conjTranspose_one

/-- Taking adjoints reverses composition. -/
theorem adjointHom_comp {X Y Z : T.Obj} (f : X ⟶ Y) (g : Y ⟶ Z) :
    adjointHom (f ≫ g) = adjointHom g ≫ adjointHom f :=
  funext fun a => Matrix.conjTranspose_mul (f a) (g a)

/-- Taking the adjoint twice gives the morphism back. -/
@[simp] theorem adjointHom_adjointHom {X Y : T.Obj} (f : X ⟶ Y) :
    adjointHom (adjointHom f) = f :=
  funext fun a => Matrix.conjTranspose_conjTranspose (f a)

/-- The adjoint of a product of morphisms is the product of the adjoints. -/
theorem adjointHom_tensorMap {X₁ Y₁ X₂ Y₂ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    adjointHom (tensorMap f g) = tensorMap (adjointHom f) (adjointHom g) :=
  funext fun u => by
    simp only [adjointHom, tensorMap]
    refine (Matrix.blockDiagonal'_conjTranspose _).trans ?_
    simp [Matrix.conjTranspose_kronecker]

/-- The adjoint commutes with whiskering on the left. -/
theorem adjointHom_whiskerLeft (X : T.Obj) {Y Z : T.Obj} (f : Y ⟶ Z) :
    adjointHom (X ◁ f) = X ◁ adjointHom f :=
  (adjointHom_tensorMap (𝟙 X) f).trans (by rw [adjointHom_id]; rfl)

/-- The adjoint commutes with whiskering on the right. -/
theorem adjointHom_whiskerRight {Y Z : T.Obj} (f : Y ⟶ Z) (X : T.Obj) :
    adjointHom (f ▷ X) = adjointHom f ▷ X :=
  (adjointHom_tensorMap f (𝟙 X)).trans (by rw [adjointHom_id]; rfl)

/-- An isomorphism is unitary when its inverse is its adjoint. -/
def IsUnitaryIso {X Y : T.Obj} (e : X ≅ Y) : Prop :=
  adjointHom e.hom = e.inv

/-- A unitary isomorphism followed by its adjoint is the identity. -/
theorem IsUnitaryIso.hom_comp_adjoint {X Y : T.Obj} {e : X ≅ Y} (h : IsUnitaryIso e) :
    e.hom ≫ adjointHom e.hom = 𝟙 X := by
  rw [h, Iso.hom_inv_id]

/-- The inverse of a unitary isomorphism is unitary. -/
theorem IsUnitaryIso.symm {X Y : T.Obj} {e : X ≅ Y} (h : IsUnitaryIso e) :
    IsUnitaryIso e.symm := by
  unfold IsUnitaryIso at h ⊢
  rw [Iso.symm_hom, Iso.symm_inv, ← h, adjointHom_adjointHom]

/-- A composite of unitary isomorphisms is unitary. -/
theorem IsUnitaryIso.trans {X Y Z : T.Obj} {e : X ≅ Y} {e' : Y ≅ Z} (h : IsUnitaryIso e)
    (h' : IsUnitaryIso e') : IsUnitaryIso (e ≪≫ e') := by
  unfold IsUnitaryIso at h h' ⊢
  rw [Iso.trans_hom, adjointHom_comp, h, h', Iso.trans_inv]

/-- Whiskering a unitary isomorphism on the left gives a unitary isomorphism. -/
theorem IsUnitaryIso.whiskerLeft {X Y : T.Obj} {e : X ≅ Y} (h : IsUnitaryIso e) (Z : T.Obj) :
    IsUnitaryIso (whiskerLeftIso Z e) := by
  unfold IsUnitaryIso at h ⊢
  rw [whiskerLeftIso_hom, adjointHom_whiskerLeft, h, whiskerLeftIso_inv]

/-- Whiskering a unitary isomorphism on the right gives a unitary isomorphism. -/
theorem IsUnitaryIso.whiskerRight {X Y : T.Obj} {e : X ≅ Y} (h : IsUnitaryIso e) (Z : T.Obj) :
    IsUnitaryIso (whiskerRightIso e Z) := by
  unfold IsUnitaryIso at h ⊢
  rw [whiskerRightIso_hom, adjointHom_whiskerRight, h, whiskerRightIso_inv]

/-- The associator is a unitary isomorphism. -/
theorem isUnitaryIso_associator (X Y Z : T.Obj) : IsUnitaryIso (α_ X Y Z) :=
  funext fun u => by
    change ((Matrix.spread (treeF T u)).submatrix _ _).conjTranspose = _
    rw [Matrix.conjTranspose_submatrix, Matrix.spread, Matrix.blockDiagonal'_conjTranspose]
    simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    rfl

/-- An isomorphism coming from bijections of the carriers is unitary. -/
theorem isUnitaryIso_isoOfEquiv {X Y : T.Obj} (e : ∀ u, X.carrier u ≃ Y.carrier u) :
    IsUnitaryIso (isoOfEquiv e) :=
  funext fun u => by
    change ((1 : Matrix (Y.carrier u) (Y.carrier u) ℂ).submatrix (e u) id).conjTranspose =
      (1 : Matrix (Y.carrier u) (Y.carrier u) ℂ).submatrix id (e u)
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]

/-- The braiding is unitary. -/
theorem Braiding.isUnitaryIso_braidIso (B : T.Braiding) (X Y : T.Obj) :
    IsUnitaryIso (B.braidIso X Y) := by
  refine funext fun u => Matrix.ext fun ⟨⟨b, a⟩, ⟨y, x⟩, i⟩ ⟨⟨a', b'⟩, ⟨x', y'⟩, i'⟩ => ?_
  refine (congrArg star (exchange_apply B.R x' y' i' x y i)).trans ?_
  refine Eq.trans ?_ (exchange_apply B.clockwise y x i y' x' i').symm
  by_cases h : (a, b) = (a', b')
  · obtain ⟨rfl, rfl⟩ : a = a' ∧ b = b' := by simpa using h
    refine (congrArg star (Matrix.spread_apply_self _ _ _ _ _ _)).trans ?_
    refine Eq.trans ?_ (Matrix.spread_apply_self _ _ _ _ _ _).symm
    by_cases hk : (x', y') = (x, y)
    · rw [if_pos hk, if_pos (show (y, x) = (y', x') from (congrArg Prod.swap hk).symm)]
      rfl
    · rw [if_neg hk, if_neg (fun h => hk (congrArg Prod.swap h).symm : ¬(y, x) = (y', x')),
        star_zero]
  · rw [Matrix.spread_apply_ne _ (Ne.symm h), Matrix.spread_apply_ne _
      fun h' => h (congrArg Prod.swap h'), star_zero]

/-- The splitting vectors of a label are orthonormal. -/
theorem splitting_comp_adjointHom {a b c : M} (i j : T.V a b c) :
    splitting i ≫ adjointHom (splitting j) = (if i = j then (1 : ℂ) else 0) • 𝟙 (simpleObj T c) := by
  refine simpleObj_hom_ext fun k => ?_
  refine (splitting_comp_apply i _ k).trans ?_
  obtain ⟨⟨⟩, _⟩ := k
  refine (congrArg star (splitting_apply j _)).trans ?_
  refine Eq.trans ?_ (((congrArg ((if i = j then (1 : ℂ) else 0) * ·)
    (Matrix.one_apply_eq (gen T c))).trans (mul_one _)).symm)
  by_cases h : i = j
  · subst h
    exact ((congrArg star (if_pos rfl)).trans (star_one ℂ)).trans (if_pos rfl).symm
  · exact ((congrArg star (if_neg fun hk : (⟨(a, b), (gen T a, gen T b), i⟩ :
      (tensor (simpleObj T a) (simpleObj T b)).carrier c) = ⟨(a, b), (gen T a, gen T b), j⟩ =>
        h (Prod.ext_iff.1 (eq_of_heq (Sigma.mk.inj_iff.1 hk).2)).2)).trans
          (star_zero ℂ)).trans (if_neg h).symm

/-- There is no morphism between different simple objects but zero. -/
theorem hom_simpleObj_eq_zero {a b : M} (h : a ≠ b) (f : simpleObj T a ⟶ simpleObj T b) : f = 0 := by
  ext c ⟨_, hc⟩ ⟨_, hc'⟩
  exact absurd (hc.symm.trans hc') h

end FusionTheory
