import Canon.Lemmas.FurtherProofs.EmergentFermions.DijkgraafWitten.Frame
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.TwoUnitors

/-!
# Points of 1-morphisms in a delooping

A point of a 1-morphism of a delooping is a map from the unit to its object. Points have products,
and the structure cells of the bicategory permute these. 2-morphisms push points. If a 1-morphism is
a sum of copies of the unit, then 2-morphisms out of it are determined by what they do to the points
of the copies. In the delooping of a fermion, points have tensor products.

## Main definitions

* `FurtherProofs.EmergentFermions.StepDelooping.Point`: the points of a 1-morphism.
* `FurtherProofs.EmergentFermions.StepDelooping.Point.push`: their images under a 2-morphism.
* `FurtherProofs.EmergentFermions.StepDelooping.Point.Spans`: the points of a sum of copies.
* `FurtherProofs.EmergentFermions.FermionDelooping.tensorPoint`: the tensor product of points.
-/

universe w v u

open CategoryTheory Limits
open scoped CategoryTheory.Prod Bicategory

noncomputable section

namespace FurtherProofs.EmergentFermions.StepDelooping

section Basic

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {K : Type w} [Monoid K]
  {R : StepRelation M K} {A B C D : StepDelooping R}

open MonoidalCategory in
/-- The points of a 1-morphism. -/
def Point (f : A ⟶ B) : Type v := 𝟙_ M ⟶ Hom.obj f

namespace Point

variable {f f' g : A ⟶ B} {h h' : B ⟶ C} {l : C ⟶ D}

/-- The image of a point under a 2-morphism. -/
def push (x : Point f) (η : f ⟶ g) : Point g := CategoryStruct.comp (obj := M) x η

open MonoidalCategory in
/-- The point of an identity. -/
def one (A : StepDelooping R) : Point (𝟙 A) := 𝟙 (𝟙_ M)

/-- The product of two points. -/
def mul (x : Point f) (y : Point h) : Point (f ≫ h) := pointMul x y

variable (x : Point f) (y : Point h) (z : Point l)

@[simp] theorem push_id : x.push (𝟙 f) = x := Category.comp_id (obj := M) x

@[simp] theorem push_comp (η : f ⟶ f') (θ : f' ⟶ g) : x.push (η ≫ θ) = (x.push η).push θ :=
  (Category.assoc (obj := M) x η θ).symm

theorem push_inv {x : Point f} {y : Point g} {e : f ≅ g} (h : x.push e.hom = y) :
    y.push e.inv = x := by
  rw [← h, ← push_comp, e.hom_inv_id, push_id]

@[simp] theorem push_whiskerLeft (η : h ⟶ h') : (x.mul y).push (f ◁ η) = x.mul (y.push η) :=
  pointMul_whiskerLeft x y η

@[simp] theorem push_whiskerRight (η : f ⟶ f') : (x.mul y).push (η ▷ h) = (x.push η).mul y :=
  pointMul_whiskerRight x y η

@[simp] theorem push_associator : ((x.mul y).mul z).push (α_ f h l).hom = x.mul (y.mul z) :=
  pointMul_associator x y z

@[simp] theorem push_associator_inv : (x.mul (y.mul z)).push (α_ f h l).inv = (x.mul y).mul z :=
  pointMul_associator_inv x y z

@[simp] theorem push_leftUnitor : ((one A).mul x).push (λ_ f).hom = x := pointMul_leftUnitor x

@[simp] theorem push_leftUnitor_inv : x.push (λ_ f).inv = (one A).mul x := comp_leftUnitor_inv x

@[simp] theorem push_rightUnitor : (x.mul (one B)).push (ρ_ f).hom = x := pointMul_rightUnitor x

@[simp] theorem push_rightUnitor_inv : x.push (ρ_ f).inv = x.mul (one B) := comp_rightUnitor_inv x

section Linear

variable [Preadditive M] {ι : Type} [Fintype ι] (r : ℂ)

open MonoidalCategory in
instance : AddCommGroup (Point f) := inferInstanceAs (AddCommGroup (𝟙_ M ⟶ Hom.obj f))

open MonoidalCategory in
instance [Linear ℂ M] : Module ℂ (Point f) := inferInstanceAs (Module ℂ (𝟙_ M ⟶ Hom.obj f))

theorem sum_push (x : ι → Point f) (η : f ⟶ g) : (∑ i, x i).push η = ∑ i, (x i).push η :=
  Preadditive.sum_comp (C := M) _ x η

theorem smul_push [Linear ℂ M] (η : f ⟶ g) : (r • x).push η = r • x.push η :=
  Linear.smul_comp (C := M) _ _ _ r x η

theorem push_add (η θ : f ⟶ g) : x.push (η + θ) = x.push η + x.push θ :=
  Preadditive.comp_add (C := M) _ _ _ x η θ

theorem push_smul [Linear ℂ M] (η : f ⟶ g) : x.push (r • η) = r • x.push η :=
  Linear.comp_smul (C := M) _ _ _ x r η

variable [MonoidalPreadditive M]

theorem mul_sum (y : ι → Point h) : x.mul (∑ i, y i) = ∑ i, x.mul (y i) := pointMul_sum _ x y

theorem sum_mul (x : ι → Point f) : mul (∑ i, x i) y = ∑ i, (x i).mul y := sum_pointMul _ x y

variable [Linear ℂ M] [MonoidalLinear ℂ M]

theorem smul_mul : mul (r • x) y = r • x.mul y := smul_pointMul r x y

theorem mul_smul : x.mul (r • y) = r • x.mul y := pointMul_smul r x y

end Linear

/-- A family of points that presents the 1-morphism as a sum of copies of the unit. -/
def Spans [Preadditive M] {ι : Type} [Fintype ι] (x : ι → Point f) : Prop :=
  ∃ a : Frame (Hom.obj f) ι, a.pt = x

namespace Spans

variable [Preadditive M] {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → Point f} {y : κ → Point h}

/-- 2-morphisms are determined on a family of points that spans. -/
theorem hom_ext (hx : Spans x) {η θ : f ⟶ g} (h : ∀ i, (x i).push η = (x i).push θ) : η = θ := by
  obtain ⟨a, rfl⟩ := hx
  exact a.hom_ext h

theorem one (A : StepDelooping R) : Spans fun _ : Unit => Point.one A := ⟨.ofIso (Iso.refl _), rfl⟩

theorem mul [MonoidalPreadditive M] (hx : Spans x) (hy : Spans y) :
    Spans fun i : ι × κ => (x i.1).mul (y i.2) := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  exact ⟨a.tensor b, rfl⟩

end Spans

end Point

end Basic

end StepDelooping

open StepDelooping StepDelooping.Point

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}

open MonoidalCategory in
theorem cross_point (P : LineCrossing F) {b a' a : ZMod 2} {X : M} (h : F.Carries b X a' a)
    (ha' : a' = 0) (ha : a = 0) (x : 𝟙_ M ⟶ X) :
    pointMul x (F.unitIso ha').hom ≫ (P.cross b X h).hom = pointMul (F.unitIso ha).hom x := by
  subst ha' ha
  have h' : F.Carries b (𝟙_ M) 0 0 := .inr ⟨0, F.hasCharge_unit, by simp⟩
  have e := P.cross_natural x h' h
  rw [P.cross_unit, Slides] at e
  have e' : pointMul x (F.unitIso rfl).hom =
      pointMul (𝟙 (𝟙_ M)) (F.unitIso rfl).hom ≫ x ▷ F.line 0 := by simp
  rw [e', Category.assoc, e]
  simp

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

namespace FermionDelooping

variable (P : LineCrossing F) (x : AssociatorCochain c)
  {A B C A' B' C' A'' B'' : FermionDelooping F c} {f f' : A ⟶ A'} {g g' : B ⟶ B'} {h : C ⟶ C'}

open MonoidalCategory in
theorem assocSquare_point (f : Hom A A') (g : Hom B B') (h : Hom C C') (p : 𝟙_ M ⟶ f.obj)
    (q : 𝟙_ M ⟶ g.obj) (r : 𝟙_ M ⟶ h.obj) (h₀ : x.charge A.elt B.elt C.elt = 0)
    (h₁ : x.charge A'.elt B'.elt C'.elt = 0) :
    pointMul (pointMul (pointMul p q) r) (F.unitIso h₁).hom ≫ (assocSquare P x f g h).hom =
      pointMul (F.unitIso h₀).hom (pointMul p (pointMul q r)) := by
  by_cases hz : IsZero ((f.obj ⊗ g.obj) ⊗ h.obj)
  · exact (isZero_tensor_right _
      (hz.of_iso (MonoidalCategory.associator _ _ _).symm)).eq_of_tgt _ _
  rw [assocSquare_of_not_isZero P x f g h hz]
  simp [cross_point _ _ h₁ h₀]

/-- The tensor product of two 2-morphisms. -/
def tensorCell (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorAssociator P x).tensorHom f g ⟶ (tensorAssociator P x).tensorHom f' g' :=
  (tensorAssociator P x).tensor.map₂ (η ×ₘ θ)

/-- The tensor product of two points. -/
def tensorPoint (p : Point f) (q : Point g) : Point ((tensorAssociator P x).tensorHom f g) :=
  pointMul p q

theorem spans_tensorPoint {ι κ : Type} [Fintype ι] [Fintype κ] {y : ι → Point f} {z : κ → Point g}
    (hy : Spans y) (hz : Spans z) :
    Spans fun i : ι × κ => tensorPoint P x (y i.1) (z i.2) := by
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  exact ⟨a.tensor b, rfl⟩

/-- The point of a component of the associator with charge zero. -/
def assocPoint (h : x.charge A.elt B.elt C.elt = 0) :
    Point ((tensorAssociator P x).assocApp A B C) :=
  (F.unitIso h).hom

variable (p : Point f) (q : Point g) (r : Point h)

@[simp] theorem push_tensorCell (η : f ⟶ f') (θ : g ⟶ g') :
    (tensorPoint P x p q).push (tensorCell P x η θ) = tensorPoint P x (p.push η) (q.push θ) :=
  pointMul_tensorHom p q η θ

@[simp] theorem push_tensorHomIso (η : f ≅ f') (θ : g ≅ g') :
    (tensorPoint P x p q).push ((tensorAssociator P x).tensorHomIso η θ).hom =
      tensorPoint P x (p.push η.hom) (q.push θ.hom) :=
  pointMul_tensorHom p q η.hom θ.hom

@[simp] theorem push_tensorIdIso :
    (tensorPoint P x (one A) (one B)).push ((tensorAssociator P x).tensorIdIso A B).hom =
      one ((tensorAssociator P x).tensorObj A B) :=
  pointMul_leftUnitor _

theorem tensorPoint_sum {ι : Type} [Fintype ι] (q : ι → Point g) :
    tensorPoint P x p (∑ i, q i) = ∑ i, tensorPoint P x p (q i) := pointMul_sum _ p q

theorem sum_tensorPoint {ι : Type} [Fintype ι] (p : ι → Point f) :
    tensorPoint P x (∑ i, p i) q = ∑ i, tensorPoint P x (p i) q := sum_pointMul _ p q

theorem tensorPoint_smul (z : ℂ) :
    tensorPoint P x p (z • q) = z • tensorPoint P x p q := pointMul_smul z p q

theorem smul_tensorPoint (z : ℂ) :
    tensorPoint P x (z • p) q = z • tensorPoint P x p q := smul_pointMul z p q

theorem push_mapComp {k : A' ⟶ A''} {l : B' ⟶ B''} (p' : Point k) (q' : Point l) :
    (tensorPoint P x (p.mul p') (q.mul q')).push
        ((tensorAssociator P x).tensor.mapComp (f ×ₘ g) (k ×ₘ l)).hom =
      (tensorPoint P x p q).mul (tensorPoint P x p' q') :=
  pointMul_tensorμ p p' q q'

@[simp] theorem push_tensorator {k : A' ⟶ A''} {l : B' ⟶ B''} (p' : Point k) (q' : Point l) :
    ((tensorPoint P x p q).mul (tensorPoint P x p' q')).push
        (Bicategory.tensorator (tensorAssociator P x).tensor f k g l).hom =
      tensorPoint P x (p.mul p') (q.mul q') :=
  push_inv (push_mapComp P x p q p' q')

@[simp] theorem push_tensorator_inv {k : A' ⟶ A''} {l : B' ⟶ B''} (p' : Point k) (q' : Point l) :
    (tensorPoint P x (p.mul p') (q.mul q')).push
        (Bicategory.tensorator (tensorAssociator P x).tensor f k g l).inv =
      (tensorPoint P x p q).mul (tensorPoint P x p' q') :=
  push_mapComp P x p q p' q'

theorem push_assocNat (h₀ : x.charge A.elt B.elt C.elt = 0)
    (h₁ : x.charge A'.elt B'.elt C'.elt = 0) :
    ((tensorPoint P x (tensorPoint P x p q) r).mul (assocPoint P x h₁)).push
        ((tensorAssociator P x).assocNat f g h).hom =
      (assocPoint P x h₀).mul (tensorPoint P x p (tensorPoint P x q r)) :=
  assocSquare_point P x f g h p q r h₀ h₁

end FermionDelooping

end FurtherProofs.EmergentFermions

end
