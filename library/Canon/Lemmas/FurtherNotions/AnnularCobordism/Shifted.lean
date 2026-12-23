/-
Curves with grading shifts.
-/
import Canon.Bicategory.Shifted
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Category
import Canon.Lemmas.FurtherNotions.AnnularCobordism.Degree

/-!
# The graded Bar-Natan category with grading shifts

The morphisms of the Bar-Natan category of an open subset of the plane are graded.  The curves with
a formal grading shift and the morphisms that preserve the degree form a linear category with an
action of the shifts.  A functor to the Bar-Natan category that respects the degrees gives a functor
between the categories with shifts.

## Main definitions

* `FurtherNotions.AnnularCobordism.ShiftedCurve`: the curves with shifts.
* `FurtherNotions.AnnularCobordism.ShiftedCurve.translation`: the shifts.
* `FurtherNotions.AnnularCobordism.ShiftedCurve.ofGraded`: the functor.
-/

open Set TopologicalSpace CategoryTheory

noncomputable section

namespace FurtherNotions.AnnularCobordism

open DottedSurface

/-- The curves in `M` with a grading shift; `⟨C, t⟩` stands for `q^t C`. -/
@[ext]
structure ShiftedCurve (k : Type*) (M : Opens ℂ) where
  /-- The curve. -/
  curve : Curve M
  /-- The shift. -/
  shift : ℤ

namespace ShiftedCurve

variable {M : Opens ℂ} {k : Type*} [CommRing k]

/-- The morphisms from `q^t C` to `q^s D` are the morphisms from `C` to `D` of degree `t - s`. -/
instance : Category (ShiftedCurve k M) where
  Hom X Y := degreePart k X.curve Y.curve (X.shift - Y.shift)
  id X := ⟨cls k (cylinder X.curve), by simpa using cls_mem_degreePart (k := k) (cylinder X.curve)⟩
  comp f g := ⟨comp _ _ _ f.1 g.1, by simpa using comp_mem_degreePart f.2 g.2⟩
  id_comp f := Subtype.ext (Category.id_comp (X := (⟨_⟩ : BarNatan k M)) (Y := ⟨_⟩) f.1)
  comp_id f := Subtype.ext (Category.comp_id (X := (⟨_⟩ : BarNatan k M)) (Y := ⟨_⟩) f.1)
  assoc f g h := Subtype.ext (comp_assoc f.1 g.1 h.1)

instance : Preadditive (ShiftedCurve k M) where
  homGroup X Y := inferInstanceAs (AddCommGroup (degreePart k X.curve Y.curve (X.shift - Y.shift)))
  add_comp X Y Z f f' g :=
    Subtype.ext (LinearMap.map_add₂ (comp (k := k) X.curve Y.curve Z.curve) f.1 f'.1 g.1)
  comp_add X Y Z f g g' :=
    Subtype.ext ((comp (k := k) X.curve Y.curve Z.curve f.1).map_add g.1 g'.1)

instance : Linear k (ShiftedCurve k M) where
  homModule X Y := inferInstanceAs (Module k (degreePart k X.curve Y.curve (X.shift - Y.shift)))
  smul_comp X Y Z a f g :=
    Subtype.ext (LinearMap.map_smul₂ (comp (k := k) X.curve Y.curve Z.curve) a f.1 g.1)
  comp_smul X Y Z f a g :=
    Subtype.ext ((comp (k := k) X.curve Y.curve Z.curve f.1).map_smul a g.1)

/-- The morphism of a dotted surface. -/
def ofSurface {C D : Curve M} (W : DottedSurface C D) {t s : ℤ} (h : W.degree = t - s) :
    (⟨C, t⟩ : ShiftedCurve k M) ⟶ ⟨D, s⟩ :=
  ⟨cls k W, h ▸ cls_mem_degreePart W⟩

/-- The shift `q^t C ↦ q^(t + s) C`. -/
def translation (s : ℤ) : ShiftedCurve k M ⥤ ShiftedCurve k M where
  obj X := ⟨X.curve, X.shift + s⟩
  map f := ⟨f.1, by simp⟩

instance (s : ℤ) : (translation (k := k) (M := M) s).Additive := ⟨Subtype.ext rfl⟩

section Functor

open Bicategory

variable {B : Type*} [Bicategory B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B] {a b : Shifted B}

/-- A functor to the Bar-Natan category that respects the degrees, on the objects with grading
shifts. -/
def ofGraded (Φ : (a.as ⟶ b.as) ⥤ BarNatan k M)
    (hΦ : ∀ {f g : a.as ⟶ b.as} {d : ℤ} {η : f ⟶ g}, η ∈ Grading.deg f g d →
      Φ.map η ∈ degreePart k (Φ.obj f).curve (Φ.obj g).curve d) :
    Shifted.Hom a b ⥤ ShiftedCurve k M where
  obj X := ⟨(Φ.obj X.1).curve, X.2⟩
  map η := ⟨Φ.map η.1, hΦ η.2⟩
  map_id X := Subtype.ext (Φ.map_id X.1)
  map_comp η θ := Subtype.ext (Φ.map_comp η.1 θ.1)

variable {Φ : (a.as ⟶ b.as) ⥤ BarNatan k M}
  {hΦ : ∀ {f g : a.as ⟶ b.as} {d : ℤ} {η : f ⟶ g}, η ∈ Grading.deg f g d →
    Φ.map η ∈ degreePart k (Φ.obj f).curve (Φ.obj g).curve d}

instance [Φ.Additive] : (ofGraded Φ hΦ).Additive := ⟨Subtype.ext Φ.map_add⟩

/-- The functor on formal sums commutes with the shifts. -/
def translationIso [Φ.Additive] (s : ℤ) :
    (Shifted.translation a b s).mapMat_ ⋙ (ofGraded Φ hΦ).mapMat_ ≅
      (ofGraded Φ hΦ).mapMat_ ⋙ (translation s).mapMat_ :=
  Iso.refl _

instance [Φ.Faithful] : (ofGraded Φ hΦ).Faithful :=
  ⟨fun h => Subtype.ext (Φ.map_injective (congrArg Subtype.val h))⟩

/-- The functor is full if only the morphisms of degree `d` go to morphisms of degree `d`. -/
theorem full_ofGraded [Φ.Full]
    (h : ∀ {f g : a.as ⟶ b.as} {d : ℤ} {η : f ⟶ g},
      Φ.map η ∈ degreePart k (Φ.obj f).curve (Φ.obj g).curve d → η ∈ Grading.deg f g d) :
    (ofGraded Φ hΦ).Full where
  map_surjective f := by
    obtain ⟨η, hη⟩ := Φ.map_surjective f.1
    exact ⟨⟨η, h (by rw [hη]; exact f.2)⟩, Subtype.ext hη⟩

end Functor

end ShiftedCurve

end FurtherNotions.AnnularCobordism
