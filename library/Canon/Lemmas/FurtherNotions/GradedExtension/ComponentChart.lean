/-
The chart of an extension over its own components.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.Chart
import Canon.Lemmas.TensorCat.GradedExtension.Invertible

/-!
# The chart of an extension over its own components

For a category with degrees in the group, the homogeneous components of an extension, their tensor
products and the associators are data over which the extension has a chart.

* `FurtherNotions.GradedExtension.componentComparison`: the tensor product of two components compares
  with that of the extension by the identity.
* `FurtherNotions.GradedExtension.assocIso_componentComparison`: the associativity isomorphisms of these
  comparisons are the associators.
* `FurtherNotions.GradedExtension.componentComparisons`: the data, which are charted by
  `TensorCat.GradedExtension.Comparisons.chart`.
-/

noncomputable section

universe w t v' u'

open CategoryTheory MonoidalCategory TensorCat TensorCat.GradedExtension

namespace FurtherNotions.GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

/-- The tensor product of two components compares with that of the extension by the identity. -/
def componentComparison {g h m : G} (p : g * h = m) :
    Comparison (E.tensorComposite p) (E.componentIncl g) (E.componentIncl h)
      (E.componentIncl m) where
  iso u v := Iso.refl (u.obj ⊗ v.obj)
  naturality_left f v := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right u {_ _} f := (Category.comp_id _).trans (Category.id_comp _).symm
  balancing u β v := by
    change (α_ u.obj (E.incl.obj β) v.obj).hom ≫ 𝟙 _ ≫ u.obj ◁ 𝟙 (E.incl.obj β ⊗ v.obj) =
      𝟙 _ ≫ 𝟙 (u.obj ⊗ E.incl.obj β) ▷ v.obj ≫ (α_ u.obj (E.incl.obj β) v.obj).hom
    simp
  left d u v := by
    change (α_ (E.incl.obj d) u.obj v.obj).hom ≫ 𝟙 _ ≫ E.incl.obj d ◁ 𝟙 (u.obj ⊗ v.obj) =
      𝟙 _ ≫ 𝟙 (E.incl.obj d ⊗ u.obj) ▷ v.obj ≫ (α_ (E.incl.obj d) u.obj v.obj).hom
    simp
  right u v d := by
    change (α_ u.obj v.obj (E.incl.obj d)).inv ≫ 𝟙 _ ≫ 𝟙 (u.obj ⊗ v.obj) ▷ E.incl.obj d =
      𝟙 _ ≫ u.obj ◁ 𝟙 (v.obj ⊗ E.incl.obj d) ≫ (α_ u.obj v.obj (E.incl.obj d)).inv
    simp

instance (g : G) : (intoTotal (E.componentIncl g)).Full :=
  inferInstanceAs (E.grading.component g).ι.Full

instance (g : G) : (intoTotal (E.componentIncl g)).Faithful :=
  inferInstanceAs (E.grading.component g).ι.Faithful

/-- The associativity isomorphisms of three components are the associators. -/
theorem assocIso_componentComparison {g h l a b m : G} (ha : g * h = a) (hb : h * l = b)
    (hl : a * l = m) (hr : g * b = m) (u : (E.component g).carrier) (v : (E.component h).carrier)
    (x : (E.component l).carrier) :
    ((Comparison.assocIso (componentComparison E ha) (componentComparison E hl)
      (componentComparison E hb) (componentComparison E hr)).iso u v x).hom =
        ObjectProperty.homMk (α_ u.obj v.obj x.obj).hom := by
  apply (intoTotal (E.componentIncl m)).map_injective
  have h := Comparison.map_assocMap (componentComparison E ha) (componentComparison E hl)
    (componentComparison E hb) (componentComparison E hr) u v x
  change _ ≫ 𝟙 _ ≫ u.obj ◁ 𝟙 (v.obj ⊗ x.obj) = 𝟙 _ ≫ 𝟙 (u.obj ⊗ v.obj) ▷ x.obj ≫
    (α_ u.obj v.obj x.obj).hom at h
  rw [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp, Category.id_comp] at h
  exact (Category.comp_id _).symm.trans h

/-- The components of an extension with their tensor products, on a category with degrees. -/
def componentComparisons {J : Type u'} [Category.{v'} J] (deg : ∀ {a b : J}, (a ⟶ b) → G)
    (hdeg : ∀ {a b c : J} (f : a ⟶ b) (g : b ⟶ c), deg (f ≫ g) = deg f * deg g) :
    E.Comparisons deg where
  obj f := ⟨E.component (deg f), E.isInvertible_component _⟩
  map f := E.componentIncl (deg f)
  full f := inferInstanceAs (E.grading.component (deg f)).ι.Full
  faithful f := inferInstanceAs (E.grading.component (deg f)).ι.Faithful
  essImage f x := E.componentIncl_essImage (deg f) x
  comp {_ _ _ f g _} p := E.tensorComposite ((hdeg f g).symm.trans (congrArg deg p))
  cmp _ := componentComparison E _

end FurtherNotions.GradedExtension

end
