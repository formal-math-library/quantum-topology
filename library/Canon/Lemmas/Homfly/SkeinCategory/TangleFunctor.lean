/-
The braided functor from framed tangles to their classes in the skein category.
-/
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.TensorCat.QuotientRibbon

/-!
# Framed tangles in the skein category

The class of a tangle is a braided functor from the category of framed tangles to the skein
category, its images satisfy the three local relations and span the morphisms, and the twist of
the skein category is a ribbon structure.

* `Homfly.SkeinCategory.tangleFunctor`: the functor.
* `Homfly.SkeinCategory.map_crossing`, `Homfly.SkeinCategory.map_kink`,
  `Homfly.SkeinCategory.map_circle`: the relations.
* `Homfly.SkeinCategory.mem_span_map`: the classes of tangles span.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly.SkeinCategory

variable {k : Type w} [Field k] (x v : kˣ) (z δ : k)

/-- The class of a framed tangle, as a functor. -/
def tangleFunctor : FT ⥤ SkeinCategory k x v z δ where
  obj u := (skeinTensorIdeal k x v z δ).quotientFunctor.obj ⟨u⟩
  map T := (skeinTensorIdeal k x v z δ).quotientFunctor.map (FreeLinear.single T)
  map_id u := (skeinTensorIdeal k x v z δ).quotientFunctor.map_id ⟨u⟩
  map_comp {a b c} f g := (congrArg (skeinTensorIdeal k x v z δ).quotientFunctor.map
      (FreeLinear.single_comp_single (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) f g).symm).trans
    ((skeinTensorIdeal k x v z δ).quotientFunctor.map_comp _ _)

/-- The class of a tangle is strict monoidal. -/
instance tangleFunctorMonoidal : (tangleFunctor x v z δ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {a b} f u => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (congrArg (skeinTensorIdeal k x v z δ).quotientFunctor.map
          (FreeLinear.single_whiskerRight (X := ⟨a⟩) (Y := ⟨b⟩) f ⟨u⟩))
      μIso_hom_natural_right := fun {a b} u f => by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
        exact (congrArg (skeinTensorIdeal k x v z δ).quotientFunctor.map
          (FreeLinear.whiskerLeft_single ⟨u⟩ (Y := ⟨a⟩) (Z := ⟨b⟩) f))
      associativity := fun a b c => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
        rfl
      left_unitality := fun a => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        rfl
      right_unitality := fun a => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        rfl }

/-- The class of a tangle is a braided functor. -/
instance tangleFunctorBraided : (tangleFunctor x v z δ).Braided where
  braided _ _ := (Category.id_comp _).trans (Category.comp_id _).symm

/-- The classes of framed tangles span. -/
theorem mem_span_map {a b : FT}
    (f : (tangleFunctor x v z δ).obj a ⟶ (tangleFunctor x v z δ).obj b) :
    f ∈ Submodule.span k (Set.range fun T : a ⟶ b => (tangleFunctor x v z δ).map T) := by
  obtain ⟨g, rfl⟩ := (skeinTensorIdeal k x v z δ).quotientFunctor_map_surjective
    (⟨a⟩ : FreeLinear k FT) ⟨b⟩ f
  induction g using FreeLinear.hom_induction with
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add f g hf hg => rw [Functor.map_add]; exact add_mem hf hg
  | smul r f hf => rw [Functor.map_smul]; exact Submodule.smul_mem _ r hf
  | hsingle T => exact Submodule.subset_span ⟨T, rfl⟩

/-- The image of a relator vanishes. -/
theorem map_relator_eq_zero {X Y : FreeLinear k FT} {f : X ⟶ Y}
    (h : SkeinRelator x v z δ f) :
    (skeinTensorIdeal k x v z δ).quotientFunctor.map f = 0 :=
  ((skeinTensorIdeal k x v z δ).quotientFunctor_map_eq_zero_iff f).2
    (TensorIdeal.subset_generate _ X Y h)

/-- The crossing relation. -/
theorem map_crossing :
    (↑x⁻¹ : k) • (tangleFunctor x v z δ).map (β_ (FT.of [false]) (FT.of [false])).hom -
      (x : k) • (tangleFunctor x v z δ).map (β_ (FT.of [false]) (FT.of [false])).inv =
        z • 𝟙 ((tangleFunctor x v z δ).obj (FT.of [false] ⊗ FT.of [false])) := by
  have h := map_relator_eq_zero x v z δ SkeinRelator.crossing
  rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
    CategoryTheory.Functor.map_id, sub_eq_zero] at h
  exact h

/-- The value of a positive kink. -/
theorem map_kink :
    (tangleFunctor x v z δ).map (FT.twist.hom.app (FT.of [false])) =
      ((x : k) * (↑v⁻¹ : k)) • 𝟙 ((tangleFunctor x v z δ).obj (FT.of [false])) := by
  have h := map_relator_eq_zero x v z δ SkeinRelator.kink
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg (_ • ·) ((skeinTensorIdeal k x v z δ).quotientFunctor.map_id _))

/-- The value of a trivial circle. -/
theorem map_circle :
    (tangleFunctor x v z δ).map Homfly.circle =
      δ • 𝟙 ((tangleFunctor x v z δ).obj (FT.of [])) := by
  have h := map_relator_eq_zero x v z δ SkeinRelator.circle
  rw [Functor.map_sub, Functor.map_smul, sub_eq_zero] at h
  exact h.trans (congrArg (_ • ·) ((skeinTensorIdeal k x v z δ).quotientFunctor.map_id _))

/-- The twist of the skein category is a ribbon structure. -/
theorem isRibbon_skeinTwist : TensorCat.IsRibbon (twist x v z δ) :=
  (FreeLinear.isRibbon_twist FT.isRibbon_twist).quotient _

end Homfly.SkeinCategory

end
