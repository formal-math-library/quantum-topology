import Canon.Lemmas.InfinityCat.DiscreteCoconeLifting
import Canon.Lemmas.InfinityCat.MarkedDescent.InvertibleSections

/-!
# CoCartesian sections over points

CoCartesian sections over a discrete diagram are families of objects of the fibres.

## Main definitions and results

* `InfinityCat.MarkedPair.valueAt`: the value of sections at a vertex.
* `InfinityCat.MarkedPair.isIso_lift_valueAt`: sections over a discrete diagram.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.MarkedPair

variable {X S K L : SSet.{u}} {q : X ⟶ S}

variable (q) in
/-- The value of sections at a vertex. -/
def valueAt (v : K ⟶ S) (k : K _⦋0⦌) : sectionsOver q v ⟶ fibre q (v.app _ k) :=
  Subcomplex.lift (lift (SSet.const k) (𝟙 _) ≫ familyOver q v) (range_le_fibre q _ _ (by
    rw [Category.assoc, sectionFamily_comp, baseAt_fst, lift_fst_assoc, const_comp]))

/-- The value at a vertex, from the family. -/
theorem comp_valueAt_ι {v : K ⟶ S} (k : K _⦋0⦌) (f : L ⟶ sectionsOver q v) :
    f ≫ valueAt q v k ≫ (fibre q _).ι = lift (SSet.const k) (𝟙 L) ≫ K ◁ f ≫ familyOver q v := by
  rw [valueAt, Subcomplex.lift_ι, comp_lift_assoc, comp_const, Category.comp_id,
    lift_whiskerLeft_assoc, Category.id_comp]

/-- The value of a restriction. -/
theorem restriction_valueAt {C : SSet.{u}} (v : K ⟶ S) (r : C ⟶ K) (c : C _⦋0⦌) :
    restriction q r (rfl : r ≫ v = r ≫ v) ≫ valueAt q (r ≫ v) c = valueAt q v (r.app _ c) := by
  refine (cancel_mono (fibre q _).ι).1
    ((Category.assoc _ _ _).trans ((comp_valueAt_ι c _).trans ?_))
  rw [restriction_family, lift_whiskerRight_assoc, const_comp]
  exact (Subcomplex.lift_ι _ _).symm

variable {I : Type}

/-- The value at a point of a discrete diagram, from the component of the family. -/
theorem comp_valueAt_point (v : nerve (Discrete (ULift.{u} I)) ⟶ S) (f : L ⟶ sectionsOver q v)
    (i : I) : f ≫ valueAt q v (nerveEquiv.symm ⟨⟨i⟩⟩) ≫ (fibre q _).ι =
      DiscreteShape.incl ⟨i⟩ L ≫ _ ◁ f ≫ familyOver q v :=
  comp_valueAt_ι _ f

variable [Quasicategory S]

/-- Families of objects of the fibres over the points are sections. -/
theorem exists_hom_points (hq : InnerFibration q) (v : nerve (Discrete (ULift.{u} I)) ⟶ S)
    (f : ∀ i : I, L ⟶ fibre q (v.app _ (nerveEquiv.symm ⟨⟨i⟩⟩))) :
    ∃ g : L ⟶ sectionsOver q v, ∀ i, g ≫ valueAt q v (nerveEquiv.symm ⟨⟨i⟩⟩) = f i := by
  let l : nerve (Discrete (ULift.{u} I)) ⊗ L ⟶ X :=
    { app d := TypeCat.ofHom fun x =>
        (f (DiscreteShape.index x.1).down ≫ (fibre q _).ι).app d x.2
      naturality d d' θ := by
        ext ⟨s, z⟩
        change (f (DiscreteShape.index ((nerve _).map θ s)).down ≫ (fibre q _).ι).app d'
          (L.map θ z) = _
        rw [DiscreteShape.index_map]
        exact NatTrans.naturality_apply (f (DiscreteShape.index s).down ≫ (fibre q _).ι) θ z }
  have hl (i : ULift.{u} I) : DiscreteShape.incl i L ≫ l = f i.down ≫ (fibre q _).ι := rfl
  obtain ⟨g, hg⟩ := exists_hom_sectionsAt (q := q) (g := fst _ Δ[0] ≫ v)
    (t := stdSimplex.obj₀Equiv.symm 0) l (DiscreteShape.hom_ext fun i => by
      rw [← Category.assoc, hl, Category.assoc, fibre_ι_comp, comp_const, baseAt_fst,
        DiscreteShape.incl, lift_fst_assoc]
      exact (const_comp _ _).symm) fun e y => by
    have he : e = (nerve _).σ 0 (nerveEquiv.symm ⟨DiscreteShape.index e⟩) :=
      (DiscreteShape.eq_const_index e).trans (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (nerve _).map θ.op _)
        (Subsingleton.elim _ _))
    rw [he]
    exact (σ_naturality_apply l 0 ((_, y) : (nerve _ ⊗ L : SSet.{u}) _⦋0⦌)).symm ▸
      isCoCartesianEdge_σ hq _
  refine ⟨g, fun i => (cancel_mono (fibre q _).ι).1 ?_⟩
  rw [Category.assoc, comp_valueAt_point, hg, hl]

/-- **Sections over a discrete diagram are families of objects of the fibres.** -/
theorem isIso_lift_valueAt (hq : InnerFibration q) (v : nerve (Discrete (ULift.{u} I)) ⟶ S) :
    IsIso (Pi.lift fun i : I => valueAt q v (nerveEquiv.symm ⟨⟨i⟩⟩)) := by
  obtain ⟨g, hg⟩ := exists_hom_points hq v (Pi.π _)
  refine ⟨g, sectionsAt_hom_ext (DiscreteShape.hom_ext fun i => ?_), Pi.hom_ext _ _ fun i => ?_⟩
  · refine (comp_valueAt_point v _ i.down).symm.trans (Eq.trans ?_ (comp_valueAt_point v _ i.down))
    rw [Category.assoc, reassoc_of% hg, Pi.lift_π_assoc, Category.id_comp]
  · rw [Category.assoc, Pi.lift_π, hg, Category.id_comp]

end InfinityCat.MarkedPair
