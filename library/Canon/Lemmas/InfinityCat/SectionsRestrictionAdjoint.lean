import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.CofinalAdjoint
import Canon.Lemmas.InfinityCat.NervePrism
import Canon.Lemmas.InfinityCat.SectionsEquivalence

/-!
# Restriction of coCartesian sections along a left adjoint

Let `q : X ⟶ S` be a coCartesian fibration over a quasicategory and `g : Q ⊗ Z ⟶ S`.  If
`j : P ⟶ Q` has a right adjoint `k`, given by homotopies for the unit and the counit and a prism
for the triangle identity at `j`, then restriction of coCartesian sections along `j` is an
equivalence.  The inverse transports the sections over `k` along the counit; no second triangle
identity is needed, as two transports along one homotopy have naturally equivalent ends.  In
particular this holds for the nerve of a left adjoint functor, such as the inclusion of `Δ` into
the category of orders with a least element.

## Main results

* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_adjoint`
* `InfinityCat.isEquivalence_coCartesianSectionsRestrict_of_adjunction`
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open TwoCells (timesHomotopy lift_const_timesHomotopy)

variable {P Q S X Z : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- **Restriction of coCartesian sections along a left adjoint is an equivalence.** -/
theorem isEquivalence_coCartesianSectionsRestrict_of_adjoint (hq : IsCoCartesianFibration q)
    [Quasicategory Z] (g : Q ⊗ Z ⟶ S) (j : P ⟶ Q) (k : Q ⟶ P) (W : P ⊗ Δ[1] ⟶ P)
    (W₀ : ι₀ ≫ W = 𝟙 _) (W₁ : ι₁ ≫ W = j ≫ k) (W' : Q ⊗ Δ[1] ⟶ Q)
    (W₀' : ι₀ ≫ W' = k ≫ j) (W₁' : ι₁ ≫ W' = 𝟙 _) (T : P ⊗ Δ[2] ⟶ Q)
    (T₂ : P ◁ stdSimplex.δ 2 ≫ T = W ≫ j) (T₀ : P ◁ stdSimplex.δ 0 ≫ T = j ▷ Δ[1] ≫ W')
    (T₁ : P ◁ stdSimplex.δ 1 ≫ T = fst _ _ ≫ j) :
    IsEquivalence (coCartesianSectionsRestrict q g j) := by
  have := hq.1
  have : Quasicategory X := quasicategory_of_innerFibration q
  let Γ : SSet.{u} := coCartesianSections q g
  let Δ' : SSet.{u} := coCartesianSections q (j ▷ Z ≫ g)
  have : Quasicategory Γ := quasicategory_coCartesianSections_of_innerFibration q g
  have : Quasicategory Δ' := quasicategory_coCartesianSections_of_innerFibration q _
  let E : (Q ⊗ Z) ⊗ Δ[1] ⟶ S := timesHomotopy W' Z ≫ g
  have E₀ : ι₀ ≫ E = k ▷ Z ≫ j ▷ Z ≫ g := by
    rw [← comp_whiskerRight_assoc, ← W₀']
    ext d x
    rfl
  have E₁ : ι₁ ≫ E = g := by
    refine Eq.trans ?_ (Category.id_comp g)
    rw [← MonoidalCategory.id_whiskerRight, ← W₁']
    ext d x
    rfl
  obtain ⟨L, h, hLv, hL, hhq, hh₀, hhe⟩ := exists_transport_coCartesianSections hq g j k E E₀ E₁
  have face : ∀ (i : Fin 3) (a : P ⊗ Δ[1] ⟶ Q), P ◁ stdSimplex.δ i ≫ T = a →
      (P ⊗ Z) ◁ stdSimplex.δ i ≫ timesHomotopy T Z ≫ g = timesHomotopy a Z ≫ g := by
    intro i a ha
    rw [← Category.assoc, TwoCells.whiskerLeft_timesHomotopy, ha]
  refine ⟨‹_›, ‹_›, L, ?_, areNaturallyEquivalent_comp_coCartesianSectionsRestrict hq g j k W W₀
    W₁ E (timesHomotopy T Z ≫ g) ((face 2 _ T₂).trans ?_) ((face 0 _ T₀).trans ?_)
    ((face 1 _ T₁).trans ?_) hLv hL hhq hh₀ hhe⟩
  rotate_left
  · ext d x
    rfl
  · ext d x
    rfl
  · ext d x
    rfl
  let R : Γ ⟶ Δ' := coCartesianSectionsRestrict q g j
  let v' : Γ ⟶ Z := coCartesianSectionsProj q g
  let w : Q ⊗ Γ ⟶ X := familyOf (𝟙 Γ)
  have hw : w ≫ q = Q ◁ v' ≫ g := by
    refine (uncurry_coCartesianFamilies_comp (𝟙 Γ)).trans ?_
    rw [Category.id_comp]
  have hR : R ≫ coCartesianSectionsProj q (j ▷ Z ≫ g) = v' :=
    coCartesianSectionsRestrict_proj q g j
  have hbase : (timesHomotopy W' Γ ≫ w) ≫ q = (Q ◁ v') ▷ Δ[1] ≫ E := by
    rw [Category.assoc, hw]
    ext d x
    rfl
  have hend : ι₁ ≫ timesHomotopy W' Γ ≫ w = w := by
    refine Eq.trans ?_ (Category.id_comp w)
    rw [← MonoidalCategory.id_whiskerRight, ← W₁']
    ext d x
    rfl
  obtain ⟨c, c₀, c₁, cq, hc⟩ := hq.exists_invertible_between_ends (timesHomotopy W' Γ ≫ w)
    ((Q ◁ R) ▷ Δ[1] ≫ h)
    (by rw [hbase, Category.assoc, hhq, ← comp_whiskerRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp, hR])
    (by
      rw [ι₀_comp_assoc, hh₀, whisker_exchange_assoc, ← familyOf_comp, Category.comp_id,
        familyOf_coCartesianSectionsRestrict, ← comp_whiskerRight_assoc, ← W₀']
      ext d x
      rfl)
    (isCoCartesianEdge_component_timesHomotopy w W'
      (isCoCartesianEdge_uncurry_coCartesianFamilies (𝟙 Γ)))
    (isCoCartesianEdge_component_whiskerRight (Q ◁ R) hhe)
  refine areNaturallyEquivalent_coCartesianSections ?_ c (c₀.trans hend) ?_ ?_ hc
  · rw [Category.id_comp, Category.assoc]
    exact (hR.symm.trans (congrArg (R ≫ ·) hLv.symm))
  · rw [c₁, ι₁_comp_assoc, ← hL, ← familyOf_comp]
  · rw [cq, Category.id_comp, ← Category.assoc ι₁ _ q, hend, hw]

/-- Restriction of coCartesian sections along the nerve of a left adjoint is an equivalence. -/
theorem isEquivalence_coCartesianSectionsRestrict_of_adjunction {S X Z : SSet.{max u v}}
    [Quasicategory S] [Quasicategory Z] {q : X ⟶ S} (hq : IsCoCartesianFibration q)
    {C D : Type u} [Category.{v} C] [Category.{v} D] {F : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (g : nerve D ⊗ Z ⟶ S) :
    IsEquivalence (coCartesianSectionsRestrict q g (nerveMap F)) := by
  refine isEquivalence_coCartesianSectionsRestrict_of_adjoint hq g (nerveMap F) (nerveMap G)
    (nerveHomotopy adj.unit) (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
    (nerveHomotopy adj.counit) (ι₀_nerveHomotopy _) (ι₁_nerveHomotopy _)
    (nervePrism (Functor.whiskerRight adj.unit F) (Functor.whiskerLeft F adj.counit))
    ((δ_two_nervePrism _ _).trans ?_) ((δ_zero_nervePrism _ _).trans ?_)
    ((δ_one_nervePrism _ _).trans ?_)
  · exact (nerveHomotopy_comp_nerveMap_eq_whiskerRight _ _).symm
  · exact (whiskerRight_nerveMap_comp_nerveHomotopy _ _).symm
  · rw [← nerveHomotopy_id]
    congr 1
    ext x
    exact adj.left_triangle_components x

end InfinityCat
