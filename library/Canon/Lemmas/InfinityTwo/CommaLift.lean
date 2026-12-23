/-
Maps to comma objects from cylinders.
-/
import Canon.Lemmas.InfinityCat.CommaCylinder

/-!
# Maps to comma objects

A map to a comma object is the same as a map to the product of the two sources with a cylinder
between its two images.

## Main definitions and results

* `AdditionalLemmas.commaLift`: the map to a comma object with given map to the product
  (`AdditionalLemmas.commaLift_toProd`) and given cylinder (`AdditionalLemmas.commaCylinder_commaLift`).
* `AdditionalLemmas.comma_hom_ext_of_vertices`: maps to a comma object are determined by their values on
  vertices when maps to the base and to the two sources are.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial SSet

namespace AdditionalLemmas

noncomputable section

variable {E F B T : SSet.{u}} {p : E ⟶ B} {q : F ⟶ B}

section Lift

variable (e : T ⟶ E ⊗ F) (h : T ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ h = e ≫ fst E F ≫ p)
  (h₁ : ι₁ ≫ h = e ≫ snd E F ≫ q)

/-- The map to the comma object of `p` and `q` that a map `e` to the product and a cylinder from the
first image of `e` to the second give. -/
def commaLift : T ⟶ comma p q :=
  pullback.lift (curry (lift (snd Δ[1] T) (fst Δ[1] T) ≫ h)) e ((comma_condition_iff _ e).2
    ⟨by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] T ≫ ·) h₀,
    by
      rw [← Category.assoc, whiskerRight_const_comp_lift_snd_fst, Category.assoc]
      exact congrArg (snd Δ[0] T ≫ ·) h₁⟩)

/-- The map to the product of the map that a cylinder gives. -/
theorem commaLift_toProd : commaLift e h h₀ h₁ ≫ comma.toProd p q = e :=
  pullback.lift_snd _ _ _

/-- The map to the arrows of the base of the map that a cylinder gives. -/
theorem commaLift_toArrow :
    commaLift e h h₀ h₁ ≫ comma.toArrow p q = curry ((β_ Δ[1] T).hom ≫ h) :=
  pullback.lift_fst _ _ _

/-- The cylinder of the map that a cylinder gives. -/
theorem commaCylinder_commaLift : commaCylinder (commaLift e h h₀ h₁) = h :=
  (congrArg (lift (snd T Δ[1]) (fst T Δ[1]) ≫ ·)
    ((congrArg uncurry (pullback.lift_fst _ _ _)).trans (uncurry_curry _))).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ h) (lift_snd_fst_comp_lift_snd_fst_eq_id _ _)).trans (Category.id_comp h)))

end Lift

/-- Maps to a comma object are determined by their values on vertices when maps to the base and to
the two sources are. -/
theorem comma_hom_ext_of_vertices
    (hB : ∀ {K : SSet.{u}} (f g : K ⟶ B), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (hE : ∀ {K : SSet.{u}} (f g : K ⟶ E), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (hF : ∀ {K : SSet.{u}} (f g : K ⟶ F), (∀ x : Δ[0] ⟶ K, x ≫ f = x ≫ g) → f = g)
    (f g : T ⟶ comma p q) (h : ∀ x : Δ[0] ⟶ T, x ≫ f = x ≫ g) : f = g := by
  have hprod : f ≫ comma.toProd p q = g ≫ comma.toProd p q := by
    apply CartesianMonoidalCategory.hom_ext
    · exact hE _ _ fun x => by rw [Category.assoc, Category.assoc, reassoc_of% (h x)]
    · exact hF _ _ fun x => by rw [Category.assoc, Category.assoc, reassoc_of% (h x)]
  refine comma_hom_ext (hB _ _ fun x => ?_) hprod
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, x ≫ snd _ _ = const (stdSimplex.obj₀Equiv.symm i) := by
    refine ⟨stdSimplex.obj₀Equiv (yonedaEquiv (x ≫ snd _ _)), ?_⟩
    rw [Equiv.symm_apply_apply, ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  have hx : x = (x ≫ fst _ _) ≫ lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm i)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, hi, comp_const]
  rw [hx, Category.assoc, Category.assoc]
  fin_cases i
  · exact congrArg ((x ≫ fst _ _) ≫ ·) ((ι₀_commaCylinder f).trans
      ((congrArg (· ≫ fst E F ≫ p) hprod).trans (ι₀_commaCylinder g).symm))
  · exact congrArg ((x ≫ fst _ _) ≫ ·) ((ι₁_commaCylinder f).trans
      ((congrArg (· ≫ snd E F ≫ q) hprod).trans (ι₁_commaCylinder g).symm))

end

end AdditionalLemmas
