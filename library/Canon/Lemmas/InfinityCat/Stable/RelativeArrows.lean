import Canon.Lemmas.InfinityCat.OverSliceRightFibration
import Canon.Lemmas.InfinityCat.RightFibrationSpheres
import Canon.Lemmas.InfinityCat.Stable.ArrowFillers

/-!
# Families of arrows from a class of objects to a fixed object

If spheres of arrows from each member of `P` to `y` fill, the projection of the arrows from `P`
to `y` onto `P` is a trivial fibration: it is a right fibration with contractible fibres (Lurie,
*Higher topos theory*, Lemma 2.1.3.4).  So families of such arrows extend along monomorphisms.

## Main results

* `InfinityCat.trivialFibrations_base_of_arrowsFill`: the trivial fibration.
* `InfinityCat.exists_arrows_extension`: the extension of families.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C B : SSet.{u}} [Quasicategory C] {P : Set (C _⦋0⦌)} {y : C _⦋0⦌}

/-- The projection of the arrows from `P` to `y` onto `P` is a trivial fibration when spheres of
these arrows fill. -/
theorem trivialFibrations_base_of_arrowsFill (hfill : ∀ v ∈ P, ∀ n, ArrowsFill v y n) :
    trivialFibrations (overObjects.base (fullSubcomplex C P).ι y) := by
  unfold SSet.trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {σ w} sq => ?_⟩
  have hvert : ∀ t : (fullSubcomplex C P : SSet.{u}) _⦋0⦌, t.1 ∈ P := fun t =>
    (vertex_mem_fullSubcomplex_iff _).1 t.2
  obtain _ | m := m
  · let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hw : w = SSet.const (w.app _ pt) := by
      rw [← const_comp]
      exact (Category.id_comp w).symm.trans
        (congrArg (· ≫ w) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    obtain ⟨F, F₀, F₁, -⟩ := hfill _ (hvert (w.app _ pt)) 0 (overObjects.homotopy σ)
      (by ext) (by ext)
    refine ⟨⟨⟨overObjects.mk w F ?_ F₁, ?_, overObjects.mk_base _ _ _ _⟩⟩⟩
    · rw [F₀, hw, const_comp]
      exact congrArg SSet.const (congrArg Subtype.val (SSet.const_app_vertex _ pt))
    · ext
  have := overObjects.quasicategory (fullSubcomplex C P).ι y
  obtain ⟨g, hg, hgb⟩ := (overObjects.liftsHomotopiesFromOne_base (fullSubcomplex C P).ι
    y).isRightFibration.exists_lift_boundary_of_first w (fun f hf => by
      let t := w.app _ (stdSimplex.obj₀Equiv.symm 0)
      obtain ⟨F, F₀, F₁, hF⟩ := hfill _ (hvert t) (m + 1) (overObjects.homotopy f)
        (by
          rw [overObjects.ι₀_homotopy, hf, const_comp]
          rfl)
        (overObjects.ι₁_homotopy f)
      refine ⟨overObjects.mk (SSet.const t) F (by rw [F₀, const_comp]; rfl) F₁,
        overObjects.hom_ext ?_ ?_, overObjects.mk_base _ _ _ _⟩
      · rw [Category.assoc, overObjects.mk_base, hf, comp_const]
      · rw [overObjects.homotopy_comp, overObjects.homotopy_mk, hF]) σ sq.w
  exact ⟨⟨⟨g, hg, hgb⟩⟩⟩

/-- **Families of arrows from `P` to `y` extend** along monomorphisms. -/
theorem exists_arrows_extension (hfill : ∀ v ∈ P, ∀ n, ArrowsFill v y n) (S : B.Subcomplex)
    (g : B ⟶ (fullSubcomplex C P : SSet.{u})) (R : (S : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (R₀ : ι₀ ≫ R = S.ι ≫ g ≫ (fullSubcomplex C P).ι) (R₁ : ι₁ ≫ R = SSet.const y) :
    ∃ R' : B ⊗ Δ[1] ⟶ C, ι₀ ≫ R' = g ≫ (fullSubcomplex C P).ι ∧ ι₁ ≫ R' = SSet.const y ∧
      S.ι ▷ Δ[1] ≫ R' = R := by
  have := trivialFibrations_base_of_arrowsFill hfill S.ι
    (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (overObjects.mk (S.ι ≫ g) R (by rw [R₀, Category.assoc]) R₁) S.ι
      (overObjects.base (fullSubcomplex C P).ι y) g := ⟨overObjects.mk_base _ _ _ _⟩
  refine ⟨overObjects.homotopy sq.lift, ?_, overObjects.ι₁_homotopy _, ?_⟩
  · rw [overObjects.ι₀_homotopy, sq.fac_right]
  · rw [← overObjects.homotopy_comp, sq.fac_left, overObjects.homotopy_mk]

end InfinityCat
