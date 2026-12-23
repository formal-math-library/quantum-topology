import Canon.Lemmas.InfinityCat.CommaAdjoint

/-!
# Homotopies onto coreflections extend

An arrow is a coreflection onto a set `P` of vertices when it is strongly final among the arrows
from `P` to its end.  A homotopy onto a diagram, given on a simplicial subset with all the
vertices, extends as soon as over every new simplex it starts in some set of vertices onto which
its component at the last vertex is a coreflection.

## Main definitions and results

* `InfinityCat.IsCoreflectionArrow`: coreflections.
* `InfinityCat.exists_homotopy_of_coreflections`: the extension.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- The arrow `η` is a *coreflection* onto `P`: it starts in `P` and is strongly final among the
arrows from `P` to its end. -/
def IsCoreflectionArrow (P : Set (C _⦋0⦌)) (η : (Δ[1] : SSet.{u}) ⟶ C) : Prop :=
  ∃ (x : C _⦋0⦌) (e : (overObjects (fullSubcomplex C P).ι x) _⦋0⦌), IsStronglyFinal e ∧
    η = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      overObjects.homotopy (SSet.yonedaEquiv.symm e)

variable {P : Set (C _⦋0⦌)}

/-- A homotopy on the point is determined by its arrow. -/
theorem homotopy_point_eq (R : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ C) :
    R = snd _ _ ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ R := by
  ext d ⟨z, t⟩
  exact congrArg (fun w => R.app d (w, t)) (SSet.stdSimplex.ext _ _ fun l => Fin.ext (by omega))

/-- The arrow of a value of a family of arrows is the component of its homotopy. -/
theorem arrowsFrom.arrow_app {A D Z : SSet.{u}} {F : A ⟶ D} (f : Z ⟶ arrowsFrom F) (z : Z _⦋0⦌) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
        arrowsFrom.homotopy (SSet.yonedaEquiv.symm (f.app _ z)) =
      lift (SSet.const z) (𝟙 Δ[1]) ≫ arrowsFrom.homotopy f := by
  rw [← SSet.yonedaEquiv_symm_comp, arrowsFrom.homotopy_comp, lift_whiskerRight_assoc,
    SSet.yonedaEquiv_symm_zero, comp_const]

/-- An arrow out of `P` whose homotopy is a coreflection is final over its target. -/
theorem IsCoreflectionArrow.isFinalOver [Quasicategory C]
    (m : (arrowsFrom (fullSubcomplex C P).ι) _⦋0⦌)
    (hm : IsCoreflectionArrow P (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
      arrowsFrom.homotopy (SSet.yonedaEquiv.symm m))) :
    IsFinalOver (arrowsFrom.π _) m := by
  obtain ⟨x, e, he, hη⟩ := hm
  have hh : arrowsFrom.homotopy (SSet.yonedaEquiv.symm m) =
      overObjects.homotopy (SSet.yonedaEquiv.symm e) := by
    rw [homotopy_point_eq (arrowsFrom.homotopy _), hη, ← homotopy_point_eq]
  refine arrowsFrom.isFinalOver_of_isStronglyFinal e m ?_ he ?_ hh
  · have h := congrArg (ι₁ ≫ ·) hh
    rw [arrowsFrom.ι₁_homotopy, overObjects.ι₁_homotopy, SSet.yonedaEquiv_symm_comp,
      ← SSet.yonedaEquiv_symm_zero] at h
    exact SSet.yonedaEquiv.symm.injective h
  · rw [← cancel_mono (fullSubcomplex C P).ι, ← arrowsFrom.ι₀_homotopy, hh,
      overObjects.ι₀_homotopy]

/-- **Homotopies onto coreflections extend.** -/
theorem exists_homotopy_of_coreflections [Quasicategory C] {B : SSet.{u}} (A : B.Subcomplex)
    (hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌)) (x : B ⟶ C) (h : (A : SSet.{u}) ⊗ Δ[1] ⟶ C)
    (hh : ι₁ ≫ h = A.ι ≫ x)
    (hedge : ∀ (n : ℕ) (b : B _⦋n + 1⦌), b ∈ B.nonDegenerate (n + 1) → b ∉ A.obj (op ⦋n + 1⦌) →
      ∃ P : Set (C _⦋0⦌),
        (∀ i : Fin (n + 2), (ι₀ ≫ h).app _ (⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op b,
          hA _⟩ : (A : SSet.{u}) _⦋0⦌) ∈ P) ∧
        IsCoreflectionArrow P
          (lift (SSet.const (⟨B.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b,
            hA _⟩ : (A : SSet.{u}) _⦋0⦌)) (𝟙 Δ[1]) ≫ h)) :
    ∃ H : B ⊗ Δ[1] ⟶ C, (A.ι ▷ Δ[1]) ≫ H = h ∧ ι₁ ≫ H = x := by
  let f : (A : SSet.{u}) ⟶ arrowsFrom (𝟙 C) := arrowsFrom.mk (ι₀ ≫ h) h (Category.comp_id _).symm
  have hf : arrowsFrom.homotopy f = h := arrowsFrom.homotopy_mk _ _ _
  obtain ⟨s, hs, hsx⟩ := EdgeExtension.exists_lift_of_boundaries (arrowsFrom.π (𝟙 C)) hA f x
    (by rw [← arrowsFrom.ι₁_homotopy, hf, hh]) fun n b hb hbA a ha hvert => by
      obtain ⟨P, hP, hlast⟩ := hedge n b hb hbA
      have hbase : ∀ w : (A : SSet.{u}) _⦋0⦌,
          (arrowsFrom.base (𝟙 C)).app _ (f.app _ w) = (ι₀ ≫ h).app _ w := fun w =>
        congrArg (fun φ : (A : SSet.{u}) ⟶ C => φ.app _ w) (arrowsFrom.mk_base _ _ _)
      have hmem : ∀ v : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌,
          (a ≫ arrowsFrom.base (𝟙 C)).app _ v ∈ P := fun v => by
        obtain ⟨i, hi⟩ := stdSimplex.obj₀Equiv.symm.surjective v.1
        obtain rfl : boundaryVertex n i = v := Subtype.ext hi
        exact (congrArg (· ∈ P) ((congrArg ((arrowsFrom.base (𝟙 C)).app _) (hvert i)).trans
          (hbase _))).mpr (hP i)
      let a' : (∂Δ[n + 1] : SSet.{u}) ⟶ arrowsFrom (fullSubcomplex C P).ι :=
        arrowsFrom.mk (Subcomplex.lift (a ≫ arrowsFrom.base _) (range_le_fullSubcomplex _ hmem))
          (arrowsFrom.homotopy a) (by
            rw [arrowsFrom.ι₀_homotopy, Subcomplex.lift_ι, Category.comp_id])
      have ha' : arrowsFrom.homotopy a' = arrowsFrom.homotopy a := arrowsFrom.homotopy_mk _ _ _
      obtain ⟨l, hl, hlπ⟩ := IsCoreflectionArrow.isFinalOver
        (a'.app _ (boundaryVertex n (Fin.last (n + 1)))) (by
          refine (congrArg (IsCoreflectionArrow P) ?_).mpr hlast
          rw [arrowsFrom.arrow_app, ha', ← arrowsFrom.arrow_app, ← hf]
          exact (congrArg (fun z => _ ≫ arrowsFrom.homotopy (SSet.yonedaEquiv.symm z))
            (hvert _)).trans (arrowsFrom.arrow_app f _)) n a' (SSet.yonedaEquiv.symm b ≫ x)
        (by rw [← arrowsFrom.ι₁_homotopy, ha', arrowsFrom.ι₁_homotopy, ha]) rfl
      refine ⟨arrowsFrom.mk (l ≫ arrowsFrom.base _ ≫ (fullSubcomplex C P).ι)
        (arrowsFrom.homotopy l) (by
          rw [arrowsFrom.ι₀_homotopy, Category.comp_id, Category.assoc]), ?_, ?_⟩
      · refine arrowsFrom.hom_ext ?_ ?_
        · rw [Category.assoc, arrowsFrom.mk_base, reassoc_of% hl, ← Category.assoc,
            arrowsFrom.mk_base, Subcomplex.lift_ι]
        · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk, ← arrowsFrom.homotopy_comp, hl, ha']
      · rw [← arrowsFrom.ι₁_homotopy, arrowsFrom.homotopy_mk, arrowsFrom.ι₁_homotopy, hlπ]
  refine ⟨arrowsFrom.homotopy s, ?_, ?_⟩
  · rw [← arrowsFrom.homotopy_comp, hs, hf]
  · rw [arrowsFrom.ι₁_homotopy, hsx]

end InfinityCat
