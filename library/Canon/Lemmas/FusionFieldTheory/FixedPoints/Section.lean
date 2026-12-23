/-
The homotopy fibres of a section of a Kan fibration.
-/
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Shift
import Canon.Lemmas.HigherCat.KanFibration

/-!
# Sections of Kan fibrations

A section of a Kan fibration has for homotopy fibres the loops in the fibres of the fibration, so
the dimensions from which its associated fibration lifts against boundaries drop by one.

* `FusionFieldTheory.LiftsFrom.hoPullback_snd_of_section`: the shift.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra HigherCat

open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {Y R : SSet.{u}}

/-- The fibration associated to a section of a Kan fibration that lifts against the boundaries
from dimension `N + 1` on lifts against them from dimension `N` on. -/
theorem LiftsFrom.hoPullback_snd_of_section [SSet.KanComplex Y] {o : Y ⟶ R} {e : R ⟶ Y}
    [Fibration e] (he : o ≫ e = 𝟙 Y) {N : ℕ} (h : LiftsFrom e (N + 1)) :
    LiftsFrom (hoPullback.snd o (𝟙 R)) N := by
  intro m hm
  refine ⟨fun {a σ} sq => ?_⟩
  let A : SSet.{u} := (∂Δ[m] : SSet.{u})
  let j : A ⟶ Δ[m] := ∂Δ[m].ι
  let P : (Δ[1] : SSet.{u}) ⊗ A ⟶ R := uncurry (a ≫ hoPullback.path o (𝟙 R))
  have hP : ∀ i : Fin 2, pathSpace.incl A i ≫ P =
      a ≫ hoPullback.path o (𝟙 R) ≫ pathSpace.ev R i := fun i => by
    rw [← pathSpace.comp_ev, Category.assoc]
  have hP₀ : pathSpace.incl A 0 ≫ P = (a ≫ hoPullback.fst o (𝟙 R)) ≫ o := by
    rw [hP, ← hoPullback.condition₀, Category.assoc]
  have hP₁ : pathSpace.incl A 1 ≫ P = j ≫ σ := by
    rw [hP, ← hoPullback.condition₁, Category.comp_id, sq.w]
  have hincl : ∀ (K : SSet.{u}) (i : Fin 2),
      lift (𝟙 K) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫
        (β_ K (Δ[1] : SSet.{u})).hom = pathSpace.incl K i := fun K i => by
    ext n y <;> rfl
  have : Fibration (toUnit Y) := by
    rw [show toUnit Y = terminal.from Y ≫ toUnit (⊤_ SSet.{u}) from toUnit_unique _ _]
    have : IsIso (toUnit (⊤_ SSet.{u})) :=
      isIso_of_isTerminal terminalIsTerminal isTerminalTensorUnit _
    infer_instance
  -- the boundary values in `Y` extend, with a homotopy to the image of the simplex
  obtain ⟨Q, -, hQ, hQ₁⟩ := exists_lift_cylinder_of_mono (p := toUnit Y) j (toUnit _)
    ((β_ A (Δ[1] : SSet.{u})).hom ≫ P ≫ e) 1 (σ ≫ e) (toUnit_unique _ _) (toUnit_unique _ _)
    (by rw [← Category.assoc (lift _ _), hincl, ← Category.assoc _ P, hP₁, Category.assoc])
  let y : Δ[m] ⟶ Y :=
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ Q
  have hy : j ≫ y = a ≫ hoPullback.fst o (𝟙 R) := by
    rw [← Category.assoc, lift_id_const_whiskerRight, Category.assoc, hQ,
      ← Category.assoc (lift _ _), hincl, ← Category.assoc _ P, hP₀]
    simp [he]
  let Q' : (Δ[1] : SSet.{u}) ⊗ Δ[m] ⟶ Y := (β_ (Δ[m] : SSet.{u}) (Δ[1] : SSet.{u})).inv ≫ Q
  have hQ' : ∀ i : Fin 2, pathSpace.incl (Δ[m] : SSet.{u}) i ≫ Q' =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ Q := fun i => by
    rw [← hincl]
    simp [Q']
  -- the homotopy lifts from the boundary of the prism
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u})
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι j
  have hlift : HasLiftingProperty sq₁₂.ι e := by
    refine (internalHomAdjunction₂.hasLiftingProperty_iff sq₁₂ (restrictSquare _ e)).2
      ((hasLiftingProperty_restrictFib_swap _ _ e).1 ?_)
    exact (hasLiftingProperty_unionProd_iff _ _ e).1
      (hasLiftingProperty_prism e (h (m + 1) (by omega)))
  have w : (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι ▷ A ≫ P =
      (∂Δ[1] : SSet.{u}) ◁ j ≫ boundaryOneTensorDesc (y ≫ o) σ := by
    rw [boundary_ι_whiskerRight_comp, whiskerLeft_boundaryOneTensorDesc, hP₀, hP₁, reassoc_of% hy,
      Category.assoc]
  let d : sq₁₂.pt ⟶ R := sq₁₂.isPushout.desc P (boundaryOneTensorDesc (y ≫ o) σ) w
  have hd : CommSq d sq₁₂.ι e Q' := by
    refine ⟨sq₁₂.isPushout.hom_ext ?_ ?_⟩
    · rw [sq₁₂.isPushout.inl_desc_assoc, Functor.PushoutObjObj.inl_ι_assoc]
      ext n x
      exact (congrArg (fun φ => φ.app n (x.2, x.1)) hQ).symm
    · rw [sq₁₂.isPushout.inr_desc_assoc, Functor.PushoutObjObj.inr_ι_assoc]
      refine Eq.trans ?_ (boundary_ι_whiskerRight_comp Q').symm
      rw [hQ', hQ', hQ₁]
      ext n x
      change e.app n (if _ then o.app n (y.app n x.2) else σ.app n x.2) =
        if _ then y.app n x.2 else e.app n (σ.app n x.2)
      split_ifs
      · exact congrArg (fun φ => φ.app n (y.app n x.2)) he
      · rfl
  obtain ⟨e₀, e₁⟩ := incl_comp_eq_of_boundary_ι_whiskerRight_comp_eq (L := hd.lift)
    (by
      have h := congrArg (sq₁₂.inr ≫ ·) hd.fac_left
      simp only [Functor.PushoutObjObj.inr_ι_assoc] at h
      exact h.trans (sq₁₂.isPushout.inr_desc _ _ _))
  have hL : (Δ[1] : SSet.{u}) ◁ j ≫ hd.lift = P := by
    have h := congrArg (sq₁₂.inl ≫ ·) hd.fac_left
    simp only [Functor.PushoutObjObj.inl_ι_assoc] at h
    exact h.trans (sq₁₂.isPushout.inl_desc _ _ _)
  refine CommSq.HasLift.mk'
    { l := hoPullback.mk y σ (curry hd.lift)
        (by rw [pathSpace.comp_ev, uncurry_curry, e₀])
        (by rw [pathSpace.comp_ev, uncurry_curry, e₁, Category.comp_id])
      fac_left := ?_
      fac_right := hoPullback.mk_snd _ _ _ _ _ }
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [Category.assoc, hoPullback.mk_fst, hy]
  · rw [Category.assoc, hoPullback.mk_snd, sq.w]
  · rw [Category.assoc, hoPullback.mk_path]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact hL

end FusionFieldTheory
