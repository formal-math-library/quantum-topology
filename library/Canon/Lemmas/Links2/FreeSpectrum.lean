/-
Free spectra of simplicial sets are left adjoint to the levels of a spectrum.
-/
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric

/-!
# The universal property of free spectra

A map of spectra out of the free spectrum on a pointed simplicial set `K` at the level `n` is the
same as a pointed map from `K` to the `n`-th level.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

universe u

namespace Published2.FreeSpectrum

open SSet (Spectrum circleCollapse smashSphere)

/-- The functor that takes the `n`-th level of a spectrum with its base point. -/
def evaluation (n : ℕ) : Spectrum.{u} ⥤ PointedSSet.{u} where
  obj E := Under.mk (E.base n)
  map f := Under.homMk (Spectrum.Hom.app f n) (Spectrum.Hom.base f n)

/-- The functor that forgets the level `0` of a spectrum and counts the others from `0`. -/
def dropLevel : Spectrum.{u} ⥤ Spectrum.{u} where
  obj E :=
    { X := fun m => E.X (m + 1)
      base := fun m => E.base (m + 1)
      σ := fun m => E.σ (m + 1)
      σ_base := fun m => E.σ_base (m + 1)
      σ_boundary := fun m => E.σ_boundary (m + 1) }
  map f :=
    { app := fun m => Spectrum.Hom.app f (m + 1)
      base := fun m => Spectrum.Hom.base f (m + 1)
      σ := fun m => Spectrum.Hom.σ f (m + 1) }

/-- Maps out of the shift of a spectrum are maps to the spectrum without the level `0`. -/
def levelShiftHomEquiv (E F : Spectrum.{u}) :
    (Spectrum.levelShift.obj E ⟶ F) ≃ (E ⟶ dropLevel.obj F) where
  toFun f :=
    { app := fun m => Spectrum.Hom.app f (m + 1)
      base := fun m => Spectrum.Hom.base f (m + 1)
      σ := fun m => Spectrum.Hom.σ f (m + 1) }
  invFun g :=
    { app := fun m => match m with
        | 0 => F.base 0
        | m + 1 => Spectrum.Hom.app g m
      base := fun m => match m with
        | 0 => Category.id_comp _
        | m + 1 => Spectrum.Hom.base g m
      σ := fun m => match m with
        | 0 => by
          change (toUnit _ ≫ E.base 0) ≫ Spectrum.Hom.app g 0 = (F.base 0 ▷ Δ[1]) ≫ F.σ 0
          rw [Category.assoc, Spectrum.Hom.base g, F.σ_base]
          rfl
        | m + 1 => Spectrum.Hom.σ g m }
  left_inv f := Spectrum.Hom.ext (funext fun m => by
    cases m with
    | zero => exact ((Category.id_comp _).symm.trans (Spectrum.Hom.base f 0)).symm
    | succ m => rfl)
  right_inv g := rfl

/-- The shift of spectra is left adjoint to forgetting the level `0`. -/
def levelShiftAdjunction : Spectrum.levelShift.{u} ⊣ dropLevel :=
  Adjunction.mkOfHomEquiv
    { homEquiv := levelShiftHomEquiv
      homEquiv_naturality_left_symm := fun f g => Spectrum.Hom.ext (funext fun m => by
        cases m with
        | zero => exact (Category.id_comp _).symm
        | succ m => rfl)
      homEquiv_naturality_right := fun _ _ => rfl }

/-- A map between levels of spectra of pointed simplicial sets, suspended, kills the part that is
collapsed in the smash product with the circle. -/
theorem circleCollapse_comp {K X Y : SSet.{u}} {k : 𝟙_ SSet.{u} ⟶ K} {x : 𝟙_ SSet.{u} ⟶ X}
    {y : 𝟙_ SSet.{u} ⟶ Y} (f : K ⟶ X) (hf : k ≫ f = x) (σ : X ⊗ Δ[1] ⟶ Y)
    (h₁ : (x ▷ Δ[1]) ≫ σ = toUnit _ ≫ y) (h₂ : (X ◁ (∂Δ[1]).ι) ≫ σ = toUnit _ ≫ y) :
    circleCollapse K k ≫ (f ▷ Δ[1]) ≫ σ = toUnit _ ≫ y := by
  apply coprod.hom_ext
  · have h : (K ◁ (∂Δ[1]).ι) ≫ (f ▷ Δ[1]) ≫ σ = toUnit _ ≫ y := by
      rw [whisker_exchange_assoc, h₂, comp_toUnit_assoc]
    rw [circleCollapse, coprod.inl_desc_assoc, comp_toUnit_assoc]
    exact h
  · have h : (k ▷ Δ[1]) ≫ (f ▷ Δ[1]) ≫ σ = toUnit _ ≫ y := by
      rw [← comp_whiskerRight_assoc, hf, h₁]
    rw [circleCollapse, coprod.inr_desc_assoc, comp_toUnit_assoc]
    exact h

/-- A pointed map to a level of a spectrum, suspended once. -/
noncomputable def suspend {K : PointedSSet.{u}} {E : Spectrum.{u}} {j : ℕ}
    (f : K ⟶ (evaluation j).obj E) : SSet.smashCircle.obj K ⟶ (evaluation (j + 1)).obj E :=
  Under.homMk (pushout.desc (f.right ▷ Δ[1] ≫ E.σ j) (E.base (j + 1))
      (circleCollapse_comp f.right (Under.w f) _ (E.σ_base j) (E.σ_boundary j)))
    (pushout.inr_desc _ _ _)

/-- The map out of a suspension spectrum that a pointed map to the level `0` determines. -/
noncomputable def extend {K : PointedSSet.{u}} {E : Spectrum.{u}} (f : K ⟶ (evaluation 0).obj E)
    (j : ℕ) : (smashSphere j).obj K ⟶ (evaluation j).obj E :=
  match j with
  | 0 => f
  | j + 1 => suspend (extend f j)

/-- Maps out of a suspension spectrum are pointed maps to the level `0`. -/
noncomputable def suspensionHomEquiv (K : PointedSSet.{u}) (E : Spectrum.{u}) :
    (Spectrum.suspensionSpectrum.obj K ⟶ E) ≃ (K ⟶ (evaluation 0).obj E) where
  toFun g := Under.homMk (Spectrum.Hom.app g 0) (Spectrum.Hom.base g 0)
  invFun f :=
    { app := fun j => (extend f j).right
      base := fun j => Under.w (extend f j)
      σ := fun j => pushout.inl_desc _ _ _ }
  left_inv g := Spectrum.Hom.ext (funext fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      refine pushout.hom_ext ?_ ?_
      · refine (pushout.inl_desc _ _ _).trans ?_
        exact (congrArg (fun h => (h ▷ Δ[1]) ≫ E.σ j) ih).trans (Spectrum.Hom.σ g j).symm
      · exact (pushout.inr_desc _ _ _).trans (Spectrum.Hom.base g (j + 1)).symm)
  right_inv f := rfl

/-- The suspension spectrum is left adjoint to the level `0`. -/
noncomputable def suspensionAdjunction :
    Spectrum.suspensionSpectrum.{u} ⊣ evaluation 0 :=
  Adjunction.mkOfHomEquiv
    { homEquiv := suspensionHomEquiv
      homEquiv_naturality_left_symm := fun _ _ =>
        (suspensionHomEquiv _ _).symm_apply_eq.2 rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- The free spectrum at the level `n` is left adjoint to the level `n`. -/
noncomputable def adjunction (n : ℕ) : Spectrum.shiftedFree.{u} n ⊣ evaluation n :=
  match n with
  | 0 => suspensionAdjunction
  | n + 1 => (adjunction n).comp levelShiftAdjunction

end Published2.FreeSpectrum
