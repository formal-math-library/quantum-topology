import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Abelian.Ext

/-!
# The cohomology of `Hom(P, Y)` for a projective resolution `P`

Let `P` be a projective resolution of an object `X` of an abelian category, linear over a ring
`A`, and let `Y` be an object. The cochain complex `Hom(P, Y)` of `A`-modules is Mathlib's
`ChainComplex.linearYonedaObj`. Its cohomology does not depend on the resolution, in degree zero
it is `Hom(X, Y)`, and it vanishes in positive degrees when `X` is projective.
-/

universe w v u

open CategoryTheory Limits

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] {A : Type w} [Ring A] [Linear A C] {X : C}

/-- The cohomology of `Hom(P, Y)` is the same for any two projective resolutions of `X`: they
are homotopy equivalent. -/
theorem nonempty_homology_linearYonedaObj_iso (P Q : ProjectiveResolution X) (Y : C) (n : ℕ) :
    Nonempty ((P.complex.linearYonedaObj A Y).homology n ≅
      (Q.complex.linearYonedaObj A Y).homology n) := by
  let h := ((linearYoneda A C).obj Y).rightOp.mapHomotopyEquiv (P.homotopyEquiv Q)
  exact ⟨HomologicalComplex.homologyUnop _ n ≪≫ (h.toHomologyIso n).unop.symm ≪≫
    (HomologicalComplex.homologyUnop _ n).symm⟩

/-- In degree zero the cohomology of `Hom(P, Y)` is `Hom(X, Y)`: a morphism `P₀ ⟶ Y` that
vanishes on the image of `P₁` factors uniquely through `P₀ ⟶ X`. -/
theorem nonempty_homology_zero_linearYonedaObj_iso (P : ProjectiveResolution X) (Y : C) :
    Nonempty ((P.complex.linearYonedaObj A Y).homology 0 ≅ ModuleCat.of A (X ⟶ Y)) := by
  let K := P.complex.linearYonedaObj A Y
  let S := K.sc' 0 0 1
  have hf : S.f = 0 := K.shape _ _ (by simp)
  let π₀ : P.complex.X 0 ⟶ X := P.π.f 0
  have hπ : P.complex.d 1 0 ≫ π₀ = 0 := P.complex_d_comp_π_f_zero
  have : Epi π₀ := inferInstanceAs (Epi (P.π.f 0))
  let ι : ModuleCat.of A (X ⟶ Y) ⟶ S.X₂ := ModuleCat.ofHom (Linear.leftComp A Y π₀)
  have hι : ι ≫ S.g = 0 := by
    ext (φ : X ⟶ Y)
    change P.complex.d 1 0 ≫ π₀ ≫ φ = 0
    rw [← Category.assoc, hπ, zero_comp]
  let T : ShortComplex (ModuleCat A) := ShortComplex.mk ι S.g hι
  have hT : T.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro (ψ : P.complex.X 0 ⟶ Y) hψ
    have hψ' : P.complex.d 1 0 ≫ ψ = 0 := hψ
    exact ⟨P.isColimitCokernelCofork.desc (CokernelCofork.ofπ ψ hψ'),
      P.isColimitCokernelCofork.fac (CokernelCofork.ofπ ψ hψ') WalkingParallelPair.one⟩
  have hmono : Mono T.f := by
    rw [ModuleCat.mono_iff_injective]
    intro (φ : X ⟶ Y) (φ' : X ⟶ Y) h
    exact (cancel_epi π₀).1 h
  exact ⟨K.homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
    (ShortComplex.LeftHomologyData.ofIsLimitKernelFork S hf _ hT.fIsKernel).homologyIso⟩

/-- For a projective object `X` the cohomology of `Hom(P, Y)` vanishes in positive degrees. -/
theorem isZero_homology_succ_linearYonedaObj [Projective X] (P : ProjectiveResolution X) (Y : C)
    (n : ℕ) : IsZero ((P.complex.linearYonedaObj A Y).homology (n + 1)) := by
  obtain ⟨e⟩ := nonempty_homology_linearYonedaObj_iso (A := A) P (ProjectiveResolution.self X) Y
    (n + 1)
  refine IsZero.of_iso ?_ e
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  refine ShortComplex.exact_of_isZero_X₂ _ ?_
  have hz : IsZero (((ChainComplex.single₀ C).obj X).X (n + 1)) :=
    HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)
  have hs : Subsingleton (((ChainComplex.single₀ C).obj X).X (n + 1) ⟶ Y) := ⟨hz.eq_of_src⟩
  exact @ModuleCat.isZero_of_subsingleton _ _ _ hs

end CategoryTheory.ProjectiveResolution
