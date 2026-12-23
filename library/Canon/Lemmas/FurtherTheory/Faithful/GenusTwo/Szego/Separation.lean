/-
The determinants of Szegő kernels as coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFrame
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Characteristic
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Equation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.HiggsField
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.ImmersionModuli

/-!
# Coordinates of the moduli space

On a surface of genus two the determinants of the Szegő kernel at three pairs of points are
coordinates of the moduli space, off the classes with spinors: they separate the classes, they are
an immersion at the irreducible ones, and at the reducible ones they satisfy a polynomial equation.

## Main definitions

* `FurtherTheory.Faithful.szegoCoordinates`.

## Main results

* `FurtherTheory.Faithful.nonempty_compl_spinorLocus`: there are classes without spinors.
* `FurtherTheory.Faithful.isRatioChart_szegoCoordinates`.
-/

open Complex FlatConnection Set
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}

/-- The conjugates of three values of the determinant of the Szegő kernel, after the constant one,
as functions of the class. -/
def szegoCoordinates (h : SurfaceGroupExtension 2 →* SL(2, ℝ)) (x : Fin 3 → ℂ)
    (y : SpecialUnitaryModuli 2 2 0) : Fin 4 → ℂ :=
  Matrix.vecCons 1 fun k => conj (szegoDet h (x (k + 1)) (x (k + 2)) y)

/-- **There are classes without spinors.** -/
theorem nonempty_compl_spinorLocus (hh : IsTeichmullerPoint h) :
    (spinorLocus h : Set (SpecialUnitaryModuli 2 2 0))ᶜ.Nonempty := by
  obtain ⟨-, ρ, -, h0⟩ := Szego.exists_hasNoSpinor (isProperCocompact_markingHom le_rfl hh)
  obtain ⟨σ, rfl⟩ := surjective_surfaceHom ρ
  exact ⟨_, mk_notMem_spinorLocus.2 h0⟩

/-- Points of the variety that are conjugate representations have one class. -/
theorem mk_eq_mk_of_surfaceHom {ρ ρ' : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0)}
    {k : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hk : ∀ γ, surfaceHom ρ' γ = k * surfaceHom ρ γ * k⁻¹) :
    (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) = Quotient.mk'' ρ' := by
  refine Quotient.sound' ⟨(ConjAct.toConjAct k)⁻¹, ?_⟩
  rw [inv_smul_eq_iff]
  refine Subtype.ext (funext fun o => ?_)
  cases o with
  | none => exact ρ'.2.2.trans (ConjAct.toConjAct k • ρ).2.2.symm
  | some x =>
    rw [← surfaceHom_of, hk, surfaceHom_of]
    rfl

/-- **The coordinates separate the classes without spinors.** -/
theorem injOn_szegoCoordinates (hh : IsTeichmullerPoint h) (hx : Szego.IsTriple (markingHom h) x m)
    : InjOn (szegoCoordinates h x) (spinorLocus h)ᶜ := by
  intro y hy y' hy' e
  obtain ⟨ρ, rfl⟩ := Quotient.mk''_surjective y
  obtain ⟨ρ', rfl⟩ := Quotient.mk''_surjective y'
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  have hS := (mk_notMem_spinorLocus.1 hy).isSzegoKernel hpc hfree
  have hS' := (mk_notMem_spinorLocus.1 hy').isSzegoKernel hpc hfree
  have hv : Szego.values x (szegoKernel (markingHom h) (surfaceHom ρ)) =
      Szego.values x (szegoKernel (markingHom h) (surfaceHom ρ')) := funext fun k => by
    have h1 := congrFun e k.succ
    simp only [szegoCoordinates, Matrix.cons_val_succ, szegoDet_mk le_rfl hh hS (hx.mem _)
      (hx.mem _), szegoDet_mk le_rfl hh hS' (hx.mem _) (hx.mem _)] at h1
    exact star_injective h1
  obtain ⟨k, hk⟩ := Szego.exists_conj_of_values_eq hS hS' hpc hfree (finrank_differentials hpc) hx
    hv
  exact mk_eq_mk_of_surfaceHom hk

/-- The reducible classes are those of representations with values that leave a line invariant. -/
theorem not_isIrreducible_surfaceHom {ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 0)}
    (hρ : (Quotient.mk'' ρ : SpecialUnitaryModuli 2 2 0) ∉ irreducibleModuli 2 2 0) :
    ¬ IsIrreducible fun x => surfaceHom ρ (PresentedGroup.of x) := fun h1 =>
  hρ ⟨ρ, ⟨h1.1, fun W hW => h1.2 W fun x => by simpa only [surfaceHom_of] using hW (some x)⟩, rfl⟩

/-- **The coordinates of the reducible classes satisfy a polynomial equation.** -/
theorem exists_polynomial_szegoCoordinates (hh : IsTeichmullerPoint h)
    (hx : Szego.IsTriple (markingHom h) x m) : ∃ P : MvPolynomial (Fin 4) ℂ, P ≠ 0 ∧
      P.IsHomogeneous 6 ∧ ∀ y ∉ irreducibleModuli 2 2 0, y ∉ spinorLocus h →
        MvPolynomial.eval (szegoCoordinates h x y) P = 0 := by
  have hpc := isProperCocompact_markingHom le_rfl hh
  have hfree := eq_one_of_moebius_markingHom le_rfl hh
  obtain ⟨P, hP, hP6, hPe⟩ := Szego.exists_equation hpc hfree (finrank_differentials hpc) hx
  refine ⟨P.map (starRingEnd ℂ), (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (starRingEnd ℂ).injective)).2 hP, hP6.map _, fun y hy hyD => ?_⟩
  obtain ⟨ρ, rfl⟩ := Quotient.mk''_surjective y
  have hS := (mk_notMem_spinorLocus.1 hyD).isSzegoKernel hpc hfree
  obtain ⟨N, hN0, hNd, hN⟩ := Szego.exists_commute_of_not_isIrreducible
    (PresentedGroup.closure_range_of _) (not_isIrreducible_surfaceHom hy)
  have h1 : szegoCoordinates h x (Quotient.mk'' ρ) = starRingEnd ℂ ∘
      Matrix.vecCons 1 (Szego.values x (szegoKernel (markingHom h) (surfaceHom ρ))) :=
    funext fun i => by
      refine Fin.cases (by simp [szegoCoordinates]) (fun k => ?_) i
      simp only [szegoCoordinates, Matrix.cons_val_succ, Function.comp_apply, szegoDet_mk le_rfl hh
        hS (hx.mem _) (hx.mem _)]
      rfl
  have h2 := MvPolynomial.eval₂_comp_left (starRingEnd ℂ) (RingHom.id ℂ)
    (Matrix.vecCons 1 (Szego.values x (szegoKernel (markingHom h) (surfaceHom ρ)))) P
  rw [RingHom.comp_id, MvPolynomial.eval₂_id, hPe _ _ N hS hN0 hNd hN, map_zero] at h2
  rw [h1, MvPolynomial.eval_map, ← h2]

/-- **The determinants of the Szegő kernel are coordinates of the moduli space.** -/
theorem isRatioChart_szegoCoordinates (Q : QuantumModuli 2 2 0) (hh : IsTeichmullerPoint h)
    (hx : Szego.IsTriple (markingHom h) x m) :
    IsRatioChart Q (spinorLocus h) (szegoCoordinates h x) where
  injOn := injOn_szegoCoordinates hh hx
  eq_zero := by
    let := Q.charted
    intro y hy X hX
    have hne : ∀ k : Fin 3, k + 2 ≠ k + 1 := by decide
    refine Szego.eq_zero_of_dComplex Q hh hx hy (fun k => ?_) X fun k => hX k.succ
    exact (isHolomorphicFunctionAt_szegoDet Q hh (hx.mem _) (hx.mem _)
      (fun γ => hx.moebius_ne (hne k) γ) hy).1.mdifferentiableAt (by simp)
  exists_polynomial := ⟨6, exists_polynomial_szegoCoordinates hh hx⟩

end FurtherTheory.Faithful
