/-
The complex structure of the moduli space of flat SU(N)-connections by periods.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Moduli
import Canon.Lemmas.FurtherTheory.Faithful.Bundle.RelatorSmooth
import Canon.Lemmas.Links.Proofs.Gauge.SpecialUnitary
import Canon.Lemmas.FurtherProofs.LaszloGluing.Surface
import Canon.Lemmas.FurtherProofs.UnitaryBundles.RotatedTangents
import Canon.QuantumRep.SUn.Prequantum

/-!
# The complex structure of the moduli space of flat connections by periods

A complex structure of the irreducible locus that rotates the velocities of all curves of
representations, read in their periods, is that of the point of Teichmüller space.

## Main results

* `UnitaryBundles.eq_of_isPeriodRotation`
-/

noncomputable section

open CharacterVariety FlatConnection LowDimensionalTopology.TwistedHodge Goldman QuantumRep.SUn ThetaMetric
open FurtherTheory.Faithful LaszloRoute Published.Links.SpecialUnitary
open scoped Manifold ContDiff Matrix.Norms.L2Operator MatrixGroups

namespace UnitaryBundles

variable {g N : ℕ}

/-- The generators of the surface group have the given values. -/
theorem rep_surfaceHom [NeZero N] {e : RelatorGroup g ≃* SurfaceGroup g}
    (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x) (ρ : Rep g N) :
    rep (MonoidHom.id _) e (surfaceHom ρ) = ρ := by
  refine Subtype.ext (funext fun o => o.casesOn ?_ fun x => ?_)
  · exact (ρ.2.2.trans (Deformation.centre_zero N)).symm
  · exact (congrArg (surfaceHom ρ) ((congrArg e.symm (he x).symm).trans
      (e.symm_apply_apply _))).trans (surfaceHom_of ρ x)

attribute [local instance] chartedSpace lieGroup

/-- A smooth curve of connections. -/
theorem isSmoothCurve_surfaceHom [NeZero N] {γ : ℝ → IrreducibleRep g N 0}
    (hγ : IsSmoothRepCurve γ) : IsSmoothCurve 𝓘(ℝ, suAlgebra N) fun t => surfaceHom (γ t).1 := by
  refine .of_contMDiff fun σ => Published.Links.SpecialUnitary.contMDiff_iff.2 ?_
  obtain ⟨F, hF, h⟩ := exists_contDiff_value (N := N) σ
  have hv : ContDiff ℝ ∞ fun t => Rep.value (γ t).1 := by
    refine contDiff_pi.2 fun x => contDiff_iff_contDiffAt.2 fun t => contDiffAt_matrix fun i j => ?_
    refine (hγ x i j).contDiffAt.congr_of_eventuallyEq (.of_forall fun t => ?_)
    simp [IrreducibleRep.holonomy, Rep.value]
  exact (hF.comp hv).contMDiff.congr fun t => (h _).symm

/-- **The complex structure of the moduli space is determined by periods.** -/
theorem eq_of_isPeriodRotation [NeZero N]
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N 0)]
    [IsManifold (𝓡 (moduliDim g N)) ∞ (irreducibleModuli g N 0)] (hA : IsModuliAtlas g N 0)
    (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {e : RelatorGroup g ≃* SurfaceGroup g} (he : ∀ x, e (PresentedGroup.of x) = pairGenerator g x)
    {p : centralLocus (RelatorGroup g) (Matrix.specialUnitaryGroup (Fin N) ℂ) →
      irreducibleModuli g N 0}
    (hp : ∀ φ, (p φ).1 = Quotient.mk'' (rep (MonoidHom.id _) e φ.1))
    (hp' : ∀ ρ : IrreducibleRep g N 0, surfaceHom ρ.1 ∈ centralLocus (RelatorGroup g) _)
    {I J : ∀ y : irreducibleModuli g N 0, TangentSpace (𝓡 (moduliDim g N)) y →L[ℝ]
      TangentSpace (𝓡 (moduliDim g N)) y}
    (hI : IsPeriodRotation (suAlgebra N) h (fun φ => rep (MonoidHom.id _) e φ.1) p I)
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m)) : I = J := by
  funext m
  obtain ⟨ρ, rfl⟩ : ∃ ρ : IrreducibleRep g N 0, ρ.toModuli = m := by
    obtain ⟨_, ρ, h1, rfl⟩ := m
    exact ⟨⟨ρ, h1⟩, rfl⟩
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (two_pos.trans_le hg) ρ
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨c, rfl⟩ := hL.surjective v
  obtain ⟨c', hc'⟩ := hL.surjective (I ρ.toModuli (L c))
  obtain ⟨γ, hγ, hγ0, hγc⟩ := exists_curve ρ c
  obtain ⟨γ', hγ', hγ0', hγc'⟩ := exists_curve ρ c'
  let a (δ : ℝ → IrreducibleRep g N 0) (t : ℝ) :
      centralLocus (RelatorGroup g) (Matrix.specialUnitaryGroup (Fin N) ℂ) :=
    ⟨surfaceHom (δ t).1, hp' (δ t)⟩
  have hpa (δ : ℝ → IrreducibleRep g N 0) (t : ℝ) : p (a δ t) = (δ t).toModuli :=
    Subtype.ext ((hp _).trans (congrArg Quotient.mk'' (rep_surfaceHom he _)))
  have hd {δ : ℝ → IrreducibleRep g N 0} (hδ : IsSmoothRepCurve δ) (h0 : δ 0 = ρ)
      {b : ρ.tangentCocycles} (hb : QuantumRep.SUn.velocity δ = b.1) :
      @id (EuclideanSpace ℝ (Fin (moduliDim g N)))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (moduliDim g N)) (p ∘ a δ) 0 (1 : ℝ)) = L b := by
    have h1 : p ∘ a δ = fun t => (δ t).toModuli := funext (hpa δ)
    rw [h1]
    exact (hL.mfderiv_eq δ hδ h0).trans (congrArg L (Subtype.ext hb))
  have hv {δ : ℝ → IrreducibleRep g N 0} {b : ρ.tangentCocycles}
      (hb : QuantumRep.SUn.velocity δ = b.1) :
      ThetaMetric.velocity (fun t => rep (MonoidHom.id _) e (a δ t).1) 0 1 = b.1 := by
    rw [← hb]
    funext w
    simp only [ThetaMetric.velocity, QuantumRep.SUn.velocity, a, rep_surfaceHom he, lineDeriv,
      zero_add, smul_eq_mul, mul_one]
    rfl
  have hIm {m : irreducibleModuli g N 0} (hm : m = ρ.toModuli)
      (v : EuclideanSpace ℝ (Fin (moduliDim g N))) :
      @id (EuclideanSpace ℝ (Fin (moduliDim g N))) (I m v) = I ρ.toModuli v := by
    subst hm
    rfl
  obtain ⟨H, hH, hHp⟩ := hI (a γ) (a γ') (by simp only [a, hγ0, hγ0'])
    (isSmoothCurve_surfaceHom hγ) (isSmoothCurve_surfaceHom hγ')
    ((hIm ((hpa γ 0).trans (congrArg _ hγ0)) _).trans
      ((congrArg (I ρ.toModuli) (hd hγ hγ0 hγc)).trans (hc'.symm.trans (hd hγ' hγ0' hγc').symm)))
  refine hc'.symm.trans (apply_eq_of_hasPeriods hg hh hL (hJ _) hH ?_).symm
  have h1 : (rep (MonoidHom.id _) e (a γ 0).1).value = fun x => ρ.holonomy (FreeGroup.of x) := by
    funext x
    simp [a, rep_surfaceHom he, hγ0, Rep.value, IrreducibleRep.holonomy]
  have h2 := hv hγc
  have h3 := hv hγc'
  simp only [Function.comp_def] at hHp
  rwa [h1, h2, h3] at hHp

end UnitaryBundles
