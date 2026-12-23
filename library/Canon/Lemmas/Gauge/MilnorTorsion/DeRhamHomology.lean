/-
The de Rham isomorphism onto the cohomology of a cochain complex with given bases.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.DeRhamIso
import Canon.Lemmas.Gauge.MilnorTorsion.Value

/-!
# The de Rham isomorphism onto the cohomology of a based complex

Let `C` be a cochain complex of real vector spaces with a basis of `C^q` indexed by the faces of
dimension `q` of a triangulation and the vectors of a frame, such that the coboundary has the matrix
of the local system of a flat connection.  The correspondence between closed forms and cocycles is
the graph of an isomorphism from the cohomology of the covariant derivative complex to that of `C`.

## Main results

* `Gauge.IsReidemeisterTorsion.exists_deRham_equiv_homology`: the isomorphism.
* `Gauge.IsReidemeisterTorsion.exists_isHarmonicBasis_iff_isMilnorTorsion`: the torsion on one
  triangulation is Milnor's torsion of `C`, read in bases through this isomorphism.
-/

namespace Gauge.IsReidemeisterTorsion

open CategoryTheory
open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

universe v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {C : CochainComplex (ModuleCat.{v} ℝ) ℕ}
  {c : ∀ q, Module.Basis (Face (faces T) q × Fin r) ℝ (C.X q)}

/-- **The de Rham isomorphism onto the cohomology of a based complex.** -/
theorem exists_deRham_equiv_homology (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g)
    (hc : ∀ q x, (c (q + 1)).equivFun (C.d q (q + 1) x) =
      coboundary (faces T) g (q + 1) q *ᵥ (c q).equivFun x) (q : ℕ) :
    ∃ Φ : A.twistedCohomology q ≃ₗ[ℝ] C.homology q,
      ∀ (η : LinearMap.ker (A.covariantExtDerivLinear q)) (z : C.cycles q),
        Φ (Submodule.Quotient.mk η) = C.homologyπ q z ↔
          IsDeRhamCocycle A T e q 0 (fun _ => η.1.1)
            (cochainExt (faces T) q ((c q).equivFun (C.iCycles q z))) := by
  obtain ⟨Φ, hΦ⟩ := exists_deRham_equiv hA hFS q
  have hD := equivFun_d_eq_coboundary_mulVec hc
  -- the classes of the coordinates of cocycles
  let ψ₀ : C.cycles q →ₗ[ℝ] LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin :=
    LinearMap.codRestrict _ ((c q).equivFun.toLinearMap ∘ₗ (C.iCycles q).hom) fun z => by
      refine (hD (q + 1) q (C.iCycles q z)).symm.trans ?_
      rw [show C.d q (q + 1) (C.iCycles q z) = 0 from
        ConcreteCategory.congr_hom (C.iCycles_d q (q + 1)) z, map_zero]
  let ψ := ((LinearMap.range (coboundary (faces T) g q (q - 1)).mulVecLin).comap
    (LinearMap.ker (coboundary (faces T) g (q + 1) q).mulVecLin).subtype).mkQ ∘ₗ ψ₀
  have hψ : Function.Surjective ψ := by
    refine (Submodule.mkQ_surjective _).comp fun w => ?_
    obtain ⟨z, hz⟩ := Torsion.exists_cocycle_of_d_eq_zero C (x := (c q).equivFun.symm w.1)
      ((c (q + 1)).equivFun.injective (by
        rw [hD, LinearEquiv.apply_symm_apply, map_zero]
        exact w.2))
    exact ⟨z, Subtype.ext (((c q).equivFun.symm_apply_eq.1 hz.symm).symm)⟩
  have hker : LinearMap.ker (C.homologyπ q).hom = LinearMap.ker ψ := by
    ext z
    refine (Torsion.cohomologyπ_eq_zero_iff C q z).trans
      (Iff.trans ?_ (Submodule.Quotient.mk_eq_zero _).symm)
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(c (q - 1)).equivFun w, (hD q (q - 1) w).symm.trans (congrArg _ hw)⟩
    · rintro ⟨b, hb⟩
      refine ⟨(c (q - 1)).equivFun.symm b, (c q).equivFun.injective ?_⟩
      rw [hD, LinearEquiv.apply_symm_apply]
      exact hb
  have hπ : Function.Surjective (C.homologyπ q).hom :=
    (ModuleCat.epi_iff_surjective (C.homologyπ q)).1 inferInstance
  let Ψ := (LinearMap.quotKerEquivOfSurjective _ hπ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hker ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective ψ hψ
  have hΨ : ∀ z, Ψ (C.homologyπ q z) = ψ z := fun z => by
    have h1 := LinearMap.quotKerEquivOfSurjective_symm_apply _ hπ z
    exact (congrArg (fun y => LinearMap.quotKerEquivOfSurjective ψ hψ
      (Submodule.quotEquivOfEq _ _ hker y)) h1).trans rfl
  refine ⟨Φ ≪≫ₗ Ψ.symm, fun η z => Ψ.symm_apply_eq.trans ?_⟩
  rw [hΨ]
  exact hΦ η (ψ₀ z)

variable {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}
  {Φ : ∀ q, A.twistedCohomology q ≃ₗ[ℝ] C.homology q}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ 𝔸] in
/-- **The torsion on one triangulation is Milnor's torsion.**  Let `Φ` be the de Rham isomorphisms
onto the cohomology of the based complex `C` of a triangulation.  The torsion of the triangulation,
for harmonic cocycles of the classes `h`, is Milnor's torsion of `C` in the bases `Φ (h)` of its
cohomology. -/
theorem exists_isHarmonicBasis_iff_isMilnorTorsion
    (hc : ∀ q x, (c (q + 1)).equivFun (C.d q (q + 1) x) =
      coboundary (faces T) g (q + 1) q *ᵥ (c q).equivFun x)
    (hΦ : ∀ q (η : LinearMap.ker (A.covariantExtDerivLinear q)) (z : C.cycles q),
      Φ q (Submodule.Quotient.mk η) = C.homologyπ q z ↔
        IsDeRhamCocycle A T e q 0 (fun _ => η.1.1)
          (cochainExt (faces T) q ((c q).equivFun (C.iCycles q z)))) (t : ℝ) :
    (∃ Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ,
      IsHarmonicBasis A T e g h Z ∧
        (∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
        t = value (faces T) g Z) ↔
      Torsion.IsMilnorTorsion C c (fun q => (h q).map (Φ q)) t := by
  constructor
  · rintro ⟨Z, hZ, -, ht⟩
    have key : ∀ q j, ∃ ζ : C.cycles q, C.homologyπ q ζ = (h q).map (Φ q) j ∧
        (c q).equivFun (C.iCycles q ζ) = fun i => Z q i j := by
      intro q j
      obtain ⟨η, hη, hrel⟩ := (hZ q).2 j
      have hx : C.d q (q + 1) ((c q).equivFun.symm fun i => Z q i j) = 0 := by
        apply (c (q + 1)).equivFun.injective
        rw [hc, LinearEquiv.apply_symm_apply, map_zero]
        exact funext fun i => congrFun (congrFun ((hZ q).1 (q + 1)).1 i) j
      obtain ⟨ζ, hζ⟩ := Torsion.exists_cocycle_of_d_eq_zero C hx
      have hζZ : (c q).equivFun (C.iCycles q ζ) = fun i => Z q i j := by
        rw [hζ, LinearEquiv.apply_symm_apply]
      refine ⟨ζ, ?_, hζZ⟩
      rw [Module.Basis.map_apply, ← hη]
      exact ((hΦ q η ζ).2 (by rw [hζZ]; exact hrel)).symm
    choose ζ hζ hζZ using key
    exact (isMilnorTorsion_iff_eq_value hc hζ hζZ (fun q => ((hZ q).1 (q - 1)).2) t).2 ht
  · intro ht
    obtain ⟨Z, ζ, hζ, hζZ, hZ, hdet⟩ := exists_harmonic_cocycles hc fun q => (h q).map (Φ q)
    refine ⟨Z, fun q => ⟨hZ q, fun j => ?_⟩, hdet,
      (isMilnorTorsion_iff_eq_value hc hζ hζZ (fun q => (hZ q (q - 1)).2) t).1 ht⟩
    obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (h q j)
    have hrel := (hΦ q η (ζ q j)).1 (by rw [hζ, Module.Basis.map_apply]; exact congrArg (Φ q) hη)
    rw [hζZ] at hrel
    exact ⟨η, hη, hrel⟩

end Gauge.IsReidemeisterTorsion
