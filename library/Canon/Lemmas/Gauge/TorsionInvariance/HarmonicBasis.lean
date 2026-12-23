/-
Harmonic cocycles of given bases of the cohomology on any triangulation.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.DeRhamHomology

/-!
# Harmonic cocycles on any triangulation

For a flat connection with local frames, the classes of given bases of its cohomology have harmonic
cocycles on every triangulation with a system of frames, and the determinants in the torsion are not
zero.

## Main results

* `Gauge.IsReidemeisterTorsion.exists_isHarmonicBasis_of_frames`: the harmonic cocycles exist.
* `Gauge.IsReidemeisterTorsion.IsHarmonicBasis.exists_eq_add`: other cocycles in the same classes
  differ from them by coboundaries.
-/

namespace Gauge.IsReidemeisterTorsion

open CategoryTheory
open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

section Complex

variable {N r : ℕ} {F : Finset (Finset (Fin N))}
  {g : Finset (Fin N) → Finset (Fin N) → Matrix (Fin r) (Fin r) ℝ}
  (hd : ∀ q, coboundary F g (q + 2) (q + 1) * coboundary F g (q + 1) q = 0)

/-- The cochain complex of the coordinate spaces of a local system. -/
def frameComplex : CochainComplex (ModuleCat ℝ) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of ℝ (Face F q × Fin r → ℝ))
    (fun q => ModuleCat.ofHom (Matrix.mulVecLin (coboundary F g (q + 1) q))) fun q => by
      rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, show coboundary F g (q + 1 + 1) (q + 1) *
        coboundary F g (q + 1) q = 0 from hd q, Matrix.mulVecLin_zero]
      rfl

/-- The standard basis of the cochains of a local system. -/
def frameComplexBasis (q : ℕ) : Module.Basis (Face F q × Fin r) ℝ ((frameComplex hd).X q) :=
  Pi.basisFun ℝ (Face F q × Fin r)

/-- The coboundary in the standard bases. -/
theorem frameComplexBasis_equivFun_d (q : ℕ) (x : (frameComplex hd).X q) :
    (frameComplexBasis hd (q + 1)).equivFun ((frameComplex hd).d q (q + 1) x) =
      coboundary F g (q + 1) q *ᵥ (frameComplexBasis hd q).equivFun x := by
  have h : (frameComplex hd).d q (q + 1) =
      ModuleCat.ofHom (Matrix.mulVecLin (coboundary F g (q + 1) q)) :=
    CochainComplex.of_d (fun q => ModuleCat.of ℝ (Face F q × Fin r → ℝ))
      (fun q => ModuleCat.ofHom (Matrix.mulVecLin (coboundary F g (q + 1) q))) q
  rw [h]
  rfl

end Complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r : ℕ} {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {T : TriangulationB M} {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
  {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (A.twistedCohomology q)}

variable (h) in
/-- **Harmonic cocycles exist.**  On every triangulation with a system of frames, given bases of the
cohomology have harmonic cocycles, and the determinants in the torsion are not zero. -/
theorem exists_isHarmonicBasis_of_frames (hA : HasLocalFrames A B r)
    (hFS : IsFrameSystem A B T e g) :
    ∃ Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ, IsHarmonicBasis A T e g h Z ∧
      ∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0 := by
  have hd := hFS.coboundary_mul_coboundary
  have hc := frameComplexBasis_equivFun_d hd
  choose Φ hΦ using exists_deRham_equiv_homology hA hFS hc
  obtain ⟨t, ht, -⟩ := Torsion.existsUnique_isMilnorTorsion _ (frameComplexBasis hd)
    (fun q => (h q).map (Φ q)) (m := T.numVertices) fun q hq => by
      have := isEmpty_face_of_le (faces T) hq
      exact (frameComplexBasis hd q).equivFun.injective.subsingleton
  obtain ⟨Z, hZ, hdet, -⟩ := (exists_isHarmonicBasis_iff_isMilnorTorsion hc hΦ t).2 ht
  exact ⟨Z, hZ, hdet⟩

/-- Cocycles in the classes of given bases differ from the harmonic ones by coboundaries. -/
theorem IsHarmonicBasis.exists_eq_add (hA : HasLocalFrames A B r) (hFS : IsFrameSystem A B T e g)
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ} (hZ : IsHarmonicBasis A T e g h Z)
    {q : ℕ} {Y : Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hY : ∀ j, ∃ η : LinearMap.ker (A.covariantExtDerivLinear q),
      (Submodule.Quotient.mk η : A.twistedCohomology q) = h q j ∧
        IsDeRhamCocycle A T e q 0 (fun _ => η.1.1) (cochainExt (faces T) q fun a => Y a j)) :
    ∃ u : Matrix (Face (faces T) (q - 1) × Fin r) (Fin (k q)) ℝ,
      Y = Z q + coboundary (faces T) g q (q - 1) * u := by
  have key : ∀ j, ∃ b, (coboundary (faces T) g q (q - 1)).mulVec b =
      (fun a => Y a j) - fun a => Z q a j := fun j => by
    obtain ⟨η, hη, hrel⟩ := hY j
    obtain ⟨η', hη', hrel'⟩ := (hZ q).2 j
    have hrel' : IsDeRhamCocycle A T e q 0 (fun _ => η'.1.1)
      (cochainExt (faces T) q fun a => Z q a j) := hrel'
    refine (mem_coboundaries_iff hA hFS (η := η - η') ?_).1
      (Submodule.mem_comap.1 ((Submodule.Quotient.eq _).1 (hη.trans hη'.symm)))
    refine (hrel.add (hrel'.smul (-1))).congr (fun _ _ x _ => by simp [sub_eq_add_neg])
      fun t _ _ => ?_
    rw [cochainExt_sub, neg_one_smul]
  choose b hb using key
  refine ⟨Matrix.of fun i j => b j i, ?_⟩
  ext a j
  rw [Matrix.add_apply]
  exact eq_add_of_sub_eq' (congrFun (hb j) a).symm

end

end Gauge.IsReidemeisterTorsion
