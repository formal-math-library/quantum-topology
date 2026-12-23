/-
Sums of the twisted forms of tangent vectors of the irreducible locus.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.SurfaceFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm

/-!
# The twisted forms of tangent vectors

The twisted one-forms that represent tangent vectors of the irreducible locus add up, every twisted
one-form represents a vector, and the harmonic primitives of the variation of a family give the forms
of the derivatives of its classes.

## Main results

* `FurtherTheory.Faithful.IsTangentForm.exists_of_isAdjointDifferential`: every form has a vector.
* `FurtherTheory.Faithful.IsTangentForm.sum`: the forms of the coordinate vectors give all forms.
* `FurtherTheory.Faithful.IsHarmonicPrimitive.isTangentForm`: variations.
-/

open Complex Matrix Set Filter Topology FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n m : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]

namespace IsTangentForm

variable {ρ : IrreducibleRep g n d} {v v' : EuclideanSpace ℝ (Fin (moduliDim g n))}
  {b b' : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- The sum of two forms represents the sum of the tangent vectors. -/
theorem add (hb : IsTangentForm h ρ v b) (hb' : IsTangentForm h ρ v' b') :
    IsTangentForm h ρ (v + v') fun z => b z + b' z := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  obtain ⟨L', c', P', hL', rfl, hP', hd'⟩ := hb'
  obtain rfl := hL.unique hL'
  exact ⟨L, c + c', _, hL, map_add L c c', hP.add hP', fun z hz =>
    (dz_add (hP.differentiableAt hz) (hP'.differentiableAt hz)).1.trans (by rw [hd z hz, hd' z hz])⟩

/-- Real multiples of a form represent those of the tangent vector. -/
theorem smul (hb : IsTangentForm h ρ v b) (r : ℝ) :
    IsTangentForm h ρ (r • v) fun z => (r : ℂ) • b z := by
  obtain ⟨L, c, P, hL, rfl, hP, hd⟩ := hb
  exact ⟨L, r • c, _, hL, map_smul L r c, hP.const_smul r, fun z hz =>
    (dz_const_smul _ (hP.differentiableAt hz)).1.trans (by rw [hd z hz])⟩

/-- **Every twisted holomorphic form** represents a tangent vector. -/
theorem exists_of_isAdjointDifferential (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    (hb : IsAdjointDifferential h ρ b) : ∃ v, IsTangentForm h ρ v b := by
  obtain ⟨c, hc⟩ := exists_periodCocycle hg hh hb
  obtain ⟨P, hP, hPd, hPe⟩ := exists_cocyclePrimitive hh hb (X := 0)
    (c := fun x => c.1 (FreeGroup.of x)) fun x => by
      rw [hc, FreeGroup.map.of]
      simp
      rfl
  exact ⟨L c, L, c, P, hL, rfl, ⟨hP, hPe⟩, hPd⟩

/-- **Tangent vectors in complex coordinates**: the forms of the coordinate vectors give those of
all vectors. -/
theorem sum (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} (hL : IsTangentMap ρ L)
    {J} (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J)
    {D : (Fin m → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hD : ∀ v, D (I • v) = J (D v)) {f : Fin m → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hf : ∀ a, IsTangentForm h ρ (D (Pi.single a 1)) (f a)) (c : Fin m → ℂ) :
    IsTangentForm h ρ (D c) fun z => ∑ a, c a • f a z := by
  have h1 : ∀ a, IsTangentForm h ρ (D (Pi.single a (c a))) fun z => c a • f a z := fun a => by
    have e : (Pi.single a (c a) : Fin m → ℂ) =
        (c a).re • (Pi.single a 1 : Fin m → ℂ) + (c a).im • (I • Pi.single a 1 : Fin m → ℂ) := by
      funext b
      rcases eq_or_ne b a with rfl | hb
      · simp
      · simp [hb]
    rw [e, map_add, map_smul, map_smul, hD]
    refine (((hf a).smul _).add (((hf a).I_smul hg hh hJ).smul _)).congr fun z _ => ?_
    beta_reduce
    rw [smul_smul, ← add_smul, re_add_im]
  have h2 : ∀ s : Finset (Fin m), IsTangentForm h ρ (D (∑ a ∈ s, Pi.single a (c a)))
      fun z => ∑ a ∈ s, c a • f a z := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨L, 0, fun _ => 0, hL, by simp, ⟨contDiffOn_const, fun x z _ => by simp⟩,
        fun z _ => by simp [dz]⟩
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, map_add]
      exact (h1 a).add (by simpa using ih)
  simpa [Finset.univ_sum_single] using h2 Finset.univ

end IsTangentForm

variable (n) in
/-- The matrix with given entries, as a linear map. -/
def matCLM : EuclideanSpace ℂ (Fin n × Fin n) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap toVec.symm.toLinearMap

omit [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)] in
/-- The law of a harmonic primitive at the marked generators. -/
theorem IsHarmonicPrimitive.isAffineSection {ρ : IrreducibleRep g n d}
    {c : FreeGroup (Fin g × Fin 2) → Matrix (Fin n) (Fin n) ℂ}
    {Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)} (hΨ : IsHarmonicPrimitive h ρ c Ψ) :
    IsAffineSection h ρ (fun x => c (FreeGroup.of x)) fun z => matCLM n (Ψ z) := by
  refine ⟨((matCLM n).restrictScalars ℝ).contDiff.comp_contDiffOn hΨ.contDiffOn, fun x z hz => ?_⟩
  have h1 := hΨ.affine (FreeGroup.of x) z hz
  obtain ⟨A, hA⟩ := toVec.surjective (Ψ z)
  rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, ← hA, adjointRep_mk, ← map_add] at h1
  rw [h1, ← hA]
  exact (toVec.symm_apply_apply _).trans (congrArg (fun B => _ + _ * B * _)
    (toVec.symm_apply_apply A).symm)

/-- The harmonic primitive of the variation of a smooth family of representations gives the form of
the derivative of its classes. -/
theorem IsHarmonicPrimitive.isTangentForm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 0 < g) {F : P → IrreducibleRep g n d} {p : P}
    (hF : ∀ᶠ q in 𝓝 p, IsSmoothFamilyAt 𝓘(ℝ, P) F q) {e : P}
    {Ψ : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hΨ : IsHarmonicPrimitive h (F p) (variation (fun q => holonomyHom (F q)) p e) Ψ) :
    IsTangentForm h (F p) (mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun q => (F q).toModuli) p e)
      fun z => matCLM n (dz Ψ z) := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap hg (F p)
  exact ⟨L, ⟨_, variation_mem_tangentCocycles hF e⟩, fun z => matCLM n (Ψ z), hL,
    (hL.mfderiv_family hF ((hA.contMDiffAt_toModuli hg hF.self_of_nhds).mdifferentiableAt
      (by simp)) e).symm, hΨ.isAffineSection,
    fun z hz => (dz_clm _ (differentiableAt_of_contDiffOn hΨ.contDiffOn hz)).1⟩

end FurtherTheory.Faithful

end
