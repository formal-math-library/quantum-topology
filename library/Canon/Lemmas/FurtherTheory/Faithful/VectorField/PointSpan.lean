/-
The vectors of the points of a surface and the tangent vectors of a torus of representations span.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointField
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusEntries
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusGauge

/-!
# Spanning vectors along a torus of representations

The tangent vectors of a torus of monomial representations have the diagonal holomorphic forms, and
a holomorphic form orthogonal to the forms with support near the points is diagonal.  So these
vectors together span the tangent spaces over the complex numbers.

## Main results

* `FurtherTheory.Faithful.IsMonomial.exists_form_eq`: the diagonal holomorphic forms;
* `FurtherTheory.Faithful.InducedTorus.dComplex_eq_zero_of_pointVector`: the vectors span.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ι : RelatorGroup g →* SL(2, ℝ)} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ₀ : IrreducibleRep g n d}

/-- **The diagonal holomorphic forms** of a monomial representation are permuted forms. -/
theorem IsMonomial.exists_form_eq (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hρ : IsMonomial ρ₀ σ) {ψ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hψ : IsAdjointDifferential h ρ₀ ψ)
    (h0 : ∀ z ∈ upperHalfPlaneSet, ∀ i j, i ≠ j → ψ z i j = 0) :
    ∃ q : permutedForms ι σ, ∀ z ∈ upperHalfPlaneSet, diagonal (q.1 z) = ψ z := by
  let q : ℂ → Fin n → ℂ := upperHalfPlaneSet.indicator fun z i => ψ z i i
  have hqz : ∀ {z}, z ∈ upperHalfPlaneSet → diagonal (q z) = ψ z := fun {z} hz => by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [q, hz]
    · rw [diagonal_apply_ne _ hij, h0 z hz i j hij]
  refine ⟨⟨q, differentiableOn_pi.2 fun i => (hψ.1 i i).congr fun z hz => ?_, fun z => ?_,
    fun γ z hz i => ?_, fun z hz => indicator_of_notMem hz _⟩, fun z hz => hqz hz⟩
  · exact congrFun (indicator_of_mem hz _) i
  · by_cases hz : z ∈ upperHalfPlaneSet
    · rw [← hψ.2.1 ⟨z, hz⟩, ← trace_diagonal, hqz hz]
    · simp [q, hz]
  · obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    have h1 := hρ.entry_moebius hι hψ w hz i i
    have h2 := hρ.conj_apply w 1 i i
    rw [mul_one, ρ₀.holonomy_mul_star, one_apply_eq, one_apply_eq, mul_one] at h2
    rw [← h2, one_mul, deriv_moebius_eq _ hz, inv_mul_eq_iff_eq_mul₀
      (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), ← hqz hz, ← hqz (moebius_mem _ hz),
      diagonal_apply_eq, diagonal_apply_eq] at h1
    exact h1

namespace InducedTorus

variable (T : InducedTorus ι σ ρ₀) (a : Fin T.dim → ℂ)
  (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)

include hι

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g)

include hA hg

/-- The forms of the tangent vectors of the torus. -/
theorem isTangentForm_mfderiv (w : Fin T.dim → ℂ) :
    ∃ b, IsTangentForm h (T.rep a) (mfderiv 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n))
      (fun b => (T.rep b).toModuli) a w) b ∧
        ∀ z ∈ upperHalfPlaneSet, b z = diagonal ((T.form w).1 z) := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (T.rep a)
  have hu := T.isGaugeFamily hι
  refine ⟨_, IsTangentForm.of_family hL (.of_forall hu.isSmoothFamilyAt)
    ((hA.contMDiffAt_toModuli (by lia) (hu.isSmoothFamilyAt a)).mdifferentiableAt (by simp))
    (hu.isAffineSection (w, 0) a), fun z hz => ?_⟩
  let L : (Fin T.dim → ℂ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a => diagonal ((T.form a).1 z)
      map_add' := fun a b => by rw [map_add]; exact (diagonal_add _ _).symm
      map_smul' := fun c a => by
        rw [← Complex.coe_smul, map_smul]
        exact (diagonal_smul (c : ℂ) ((T.form a).1 z)).trans (Complex.coe_smul _ _) }
  rw [hu.dz_gaugeVariation _ a hz]
  simp only [T.inv_mul_dz_gauge _ hz]
  have h1 : cderiv (w, 0) (fun b => diagonal ((T.form b).1 z)) a = diagonal ((T.form w).1 z) := by
    rw [cderiv, map_zero, smul_zero, add_zero]
    exact congrArg (fun L : _ →L[ℝ] _ => L w) (L.toContinuousLinearMap.hasFDerivAt (x := a)).fderiv
  have h2 : Commute (T.gauge a z) (diagonal ((T.form w).1 z)) := commute_diagonal _ _
  rw [h1, h2.eq, mul_assoc, hu.mul_inv a hz, mul_one]

variable (hh : IsTeichmullerPoint h) (hpc : IsProperCocompact ι)
  {J : irreducibleModuli g n d →
    EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))

include hpc hJ

/-- **The vectors of the points and the tangent vectors of the torus span** the tangent spaces over
the complex numbers. -/
theorem dComplex_eq_zero_of_pointVector {f : irreducibleModuli g n d → ℂ}
    (hf : IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (fun m => J m) f (T.rep a).toModuli)
    (h1 : ∀ i j, i ≠ j → ∀ x ∈ upperHalfPlaneSet,
      dComplex (𝓡 (moduliDim g n)) f (T.rep a).toModuli (T.pointVector h a i j x) = 0)
    (h2 : ∀ w, dComplex (𝓡 (moduliDim g n)) f (T.rep a).toModuli
      (mfderiv 𝓘(ℝ, Fin T.dim → ℂ) (𝓡 (moduliDim g n)) (fun b => (T.rep b).toModuli) a w) = 0) :
    dComplex (𝓡 (moduliDim g n)) f (T.rep a).toModuli = 0 := by
  obtain ⟨χ, hχ⟩ : ∃ χ, IsCutoff ι χ := by
    obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hpc.exists_cutoff
    exact ⟨χ, h1, h2, h3, h4, h5⟩
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (T.rep a)
  obtain ⟨ψ, hψ, e⟩ := exists_formInner_eq_of_complex hι hpc hχ hg hh hL (hJ _)
    (ℓ := (dComplex (𝓡 (moduliDim g n)) f (T.rep a).toModuli).toLinearMap) hf.2
  obtain ⟨q, hq⟩ := (T.isMonomial_rep a).exists_form_eq hι hψ fun z hz i j hij => by
    have h3 := T.isTangentForm_pointVector a hA hg hh hι hpc hz hij
    have h4 := (e _ _ h3).symm.trans (h1 i j hij z hz)
    rw [T.formInner_pointVector a hA hg hh hι hpc hχ hz hij hψ h3] at h4
    simpa using (mul_eq_zero.1 h4).resolve_left (phaseAt_ne_zero _ _)
  obtain ⟨w, rfl⟩ := T.form.surjective q
  obtain ⟨b, hb, hbw⟩ := T.isTangentForm_mfderiv a hι hA hg w
  have h3 : ∀ z ∈ upperHalfPlaneSet, ψ z = 0 := fun z hz => by
    refine eq_zero_of_formInner_self hι hχ hψ ?_ hz
    rw [← h2 w]
    exact (hχ.formInner_congr fun z hz => by rw [hbw z hz, hq z hz]).trans (e _ _ hb).symm
  obtain ⟨F, -, hF, -⟩ := IsTangentForm.exists_holomorphic hL hg hh (hJ _)
  refine ContinuousLinearMap.ext fun v => (e v _ (hF v)).trans ?_
  rw [← conj_formInner, hχ.formInner_congr (b' := fun _ => 0) h3]
  simp [formInner]

end InducedTorus

end FurtherTheory.Faithful
