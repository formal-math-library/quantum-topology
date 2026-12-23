/-
Invariant holomorphic vector fields along a torus of monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coordinates
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Diagonal
import Canon.Lemmas.FurtherProofs.LaszloRigidity.InvariantForm
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LinearSolution
import Canon.Lemmas.FurtherProofs.LaszloRigidity.TorusPeriods

/-!
# Invariant vector fields along a torus

A holomorphic vector field that is invariant under the twists is tangent to the torus through a
monomial representation, at its irreducible points.  In the coordinates of the torus it is a
holomorphic function off a set of codimension two, periodic for a lattice, hence constant.

## Main results

* `LaszloRigidity.isTangentForm_torus`: the tangent vectors of the torus.
-/

open Complex Filter FlatConnection Function Matrix QuantumRep.SUn Set Topology
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ₀ : IrreducibleRep g n d}

/-- The diagonal matrices of a permuted form are holomorphic. -/
theorem differentiableOn_diagonal {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
    (q : permutedForms ι σ) : DifferentiableOn ℂ (fun z => diagonal (q.1 z)) upperHalfPlaneSet :=
  (diagonalLinearMap (Fin n) ℂ ℂ).toContinuousLinearMap.differentiable.comp_differentiableOn q.2.1

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

include hA hg

/-- **The tangent vectors of the torus** have constant diagonal forms. -/
theorem isTangentForm_torus {σ : RelatorGroup g →* Equiv.Perm (Fin n)} (hρ : IsMonomial ρ₀ σ)
    (form : V ≃ₗ[ℂ] permutedForms ι σ) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {a : V} (ha : IsIrreducible (torusTuple ρ₀ (form a))) (v : V) :
    IsTangentForm h (torusRep ρ₀ (form a)) (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n))
      (fun b => (torusRep ρ₀ (form b)).toModuli) a v) fun z => diagonal ((form v).1 z) := by
  refine ((isGaugeFamilyOn_torus form hρ hι).isTangentForm hA hg ha v).congr fun z hz => ?_
  let L : V →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a => diagonal ((form a).1 z)
      map_add' := fun a b => by rw [map_add]; exact (diagonal_add _ _).symm
      map_smul' := fun c a => by
        rw [← Complex.coe_smul, map_smul]
        exact (diagonal_smul (c : ℂ) ((form a).1 z)).trans (Complex.coe_smul _ _) }
  have := FiniteDimensional.complexToReal V
  have h1 : fderiv ℝ (fun b => diagonal ((form b).1 z)) a v = diagonal ((form v).1 z) :=
    congrArg (fun L : _ →L[ℝ] _ => L v) (L.toContinuousLinearMap.hasFDerivAt (x := a)).fderiv
  have h2 : Commute (torusGauge (form a) z) (diagonal ((form v).1 z)) := commute_diagonal _ _
  have h3 : torusGauge (form a) z * (torusGauge (form a) z)⁻¹ = 1 := by
    rw [Matrix.inv_eq_right_inv (torusGauge_mul_star _ z), torusGauge_mul_star]
  simp only [inv_mul_dz_torusGauge _ hz]
  rw [h1, h2.eq, mul_assoc, h3, mul_one]

variable (hh : IsTeichmullerPoint h)

include hh

/-- The torus is immersed. -/
theorem mfderiv_torus_injective {σ : RelatorGroup g →* Equiv.Perm (Fin n)} (hρ : IsMonomial ρ₀ σ)
    (form : V ≃ₗ[ℂ] permutedForms ι σ) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {a : V} (ha : IsIrreducible (torusTuple ρ₀ (form a))) {v : V}
    (hv : (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) (fun b => (torusRep ρ₀ (form b)).toModuli) a v :
      EuclideanSpace ℝ (Fin (moduliDim g n))) = 0) : v = 0 := by
  have hd := differentiableOn_diagonal (form v)
  have h1 : IsTangentForm h (torusRep ρ₀ (form a)) 0 fun z => diagonal ((form v).1 z) :=
    hv ▸ isTangentForm_torus hA hg hρ form hι ha v
  have h2 := h1.sub h1
  rw [sub_self] at h2
  refine form.map_eq_zero_iff.1 (Subtype.ext (funext fun z => ?_))
  by_cases hz : z ∈ upperHalfPlaneSet
  · exact diagonal_injective ((h1.eqOn hg hh h2 hd (hd.sub hd) hz).trans
      ((sub_self _).trans diagonal_zero.symm))
  · exact (form v).2.2.2.2 z hz

variable {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hX : ∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m))

include hX in
omit [FiniteDimensional ℂ V] in
/-- **Invariant vector fields are tangent to the torus.** -/
theorem exists_torusField [NeZero n] {x : Fin g × Fin 2} (hρ : IsMonomial ρ₀ (rotationHom n x))
    (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x))
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) :
    ∃ w : V → V, ∀ a, IsIrreducible (torusTuple ρ₀ (form a)) →
      IsTangentForm h (torusRep ρ₀ (form a)) (X (torusRep ρ₀ (form a)).toModuli)
        fun z => diagonal ((form (w a)).1 z) := by
  have hex : ∀ a, ∃ w, IsIrreducible (torusTuple ρ₀ (form a)) →
      IsTangentForm h (torusRep ρ₀ (form a)) (X (torusRep ρ₀ (form a)).toModuli)
        fun z => diagonal ((form w).1 z) := fun a => by
    by_cases ha : IsIrreducible (torusTuple ρ₀ (form a))
    swap
    · exact ⟨0, fun h => absurd h ha⟩
    obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (torusRep ρ₀ (form a))
    obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
    obtain ⟨f, hf, hfv, -, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
    have hm := isMonomial_torusRep hρ ha
    obtain ⟨q, hq⟩ := exists_permutedForm hι hm (hf (X (torusRep ρ₀ (form a)).toModuli))
      fun z hz i j hij => apply_eq_zero_of_isMonomial hA hg hh hX hm (hfv _)
        (differentiableOn_of_isAdjointDifferential (hf _)) hz hij
    refine ⟨form.symm q, fun _ => (hfv _).congr fun z hz => ?_⟩
    rw [LinearEquiv.apply_symm_apply, hq z hz]
  choose w hw using hex
  exact ⟨w, hw⟩

omit hA hg hh in
/-- The forms of the gauge transformations are linear in the parameter. -/
theorem differentiableAt_torusGauge {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
    (form : V ≃ₗ[ℂ] permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (a : V) :
    DifferentiableAt ℂ (fun b => (torusGauge (form b) z)⁻¹ * dz (torusGauge (form b)) z) a := by
  let L : V →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun a => diagonal ((form a).1 z)
      map_add' := fun a b => by rw [map_add]; exact (diagonal_add _ _).symm
      map_smul' := fun c a => by rw [map_smul]; exact diagonal_smul c ((form a).1 z) }
  simp only [inv_mul_dz_torusGauge _ hz]
  exact L.toContinuousLinearMap.differentiableAt

/-- **Invariant holomorphic vector fields are holomorphic in the coordinates of the torus.** -/
theorem differentiableAt_torusField {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {σ : RelatorGroup g →* Equiv.Perm (Fin n)} (hρ : IsMonomial ρ₀ σ)
    (form : V ≃ₗ[ℂ] permutedForms ι σ) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    {J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
    (hJf : ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (fun m => J m) m)
    (hXh : IsHolomorphicField (𝓡 (moduliDim g n)) (fun m => J m) X) {w : V → V}
    (hw : ∀ a, IsIrreducible (torusTuple ρ₀ (form a)) →
      IsTangentForm h (torusRep ρ₀ (form a)) (X (torusRep ρ₀ (form a)).toModuli)
        fun z => diagonal ((form (w a)).1 z)) {a : V}
    (ha : IsIrreducible (torusTuple ρ₀ (form a))) : DifferentiableAt ℂ w a := by
  have hG := isGaugeFamilyOn_torus form hρ hι
  set F : V → irreducibleModuli g n d := fun b => (torusRep ρ₀ (form b)).toModuli
  have hF : ∀ {f : irreducibleModuli g n d → ℂ} {b : V}, IsIrreducible (torusTuple ρ₀ (form b)) →
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (fun m => J m) f (F b) →
        DifferentiableAt ℂ (fun b => f (F b)) b := fun {f b} hb hf =>
    hG.differentiableAt_comp hA hg hb hJ (fun z hz => differentiableAt_torusGauge form hz b) hf
  obtain ⟨z, hm, hz⟩ := exists_isHolomorphicChart (hJf (F a)) (finrank_eq_two_mul (hJf (F a)))
  obtain ⟨Ω, hΩ, hΩo, haΩ⟩ := eventually_nhds_iff.1 ((hG.isOpen.eventually_mem ha).and
    ((hG.contMDiffAt hA hg ha).continuousAt.eventually (z.open_source.eventually_mem hm)))
  have hΦ : ∀ b ∈ Ω, ∀ i, DifferentiableAt ℂ (fun b => z (F b) i) b := fun b hb i =>
    hF (hΩ b hb).1 (hz.holomorphic _ (hΩ b hb).2 i)
  have hΦ' : DifferentiableOn ℂ (fun b => z (F b)) Ω := fun b hb =>
    (differentiableAt_pi.2 (hΦ b hb)).differentiableWithinAt
  have hd : ∀ b ∈ Ω, ∀ v, fderiv ℂ (fun b => z (F b)) b v = vectorIn (𝓡 (moduliDim g n)) z (F b)
      (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g n)) F b v) := fun b hb v => by
    ext i
    rw [fderiv_pi (φ := fun i b => z (F b) i) (hΦ b hb)]
    exact (congrArg (fun L : V →L[ℝ] ℂ => L v) ((hΦ b hb i).fderiv_restrictScalars ℝ)).symm.trans
      (hG.fderiv_comp hA hg (hΩ b hb).1 (hz.holomorphic _ (hΩ b hb).2 i).1 v)
  refine differentiableAt_of_apply_eq (A := fderiv ℂ fun b => z (F b))
    (Y := fun b => vectorIn (𝓡 (moduliDim g n)) z (F b) (X (F b)))
    (AnalyticAt.differentiableAt (AnalyticAt.fderiv
      (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hΩo hΦ' a haΩ)))
    ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    (differentiableAt_pi.2 fun i => hF ha (hXh _ _ (hz.eventually hm i)).self_of_nhds) ?_
  · rw [hd a haΩ] at hv
    exact mfderiv_torus_injective hA hg hh hρ form hι ha
      (hz.vectorIn_injective hm (hv.trans (funext fun _ => (map_zero _).symm)))
  · filter_upwards [hΩo.mem_nhds haΩ] with b hb
    rw [hd b hb]
    exact congrArg _ ((isTangentForm_torus hA hg hρ form hι (hΩ b hb).1 (w b)).eq hg hh
      (hw b (hΩ b hb).1) fun _ _ => rfl)

/-- **Invariant holomorphic vector fields are constant along the torus.** -/
theorem exists_eq_const_torusField [NeZero n] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (hgn : ¬(g = 2 ∧ n = 2)) {x : Fin g × Fin 2}
    (hρ : IsMonomial ρ₀ (rotationHom n x)) (form : V ≃ₗ[ℂ] permutedForms ι (rotationHom n x))
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hc : IsProperCocompact ι)
    {J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
    (hJf : ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (fun m => J m) m)
    (hXh : IsHolomorphicField (𝓡 (moduliDim g n)) (fun m => J m) X)
    (hX : ∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m)) :
    ∃ w : V, ∀ a, IsIrreducible (torusTuple ρ₀ (form a)) →
      IsTangentForm h (torusRep ρ₀ (form a)) (X (torusRep ρ₀ (form a)).toModuli)
        fun z => diagonal ((form w).1 z) := by
  obtain ⟨w, hw⟩ := exists_torusField hA hg hh hX hρ form hι
  obtain ⟨c, hc⟩ := exists_eq_const_torus hc hg hgn hρ form (f := w)
    (fun a ha => differentiableAt_torusField hA hg hh hρ form hι hJ hJf hXh hw ha)
    fun a l hl ha ha' => by
      obtain ⟨χ, κ, hκ, h1⟩ := exists_torusRep_add_eq hρ hl ha
      rw [← map_add] at h1
      have h2 := eqOn_conjugate_of_invariant hA hg hh hX h1 (hw a ha) (hw _ ha')
        (differentiableOn_diagonal _) (differentiableOn_diagonal _)
      refine form.injective (Subtype.ext (funext fun z => ?_))
      by_cases hz : z ∈ upperHalfPlaneSet
      · refine diagonal_injective ((h2 hz).trans ?_)
        change phaseMatrix κ * _ * star (phaseMatrix κ) = _
        rw [phaseMatrix, (commute_diagonal _ _).eq, mul_assoc]
        exact (congrArg _ (su_mul_star ⟨phaseMatrix κ, phaseMatrix_mem hκ⟩)).trans (mul_one _)
      · rw [(form (w (a + l))).2.2.2.2 z hz, (form (w a)).2.2.2.2 z hz]
  exact ⟨c, fun a ha => hc a ha ▸ hw a ha⟩

end LaszloRigidity

end
