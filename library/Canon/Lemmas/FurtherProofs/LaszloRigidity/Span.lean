/-
The directions of lines through a monomial representation and the directions of its torus span.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.FormInner
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointSpan
import Canon.Lemmas.FurtherProofs.LaszloRigidity.PolarVelocity
import Canon.Lemmas.FurtherProofs.LaszloRigidity.TorusField

/-!
# Spanning vectors at monomial representations

The velocity of a bundle that is glued anew at a marked point by `1 + b s⁻¹ E_ij` is dual to an
entry of the holomorphic forms there.  So a covector that vanishes at these velocities, for enough
marked points, is given by a diagonal form, and it is zero when it vanishes at the tangent vectors
of the torus as well.

## Main results

* `LaszloRigidity.apply_eq_formInner_pullbackForm`: the form of a covector over conjugate markings.
* `LaszloRigidity.IsPolarVelocity.formInner_eq_entry`: the velocities are dual to the entries.
* `LaszloRigidity.eq_zero_of_isPolarVelocity`: the vectors span.
-/

open Complex Filter Topology Set Matrix FlatConnection QuantumRep.SUn
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace LaszloRigidity

section Pullback

variable {g n : ℕ} {d : ZMod n} {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : IrreducibleRep g n d} {a : SL(2, ℝ)} {b : ℂ → Matrix (Fin n) (Fin n) ℂ}
  {v : EuclideanSpace ℝ (Fin (moduliDim g n))}
  (ha : ∀ x, ∀ z ∈ upperHalfPlaneSet,
    moebius (markedGenerator h' x) (moebius a z) = moebius a (moebius (markedGenerator h x) z))

include ha

/-- The forms of a tangent vector over conjugate markings are moved to each other. -/
theorem isTangentForm_pullbackForm
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    (hb : IsTangentForm h' ρ v b) : IsTangentForm h ρ v (pullbackForm a b) := by
  obtain ⟨L, c, P, hL, hc, hP, hd⟩ := hb
  refine ⟨L, c, P ∘ moebius a, hL, hc, ⟨hP.contDiffOn.comp (contDiffOn_moebius a) fun z hz =>
    moebius_mem a hz, fun x z hz => ?_⟩, fun z hz => ?_⟩
  · rw [Function.comp_apply, ← ha x z hz, hP.apply_moebius x _ (moebius_mem a hz)]
    rfl
  · rw [(dz_comp (hP.differentiableAt (moebius_mem a hz)) (differentiableAt_moebius a hz)).1,
      hd _ (moebius_mem a hz)]
    rfl

/-- The form of a covector over a conjugate marking. -/
theorem apply_eq_formInner_pullbackForm (Q : QuantumModuli g n d) (hh : IsTeichmullerPoint h)
    (hh' : IsTeichmullerPoint h') {χ χ' : ℂ → ℝ} (hχ : IsCutoff (markingHom h) χ)
    (hχ' : IsCutoff (markingHom h') χ') {ψ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hψ : IsAdjointDifferential h' ρ ψ)
    {ℓ : EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ}
    (hℓ : letI := Q.charted; ∀ v b, IsTangentForm h' ρ v b → ℓ v = formInner χ' ψ b)
    (hb : letI := Q.charted; IsTangentForm h ρ v b) :
    ℓ v = formInner χ (pullbackForm a ψ) b := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨L, -, -, hL, -⟩ := id hb
  have hJ := (Q.complexStructureData h' hh' ρ.toModuli).2
  obtain ⟨F, hF, hFv, hFJ, -⟩ := IsTangentForm.exists_holomorphic hL hg hh' hJ
  obtain ⟨w, hw⟩ := IsTangentForm.exists_of_isAdjointDifferential hg hh' hL hψ
  have hA : (ampleMultiple n d / π ^ 2 : ℝ) ≠ 0 :=
    (div_pos (pos_of_mul_pos_right (ampleMultiple_pos Q) zero_le_two) (by positivity)).ne'
  have h1 : ∀ v,
      (ℓ v).im = (formInner χ (pullbackForm a ψ) (pullbackForm a (F v))).im := fun v => by
    have h2 := form_eq_formInner hh' hχ' hψ (hF v) hw (hFv v)
    rw [form_eq_formInner hh hχ (isAdjointDifferential_pullbackForm ha hψ)
      (isAdjointDifferential_pullbackForm ha (hF v)) (isTangentForm_pullbackForm ha hw)
      (isTangentForm_pullbackForm ha (hFv v)), ← hℓ v _ (hFv v)] at h2
    exact (mul_left_cancel₀ hA h2).symm
  have h2 : ℓ v = formInner χ (pullbackForm a ψ) (pullbackForm a (F v)) := by
    refine Complex.ext ?_ (h1 v)
    have h3 := h1 ((Q.complexStructureData h' hh' ρ.toModuli).1 v)
    rw [hχ.formInner_congr (b' := fun z => I • pullbackForm a (F v) z) fun z hz => ?_,
      formInner_smul, I_mul_im] at h3
    · rw [← h3, hℓ _ _ ((hFv v).I_smul hg hh' hJ), formInner_smul, ← hℓ _ _ (hFv v), I_mul_im]
    · rw [pullbackForm, hFJ v _ (moebius_mem a hz), smul_comm]
      rfl
  rw [h2]
  exact IsTangentForm.formInner_eq (markingHom_of hg hh) (isProperCocompact_markingHom hg hh) hχ
    (isAdjointDifferential_pullbackForm ha hψ) (isTangentForm_pullbackForm ha (hFv v)) hb

end Pullback

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The velocity of the bundles glued anew by `1 + b s⁻¹ E_ij` is dual to an entry of the
holomorphic forms at the marked point. -/
theorem IsPolarVelocity.formInner_eq_entry {d : ZMod N} {ρ : IrreducibleRep g N d}
    {v : EuclideanSpace ℝ (Fin (moduliDim g N))}
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N d)] {i j : Fin N}
    (hv : IsPolarVelocity h ρ (fun s => s⁻¹ • single i j 1) v) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {χ : ℂ → ℝ} (hχ : IsCutoff (markingHom h) χ)
    {ψ b : ℂ → Matrix (Fin N) (Fin N) ℂ} (hψ : IsAdjointDifferential h ρ ψ)
    (hb : IsTangentForm h ρ v b) : formInner χ ψ b = π * conj (ψ I i j) := by
  have h1 : AnalyticAt ℂ (fun s => star (ψ (mirror (I + s))) j i) 0 :=
    ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ j i)).analyticAt _).comp
      (LaszloHitchin.analyticAt_star_mirror hψ)
  have h2 : (fun s => (star (ψ (mirror (I + s))) * s⁻¹ • single i j (1 : ℂ)).trace) =
      fun s => star (ψ (mirror (I + s))) j i / (s - 0) := funext fun s => by
    rw [Matrix.mul_smul, trace_smul, trace_mul_single, MulOpposite.op_one, one_smul, sub_zero,
      smul_eq_mul, inv_mul_eq_div]
  rw [hv.formInner_eq hg hh hχ hψ hb fun k l => ?_, h2, TopologicalRecursion.residue_div_sub h1,
    add_zero, mirror_I, star_apply]
  · rfl
  · exact MeromorphicAt.mul (by fun_prop) (MeromorphicAt.const _ 0)

variable {σ : RelatorGroup g →* Equiv.Perm (Fin N)} {d : ZMod N} {ρ₀ : IrreducibleRep g N d}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- **Spanning vectors.**  A covector of type `(1, 0)` is zero if it vanishes at the tangent vectors
of the torus and at the velocities of the bundles that are glued anew by the loops `1 + b s⁻¹ E_ij`
at enough points of the surface. -/
theorem eq_zero_of_isPolarVelocity (Q : QuantumModuli g N d) (hh : IsTeichmullerPoint h)
    (hρ : IsMonomial ρ₀ σ) (form : V ≃ₗ[ℂ] permutedForms (markingHom h) σ) {a : V}
    (ha : IsIrreducible (torusTuple ρ₀ (form a)))
    {ℓ : EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ}
    (hℓ : ∀ v, ℓ (Q.complexStructure h hh (torusRep ρ₀ (form a)).toModuli v) = I * ℓ v)
    {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (h1 : letI := Q.charted; ∃ᶠ z in 𝓝[≠] z₀, ∃ (t : SL(2, ℝ))
      (h' : SurfaceGroupExtension g →* SL(2, ℝ)), IsTeichmullerPoint h' ∧
        (∀ x, markedGenerator h' x = t⁻¹ * markedGenerator h x * t) ∧ moebius t I = z ∧
          ∀ i j, i ≠ j → ∃ v, IsPolarVelocity h' (torusRep ρ₀ (form a))
            (fun s => s⁻¹ • single i j 1) v ∧ ℓ v = 0)
    (h2 : letI := Q.charted; ∀ w, ℓ (mfderiv 𝓘(ℝ, V) (𝓡 (moduliDim g N))
      (fun b => (torusRep ρ₀ (form b)).toModuli) a w) = 0) : ℓ = 0 := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hι := markingHom_of hg hh
  have hpc := isProperCocompact_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hpc
  obtain ⟨L, hL⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg)
    (torusRep ρ₀ (form a))
  obtain ⟨ψ, hψ, e⟩ := exists_formInner_eq_of_complex hι hpc hχ hg hh hL
    (Q.complexStructureData h hh _).2 (ℓ := ℓ.toLinearMap) hℓ
  have h3 : ∀ z ∈ upperHalfPlaneSet, ∀ i j, i ≠ j → ψ z i j = 0 := fun z hz i j hij => by
    refine ((hψ.1 i j).analyticOnNhd isOpen_upperHalfPlaneSet)
      |>.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
        hz₀ (h1.mono ?_) hz
    rintro _ ⟨t, h', hh', ht, rfl, h4⟩
    obtain ⟨v, hv, hv0⟩ := h4 i j hij
    have ht' : ∀ x, ∀ z ∈ upperHalfPlaneSet, moebius (markedGenerator h x) (moebius t z) =
        moebius t (moebius (markedGenerator h' x) z) := fun x z hz => by
      rw [← moebius_mul _ _ hz, ← moebius_mul _ _ hz, ht, mul_assoc, mul_inv_cancel_left]
    obtain ⟨χ', hχ'⟩ := exists_isCutoff (isProperCocompact_markingHom hg hh')
    obtain ⟨F, -, hF, -⟩ := IsTangentForm.exists_holomorphic hL hg hh'
      (Q.complexStructureData h' hh' _).2
    have h5 := apply_eq_formInner_pullbackForm ht' Q hh' hh hχ' hχ hψ e (hF v)
    rw [hv.formInner_eq_entry hg hh' hχ' (isAdjointDifferential_pullbackForm ht' hψ) (hF v)] at h5
    have h6 : deriv (moebius t) I * ψ (moebius t I) i j = 0 := by
      simpa [pullbackForm, hv0] using h5.symm
    exact (mul_eq_zero.1 h6).resolve_left (analyticAt_moebius t (by simp [upperHalfPlaneSet])).2
  obtain ⟨q, hq⟩ := (isMonomial_torusRep hρ ha).exists_form_eq hι hψ h3
  obtain ⟨w, rfl⟩ := form.surjective q
  have h4 := isTangentForm_torus Q.smooth_iff hg hρ form hι ha w
  have h5 : ∀ z ∈ upperHalfPlaneSet, ψ z = 0 := fun z hz => by
    refine eq_zero_of_formInner_self hι hχ hψ ?_ hz
    rw [← h2 w]
    exact (hχ.formInner_congr fun z hz => (hq z hz).symm).trans (e _ _ h4).symm
  obtain ⟨F, -, hF, -⟩ := IsTangentForm.exists_holomorphic hL hg hh
    (Q.complexStructureData h hh _).2
  refine ContinuousLinearMap.ext fun v => (e v _ (hF v)).trans ?_
  rw [← conj_formInner, hχ.formInner_congr (b' := fun _ => 0) h5]
  simp [formInner]

end LaszloRigidity
