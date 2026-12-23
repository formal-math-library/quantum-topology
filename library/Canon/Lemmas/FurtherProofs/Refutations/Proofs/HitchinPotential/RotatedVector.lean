/-
The printed formula for Hitchin's connection along a tangent vector and the same vector turned.
-/
import Canon.Lemmas.FurtherNotions.ProjectiveFlatness.Proofs.Theorem
import Canon.Lemmas.FurtherProofs.Refutations.Proofs.HitchinFactor

/-!
# The printed formula for Hitchin's connection along a vector and the same vector turned

Turning a tangent vector `v` of Teichmüller space by `√-1` multiplies the bivector `G(v)` with
`v[I] = G(v)·ω` by `√-1`.  So in `u(√-1 v) - √-1 u(v)` only the terms of order zero are left.

## Main results

* `FurtherProofs.exists_isBivectorDecomposition`: the bivector in a Hamiltonian frame.
* `FurtherProofs.mul_mem_verlindeFibre_of_isFormulaWithFactors`: the terms of order zero multiply
  the holomorphic sections.
-/

open FurtherTheory.Faithful Filter FlatConnection FurtherNotions.HitchinOperator QuantumRep.SUn
open Disproofs FurtherProofs.HitchinFlatness Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherProofs

section Frame

variable {g n r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}
  {H : Fin r → irreducibleModuli g n d → ℝ}
  {X Y : Fin r → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  {W : Fin r → Π p : IrrTotal Q, TangentSpace (𝓡 (moduliDim g n + 1)) p}

/-- Hitchin's tensor of a tangent vector of Teichmüller space in a Hamiltonian frame. -/
theorem exists_isBivectorDecomposition (hfr : letI := Q.charted; letI := Q.isManifold;
      IsHamiltonianFrame Q.projIrr Q.θ (curvatureMap Q) H X Y W)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c) (t : ℝ)
    {G : irreducibleModuli g n d →
      LinearMap.BilinForm ℂ (EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ)}
    (hG : ∀ m, IsContractedBivector (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (complexCovector (curvatureBilin Q m)) (G m)) :
    ∃ a : Fin r → Fin r → irreducibleModuli g n d → ℂ,
      (∀ i j, Q.IsSmoothFunction (fun m => (a i j m).re) ∧
        Q.IsSmoothFunction fun m => (a i j m).im) ∧
      ∀ q : IrrTotal Q, IsBivectorDecomposition (G (Q.projIrr q))
        (complexCovector (curvatureBilin Q (Q.projIrr q)))
        (fun X Y => curvatureBilin Q (Q.projIrr q) X Y) (fun i j => a i j (Q.projIrr q))
        fun i => Q.dproj q (W i q) := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨N, ⟨C⟩⟩ := exists_teichmullerCoordinates Q.two_le_genus
  have hC : ∀ h h' (e : SameMarkedStructure h h') (m : irreducibleModuli g n d),
      Q.complexStructure h e.1 m = Q.complexStructure h' e.2.1 m :=
    fun h h' e => complexStructure_congr Q e
  have hJ := contMDiff_complexStructure_dual (C := C) hfr
  have hD := differentiable_complexStructure hfr hJ
  obtain ⟨v, hv⟩ : ∃ v, C.dcoord (c t) (markingVelocity c t) = v := ⟨_, rfl⟩
  have hv' : ∀ m X, Q.complexStructureVariation c hc t m X =
      ∑ a, v a • coordVariation Q C (C.coord (c t)) a m X := fun m X => by
    rw [complexStructureVariation_eq_sum hC hD hc t, hv]
  have hJy := fun m => complexStructure_eq_lift (C := C) hC (hc.1 t) m
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hcov : ∀ m Y, complexCovector (curvatureBilin Q m) Y =
      (2 * Real.pi : ℂ) • Q.formCovector m Y := fun m Y => by
    ext v
    change ((2 * Real.pi * Q.form m v Y : ℝ) : ℂ) = (2 * Real.pi : ℂ) * (Q.form m v Y : ℂ)
    push_cast
    ring
  have hA := contMDiff_frameCoeff hfr hJ (C.coord (c t)) fun a => (v a : ℂ)
  refine ⟨_, fun i j => ⟨Complex.reCLM.contDiff.comp_contMDiff (hA i j),
    Complex.imCLM.contDiff.comp_contMDiff (hA i j)⟩, fun q α Z => ?_⟩
  have h1 : IsContractedBivector (Q.complexStructure (c t) (hc.1 t) (Q.projIrr q))
      (Q.complexStructureVariation c hc t (Q.projIrr q)) (Q.formCovector (Q.projIrr q))
      ((2 * Real.pi : ℂ) • G (Q.projIrr q)) :=
    ⟨fun α β => congrArg (_ * ·) ((hG _).symm α β), fun α β h =>
      (congrArg (_ * ·) ((hG _).vanish α β h)).trans (mul_zero _), fun α Y => by
      rw [← (hG _).contract α Y, hcov, map_smul]
      rfl⟩
  rw [hJy, funext (hv' (Q.projIrr q))] at h1
  have h2 := isBivectorDecomposition_frame hD hfr _ v _ h1 α Z
  have h3 : ∀ i, Q.dproj q (W i q) = X i (Q.projIrr q) := fun i => hfr.proj_lift i q
  simp only [h3]
  rw [hcov, map_smul]
  refine h2.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  have h4 : (curvatureBilin Q (Q.projIrr q) (X j (Q.projIrr q)) Z : ℂ) =
      2 * Real.pi * (Q.form (Q.projIrr q) (X j (Q.projIrr q)) Z : ℂ) := by
    change ((2 * Real.pi * Q.form _ _ Z : ℝ) : ℂ) = _
    push_cast
    ring
  rw [h4]
  simp only [mul_assoc (2 * Real.pi : ℂ), ← Finset.mul_sum]
  ring

end Frame

variable {Q : QuantumModuli 2 2 0}

/-- **The terms of the formula that depend on the tensor cancel** between a tangent vector and the
same vector turned.  If the operators `(Δ_G s + a ∇_{G∂F} s + b k f(v) s) / r(k + l)` give a
connection in the Verlinde bundle of level `k`, then `f(v') - √-1 f(v)` multiplies its holomorphic
sections, when `v'` is `v` turned by `√-1`. -/
theorem mul_mem_verlindeFibre_of_isFormulaWithFactors {r a b : ℂ} (hr : r ≠ 0) (hb : b ≠ 0) {l : ℕ}
    {F : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → irreducibleModuli 2 2 0 → ℝ}
    {f : (ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)) → ℝ → irreducibleModuli 2 2 0 → ℂ} {k : ℕ+}
    {u : (SurfaceGroupExtension 2 →* SL(2, ℝ)) → (Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)} (hu : IsFormulaWithFactors Q r a b l F f k u)
    (hp : PreservesFibres (path := IsSmoothMarkingCurve) (fun _ hc => hc.1)
      (fun h hh => Q.verlindeFibre k h hh) markingVelocity u (Q.IsSmoothVerlindeSection k))
    {c c' : ℝ → SurfaceGroupExtension 2 →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    (hc' : IsSmoothMarkingCurve c') {t : ℝ} (hct : c' t = c t)
    (hrot : ∀ m, IsRotatedVariation (Q.complexStructure (c t) (hc.1 t) m)
      (Q.complexStructureVariation c hc t m) (Q.complexStructureVariation c' hc' t m))
    {s : IrrTotal Q → ℂ} (hs : s ∈ Q.verlindeFibre k (c t) (hc.1 t)) :
    (fun p => (f c' t (Q.projIrr p) - Complex.I * f c t (Q.projIrr p)) * s p) ∈
      Q.verlindeFibre k (c t) (hc.1 t) := by
  let := Q.charted
  let := Q.isManifold
  have hJ : ∀ m, Q.complexStructure (c' t) (hc'.1 t) m = Q.complexStructure (c t) (hc.1 t) m := by
    have h1 : ∀ h hh, h = c t → ∀ m, Q.complexStructure h hh m =
        Q.complexStructure (c t) (hc.1 t) m := by
      rintro _ _ rfl m
      rfl
    exact h1 _ _ hct
  have hJJ : ∀ m v, Q.complexStructure (c t) (hc.1 t) m (Q.complexStructure (c t) (hc.1 t) m v) =
    -v := fun m v => (Q.complexStructureData (c t) (hc.1 t) m).2.1 v
  obtain ⟨S, hS, rfl⟩ := exists_isSmoothVerlindeSection (hasFlatVerlindeBundles_genusTwo Q) k
    (hc.1 t) hs
  -- the values of the operators
  obtain ⟨hU, hUe⟩ := satisfiesDeformationEquation_of_preservesFibres hp hS hc t
  obtain ⟨hU', hUe'⟩ := satisfiesDeformationEquation_of_preservesFibres hp hS hc' t
  have hext : ∀ c, IsSmoothMarkingCurve c → HasContinuousExtension (fun p : IrrTotal Q => p.1)
      (u (c t) (markingVelocity c t) (S (c t))) := fun c hc => by
    obtain ⟨-, -, ⟨u₀, hu₀⟩, h1⟩ := (FurtherNotions.exists_hitchinConnection_projectivelyFlat le_rfl
      le_rfl 0 (.inr ⟨rfl, rfl, rfl⟩)).2.2.2 Q (isAmple_genusTwo Q) k
    obtain ⟨⟨-, h1⟩, -, hop, -⟩ := h1 u₀ hu₀
    obtain ⟨E, hE, hEu⟩ := (sub_mem (h1 S hS c hc t) (hp S hS c hc t)).2.2
    obtain ⟨E₀, hE₀, hE₀u⟩ := hop.continuous_extension c hc t _ (hS.1 _ (hc.1 t))
    refine ⟨E + E₀, hE.add hE₀, fun p => ?_⟩
    rw [Pi.add_apply, hEu, hE₀u]
    simp [derivSubOperator]
  simp only [hJ] at hUe'
  rw [hct] at hU' hUe'
  have hext' := hext c' hc'
  rw [hct] at hext'
  set U := u (c t) (markingVelocity c t) (S (c t))
  set U' := u (c t) (markingVelocity c' t) (S (c t))
  have hmem : U' - Complex.I • U ∈ Q.verlindeFibre k (c t) (hc.1 t) := by
    refine ⟨sub_mem hU' (Submodule.smul_mem _ _ hU), fun p w w' hw => ?_, ?_⟩
    · obtain ⟨D, hD, hDp⟩ := exists_dprojL Q p
      obtain ⟨w₁, hw₁⟩ := hD (Q.complexStructureVariation c hc t (Q.projIrr p) (Q.dproj p w))
      obtain ⟨w₂, hw₂⟩ := hD (Q.complexStructureVariation c' hc' t (Q.projIrr p) (Q.dproj p w))
      rw [← hDp] at hw₁ hw₂
      have h1 := hUe p w w' w₁ hw hw₁
      have h2 := hUe' p w w' w₂ hw hw₂
      have h3 : Q.cov k (S (c t)) p w₂ = Complex.I * Q.cov k (S (c t)) p w₁ :=
        hs.2.1 p w₁ w₂ (by rw [hw₂, hrot, hw₁])
      change Q.cov k _ p w' = Complex.I * Q.cov k _ p w
      rw [cov_sub hU' (Submodule.smul_mem _ _ hU), cov_sub hU' (Submodule.smul_mem _ _ hU),
        Q.cov_smul k hU.1, Q.cov_smul k hU.1]
      linear_combination h2 - Complex.I * h1 - h3
    · obtain ⟨E, hE, hEU⟩ := hext c hc
      obtain ⟨E', hE', hEU'⟩ := hext'
      exact ⟨fun x => E' x - Complex.I * E x, hE'.sub (continuous_const.mul hE), fun p =>
        congrArg₂ (fun x y => x - Complex.I * y) (hEU' p) (hEU p)⟩
  -- the formula in a Hamiltonian frame
  obtain ⟨R, H, hH, hH0, -⟩ := exists_functions_twistModuli Q
  obtain ⟨X, Y, W, hfr⟩ := exists_isHamiltonianFrame Q hH hH0
  obtain ⟨G, hG, hB⟩ := hu c hc t
  obtain ⟨G', hG', hB'⟩ := hu c' hc' t
  rw [hct] at hB'
  obtain ⟨A, hA, hAG⟩ := exists_isBivectorDecomposition hfr hc t hG
  have hW : ∀ p i Y, curvatureBilin Q (Q.projIrr p) (Q.dproj p (W i p)) Y =
      Q.dFunction (H i) (Q.projIrr p) Y := fun p i Y => by
    have h1 : Q.dproj p (W i p) = X i (Q.projIrr p) := hfr.proj_lift i p
    rw [h1]
    exact hfr.form_hamiltonian i _ Y
  have hAG' : ∀ p : IrrTotal Q, IsBivectorDecomposition (G' (Q.projIrr p))
      (complexCovector (curvatureBilin Q (Q.projIrr p)))
      (fun X Y => curvatureBilin Q (Q.projIrr p) X Y)
      (fun i j => Complex.I * A i j (Q.projIrr p)) fun i => Q.dproj p (W i p) := fun p α Y => by
    have h1 := (hG' (Q.projIrr p)).contract α Y
    rw [hJ, hrot, hJJ] at h1
    have h2 := (hG (Q.projIrr p)).contract α Y
    rw [h1, map_neg]
    simp only [mul_assoc Complex.I, ← Finset.mul_sum]
    rw [← hAG p α Y, h2]
    linear_combination (1 / 2) * α _ * Complex.I_sq
  have hval : ∀ p, U' p - Complex.I * U p = b * k / (r * (k + l)) *
      ((f c' t (Q.projIrr p) - Complex.I * f c t (Q.projIrr p)) * S (c t) p) := fun p => by
    have h1 := hB _ hs.1 p R A H W hA hH (.of_forall (hW ·)) (.of_forall hAG)
    have h2 := hB' _ hs.1 p R (fun i j m => Complex.I * A i j m) H W (fun i j => ⟨?_, ?_⟩) hH
      (.of_forall (hW ·)) (.of_forall hAG')
    · have h3 : ∀ i j, Q.cov k (fun q => Complex.I * (A i j (Q.projIrr q) *
          Q.cov k (S (c t)) q (W j q))) p (W i p) = Complex.I * Q.cov k (fun q =>
            A i j (Q.projIrr q) * Q.cov k (S (c t)) q (W j q)) p (W i p) := fun i j =>
        StatementNotions.cov_const_mul _ _ _ _
      simp only [mul_assoc Complex.I, h3, ← Finset.mul_sum] at h2
      refine (congrArg₂ (fun x y => x - Complex.I * y) h2 h1).trans ?_
      ring
    · have h3 : Q.IsSmoothFunction fun m => -(A i j m).im := (hA i j).2.neg
      simpa using h3
    · simpa using (hA i j).1
  have hne : b * k / (r * (k + l)) ≠ 0 := by
    have h1 : (k : ℂ) + l ≠ 0 := by exact_mod_cast (Nat.add_pos_left k.pos l).ne'
    have h2 : (k : ℂ) ≠ 0 := by exact_mod_cast k.pos.ne'
    positivity
  convert! Submodule.smul_mem _ (b * k / (r * (k + l)))⁻¹ hmem using 1
  funext p
  exact (inv_mul_eq_iff_eq_mul₀ hne).2 (hval p) |>.symm

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
