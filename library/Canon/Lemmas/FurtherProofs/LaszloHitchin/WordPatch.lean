/-
Hitchin's operators in the coordinates of words.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Family
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.SymbolForm
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SectionVelocity
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SugawaraOperator
import Canon.Lemmas.FurtherProofs.LaszloHitchin.SymbolSeries
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordFrame

/-!
# Hitchin's operators in the coordinates of words

The derivatives of the sections of moving vacua are given, in homogeneous coordinates from a chart
of words, by operators of order two.  Their symbol is the symbol of Hitchin's operators: both are a
residue of the square of the matrix of series of a covector.

## Main results

* `LaszloHitchin.exists_movingVacuum`: a moving vacuum through every holomorphic section.
* `LaszloHitchin.IsWordChart.symbol_eq`: the symbol.
* `LaszloHitchin.IsWordChart.coneOperator_eq`: the derivatives of the sections.
* `LaszloHitchin.IsWordChart.exists_isConePatch`: the operators near every point.
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute
  LaszloLoops CFT LieAlgebra FarTopology.ConformalBlocks
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {T E : Type} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)}
  {W W' : Set T} {B B' : Set E} {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
  {m : T → E → irreducibleModuli g N 0} {κ : T → Q.Total → List (RootFactor N) → ℂ}

/-- Charts of words can be restricted. -/
theorem IsWordChart.mono (hC : IsWordChart Q h hh W B L m) (hW : IsOpen W') (hB : IsOpen B')
    (hW' : W' ⊆ W) (hB' : B' ⊆ B) : IsWordChart Q h hh W' B' L m where
  toIsWordMap := hC.toIsWordMap.mono hW hB hW' hB'
  finrank_eq := hC.finrank_eq
  injOn y hy := (hC.injOn y (hW' hy)).mono hB'
  injective_mfderiv y hy x hx := hC.injective_mfderiv y (hW' hy) x (hB' hx)

/-- **A moving vacuum** through every holomorphic section. -/
theorem exists_movingVacuum [FiniteDimensional ℝ T]
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hκ : IsComparisonFamily Q hN h hh W κ) {y : T} (hy : y ∈ W) {e : T} {v : ℂ → ℂ}
    {ℓ : LaurentSeries ℂ}
    (hv : IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) {k : ℕ+} {s : IrrTotal Q → ℂ}
    (hsk : s ∈ Q.verlindeFibre k (h y) (hh y)) :
    ∃ (U : Set T) (φ : T → Dual ℂ (vacuumModule hN k)) (F : T → IrrTotal Q → ℂ) (a : ℂ),
      IsOpen U ∧ y ∈ U ∧ (∀ z ∈ U, φ z ∈ vacuaFibre hN k (mirrorMarking (h z)) ∧
        IsSectionOf hN k (h z) (κ z) (φ z) (F z)) ∧ (∀ u, ContDiffOn ℝ ∞ (fun z => φ z u) U) ∧
      F y = s ∧ ∀ u, HasLineDerivAt ℝ (fun z => φ z u)
        (φ y (vectorFieldOperator hN k ℓ u) + a * φ y u) y e := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨U', d, F, hyU', hF⟩ := exists_isVacuumFrame Q.two_le_genus hN k (t₀ := y) (.of_forall hh)
    (.of_forall fun t x i j => (hs x i j).contDiffAt)
  obtain ⟨φ₀, ⟨hφ₀, hφ₀s⟩, -⟩ := LaszloVacuum.hasVacua (hκ.isComparison hs hy) k s hsk
  rw [← hF.span_eq y hyU'] at hφ₀
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hφ₀
  have h0y : y = y + (0 : ℝ) • e := by simp
  obtain ⟨a, ha⟩ := hF.hasDerivAt (fun τ : ℝ => y + τ • e) (by fun_prop) 0 (h0y ▸ hyU') v ℓ hv hℓ
  have hφ : ∀ z ∈ U', ∑ i, c i • F i z ∈ vacuaFibre hN k (mirrorMarking (h z)) := fun z hz =>
    hF.span_eq z hz ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hφs : ∀ u, ContDiffOn ℝ ∞ (fun z => (∑ i, c i • F i z) u) U' := fun u => by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun i _ => contDiffOn_const.mul (hF.contDiffOn i u)
  obtain ⟨S, hS⟩ := hκ.exists_isSectionOf hF.isOpen hφ hφs
  refine ⟨W ∩ U', fun z => ∑ i, c i • F i z, S, a, hκ.isOpen.inter hF.isOpen, ⟨hy, hyU'⟩,
    fun z hz => ⟨hφ z hz.2, (hS z hz).2.1⟩, fun u => (hφs u).mono Set.inter_subset_right,
    (hS y ⟨hy, hyU'⟩).2.1.unique hφ₀s (hh _), fun u => ?_⟩
  have h1 := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (ha i u).const_mul (c i)
  rw [← h0y] at h1
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun τ => ?_)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

/-- Homogeneous holomorphic functions of homogeneous coordinates are sections. -/
theorem IsConeFrame.isSectionFamily {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {W : Set T} {O : Set (IrrTotal Q)}
    {Z : T → IrrTotal Q → V} (hZ : IsConeFrame h hh W O Z) {G : T × V → F}
    (hG : ∀ y ∈ W, ∀ p ∈ O, ContDiffAt ℝ ∞ G (y, Z y p))
    (hG' : ∀ y ∈ W, ∀ p ∈ O, DifferentiableAt ℂ (fun z => G (y, z)) (Z y p))
    (hGs : ∀ (y : T) (a : ℂ) (z : V), a ≠ 0 → G (y, a • z) = a • G (y, z)) :
    IsSectionFamily h hh W O fun y p => G (y, Z y p) where
  contMDiffOn x hx := ((hG x.1 hx.1 x.2 hx.2).contMDiffAt.comp x
    ((contMDiffAt_fst).prodMk_space (hZ.contMDiffAt hx.1 hx.2))).contMDiffWithinAt
  smul_eq y hy p hp b p' hb := by
    rw [hZ.smul_eq y hy p hp b p' hb, hGs y b _ (Circle.coe_ne_zero b)]
  isHolomorphicSection y hy p hp := by
    refine (hZ.isHolomorphicSection y hy p hp).comp (φ := fun z => G (y, z))
      ((hZ.contMDiffAt_right hy hp).mdifferentiableAt (by simp)) (hG' y hy p hp) ?_
    refine fderiv_ray_self (hG' y hy p hp) ?_
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    rw [hGs y a _ ha, pow_one]

variable {O : Set (IrrTotal Q)} {Z : T → IrrTotal Q → ℂ × E}

/-- The derivative of the quotient of the coordinates. -/
theorem fderiv_inv_smul {z : ℂ × E} (h0 : z.1 ≠ 0) (w : ℂ × E) :
    fderiv ℂ (fun z : ℂ × E => z.1⁻¹ • z.2) z w = z.1⁻¹ • (w.2 - w.1 • z.1⁻¹ • z.2) := by
  have h1 : HasFDerivAt (fun z : ℂ × E => z.1⁻¹ • z.2) _ z := ((hasDerivAt_inv h0).hasFDerivAt.comp
    z (hasFDerivAt_fst (𝕜 := ℂ) (p := z))).smul (hasFDerivAt_snd (𝕜 := ℂ) (p := z))
  rw [h1.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, smul_sub, smul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- The velocity of the coefficients of the words, and the velocity of the classes. -/
theorem IsWordMap.mfderiv_eq_dproj (hC : IsWordMap Q h hh W B L m)
    (hZ : IsConeFrame h hh W' O Z) (hW : W' ⊆ W) (hZm : ∀ y ∈ W', ∀ p ∈ O, (Z y p).1 ≠ 0 ∧
      (Z y p).1⁻¹ • (Z y p).2 ∈ B ∧ m y ((Z y p).1⁻¹ • (Z y p).2) = Q.projIrr p) {y : T}
    (hy : y ∈ W') {p : IrrTotal Q} (hp : p ∈ O) {b : ℂ × E} {a : ℂ}
    {v : EuclideanSpace ℝ (Fin (moduliDim g N + 1))}
    (hb : (Z y p).1 • b = a • Z y p + vcov 1 (Z y) p v) : letI := Q.charted
    (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) ((Z y p).1⁻¹ • (Z y p).2)
      (b.2 - b.1 • (Z y p).1⁻¹ • (Z y p).2) : EuclideanSpace ℝ (Fin (moduliDim g N))) =
        Q.dproj p v := by
  let := Q.charted
  obtain ⟨h0, hB, -⟩ := hZm y hy p hp
  let q : ℂ × E → E := fun z => z.1⁻¹ • z.2
  have hq : DifferentiableAt ℂ q (Z y p) :=
    (differentiableAt_fst.fun_inv h0).smul differentiableAt_snd
  have hZd := (hZ.contMDiffAt_right hy hp).mdifferentiableAt (by simp)
  have hqZ : fderiv ℂ q (Z y p) (Z y p) = 0 := by
    rw [fderiv_inv_smul h0, smul_inv_smul₀ h0, sub_self, smul_zero]
  -- the velocity of the coefficients
  have h1 : vcov 0 (fun p => q (Z y p)) p v = b.2 - b.1 • q (Z y p) := by
    have h2 : fderiv ℂ q (Z y p) (vcov 1 (Z y) p v) = fderiv ℂ q (Z y p) ((Z y p).1 • b) := by
      rw [hb, map_add, map_smul, hqZ, smul_zero, zero_add]
    rw [vcov_comp hZd hq (by rw [hqZ, Nat.cast_zero, zero_smul]), h2, map_smul, fderiv_inv_smul h0,
      smul_inv_smul₀ h0]
  have hd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) (q (Z y p)) :=
    (ContMDiffAt.comp (q (Z y p)) (f := fun x => (y, x)) (g := fun q : T × E => m q.1 q.2)
      (hC.contMDiffOn.contMDiffAt ((hC.isOpen_left.prod hC.isOpen_right).mem_nhds ⟨hW hy, hB⟩))
      (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
  have h2 : m y ∘ (fun p => q (Z y p)) =ᶠ[𝓝 p] Q.projIrr := by
    filter_upwards [hZ.isOpen_right.mem_nhds hp] with p' hp' using (hZm y hy p' hp').2.2
  rw [vcov_zero] at h1
  rw [← h1]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g N + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (moduliDim g N)) => L v)
    ((mfderiv_comp p hd ((hq.restrictScalars ℝ).mdifferentiableAt.comp p hZd)).symm.trans
      h2.mfderiv_eq)


/-- **The symbol in the coordinates of words.** -/
theorem IsWordChart.symbol_eq [NeZero N] [FiniteDimensional ℂ E] (hC : IsWordChart Q h hh W B L m)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hZ : IsConeFrame h hh W' O Z) (hW : W' ⊆ W) (hZm : ∀ y ∈ W', ∀ p ∈ O, (Z y p).1 ≠ 0 ∧
      (Z y p).1⁻¹ • (Z y p).2 ∈ B ∧ m y ((Z y p).1⁻¹ • (Z y p).2) = Q.projIrr p) {y : T}
    (hy : y ∈ W') {p : IrrTotal Q} (hp : p ∈ O) {e : T} {v : ℂ → ℂ} {ℓ : LaurentSeries ℂ}
    (hv : IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) {M : ℕ}
    (hM : ∀ k < -(M : ℤ), ℓ.coeff k = 0)
    {b b' : ℕ → ℕ → Fin (finrank ℂ (SpecialLinear.sl (Fin N) ℂ)) → ℂ × E}
    (hb : letI := Q.charted
      ∀ i ∈ Finset.range M, ∀ j ∈ Finset.range M, ∀ a,
        IsLoopVelocity Q (h y) (wordAt L ((Z y p).1⁻¹ • (Z y p).2)) (-(i + 1)) (slBasis N a)
          (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) ((Z y p).1⁻¹ • (Z y p).2)
            ((b i j a).2 - (b i j a).1 • (Z y p).1⁻¹ • (Z y p).2)) ∧
        IsLoopVelocity Q (h y) (wordAt L ((Z y p).1⁻¹ • (Z y p).2)) (-(j + 1))
          ((slTraceForm N).dualBasis SpecialLinear.traceForm_nondegenerate (slBasis N) a)
          (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) ((Z y p).1⁻¹ • (Z y p).2)
            ((b' i j a).2 - (b' i j a).1 • (Z y p).1⁻¹ • (Z y p).2)))
    {X : EuclideanSpace ℝ (Fin (moduliDim g N))} {β : ℂ × E →ₗ[ℂ] ℂ} (hβ : IsFormCovector Q (Z y) p
      (Q.complexStructure (h y) (hh y) (Q.projIrr p)) X β) :
    -(2 : ℂ)⁻¹ * ∑ i ∈ Finset.range M, ∑ j ∈ Finset.range M, ℓ.coeff (-1 - i - j) *
      ∑ a, β ((Z y p).1 • b i j a) * β ((Z y p).1 • b' i j a) =
        -hitchinTensorValue (Q.curvatureForm (Q.projIrr p))
          (Q.complexStructure (h y) (hh y) (Q.projIrr p))
          (variation Q h hh e y (Q.projIrr p)) X / 4 := by
  let := Q.charted
  obtain ⟨h0, hB, hm⟩ := hZm y hy p hp
  set ξ := (Z y p).1⁻¹ • (Z y p).2
  obtain ⟨ρ, hρ, hρm⟩ := hC.exists_glues y (hW hy) ξ hB
  have hc : IsSmoothMarkingCurve fun τ : ℝ => h (y + τ • e) :=
    ⟨fun τ => hh _, fun x i j => (hs x i j).comp (by fun_prop)⟩
  have h0y : y + (0 : ℝ) • e = y := by simp
  obtain ⟨θ, hθ, hθ0, hθv, hθx⟩ := exists_residueForm Q hc (ρ := ρ) (w := wordAt L ξ)
    (by rwa [h0y]) X
  rw [hρm, hm] at hθv hθx
  have hJ : Q.complexStructure (h (y + (0 : ℝ) • e)) (hc.1 0) =
      Q.complexStructure (h y) (hh y) := by
    have h1 : ∀ y', y' = y →
        Q.complexStructure (h y') (hh y') = Q.complexStructure (h y) (hh y) := by
      rintro _ rfl
      rfl
    exact h1 _ h0y
  have hV : 2 * finrank ℂ (ℂ × E) = moduliDim g N + 2 := by
    rw [finrank_prod, finrank_self, ← hC.finrank_eq]
    ring
  have key : ∀ (i : ℕ) (x : SpecialLinear.sl (Fin N) ℂ) (b : ℂ × E),
      IsLoopVelocity Q (h y) (wordAt L ξ) (-(i + 1)) x
        (mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) ξ (b.2 - b.1 • ξ)) →
          β ((Z y p).1 • b) = Matrix.trace (coeffMatrix θ i * x.1) := by
    rintro i x b ⟨L', ρ', r, A, B', hF, hL0, hd, hY⟩
    obtain ⟨a, v, hb⟩ := exists_eq_smul_add_vcov hV (hZ.eq_zero_of_smul_add hy hp) ((Z y p).1 • b)
    have h1 := hθx L' ρ' r A B' (x.1.map fun c => HahnSeries.single (-((i : ℤ) + 1)) c)
      (fun s => s ^ (-((i : ℤ) + 1)) • x.1) (by rwa [h0y]) hL0 (isMatrixExpansion_single _ _) hd
      _ hY
    rw [hC.mfderiv_eq_dproj hZ hW hZm hy hp hb, hJ, coeff_trace_mul_single] at h1
    rw [hb, map_add, map_smul, hβ.apply_self, smul_zero, zero_add, hβ.apply_vcov, h1,
      mul_div_cancel_left₀ _ two_ne_zero]
  have h1 := hθv v ℓ hv hℓ
  rw [hJ] at h1
  have h2 : variation Q h hh e y (Q.projIrr p) =
    Q.complexStructureVariation (fun τ : ℝ => h (y + τ • e)) hc 0 (Q.projIrr p) := rfl
  rw [h2, h1, ← sum_coeff_mul_trace hM hθ hθ0, Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl
    fun j hj => congrArg _ (Finset.sum_congr rfl fun a _ => by
      rw [key i _ _ (hb i hi j hj a).1, key j _ _ (hb i hi j hj a).2])]
  ring

/-- **The derivatives of the sections of moving vacua** are the values of the operators of order two
in the coordinates of words. -/
theorem IsWordChart.coneOperator_eq {ι : Type*} [Fintype ι] [FiniteDimensional ℝ T]
    [FiniteDimensional ℂ E] (hC : IsWordChart Q h hh W B L m)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j) {W'' : Set T}
    (hκ : IsComparisonFamily Q hN h hh W'' κ) (hZ : IsConeFrame h hh W' O Z) (hW : W' ⊆ W)
    (hZm : ∀ y ∈ W', ∀ p ∈ O, (Z y p).1 ≠ 0 ∧ (Z y p).1⁻¹ • (Z y p).2 ∈ B ∧
      m y ((Z y p).1⁻¹ • (Z y p).2) = Q.projIrr p ∧
        (Z y p).1 = κ y p.1 (wordAt L ((Z y p).1⁻¹ • (Z y p).2)))
    {y : T} (hy : y ∈ W') (hy' : y ∈ W'') {p : IrrTotal Q} (hp : p ∈ O) {e : T} {v : ℂ → ℂ}
    {ℓ : LaurentSeries ℂ}
    (hv : IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (Complex.I + s))
    {c : T → IrrTotal Q → (ι → (ℂ × E) × (ℂ × E)) × (ℂ × E)}
    {c₀ : (ι → (ℂ × E) × (ℂ × E)) × (ℂ × E)} (hc : c y p = (Z y p).1 • c₀) {k : ℕ+}
    (hc₀ : ∀ φ ∈ vacuaFibre hN k (mirrorMarking (h y)), secondOrder c₀ (wordFunction hN L k φ)
      (1, (Z y p).1⁻¹ • (Z y p).2) = (((k : ℕ) : ℂ) + N) * φ (vectorFieldOperator hN k ℓ
        (loopOrbitVector hN k (wordAt L ((Z y p).1⁻¹ • (Z y p).2)))))
    {s s' : IrrTotal Q → ℂ} (hsk : s ∈ Q.verlindeFibre k (h y) (hh y))
    (hD : IsVelocityAt hN h κ e y ℓ k s s') : coneOperator O Z c e k N y s p = s' p := by
  obtain ⟨U, φ, F, a, hU, hyU, hφ, hφs, rfl, ha⟩ := exists_movingVacuum hs hκ hy' hv hℓ hsk
  obtain ⟨h0, -⟩ := hZm y hy p hp
  set ξ := (Z y p).1⁻¹ • (Z y p).2 with hξ
  have hV : 2 * finrank ℂ (ℂ × E) = moduliDim g N + 2 := by
    rw [finrank_prod, finrank_self, ← hC.finrank_eq]
    ring
  have h1 := HasDerivAt.unique (hD U φ F a hU hyU hφ hφs rfl ha p)
    (hC.hasLineDerivAt_section hZ hW hZm hy hp hU hyU (fun z hz => (hφ z hz).2) hφs
      (φ' := φ y ∘ₗ vectorFieldOperator hN k ℓ + a • φ y) fun u => ha u)
  -- the section in the coordinates
  have h2 : ∀ p' ∈ O, wordFunction hN L k (φ y) (Z y p') = F y p' := fun p' hp' => by
    obtain ⟨-, h3, h4, h5⟩ := hZm y hy p' hp'
    obtain ⟨ρ, h6, h7⟩ := hC.exists_glues y (hW hy) _ h3
    rw [(hφ y hyU).2 ρ.1 _ p' h6 (congrArg Subtype.val (h7.trans h4)).symm, ← h5, wordFunction]
  have h3 : coneExtension O (Z y) k (F y) =ᶠ[𝓝 (Z y p)] wordFunction hN L k (φ y) :=
    hZ.coneExtension_eventuallyEq hy hp hV (isEquivariant_of_mem hsk.1) <| by
      filter_upwards [hZ.isOpen_right.mem_nhds hp] with p' hp' b hb
      rw [wordFunction_smul hb, h2 p' hp']
  have h4 : (Z y p).1 • ((1 : ℂ), ξ) = Z y p :=
    Prod.ext (mul_one _) (smul_inv_smul₀ h0 _)
  have h5 := secondOrder_smul_smul (c := c₀) (z := ((1 : ℂ), ξ))
    (fun w => wordFunction_smul (hN := hN) (L := L) (K := k) (φ := φ y) h0 w)
    (contDiffAt_wordFunction hC.differentiable (by rwa [h4]))
    (contDiffAt_wordFunction hC.differentiable one_ne_zero)
  rw [h4, hc₀ _ (hφ y hyU).1] at h5
  have h6 : ((k : ℕ) : ℂ) + N ≠ 0 := by
    exact_mod_cast (k.pos.trans_le (Nat.le_add_right _ _)).ne'
  have h7 : dHol (fderiv ℝ (fun y => Z y p) y e) (coneExtension O (Z y) k (F y)) (Z y p) =
    dHol (fderiv ℝ (fun y => Z y p) y e) (wordFunction hN L k (φ y)) (Z y p) := wirtinger_congr h3
  have h8 := h2 p hp
  rw [wordFunction] at h8
  rw [wordFunction, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply, mul_add,
    smul_eq_mul, mul_left_comm _ a, h8, ← add_assoc] at h1
  rw [LaszloHitchin.coneOperator_eq, secondOrder_congr h3, hc, h5, h7, smul_eq_mul,
    mul_left_comm _ (_ ^ _), inv_mul_cancel_left₀ h6]
  exact (add_right_cancel h1).symm

/-- **Operators of order two in the coordinates of words** near every point give the derivatives of
the sections of moving vacua. -/
theorem IsWordChart.exists_isConePatch [NeZero N] [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
    (hC : IsWordChart Q h hh W B L m) (hg : 2 ≤ g)
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hκ : IsComparisonFamily Q hN h hh W' κ) {e : T} {v : T → ℂ → ℂ}
    {ℓ : T → LaurentSeries ℂ} {U : Set T} (hU : IsOpen U) (hℓ : IsSeriesFamily ∞ U ℓ)
    (hv : ∀ y ∈ U, IsVectorFieldLift (fun τ : ℝ => mirrorMarking (h (y + τ • e))) 0 (v y) ∧
      (ℓ y).IsExpansionAtZero fun s => v y (Complex.I + s))
    {D : ℕ+ → T → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    (hD : ∀ k, ∀ y ∈ U ∩ W', ∀ s ∈ Q.verlindeFibre k (h y) (hh y),
      IsVelocityAt hN h κ e y (ℓ y) k s (D k y s)) {y₀ : T} (hy : y₀ ∈ W) (hy' : y₀ ∈ W')
    (hyU : y₀ ∈ U) {x₀ : E} (hx : x₀ ∈ B) {p₀ : IrrTotal Q} (hp : Q.projIrr p₀ = m y₀ x₀) :
    ∃ (ι : Type) (_ : Fintype ι) (W'' : Set T) (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → ℂ × E)
      (c : T → IrrTotal Q → (ι → (ℂ × E) × (ℂ × E)) × (ℂ × E)),
        y₀ ∈ W'' ∧ p₀ ∈ O ∧ IsConePatch h hh e D W'' O Z c := by
  let := Q.charted
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ y, ∀ k < -(M : ℤ), (ℓ y).coeff k = 0 := by
    obtain ⟨b, hb⟩ := hℓ.2
    exact ⟨(-b).toNat, fun y k hk => hb y k (by omega)⟩
  obtain ⟨b, b', ⟨ι, hι, c₀, V, hV, hqV, hc₀, hc₀'⟩, hb⟩ :=
    exists_hasOperatorNear_vectorFieldOperator (q₀ := (y₀, x₀)) hg hs hC hy hx hU hyU hℓ M hM
  have h1 := hb.and ((hV.eventually_mem hqV).and
    (((hC.isOpen_left.inter hU).prod hC.isOpen_right).eventually_mem (x := (y₀, x₀))
      ⟨⟨hy, hyU⟩, hx⟩))
  obtain ⟨W₁, B₁, hW₁, hy₁, hB₁, hx₁, hWB⟩ := mem_nhds_prod_iff'.1 h1
  have hWB' : ∀ y ∈ W₁, ∀ x ∈ B₁, (y, x) ∈ V ∧ (y ∈ W ∧ y ∈ U) ∧ x ∈ B := fun y hy x hx =>
    (hWB (Set.mk_mem_prod hy hx)).2
  have hC' := hC.mono hW₁ hB₁ (fun y hy => (hWB' y hy x₀ hx₁).2.1.1)
    fun x hx => (hWB' y₀ hy₁ x hx).2.2
  obtain ⟨W'', O, Z, hy'', hp'', hW'', hZ, hZm⟩ := hC'.exists_isConeFrame hs hκ hy₁ hy' hx₁ hp
  have hN0 : Nat.gcd N (0 : ZMod N).val = N := by rw [ZMod.val_zero, Nat.gcd_zero_right]
  have hZ1 : ∀ y ∈ W'', ∀ p ∈ O, (Z y p).1 • ((1 : ℂ), (Z y p).1⁻¹ • (Z y p).2) = Z y p :=
    fun y hy p hp => Prod.ext (mul_one _) (smul_inv_smul₀ (hZm y hy p hp).1 _)
  have hV' : ∀ y ∈ W'', ∀ p ∈ O, (y, (Z y p).1⁻¹ • (Z y p).2) ∈ V := fun y hy p hp =>
    (hWB' y (hW'' hy).1 _ (hZm y hy p hp).2.1).1
  refine ⟨ι, hι, W'', O, Z, fun y p => (Z y p).1 • c₀ (y, (Z y p).1⁻¹ • (Z y p).2), hy'', hp'', ⟨hZ,
    hZ.isSectionFamily (G := fun q => q.2.1 • c₀ (q.1, q.2.1⁻¹ • q.2.2)) (fun y hy p hp => ?_)
      (fun y hy p hp => ?_) fun y a z ha => ?_, fun y hy p hp k s hsk => ?_,
        fun y hy p hp X β hβ => ?_⟩⟩
  · have h2 : ContDiffAt ℝ ∞ (fun q : T × ℂ × E => (q.1, q.2.1⁻¹ • q.2.2)) (y, Z y p) := by
      have h3 : ContDiffAt ℝ ∞ (fun q : T × ℂ × E => q.2.1⁻¹) (y, Z y p) :=
        (contDiffAt_fst.comp _ contDiffAt_snd).fun_inv (hZm y hy p hp).1
      fun_prop
    exact (contDiffAt_fst.comp _ contDiffAt_snd).smul
      ((hc₀.contDiffOn.contDiffAt (hV.mem_nhds (hV' y hy p hp))).comp (y, Z y p) h2)
  · exact differentiableAt_fst.smul (DifferentiableAt.comp (Z y p) (g := fun x => c₀ (y, x))
      (hc₀.differentiableAt _ (hV' y hy p hp))
      ((differentiableAt_fst.fun_inv (hZm y hy p hp).1).smul differentiableAt_snd))
  · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_inv_rev, mul_smul,
      inv_smul_smul₀ ha]
  · have hyU := (hWB' y (hW'' hy).1 x₀ hx₁).2.1.2
    rw [hN0]
    exact hC'.coneOperator_eq hs hκ hZ (fun y hy => (hW'' hy).1) hZm hy (hW'' hy).2 hp
      (hv y hyU).1 (hv y hyU).2 rfl
      (fun φ hφ => (hc₀' _ (hV' y hy p hp)).1 k φ k.pos hφ) hsk (hD k y ⟨hyU, (hW'' hy).2⟩ s hsk)
  · have hyU := (hWB' y (hW'' hy).1 x₀ hx₁).2.1.2
    have h2 := (hc₀' _ (hV' y hy p hp)).2 (β ∘ₗ LinearMap.lsmul ℂ (ℂ × E) (Z y p).1) (by
      rw [LinearMap.comp_apply, LinearMap.lsmul_apply, hZ1 y hy p hp, hβ.apply_self])
    refine Eq.trans ?_ (h2.trans (hC'.symbol_eq hs hZ (fun y hy => (hW'' hy).1)
      (fun y hy p hp => ⟨(hZm y hy p hp).1, (hZm y hy p hp).2.1, (hZm y hy p hp).2.2.1⟩) hy hp
      (hv y hyU).1 (hv y hyU).2 (hM y)
      (hWB (Set.mk_mem_prod (hW'' hy).1 (hZm y hy p hp).2.1)).1 hβ))
    rfl

end LaszloHitchin
