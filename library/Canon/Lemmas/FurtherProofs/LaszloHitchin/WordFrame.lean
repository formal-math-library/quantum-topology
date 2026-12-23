/-
Homogeneous coordinates of the moduli space from words.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ChartInverse
import Canon.Lemmas.FurtherProofs.LaszloHitchin.NonzeroVacua
import Canon.Lemmas.FurtherProofs.LaszloHitchin.PowerFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordValues
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families

/-!
# Homogeneous coordinates from words

The factor that turns the values of vacua at the words of a chart into sections is itself a section
without zeros: its powers are quotients of sections by values of vacua, which are holomorphic
functions of the coefficients of the words.  With the coefficients it gives homogeneous coordinates.

## Main results

* `LaszloHitchin.IsWordChart.isPowerFamily`: the coefficients as functions on the circle bundle.
* `LaszloHitchin.IsWordChart.exists_isConeFrame`: homogeneous coordinates.
-/

noncomputable section

open Filter Topology FurtherTheory.Faithful FlatConnection QuantumRep.SUn LaszloRoute Set
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

variable {g N : ℕ} {T E : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup E]
  [NormedSpace ℂ E] {Q : QuantumModuli g N 0} {hN : 2 ≤ N}
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)}
  {W W' : Set T} {B : Set E} {O : Set (IrrTotal Q)}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
  {m : T → E → irreducibleModuli g N 0}

/-- Global sections that depend smoothly on the parameter. -/
theorem isPowerFamily_of_mem_globalSections {k : ℕ+} {F : T → Q.Total → ℂ}
    (hF : ∀ y ∈ W, F y ∈ Q.globalSections k (h y) (hh y))
    (hFs : ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
      (fun q : T × IrrTotal Q => F q.1 q.2.1) (W ×ˢ O)) :
    IsPowerFamily h hh W O k fun y (p : IrrTotal Q) => F y p.1 :=
  ⟨hFs, fun y hy p _ p' _ c hc => ((hF y hy).2.1.2 c p p' hc).symm.trans (mul_comm _ _),
    fun y hy p _ => (hF y hy).2.2.1 p⟩

/-- **The coefficients of the words of a chart** are holomorphic functions on the circle bundle,
whose derivatives vanish only along the fibres. -/
theorem IsWordChart.isPowerFamily (hC : IsWordChart Q h hh W B L m) (hW : W' ⊆ W)
    (hW' : IsOpen W') (hO : IsOpen O) {c : T → IrrTotal Q → E}
    (hc : ContMDiffOn (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, E) ∞
      (fun q : T × IrrTotal Q => c q.1 q.2) (W' ×ˢ O))
    (hB : ∀ y ∈ W', ∀ p ∈ O, c y p ∈ B) (hm : ∀ y ∈ W', ∀ p ∈ O, m y (c y p) = Q.projIrr p) :
    IsPowerFamily h hh W' O 0 c ∧
      ∀ y ∈ W', ∀ p ∈ O, ∀ v, vcov 0 (c y) p v = 0 → Q.dproj p v = 0 := by
  let := Q.charted
  have key : ∀ y ∈ W', ∀ p ∈ O, IsHolomorphicSection (h y) (hh y) 0 (c y) p ∧
      ∀ v, vcov 0 (c y) p v = 0 → Q.dproj p v = 0 := fun y hy p hp => by
    have hd : MDifferentiableAt 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) (c y p) :=
      (ContMDiffAt.comp (c y p) (f := fun x => (y, x)) (g := fun q : T × E => m q.1 q.2)
        (hC.contMDiffOn.contMDiffAt
          ((hC.isOpen_left.prod hC.isOpen_right).mem_nhds ⟨hW hy, hB y hy p hp⟩))
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp)
    have hcp : MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, E) (c y) p :=
      (ContMDiffAt.comp p (f := fun p => (y, p)) (g := fun q : T × IrrTotal Q => c q.1 q.2)
        (hc.contMDiffAt ((hW'.prod hO).mem_nhds ⟨hy, hp⟩))
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    let A : E →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)) :=
      mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) (c y p)
    have hA : Function.Injective A := hC.injective_mfderiv y (hW hy) _ (hB y hy p hp)
    have hAI : ∀ v, A (Complex.I • v) = Q.complexStructure (h y) (hh y) (Q.projIrr p) (A v) := by
      rw [← hm y hy p hp]
      exact hC.mfderiv_I_smul y (hW hy) _ (hB y hy p hp)
    have hAc : ∀ v, A (vcov 0 (c y) p v) = Q.dproj p v := fun v => by
      have h1 : m y ∘ c y =ᶠ[𝓝 p] Q.projIrr := by
        filter_upwards [hO.mem_nhds hp] with p' hp' using hm y hy p' hp'
      rw [vcov_zero]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g N + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (moduliDim g N)) => L v)
        ((mfderiv_comp p hd hcp).symm.trans h1.mfderiv_eq)
    exact ⟨fun v w hvw => hA (by rw [hAI, hAc, hAc, hvw]), fun v hv => by rw [← hAc, hv, map_zero]⟩
  refine ⟨⟨hc, fun y hy p hp p' hp' a ha => ?_, fun y hy p hp => (key y hy p hp).1⟩,
    fun y hy p hp => (key y hy p hp).2⟩
  have h1 : Q.projIrr p = Q.projIrr p' := Subtype.ext ((Q.proj_eq_iff p.1 p'.1).2 ⟨a, ha⟩)
  rw [pow_zero, one_smul]
  exact hC.injOn y (hW hy) (hB y hy p hp) (hB y hy p' hp')
    ((hm y hy p hp).trans (h1.trans (hm y hy p' hp').symm))

/-- The sections of a smooth family of vacua of a large level, at the words of a chart. -/
theorem IsWordChart.exists_section_eq_pow_mul [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m) {κ : T → Q.Total → List (RootFactor N) → ℂ}
    (hκ : IsComparisonFamily Q hN h hh W' κ) {y₀ : T} (hy' : y₀ ∈ W') {x₀ : E} {k : ℕ+}
    (hk : ∃ φ ∈ vacuaFibre hN k (mirrorMarking (h y₀)),
      φ (loopOrbitVector hN k (wordAt L x₀)) ≠ 0) :
    ∃ (U : Set T) (G : T × E → ℂ) (F : T → Q.Total → ℂ), IsOpen U ∧ y₀ ∈ U ∧ U ⊆ W' ∧
      (∀ y ∈ U, ∀ x, ContDiffAt ℝ ∞ G (y, x) ∧ DifferentiableAt ℂ (fun x => G (y, x)) x) ∧
      G (y₀, x₀) ≠ 0 ∧ IsPowerFamily h hh U univ k (fun y (p : IrrTotal Q) => F y p.1) ∧
      ∀ y ∈ U, ∀ x (ρ : Rep g N) (p : Q.Total), Glues (h y) ρ (wordAt L x) →
        Q.proj p = ρ.toModuli → F y p = κ y p (wordAt L x) ^ (k : ℕ) * G (y, x) := by
  obtain ⟨φ₀, hφ₀, h0⟩ := hk
  obtain ⟨U, φ, hU, hyU, rfl, hφ, hφs⟩ := exists_vacuum_family Q.two_le_genus hh hs hφ₀
  obtain ⟨F, hF1, hF2, hF3, -⟩ := hκ.exists_section k (U ∩ W') φ (hU.inter hκ.isOpen)
    inter_subset_right (fun y hy => hφ y hy.1) fun u => (hφs u).mono inter_subset_left
  exact ⟨U ∩ W', fun q => φ q.1 (loopOrbitVector hN k (wordAt L q.2)), F, hU.inter hκ.isOpen,
    ⟨hyU, hy'⟩, inter_subset_right, fun y hy x =>
      ⟨contDiffAt_apply_wordAt hN hC.differentiable (hU.mem_nhds hy.1) hφs x,
        differentiableAt_apply_loopOrbitVector hN (fun f hf => hC.differentiable f hf x) (φ y)⟩,
    h0, isPowerFamily_of_mem_globalSections hF1 hF3, fun y hy x ρ p => hF2 y hy ρ _ p⟩

/-- **Homogeneous coordinates from a chart of words**: the factor of the comparison and its products
with the coefficients of the words. -/
theorem IsWordChart.exists_isConeFrame [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m)
    {κ : T → Q.Total → List (RootFactor N) → ℂ} (hκ : IsComparisonFamily Q hN h hh W' κ) {y₀ : T}
    (hy : y₀ ∈ W) (hy' : y₀ ∈ W') {x₀ : E} (hx : x₀ ∈ B) {p₀ : IrrTotal Q}
    (hp : Q.projIrr p₀ = m y₀ x₀) :
    ∃ (W'' : Set T) (O : Set (IrrTotal Q)) (Z : T → IrrTotal Q → ℂ × E), y₀ ∈ W'' ∧ p₀ ∈ O ∧
      W'' ⊆ W ∩ W' ∧ IsConeFrame h hh W'' O Z ∧ ∀ y ∈ W'', ∀ p ∈ O, (Z y p).1 ≠ 0 ∧
        (Z y p).1⁻¹ • (Z y p).2 ∈ B ∧ m y ((Z y p).1⁻¹ • (Z y p).2) = Q.projIrr p ∧
          (Z y p).1 = κ y p.1 (wordAt L ((Z y p).1⁻¹ • (Z y p).2)) := by
  let := Q.charted
  obtain ⟨hS, hξ⟩ := hC.contMDiffOn_invFunOn
  set S := {q : T × irreducibleModuli g N 0 | q.1 ∈ W ∧ q.2 ∈ m q.1 '' B}
  let ξ : T × irreducibleModuli g N 0 → E := fun q => Function.invFunOn (m q.1) B q.2
  have hξB : ∀ q ∈ S, ξ q ∈ B := fun q hq => Function.invFunOn_mem hq.2
  have hξm : ∀ q ∈ S, m q.1 (ξ q) = q.2 := fun q hq => Function.invFunOn_eq hq.2
  have h0S : (y₀, m y₀ x₀) ∈ S := ⟨hy, x₀, hx, rfl⟩
  have hξ0 : ξ (y₀, m y₀ x₀) = x₀ := hC.injOn y₀ hy (hξB _ h0S) hx (hξm _ h0S)
  obtain ⟨ρ₀, hρ₀, -⟩ := hC.exists_glues y₀ hy x₀ hx
  obtain ⟨M, hM⟩ := exists_forall_apply_ne_zero Q.two_le_genus hN (hh y₀)
  -- sections of two levels whose factors at the words do not vanish
  obtain ⟨U, G, F, hU, hyU, hUW, hG, hG0, hF1, hF2⟩ := hC.exists_section_eq_pow_mul hs hκ hy'
    (k := ⟨M + 1, M.succ_pos⟩) (hM (M + 1) M.le_succ ρ₀.1 _ hρ₀)
  obtain ⟨U', G', F', hU', hyU', -, hG', hG0', hF1', hF2'⟩ := hC.exists_section_eq_pow_mul hs hκ hy'
    (k := ⟨M + 2, (M + 1).succ_pos⟩) (hM (M + 2) (M.le_succ.trans (M + 1).le_succ) ρ₀.1 _ hρ₀)
  have h1 : ∀ᶠ q in 𝓝 (y₀, m y₀ x₀), q ∈ S ∧ (q.1 ∈ U ∧ q.1 ∈ U') ∧ G (q.1, ξ q) ≠ 0 ∧
      G' (q.1, ξ q) ≠ 0 := by
    have h2 : Tendsto (fun q => (q.1, ξ q)) (𝓝 (y₀, m y₀ x₀)) (𝓝 (y₀, x₀)) := by
      have h3 : ContinuousAt (fun q => (q.1, ξ q)) (y₀, m y₀ x₀) :=
        continuousAt_fst.prodMk (hξ.continuousOn.continuousAt (hS.mem_nhds h0S))
      rwa [ContinuousAt, hξ0] at h3
    filter_upwards [hS.mem_nhds h0S, continuousAt_fst (hU.mem_nhds hyU),
      continuousAt_fst (hU'.mem_nhds hyU'),
      h2.eventually ((hG y₀ hyU x₀).1.continuousAt.eventually_ne hG0),
      h2.eventually ((hG' y₀ hyU' x₀).1.continuousAt.eventually_ne hG0')] with q a b c d e
      using ⟨a, ⟨b, c⟩, d, e⟩
  obtain ⟨W'', O', hW'', hy'', hO', hm, hWO⟩ := mem_nhds_prod_iff'.1 h1
  let O : Set (IrrTotal Q) := Q.projIrr ⁻¹' O'
  let c : T → IrrTotal Q → E := fun y p => ξ (y, Q.projIrr p)
  let K : T → IrrTotal Q → ℂ := fun y p => κ y p.1 (wordAt L (c y p))
  have hO : IsOpen O := hO'.preimage Q.contMDiff_proj.continuous
  have hp₀ : p₀ ∈ O := by
    change Q.projIrr p₀ ∈ O'
    rwa [hp]
  have hmem : ∀ y ∈ W'', ∀ p ∈ O, (y, Q.projIrr p) ∈ S ∧ (y ∈ U ∧ y ∈ U') ∧ G (y, c y p) ≠ 0 ∧
      G' (y, c y p) ≠ 0 := fun y hy p hp => hWO ⟨hy, hp⟩
  have hcB : ∀ y ∈ W'', ∀ p ∈ O, c y p ∈ B := fun y hy p hp => hξB _ (hmem y hy p hp).1
  have hcm : ∀ y ∈ W'', ∀ p ∈ O, m y (c y p) = Q.projIrr p := fun y hy p hp =>
    hξm _ (hmem y hy p hp).1
  obtain ⟨hc, hci⟩ := hC.isPowerFamily (fun y hy => (hmem y hy p₀ hp₀).1.1) hW'' hO (c := c)
    (hξ.comp ((contMDiff_fst.prodMk (Q.contMDiff_proj.comp contMDiff_snd)).contMDiffOn)
      fun q hq => (hmem q.1 hq.1 q.2 hq.2).1) hcB hcm
  -- the powers of the factor
  have hK : ∀ y ∈ W'', ∀ p ∈ O, K y p ≠ 0 ∧ F y p.1 = K y p ^ (M + 1) * G (y, c y p) ∧
      F' y p.1 = K y p ^ (M + 2) * G' (y, c y p) := fun y hy p hp => by
    have hq := hmem y hy p hp
    obtain ⟨ρ, hρ, hρm⟩ := hC.exists_glues y hq.1.1 (c y p) (hcB y hy p hp)
    have h2 : Q.proj p.1 = Rep.toModuli ρ.1 :=
      congrArg Subtype.val ((hcm y hy p hp).symm.trans hρm.symm)
    exact ⟨hκ.ne_zero y (hUW hq.2.1.1) ρ.1 _ p.1 hρ h2, hF2 y hq.2.1.1 _ ρ.1 p.1 hρ h2,
      hF2' y hq.2.1.2 _ ρ.1 p.1 hρ h2⟩
  have hKs : IsPowerFamily h hh W'' O 1 K := by
    have h2 := (hF1.mono (fun y hy => (hmem y hy p₀ hp₀).2.1.1) (subset_univ O)).smul hW'' hO
      (hc.comp hW'' hO (G := G') (fun y hy p hp => (hG' y (hmem y hy p hp).2.1.2 _).1)
        fun y hy p hp => (hG' y (hmem y hy p hp).2.1.2 _).2)
    have h3 := (hF1'.mono (fun y hy => (hmem y hy p₀ hp₀).2.1.2) (subset_univ O)).smul hW'' hO
      (hc.comp hW'' hO (G := G) (fun y hy p hp => (hG y (hmem y hy p hp).2.1.1 _).1)
        fun y hy p hp => (hG y (hmem y hy p hp).2.1.1 _).2)
    refine h2.of_smul hW'' hO (fun y hy p hp => ?_) (h3.congr hO fun y hy p hp => ?_)
    · rw [(hK y hy p hp).2.1]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hK y hy p hp).1) (hmem y hy p hp).2.2.1)
        (hmem y hy p hp).2.2.2
    · rw [(hK y hy p hp).2.1, (hK y hy p hp).2.2]
      simp only [smul_eq_mul]
      ring
  refine ⟨W'', O, fun y p => (K y p, K y p • c y p), hy'', hp₀, fun y hy =>
    ⟨(hmem y hy p₀ hp₀).1.1, hUW (hmem y hy p₀ hp₀).2.1.1⟩,
    hKs.isConeFrame hW'' hO hc (fun y hy p hp => (hK y hy p hp).1) (fun p hp p' hpp => ?_)
      (fun y hy p hp p' hp' hcc => ?_) hci, fun y hy p hp => ?_⟩
  · change Q.projIrr p' ∈ O'
    rwa [hpp]
  · rw [← hcm y hy p hp, ← hcm y hy p' hp', hcc]
  · have h2 : (K y p)⁻¹ • K y p • c y p = c y p := inv_smul_smul₀ (hK y hy p hp).1 _
    simp only [h2]
    exact ⟨(hK y hy p hp).1, hcB y hy p hp, hcm y hy p hp, rfl⟩

end LaszloHitchin
