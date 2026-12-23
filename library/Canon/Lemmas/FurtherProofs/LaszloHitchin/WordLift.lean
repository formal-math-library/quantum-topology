/-
Words in the coordinates of a chart of words.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Parametrisation
import Canon.Lemmas.FurtherProofs.LaszloHitchin.ChartInverse
import Canon.Lemmas.FurtherProofs.LaszloHitchin.NonzeroVacua
import Canon.Lemmas.FurtherProofs.LaszloHitchin.WordValues

/-!
# Words in the coordinates of a chart

Where the coefficients of the words `L` are coordinates of the moduli space, the bundles that other
words glue have coordinates in this chart.  They depend smoothly on the parameter and
holomorphically on the coefficients.  The values of the vacua at the two words differ by the powers
of one number, which depends on them in the same way.

## Main results

* `LaszloHitchin.IsWordChart.exists_isWordLift`: the coordinates of other words.
-/

open Filter FurtherTheory.Faithful FlatConnection Function LaszloRoute QuantumRep.SUn Set
open scoped ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ} {T E E' : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
  {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : ∀ y, IsTeichmullerPoint (h y)} {W W' : Set T} {B : Set E} {B' : Set E'}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E → ℂ))}
  {L' : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (E' → ℂ))}
  {m : T → E → irreducibleModuli g N 0} {m' : T → E' → irreducibleModuli g N 0}

/-- The coordinates of the classes of other words in a chart. -/
def coordinate (B : Set E) (m : T → E → irreducibleModuli g N 0)
    (m' : T → E' → irreducibleModuli g N 0) (q : T × E') : E :=
  invFunOn (m q.1) B (m' q.1 q.2)

/-- The classes of a word map depend smoothly on the coefficients. -/
theorem IsWordMap.contMDiffAt (hC : IsWordMap Q h hh W B L m) {y : T} (hy : y ∈ W) {x : E}
    (hx : x ∈ B) : letI := Q.charted; ContMDiffAt 𝓘(ℝ, E) (𝓡 (moduliDim g N)) ∞ (m y) x := by
  let := Q.charted
  exact (hC.contMDiffOn.contMDiffAt ((hC.isOpen_left.prod hC.isOpen_right).mem_nhds ⟨hy, hx⟩)).comp
    x (by fun_prop : ContDiff ℝ ∞ fun x : E => (y, x)).contMDiff.contMDiffAt

/-- The coordinates depend smoothly on the parameter and holomorphically on the coefficients. -/
theorem IsWordChart.contDiffOn_coordinate [FiniteDimensional ℝ T] [FiniteDimensional ℂ E]
    (hC : IsWordChart Q h hh W B L m) (hC' : IsWordMap Q h hh W' B' L' m') :
    let U := {q : T × E' | (q.1 ∈ W' ∧ q.2 ∈ B') ∧ q.1 ∈ W ∧ m' q.1 q.2 ∈ m q.1 '' B}
    IsOpen U ∧ ContDiffOn ℝ ∞ (coordinate B m m') U ∧
      ∀ q ∈ U, DifferentiableAt ℂ (fun x => coordinate B m m' (q.1, x)) q.2 := by
  intro U
  let := Q.charted
  have := Q.isManifold
  obtain ⟨h1, h2⟩ := hC.contMDiffOn_invFunOn
  have h3 : ContMDiffOn 𝓘(ℝ, T × E') (𝓘(ℝ, T).prod (𝓡 (moduliDim g N))) ∞
      (fun q : T × E' => (q.1, m' q.1 q.2)) (W' ×ˢ B') :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk hC'.contMDiffOn
  have hU : IsOpen U := h3.continuousOn.isOpen_inter_preimage
    (hC'.isOpen_left.prod hC'.isOpen_right) h1
  have hsm : ContDiffOn ℝ ∞ (coordinate B m m') U :=
    (h2.comp (h3.mono fun q hq => hq.1) fun q hq => hq.2).contDiffOn
  refine ⟨hU, hsm, fun ⟨y, x⟩ hq => ?_⟩
  have hc : ContDiff ℝ ∞ fun x : E' => (y, x) := by fun_prop
  have hd : DifferentiableAt ℝ (fun x => coordinate B m m' (y, x)) x :=
    ((hsm.contDiffAt (hU.mem_nhds hq)).comp x hc.contDiffAt).differentiableAt (by simp)
  have hB : coordinate B m m' (y, x) ∈ B := invFunOn_mem hq.2.2
  have he : m' y =ᶠ[𝓝 x] m y ∘ fun x => coordinate B m m' (y, x) := by
    filter_upwards [hc.continuous.continuousAt.eventually (hU.mem_nhds hq)] with x hx
    exact (invFunOn_eq hx.2.2).symm
  have h4 : ∀ v, (mfderiv 𝓘(ℝ, E') (𝓡 (moduliDim g N)) (m' y) x v :
      EuclideanSpace ℝ (Fin (moduliDim g N))) =
        mfderiv 𝓘(ℝ, E) (𝓡 (moduliDim g N)) (m y) (coordinate B m m' (y, x))
          (fderiv ℝ (fun x => coordinate B m m' (y, x)) x v) := fun v => by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun D : E' →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)) => D v)
      (he.mfderiv_eq.trans (mfderiv_comp x ((hC.contMDiffAt hq.2.1 hB).mdifferentiableAt (by simp))
        hd.mdifferentiableAt))
  have h5 : m y (coordinate B m m' (y, x)) = m' y x := he.self_of_nhds.symm
  refine differentiableAt_of_fderiv_smul_I (z := x) hd fun v =>
    hC.injective_mfderiv y hq.2.1 _ hB ((h4 _).symm.trans ?_)
  refine (hC'.mfderiv_I_smul y hq.1.1 x hq.1.2 v).trans
    (Eq.trans ?_ (hC.mfderiv_I_smul y hq.2.1 _ hB _).symm)
  rw [h5]
  exact congrArg _ (h4 v)

variable [FiniteDimensional ℝ T] [FiniteDimensional ℂ E] [FiniteDimensional ℂ E']

/-- **The coordinates of other words in a chart of words.** -/
theorem IsWordChart.exists_isWordLift
    (hs : ∀ x i j, ContDiff ℝ ∞ fun y => (markedGenerator (h y) x).1 i j)
    (hC : IsWordChart Q h hh W B L m) (hC' : IsWordMap Q h hh W' B' L' m') {y₀ : T}
    (hy : y₀ ∈ W) (hy' : y₀ ∈ W') {x₀ : E}
    (hx : x₀ ∈ B) {x₀' : E'} (hx' : x₀' ∈ B') (hm : m y₀ x₀ = m' y₀ x₀') :
    ∃ U σ, (y₀, x₀') ∈ U ∧ IsWordLift hN h B L m U L' m' σ := by
  have hg := Q.two_le_genus
  obtain ⟨hU, hτ, hτd⟩ := hC.contDiffOn_coordinate hC'
  set U := {q : T × E' | (q.1 ∈ W' ∧ q.2 ∈ B') ∧ q.1 ∈ W ∧ m' q.1 q.2 ∈ m q.1 '' B}
  set τ := coordinate B m m'
  have h₀ : (y₀, x₀') ∈ U := ⟨⟨hy', hx'⟩, hy, x₀, hx, hm⟩
  have hB : ∀ q ∈ U, τ q ∈ B := fun q hq => invFunOn_mem hq.2.2
  have hmτ : ∀ q ∈ U, m q.1 (τ q) = m' q.1 q.2 := fun q hq => invFunOn_eq hq.2.2
  -- the number
  have hχ : ∀ q ∈ U, ∃ χ : ℂ, χ ≠ 0 ∧ ∀ K, ∀ φ ∈ vacuaFibre hN K (mirrorMarking (h q.1)),
      φ (loopOrbitVector hN K (wordAt L' q.2)) =
        χ ^ K * φ (loopOrbitVector hN K (wordAt L (τ q))) := fun q hq => by
    obtain ⟨ρ, h1, h2⟩ := hC.exists_glues q.1 hq.2.1 _ (hB q hq)
    obtain ⟨ρ', h3, h4⟩ := hC'.exists_glues q.1 hq.1.1 _ hq.1.2
    exact exists_forall_apply_eq_pow_mul hN hg (hh q.1) h1 h3
      (congrArg Subtype.val (h4.trans ((hmτ q hq).symm.trans h2.symm)))
  -- families of vacua that do not vanish
  obtain ⟨M, hM⟩ := exists_forall_apply_ne_zero hg hN (hh y₀)
  have hφ : ∀ K, M ≤ K → ∃ (V : Set T) (φ : T → Module.Dual ℂ (vacuumModule hN K)), IsOpen V ∧
      y₀ ∈ V ∧ φ y₀ (loopOrbitVector hN K (wordAt L (τ (y₀, x₀')))) ≠ 0 ∧
      (∀ y ∈ V, φ y ∈ vacuaFibre hN K (mirrorMarking (h y))) ∧
        ∀ v, ContDiffOn ℝ ∞ (fun y => φ y v) V := fun K hK => by
    obtain ⟨ρ, h1, -⟩ := hC.exists_glues y₀ hy _ (hB _ h₀)
    obtain ⟨φ₀, h2, h3⟩ := hM K hK _ _ h1
    obtain ⟨V, φ, hV, hyV, rfl, h4⟩ := exists_vacuum_family hg hh hs h2
    exact ⟨V, φ, hV, hyV, h3, h4⟩
  obtain ⟨V, φ, hV, hyV, hφ0, hφv, hφs⟩ := hφ M le_rfl
  obtain ⟨V', φ', hV', hyV', hφ0', hφv', hφs'⟩ := hφ (M + 1) M.le_succ
  -- the values are smooth and holomorphic
  have key : ∀ {K : ℕ} {V : Set T} {φ : T → Module.Dual ℂ (vacuumModule hN K)}, IsOpen V →
      (∀ v, ContDiffOn ℝ ∞ (fun y => φ y v) V) → ∀ q ∈ U, q.1 ∈ V →
        (ContDiffAt ℝ ∞ (fun q : T × E' => φ q.1 (loopOrbitVector hN K (wordAt L (τ q)))) q ∧
          ContDiffAt ℝ ∞ (fun q : T × E' => φ q.1 (loopOrbitVector hN K (wordAt L' q.2))) q) ∧
        DifferentiableAt ℂ (fun x => φ q.1 (loopOrbitVector hN K (wordAt L (τ (q.1, x))))) q.2 ∧
          DifferentiableAt ℂ (fun x => φ q.1 (loopOrbitVector hN K (wordAt L' x))) q.2 :=
    fun {K V φ} hV hφ q hq hqV => by
      refine ⟨⟨?_, contDiffAt_apply_wordAt hN hC'.differentiable (hV.mem_nhds hqV) hφ q.2⟩, ?_,
        differentiableAt_apply_loopOrbitVector hN (fun f hf => hC'.differentiable f hf _) _⟩
      · exact ContDiffAt.comp q (f := fun q : T × E' => (q.1, τ q))
          (contDiffAt_apply_wordAt hN hC.differentiable (hV.mem_nhds hqV) hφ (τ q))
            (contDiffAt_fst.prodMk (hτ.contDiffAt (hU.mem_nhds hq)))
      · exact DifferentiableAt.comp q.2 (f := fun x => τ (q.1, x))
          (differentiableAt_apply_loopOrbitVector hN (fun f hf => hC.differentiable f hf _) _)
            (hτd q hq)
  let a : T × E' → ℂ := fun q => φ q.1 (loopOrbitVector hN M (wordAt L (τ q)))
  let b : T × E' → ℂ := fun q => φ q.1 (loopOrbitVector hN M (wordAt L' q.2))
  let a' : T × E' → ℂ := fun q => φ' q.1 (loopOrbitVector hN (M + 1) (wordAt L (τ q)))
  let b' : T × E' → ℂ := fun q => φ' q.1 (loopOrbitVector hN (M + 1) (wordAt L' q.2))
  let χ : T × E' → ℂ := fun q => b' q * a q * (a' q * b q)⁻¹
  have hU₂ : IsOpen (U ∩ Prod.fst ⁻¹' (V ∩ V')) :=
    hU.inter ((hV.inter hV').preimage continuous_fst)
  have hU' : IsOpen ((U ∩ Prod.fst ⁻¹' (V ∩ V')) ∩ (fun q => a' q * a q) ⁻¹' {0}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage (fun q hq => ((key hV' hφs' q hq.1 hq.2.2).1.1.mul
      (key hV hφs q hq.1 hq.2.1).1.1).continuousAt.continuousWithinAt) hU₂ isOpen_compl_singleton
  set U' := (U ∩ Prod.fst ⁻¹' (V ∩ V')) ∩ (fun q => a' q * a q) ⁻¹' {0}ᶜ
  have hχ' : ∀ q ∈ U', a' q * b q ≠ 0 ∧ χ q ≠ 0 ∧ ∀ K,
      ∀ φ ∈ vacuaFibre hN K (mirrorMarking (h q.1)), φ (loopOrbitVector hN K (wordAt L' q.2)) =
        χ q ^ K * φ (loopOrbitVector hN K (wordAt L (τ q))) := fun q hq => by
    obtain ⟨c, hc, hcφ⟩ := hχ q hq.1.1
    have h1 : b q = c ^ M * a q := hcφ M _ (hφv _ hq.1.2.1)
    have h2 : b' q = c ^ (M + 1) * a' q := hcφ (M + 1) _ (hφv' _ hq.1.2.2)
    obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 hq.2
    have h5 : χ q = c := by
      simp only [χ, h1, h2]
      rw [← div_eq_mul_inv, div_eq_iff (mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ hc) h4))]
      ring
    exact ⟨mul_ne_zero h3 (h1 ▸ mul_ne_zero (pow_ne_zero _ hc) h4), h5 ▸ hc, h5 ▸ hcφ⟩
  have hcancel : ∀ q ∈ U', (χ q)⁻¹ • χ q • τ q = τ q := fun q hq =>
    inv_smul_smul₀ (hχ' q hq).2.1 _
  refine ⟨U', fun q => (χ q, χ q • τ q), ⟨⟨h₀, hyV, hyV'⟩, mul_ne_zero hφ0' hφ0⟩, hU',
    fun q hq => ?_, fun q hq => ?_, fun q hq => (hχ' q hq).2.1, fun q hq => ?_, fun q hq => ?_,
    fun q hq K ψ hψ => ?_⟩
  · have h1 := key hV hφs q hq.1.1 hq.1.2.1
    have h2 := key hV' hφs' q hq.1.1 hq.1.2.2
    have h3 : ContDiffAt ℝ ∞ χ q :=
      (h2.1.2.mul h1.1.1).mul ((h2.1.1.mul h1.1.2).fun_inv (hχ' q hq).1)
    exact (h3.prodMk (h3.smul (hτ.contDiffAt (hU.mem_nhds hq.1.1)))).contDiffWithinAt
  · have h1 := key hV hφs q hq.1.1 hq.1.2.1
    have h2 := key hV' hφs' q hq.1.1 hq.1.2.2
    have h3 : DifferentiableAt ℂ (fun x => χ (q.1, x)) q.2 :=
      (h2.2.2.mul h1.2.1).mul ((h2.2.1.mul h1.2.2).fun_inv (hχ' q hq).1)
    exact h3.prodMk (h3.smul (hτd q hq.1.1))
  · exact (hcancel q hq).symm ▸ hB q hq.1.1
  · exact (congrArg (m q.1) (hcancel q hq)).trans (hmτ q hq.1.1)
  · rw [(hχ' q hq).2.2 K ψ hψ, wordFunction, hcancel q hq]

end LaszloHitchin

end
