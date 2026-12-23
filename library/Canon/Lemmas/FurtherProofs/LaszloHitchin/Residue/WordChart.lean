/-
Coordinates of the moduli space from the coefficients of words.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.ResiduePairing
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.UniqueGluing
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Velocity
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families

/-!
# Word coordinates

An irreducible flat bundle is glued by a word.  The word is the member at the origin of a family of
words whose coefficients are affine functions of as many complex coordinates as the moduli space
has.  At the origin the classes of the bundles glued by the words have an injective derivative.

## Main results

* `LaszloHitchin.exists_adjointDifferentials`: independent holomorphic forms.
* `LaszloHitchin.exists_wordChart`: the words.
-/

open Complex Set Filter Topology Metric FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open TopologicalRecursion (residue)
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace LaszloHitchin

section Forms

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}

/-- The zero form represents the zero vector. -/
theorem isTangentForm_zero (hL : IsTangentMap ρ L) : IsTangentForm h ρ 0 fun _ => 0 :=
  ⟨L, 0, fun _ => 0, hL, map_zero L, ⟨contDiffOn_const, fun x z _ => by simp⟩, fun z _ => by
    simp [dz]⟩

/-- Forms of real combinations of tangent vectors. -/
theorem isTangentForm_sum (hL : IsTangentMap ρ L) {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    {v : ι → EuclideanSpace ℝ (Fin (moduliDim g n))} {b : ι → ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hb : ∀ i, IsTangentForm h ρ (v i) (b i)) :
    IsTangentForm h ρ (∑ i ∈ S, a i • v i) fun z => ∑ i ∈ S, (a i : ℂ) • b i z := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using isTangentForm_zero hL
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi, add_comm (_ • _)]
    exact ih.add_smul (hb i) (a i)

/-- **Independent holomorphic forms**, as many as the real dimension of the moduli space. -/
theorem exists_adjointDifferentials (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hL : IsTangentMap ρ L) : ∃ ψ : Fin (moduliDim g n) → ℂ → Matrix (Fin n) (Fin n) ℂ,
      (∀ i, IsAdjointDifferential h ρ (ψ i)) ∧ ∀ a : Fin (moduliDim g n) → ℝ,
        (∀ᶠ z in 𝓝 I, ∑ i, (a i : ℂ) • ψ i z = 0) → a = 0 := by
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, hf, hfv, -, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  refine ⟨fun i => f (EuclideanSpace.single i 1), fun i => hf _, fun a ha => ?_⟩
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h1 : DifferentiableOn ℂ (fun z => ∑ i, (a i : ℂ) • f (EuclideanSpace.single i 1) z)
      upperHalfPlaneSet := DifferentiableOn.fun_sum fun i _ =>
    (differentiableOn_of_isAdjointDifferential (hf _)).fun_const_smul _
  have h2 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (h1.analyticOnNhd isOpen_upperHalfPlaneSet) (convex_halfSpace_im_gt 0).isPreconnected hI ha
  have h3 := (isTangentForm_sum hL Finset.univ a fun i => hfv (EuclideanSpace.single i 1)).eq hg hh
    (isTangentForm_zero hL) h2
  funext i
  have h4 := congrArg (fun v : EuclideanSpace ℝ (Fin (moduliDim g n)) => v i) h3
  simpa [Pi.single_apply] using h4

end Forms

/-- A smooth family of matrix functions is smooth along the lines through the origin. -/
theorem contDiffAt_comp_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
    {C : E → ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}
    (hC : ∀ i j, ContDiffAt ℝ ∞ (fun q : E × ℂ => C q.1 q.2 i j) (0, z)) (u : E) (i j : Fin N) :
    ContDiffAt ℝ 2 (fun q : ℝ × ℂ => C (q.1 • u) q.2 i j) (0, z) := by
  refine ContDiffAt.comp (g := fun q : E × ℂ => C q.1 q.2 i j)
    (f := fun q : ℝ × ℂ => (q.1 • u, q.2)) (0, z) ?_ (by fun_prop)
  change ContDiffAt ℝ 2 _ ((0 : ℝ) • u, z)
  rw [zero_smul]
  exact (hC i j).of_le ENat.LEInfty.out

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **Word coordinates.**  An irreducible bundle is glued by a member of a family of words with as
many coordinates as the moduli space, and the classes of the bundles glued by the words of the
family have an injective derivative there. -/
theorem exists_wordChart (Q : QuantumModuli g N 0) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    {ρ₀ : IrreducibleRep g N 0} {w₀ : List (RootFactor N)} (hw : Glues h ρ₀.1 w₀) :
    ∃ L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × ((Fin ((N ^ 2 - 1) * (g - 1)) → ℂ) → ℂ)),
      (∀ f ∈ L, ∃ α β j, ∀ x, f.2.2 x = α + β * x j) ∧
      (∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = loopMatrix w₀ s) ∧
      ∀ ρ r A B, IsWordFamilyAt (fun _ => h) 0 L ρ r A B → ρ 0 = ρ₀ → letI := Q.charted
        Function.Injective (mfderiv 𝓘(ℝ, Fin ((N ^ 2 - 1) * (g - 1)) → ℂ) (𝓡 (moduliDim g N))
          (fun x => (ρ x).toModuli) 0) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨r₀, hr₀, A₀, B₀, hAB₀⟩ := LaszloLoops.exists_isGluingData hg hh hw
  obtain ⟨T, hT⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ₀
  obtain ⟨ψ, hψ, hψi⟩ := exists_adjointDifferentials hg hh hT
  let θ : Fin (moduliDim g N) → ℂ → Matrix (Fin N) (Fin N) ℂ := fun i s =>
    (B₀ s)⁻¹ * star (ψ i (mirror (I + s))) * B₀ s
  have hBu : ∀ s ∈ ball (0 : ℂ) r₀, IsUnit (B₀ s).det := fun s hs => by
    rw [hAB₀.det_disc s hs]
    exact isUnit_one
  have hBa : AnalyticAt ℂ B₀ 0 := analyticAt_of_entries fun i j =>
    (hAB₀.differentiableOn_disc i j).analyticAt (ball_mem_nhds 0 hr₀)
  have hBi : AnalyticAt ℂ (fun s => (B₀ s)⁻¹) 0 := by
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (hBu 0 (mem_ball_self hr₀))
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact AnalyticAt.comp (hu ▸ analyticAt_inverse u) hBa
  obtain ⟨X, hX⟩ := exists_laurent_dual (θ := θ) (fun i => (hBi.mul (analyticAt_of_entries
    fun j l => AnalyticAt.comp_of_eq (analyticAt_conj_mirror (((hψ i).1 l j).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hI))) (by fun_prop) (add_zero I))).mul hBa) (fun i => by
        have h1 : ContinuousAt (fun s : ℂ => mirror (I + s)) 0 := by fun_prop
        filter_upwards [ball_mem_nhds 0 hr₀, h1.eventually_mem (isOpen_upperHalfPlaneSet.mem_nhds
          (by rwa [add_zero, mirror_I]))] with s hs hs'
        have h2 := (hψ i).2.1 ⟨_, hs'⟩
        rw [Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_left _ _ (hBu s hs)]
        exact (Matrix.trace_conjTranspose _).trans ((congrArg star h2).trans (star_zero _)))
    fun a ha => hψi a (by
      have h1 : Tendsto (fun z => mirror z - I) (𝓝 I) (𝓝 0) := by
        simpa using tendsto_mirror.sub_const I
      filter_upwards [h1.eventually ha, h1.eventually (ball_mem_nhds 0 hr₀)] with z hz hz'
      have h2 : ∑ i, (a i : ℂ) • θ i (mirror z - I) = (B₀ (mirror z - I))⁻¹ *
          star (∑ i, (a i : ℂ) • ψ i z) * B₀ (mirror z - I) := by
        simp only [θ, add_sub_cancel, mirror_mirror, star_sum, star_smul, Finset.mul_sum,
          Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, star_def, conj_ofReal]
      have h3 := hBu _ hz'
      rw [h2] at hz
      refine star_eq_zero.1 ?_
      rw [← Matrix.mul_nonsing_inv_cancel_left _ (star _) h3,
        ← Matrix.mul_nonsing_inv_cancel_right _ (_ * star _) h3, hz, zero_mul, mul_zero])
  have : Nonempty (Fin ((N ^ 2 - 1) * (g - 1))) := ⟨⟨0, Nat.mul_pos (Nat.sub_pos_of_lt
    (by nlinarith)) (by omega)⟩⟩
  obtain ⟨L, hL, hL0, hLd⟩ := exists_hasDerivAt_loopMatrix hN X w₀
  refine ⟨L, hL, hL0, fun ρ r A B hF h0 => (injective_iff_map_eq_zero _).2 fun v hv =>
    hX v fun i => ?_⟩
  subst h0
  obtain ⟨u, rfl⟩ : ∃ u : Fin ((N ^ 2 - 1) * (g - 1)) → ℂ, u = v := ⟨v, rfl⟩
  have hR : ∀ q x, Rep.value (ρ q).1 x = (ρ q).holonomy (FreeGroup.of x) := fun q x => by
    rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
    rfl
  obtain ⟨k, hk, hkv⟩ := exists_velocityCocycle Q.smooth_iff (two_pos.trans_le hg)
    (fun x i j => by
      simp only [← hR]
      exact (hF.contDiffAt_value x i j).contMDiffAt) hT u
  simp only [zero_add] at hk
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := (isProperCocompact_markingHom hg hh).exists_cutoff
  have hb : IsTangentForm h (ρ 0) (T k) fun _ => 0 := by
    rw [← hkv, hv]
    exact isTangentForm_zero hT
  have hc : Tendsto (fun τ : ℝ => τ • u) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).smul_const u
  have key := formInner_eq_residue (t := 0) (R := fun τ : ℝ => Rep.value (ρ (τ • u)).1)
    (w := fun τ => wordAt L (τ • u)) (A := fun τ => A (τ • u)) (B := fun τ => B (τ • u))
    (X := fun s => ∑ j, u j • laurentValue s (X j)) hg hh (hc.eventually hF.isGluingData)
    (fun z hz hz' => contDiffAt_comp_smul (hF.contDiffAt_upperHalfPlane z hz hz') u) hF.pos (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [zero_smul, hL0 s hs]
      exact hLd u s hs) ⟨h1, h2, h3, h4, h5⟩ (hψ i) hT hb (fun x => by rw [zero_smul, hR])
    (fun x => by simpa only [hR, zero_smul] using hk x) (contDiffAt_comp_smul hF.contDiffAt_disc u)
    fun p q => by
      simpa only [map_sum, map_smul] using meromorphicAt_laurentValue (∑ j, u j • X j) p q
  have h6 : formInner χ (ψ i) (fun _ => 0) = 0 := by simp [formInner]
  rw [h6, eq_comm, mul_eq_zero, or_iff_right (ofReal_ne_zero.2 Real.pi_ne_zero)] at key
  refine Eq.trans (TopologicalRecursion.residue_congr (nhdsWithin_le_nhds ?_)) key
  filter_upwards [eventually_eq_smul hg hh (hR 0) hr₀ hF.pos hAB₀ hF.isGluingData.self_of_nhds hL0,
    ball_mem_nhds 0 hr₀, ball_mem_nhds 0 hF.pos] with s hs hs₀ hsr
  obtain ⟨μ, hμ⟩ := hs
  have h7 : IsUnit (B 0 s).det := by
    rw [hF.isGluingData.self_of_nhds.det_disc s hsr]
    exact isUnit_one
  have h8 : (B 0 s)⁻¹ * star (ψ i (mirror (I + s))) * B 0 s = θ i s := by
    rw [mul_assoc, ← Matrix.nonsing_inv_mul_cancel_left _ (θ i s) h7]
    refine congrArg _ ?_
    simp only [θ, hμ, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ (hBu s hs₀)]
  rw [zero_smul, h8]

end LaszloHitchin

end
