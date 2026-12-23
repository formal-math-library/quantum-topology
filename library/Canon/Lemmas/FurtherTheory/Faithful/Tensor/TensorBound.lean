/-
Bounds for the tensor of a variation of the complex structure.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.PeriodBound

/-!
# Bounds for the tensor of a variation

The tensor of a variation of the complex structure of the moduli space is bounded on the covectors
that are bounded on the cocycles, with one bound for all classes and all markings near a given one.

## Main results

* `FurtherTheory.Faithful.contDiffAt_averagePoint`: equivariant maps of the half-plane in families.
* `FurtherTheory.Faithful.exists_norm_variationPairing_le`: the bound.
-/

open Complex FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge MeasureTheory Set Filter
open Topology Metric Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace FurtherTheory.Faithful

/-- The average is smooth in the point, the two homomorphisms and the weight. -/
theorem contDiffAt_averagePoint {Γ P : Type*} [Group Γ] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {ι ι' : P → Γ →* SL(2, ℝ)} {χ : P → ℂ → ℝ} {q : P} {L : Set ℂ} {z : ℂ}
    (h : IsProperCocompact (ι q)) (hχ : IsCutoff (ι q) (χ q))
    (hι : ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι p γ).1 i j) q)
    (hι' : ∀ γ i j, ContDiffAt ℝ ∞ (fun p => (ι' p γ).1 i j) q) (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hχL : ∀ᶠ p in 𝓝 q, tsupport (χ p) ⊆ L)
    (hχs : ∀ w, ContDiffAt ℝ ∞ (uncurry χ) (q, w)) (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : P × ℂ => averagePoint (ι p.1) (ι' p.1) (χ p.1) p.2) (q, z) := by
  obtain ⟨hmem, r, hr, e⟩ := hχ.averagePoint_spec h (ι' q) hz
  refine (contMDiffAt_formPoint (J := 𝓘(ℝ, P × ℂ)) (fun k l => ContDiffAt.contMDiffAt ?_) hr hmem
    e).contDiffAt
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset isOpen_upperHalfPlaneSet hz
  obtain ⟨S, hS⟩ := exists_finset_moebius h (fun γ i j => (hι γ i j).continuousAt) hK hKU hL hLU
  have hS' : ∀ᶠ p : P × ℂ in 𝓝 (q, z),
      orbitSum (ι p.1) (congruenceHom (ι' p.1)) (fun w => χ p.1 w • formMatrix w) p.2 k l =
        ∑ γ ∈ S, χ p.1 (moebius (ι p.1 γ) p.2) * ∑ j, (∑ i, (ι' p.1 γ⁻¹).1 k i *
          formMatrix (moebius (ι p.1 γ) p.2) i j) * (ι' p.1 γ⁻¹).1 l j := by
    filter_upwards [continuousAt_fst.eventually hS, continuousAt_fst.eventually hχL,
      continuousAt_snd.eventually (mem_interior_iff_mem_nhds.1 hzK)] with p h1 h2 h3
    rw [orbitSum, finsum_eq_sum_of_support_subset (s := S) _ fun γ hγ => h1 _ h3 γ (h2
      (subset_tsupport _ fun h0 => hγ (by simp only [h0, zero_smul, map_zero]))), Matrix.sum_apply]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, congruenceHom_apply]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ hS'
  have h1 : ∀ γ i j, ContDiffAt ℝ ∞ (fun p : P × ℂ => (ι' p.1 γ).1 i j) (q, z) := fun γ i j =>
    (hι' γ i j).comp (q, z) contDiffAt_fst
  have h2 := fun γ => (contDiffAt_moebius_param (hι γ) hz).1
  refine ContDiffAt.sum fun γ _ => ContDiffAt.mul ?_ (ContDiffAt.sum fun j _ => ContDiffAt.mul
    (ContDiffAt.sum fun i _ => (h1 _ _ _).mul ?_) (h1 _ _ _))
  · exact ContDiffAt.comp (g := uncurry χ) (f := fun p : P × ℂ => (p.1, moebius (ι p.1 γ) p.2))
      (q, z) (hχs _) (contDiffAt_fst.prodMk (h2 γ))
  · exact (contMDiffAt_formMatrix (h2 γ).contMDiffAt (moebius_mem _ hz) i j).contDiffAt

variable {g N : ℕ} {C : TeichmullerCoordinates g N}

/-- The velocities of the Beltrami coefficients in a direction of the coordinate space are
continuous in the point of this space, for a smooth family of cut-offs. -/
theorem continuousOn_coordVelocity (hg : 2 ≤ g) {U : Set (EuclideanSpace ℝ (Fin N))}
    (hU : IsOpen U) {χ : EuclideanSpace ℝ (Fin N) → ℂ → ℝ}
    (hχs : ContDiffOn ℝ ∞ (uncurry χ) (U ×ˢ univ)) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet)
    (hχ : ∀ y ∈ U, IsCutoff (markingHom (C.lift y)) (χ y) ∧ tsupport (χ y) ⊆ L) (i : Fin N) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℂ => coordVelocity C p.1 i (χ p.1) p.2)
      (U ×ˢ upperHalfPlaneSet) := by
  let F : EuclideanSpace ℝ (Fin N) × ℝ → ℂ → ℂ := fun p => averagePoint (markingHom (C.lift p.1))
    (markingHom (C.lift (p.1 + p.2 • EuclideanSpace.single i 1))) (χ p.1)
  have hι : ∀ y γ i j, ContDiffAt ℝ ∞ (fun y => (markingHom (C.lift y) γ).1 i j) y := fun y =>
    contDiffAt_markingHom hg C.isTeichmullerPoint_lift fun x i j =>
      (C.contDiff_lift x i j).contDiffAt
  have hU' : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hF : ContDiffOn ℝ ∞ (uncurry F) ((U ×ˢ univ) ×ˢ upperHalfPlaneSet) := by
    rintro ⟨⟨y, t⟩, z⟩ ⟨⟨hy, -⟩, hz⟩
    have h1 : ∀ γ i j, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
        (markingHom (C.lift p.1) γ).1 i j) (y, t) := fun γ i j =>
      (hι y γ i j).comp (y, t) contDiffAt_fst
    have h2 : ∀ γ a b, ContDiffAt ℝ ∞ (fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
        (markingHom (C.lift (p.1 + p.2 • EuclideanSpace.single i 1)) γ).1 a b) (y, t) :=
      fun γ a b => ContDiffAt.comp (f := fun p : EuclideanSpace ℝ (Fin N) × ℝ =>
        p.1 + p.2 • EuclideanSpace.single i (1 : ℝ)) (y, t) (hι _ γ a b) (by fun_prop)
    have h3 : ∀ w, ContDiffAt ℝ ∞ (uncurry fun p : EuclideanSpace ℝ (Fin N) × ℝ => χ p.1)
        ((y, t), w) := fun w => ContDiffAt.comp (g := uncurry χ)
      (f := fun p : (EuclideanSpace ℝ (Fin N) × ℝ) × ℂ => (p.1.1, p.2)) ((y, t), w)
      (hχs.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, mem_univ _⟩)) (by fun_prop)
    have h4 : ∀ᶠ p : EuclideanSpace ℝ (Fin N) × ℝ in 𝓝 (y, t), tsupport (χ p.1) ⊆ L :=
      continuousAt_fst.eventually (eventually_of_mem (hU.mem_nhds hy) fun y hy => (hχ y hy).2)
    have h0 := isProperCocompact_markingHom hg (C.isTeichmullerPoint_lift y)
    have h5 := contDiffAt_averagePoint (P := EuclideanSpace ℝ (Fin N) × ℝ) (q := (y, t))
      (ι := fun p => markingHom (C.lift p.1)) (χ := fun p => χ p.1)
      (ι' := fun p => markingHom (C.lift (p.1 + p.2 • EuclideanSpace.single i 1))) h0 (hχ y hy).1
      h1 h2 hL hLU h4 h3 hz
    exact ContDiffAt.contDiffWithinAt h5
  have hD := (contDiffOn_dz_param hU' hF).2
  have hV : IsOpen ((U ×ˢ (univ : Set ℝ)) ×ˢ upperHalfPlaneSet) := hU'.prod isOpen_upperHalfPlaneSet
  have h6 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × ℂ => fderiv ℝ
      (uncurry fun q => dzbar (F q)) ((p.1, 0), p.2) ((0, 1), 0)) (U ×ˢ upperHalfPlaneSet) :=
    ((hD.continuousOn_fderiv_of_isOpen hV (by simp)).comp (by fun_prop)
      fun p hp => ⟨⟨hp.1, mem_univ _⟩, hp.2⟩).clm_apply continuousOn_const
  refine (Complex.continuous_conj.comp_continuousOn h6).congr fun p hp => ?_
  have h1 := ((hD.contDiffAt (hV.mem_nhds (x := ((p.1, 0), p.2))
    ⟨⟨hp.1, mem_univ _⟩, hp.2⟩)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (f := fun t : ℝ => ((p.1, t), p.2)) (0 : ℝ) (((hasDerivAt_const (0 : ℝ) p.1).prodMk
        (hasDerivAt_id (0 : ℝ))).prodMk (hasDerivAt_const (0 : ℝ) p.2))
  refine congrArg conj ((congrArg (fun f => deriv f 0) (funext fun t => ?_)).trans h1.deriv)
  exact congrArg (fun f => dzbar f p.2) (funext fun z => by simp [pathMap, F])

/-- **The tensor of a variation is bounded** on covectors that are bounded on the cocycles, with one
bound for all representations and all markings near a given one. -/
theorem exists_norm_variationPairing_le {n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
    (C : TeichmullerCoordinates g N) (y₀ : EuclideanSpace ℝ (Fin N)) :
    ∃ B : ℝ, ∀ᶠ y in 𝓝 y₀, ∀ (i : Fin N) (ρ : IrreducibleRep g n d)
      (lam : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ) (a : ℝ),
      (∀ v, lam (Q.complexStructure (C.lift y) (C.isTeichmullerPoint_lift y) ρ.toModuli v) =
        I * lam v) →
      (letI := Q.charted; ∀ L, IsTangentMap ρ L → ∀ (c : ρ.tangentCocycles) (r : ℝ),
        (∀ x, ‖toVec (c.1 (FreeGroup.of x))‖ ≤ r) → (lam (L c)).re ≤ a * r) →
      ‖variationPairing Q C y i ρ.toModuli lam lam‖ ≤ B * a ^ 2 := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := C.isTeichmullerPoint_lift
  obtain ⟨K, hK⟩ := exists_norm_harmonicPeriod_le (n := n) (d := d) hg hh C.contDiff_lift y₀
  obtain ⟨U, L, χ, hU, hy₀, -, hL, hLU, hχs, hχ⟩ := exists_cutoffFamily
    (ι := fun y => markingHom (C.lift y)) isOpen_univ
    (fun y _ => isProperCocompact_markingHom hg (hh y)) (fun y _ =>
      contDiffAt_markingHom hg hh fun x i j => (C.contDiff_lift x i j).contDiffAt) (mem_univ y₀)
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 y₀, ∀ i, ∀ z ∈ L, ‖coordVelocity C y i (χ y) z‖ ≤ M := by
    obtain ⟨δ, hδ, hδU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy₀)
    choose M hM using fun i => ((isCompact_closedBall y₀ δ).prod hL).exists_bound_of_continuousOn
      ((continuousOn_coordVelocity hg hU hχs hL hLU hχ i).mono (prod_mono hδU hLU))
    refine ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
    filter_upwards [closedBall_mem_nhds y₀ hδ] with y hy i z hz
    exact (hM i (y, z) ⟨hy, hz⟩).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨M, hM0, hM⟩ := hM
  refine ⟨|π / ampleMultiple n d| * (M * max K 0), ?_⟩
  filter_upwards [hK, hM, hU.mem_nhds hy₀] with y h1 h2 h3 i ρ lam a hlam ha
  obtain ⟨T, hT⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  obtain ⟨f, hf, hfl⟩ := exists_formInner_eq_of_complex (markingHom_of hg (hh y))
    (isProperCocompact_markingHom hg (hh y)) (hχ y h3).1 hg (hh y) hT
    (Q.complexStructureData _ (hh y) _).2 (ℓ := lam.toLinearMap) hlam
  obtain ⟨c, hc⟩ := exists_periodCocycle hg (hh y) hf
  have hc' : ∀ x, c.1 (FreeGroup.of x) =
      harmonicPeriod (C.lift y) (hh y) hf (PresentedGroup.of (some x)) := fun x => by
    rw [hc, FreeGroup.map.of]
    rfl
  obtain ⟨v, hv⟩ := IsTangentForm.exists_of_isAdjointDifferential hg (hh y) hT hf
  have hTv := hv.eq_of_period hg (hh y) hf hT hc'
  set s := ∫ z, χ y z * ‖toVec (f z)‖ ^ 2
  have hs : formInner (χ y) f f = (s : ℂ) := formInner_self _ _
  have hs0 : 0 ≤ s := integral_nonneg fun z => mul_nonneg ((hχ y h3).1.nonneg z) (sq_nonneg _)
  have h4 : s ≤ a * √(max K 0 * s) := by
    have e := ha T hT c (√(max K 0 * s)) fun x => by
      refine Real.le_sqrt_of_sq_le ?_
      have e := h1 (χ y) (hχ y h3).1 ρ f hf x
      rw [hs, ofReal_re] at e
      rw [hc']
      exact e.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs0)
    rwa [hTv, show lam v = formInner (χ y) f f from hfl v f hv, hs, ofReal_re] at e
  have h5 : s ≤ max K 0 * a ^ 2 := by
    rcases hs0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have e := pow_le_pow_left₀ hs0 h4 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at e
      nlinarith
  have hfc : ContinuousOn (fun z => ‖toVec (f z)‖ ^ 2) upperHalfPlaneSet :=
    ((toVecCLM n).continuous.comp_continuousOn
      (differentiableOn_of_isAdjointDifferential hf).continuousOn).norm.pow 2
  rw [variationPairing_eq (hχ y h3).1 hf hf hfl hfl, norm_mul, mul_assoc]
  refine mul_le_mul (by rw [← ofReal_natCast, ← ofReal_div, norm_real, Real.norm_eq_abs]) ?_
    (norm_nonneg _) (abs_nonneg _)
  refine (norm_integral_le_of_norm_le (((hχ y h3).1.integrable_mul hfc).const_mul M)
    (Eventually.of_forall fun z => ?_)).trans ?_
  · by_cases hz : z ∈ L
    · have e : ‖(f z * f z).trace‖ ≤ ‖toVec (f z)‖ ^ 2 := by
        have e := norm_inner_le_norm (𝕜 := ℂ) (toVec (star (f z))) (toVec (f z))
        rw [inner_toVec, star_star, norm_toVec_star] at e
        rwa [sq]
      rw [norm_smul, norm_mul, RCLike.norm_conj, Real.norm_of_nonneg ((hχ y h3).1.nonneg z)]
      have e2 := mul_le_mul (h2 i z hz) e (norm_nonneg _) hM0
      nlinarith [(hχ y h3).1.nonneg z]
    · rw [image_eq_zero_of_notMem_tsupport fun hm => hz ((hχ y h3).2 hm)]
      simp
  · rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h5 hM0

end FurtherTheory.Faithful

end
