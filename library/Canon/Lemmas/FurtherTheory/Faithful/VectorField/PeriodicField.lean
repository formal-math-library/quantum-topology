/-
Periodic vector fields along the torus of a Heisenberg representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Dictionary
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.ScalarKey
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusFamily

/-!
# Periodic vector fields along the torus of a Heisenberg representation

A holomorphic vector field along the torus of a Heisenberg representation that is periodic up to
twists and constants, and vanishes at the representation, is zero, unless the constants are the
phases of one of countably many points.  The products of the phases of most tuples of points are not
such phases.

## Main results

* `FurtherTheory.Faithful.IsHeisenberg.exists_countable_vector`: periodic vector fields with a zero.
* `FurtherTheory.Faithful.InducedTorus.dense_forall_prod_phase_ne`: the phases of most tuples.
* `FurtherTheory.Faithful.IsHeisenberg.dense_forall_eq_zero`: the periodic family of the torus.
-/

open Complex Filter FlatConnection Function Matrix QuantumRep.SUn Set Topology
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet isOpenEmbedding_coe)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real
  UpperHalfPlane

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} [NeZero n] {d : ZMod n} {Q : QuantumModuli g n d}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {k : Fin g} {ρ₀ : IrreducibleRep g n d}
  {ι : RelatorGroup g →* SL(2, ℝ)}

omit [NeZero n] in
/-- Twists and conjugations commute. -/
theorem twistRep_conjugate (χ : Fin g × Fin 2 → ZMod n) (k : specialUnitaryGroup (Fin n) ℂ)
    (ρ : IrreducibleRep g n d) : twistRep χ (conjugate k ρ) = conjugate k (twistRep χ ρ) :=
  irreducibleRep_ext fun x => by
    rw [holonomy_twistRep_of, holonomy_conjugate, holonomy_conjugate, holonomy_twistRep_of,
      Matrix.mul_smul, Matrix.smul_mul]

/-- **Periodic vector fields that vanish at a Heisenberg representation** are zero if their
constants are not the phases of one of countably many points. -/
theorem IsHeisenberg.exists_countable_vector (hρ : IsHeisenberg k ρ₀) (hd : IsUnit d)
    (T : InducedTorus ι (rotationHom n (k, 1)) ρ₀)
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {J : irreducibleModuli g n d →
      EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))}
    (hJ : ∀ m, IsRotationBy (IsHarmonicPair h hh m) (J m))
    (hC : ∀ m, HasHolomorphicFunctionsAt (𝓡 (moduliDim g n)) (fun m => J m) m)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hpc : IsProperCocompact ι) :
    ∃ B : Set ℍ, B.Countable ∧ ∀ c : T.Period → ℂ, (∀ s, ‖c s‖ = 1) →
      (∀ y ∈ B, ∀ i j, i ≠ j → ∃ s : T.Period, c s ≠ s.phase i j y) →
      ∀ τ, IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun m v => J m v)
        (fun a => (T.rep a).toModuli) τ →
      (∀ a (s : T.Period), τ (a + s.vec) = complexMul (fun m v => J m v)
        (twistModuli s.character (T.rep a).toModuli) (c s)
        (dSelf (𝓡 (moduliDim g n)) (twistModuli s.character) (T.rep a).toModuli (τ a))) →
      τ 0 = 0 → ∀ a, τ a = 0 := by
  have hH := mem_ker_rotationHom (n := n) (k, 1)
  have := finiteIndex_of_stabilizer fun γ => hH γ 0
  have hi := fun i γ hγ => (hH γ i).1 hγ
  let R : Fin n → Fin n → (Fin T.dim → ℂ) → (rotationHom n (k, 1)).ker →* ℂ := fun i j a =>
    Circle.coeHom.comp ((T.isMonomial_rep a).entryPhase (hi i) (hi j))
  have hR : ∀ i j a w (hw : PresentedGroup.mk _ w ∈ (rotationHom n (k, 1)).ker), R i j a ⟨_, hw⟩ =
      (T.rep a).holonomy w i i * conj ((T.rep a).holonomy w j j) := fun i j a =>
    (T.isMonomial_rep a).coe_entryPhase (hi i) (hi j)
  obtain ⟨B, hB, hkey⟩ := hρ.exists_countable_section hg hd hpc T hR
  refine ⟨UpperHalfPlane.coe ⁻¹' B, hB.preimage UpperHalfPlane.coe_injective,
    fun c hc hgen τ hτ hadd h0 a => ?_⟩
  choose L hL using fun a => hA.exists_isTangentMap (two_pos.trans_le hg) (T.rep a)
  choose f hf hfv hfJ hf0 using fun a => IsTangentForm.exists_holomorphic (hL a) hg hh
    (hJ (T.rep a).toModuli)
  obtain ⟨h1, h2⟩ := (T.isGaugeFamily hι).exists_cderiv_eq hA hg hJ hC (fun a => hf a (τ a))
    (fun a => hfv a (τ a)) (fun z hz => T.differentiable_inv_mul_dz_gauge hz) hτ
  refine hf0 a (τ a) fun z hz => ?_
  refine T.apply_eq_zero hι (isProperCocompact_comp_subtype hpc _) (fun γ hγ => hγ)
    (T.span_lattice hpc (exists_rotationHom_eq (k, 1) 0)) hR hkey h1 (fun a => hf a (τ a)) h2 hc
    (fun l hl => T.exists_period_of_hasTrivialPhases hl) (fun s => s.hasTrivialPhases)
    (θ := fun s => s.arg) (fun s a z hz => ?_) (fun i j hij y hy hyB => ?_) (fun z hz => ?_) a hz
  · exact (hfv a (τ a)).eqOn_conjugate_twist hg hh hA hJ (k := s.matrix)
      (by rw [s.rep_add, twistRep_conjugate]) (hf _ _) (hf _ _) (by rw [← hadd]; exact hfv _ _) hz
  · obtain ⟨s, hs⟩ := hgen ⟨y, hy⟩ hyB i j hij
    refine ⟨s, fun h3 => hs ?_⟩
    have h4 : exp ((s.arg i - s.arg j) * I) * exp ((s.arg j - s.arg i : ℝ) * I) = 1 := by
      rw [← exp_add, ← exp_zero]
      push_cast
      ring_nf
    rw [InducedTorus.Period.phase]
    exact (mul_one _).symm.trans (by rw [← h4, ← mul_assoc, h3]; rfl)
  · have h3 := hfJ 0 0 z hz
    rw [map_zero] at h3
    show f 0 (τ 0) z = 0
    rw [h0]
    have h5 : (1 - I) • f 0 0 z = 0 := by rw [sub_smul, one_smul, ← h3, sub_self]
    exact (smul_eq_zero.1 h5).resolve_left fun h6 => by simpa using congrArg im h6

section

variable {σ : RelatorGroup g →* Equiv.Perm (Fin n)} (T : InducedTorus ι σ ρ₀) {i j : Fin n}

omit [NeZero n] in
/-- If some permuted form has different components, the derivatives of the weights are not all zero
near any point. -/
theorem InducedTorus.frequently_deriv_weight_ne
    (hij : ∃ v, ∃ z ∈ upperHalfPlaneSet, (T.form v).1 z i ≠ (T.form v).1 z j) (z : ℍ) :
    ∃ᶠ w : ℍ in 𝓝 z, ∃ v, deriv (T.weight v i j) w ≠ 0 := fun h => by
  obtain ⟨v, z₀, hz₀, hv⟩ := hij
  have hd : ∀ w ∈ upperHalfPlaneSet, HasDerivAt (T.weight v i j)
      ((T.form v).1 w i - (T.form v).1 w j) w := fun w hw =>
    (T.hasDerivAt_potential v hw i).sub (T.hasDerivAt_potential v hw j)
  have ha : AnalyticOnNhd ℂ (deriv (T.weight v i j)) upperHalfPlaneSet :=
    (DifferentiableOn.analyticOnNhd (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      isOpen_upperHalfPlaneSet).deriv
  have h1 : ∀ᶠ w in 𝓝 (z : ℂ), deriv (T.weight v i j) w = 0 :=
    isOpenEmbedding_coe.map_nhds_eq z ▸ h.mono fun w hw => not_not.1 fun h2 => hw ⟨v, h2⟩
  have h2 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_upperHalfPlaneSet z.2
    h1 hz₀
  rw [(hd z₀ hz₀).deriv] at h2
  exact hv (sub_eq_zero.1 h2)

/-- **Most tuples have no phase of a countable set.** -/
theorem InducedTorus.dense_forall_prod_phase_ne (h : IsProperCocompact ι)
    (htr : ∀ j, ∃ γ, σ γ 0 = j)
    (hne : ∀ i j, i ≠ j → ∃ v, ∃ z ∈ upperHalfPlaneSet, (T.form v).1 z i ≠ (T.form v).1 z j)
    (h0 : ∃ s : T.Period, s.vec = 0 ∧ ∀ i j, i ≠ j → exp ((s.arg i - s.arg j : ℝ) * I) ≠ 1)
    {B : Set ℍ} (hB : B.Countable) (l : ℕ) :
    Dense {x : Fin l → ℍ × {q : Fin n × Fin n // q.1 ≠ q.2} |
      ∀ y ∈ B, ∀ q : {q : Fin n × Fin n // q.1 ≠ q.2}, ∃ s : T.Period,
        ∏ m, s.phase (x m).2.1.1 (x m).2.1.2 (x m).1 ≠ s.phase q.1.1 q.1.2 y} := by
  obtain _ | l := l
  · obtain ⟨s, hs, hs'⟩ := h0
    convert dense_univ
    refine eq_univ_of_forall fun x y _ q => ⟨s, ?_⟩
    have h1 : T.weight s.vec q.1.1 q.1.2 y = 0 := by
      have h2 := T.potential_smul 0 0 y.2
      simp only [zero_smul, zero_mul] at h2
      rw [hs, weight]
      exact (congrArg₂ (· - ·) (h2 _) (h2 _)).trans (sub_zero 0)
    rw [Fin.prod_univ_zero, InducedTorus.Period.phase, phaseAt, h1, map_zero, sub_zero, exp_zero,
      one_mul]
    exact (hs' _ _ q.2.symm).symm
  · refine Faithful.dense_forall_prod_phase_ne (κ := {q : Fin n × Fin n // q.1 ≠ q.2})
      (Ω := fun q v => T.weight v q.1.1 q.1.2) (b := fun s : T.Period => s.vec)
      (phase := fun q s => s.phase q.2.1.1 q.2.1.2 q.1)
      (c := fun q s => exp ((s.arg q.1.2 - s.arg q.1.1 : ℝ) * I)) (fun q v z => ?_)
      (fun q z => ⟨fun v w => ?_, fun c v => ?_⟩) ?_
      (fun q z => T.frequently_deriv_weight_ne (hne _ _ q.2) z) (fun _ _ => exp_ne_zero _)
      (fun _ _ _ => rfl) hB l
    · exact ((T.hasDerivAt_potential v z.2 _).sub (T.hasDerivAt_potential v z.2 _)).differentiableAt
    · simp only [weight, T.potential_add _ _ z.2]
      ring
    · simp only [weight, ← Complex.coe_smul, T.potential_smul _ _ z.2]
      rw [Complex.coe_smul, Complex.real_smul]
      ring
    · refine eq_top_iff.2 ((T.span_lattice h htr).ge.trans (Submodule.span_mono fun l hl => ?_))
      obtain ⟨s, hs⟩ := T.exists_period_of_hasTrivialPhases hl
      exact ⟨s, hs⟩

end

/-- The stabiliser of the torus of a Heisenberg representation. -/
theorem InducedTorus.exists_period_ne_one (T : InducedTorus ι (rotationHom n (k, 1)) ρ₀) :
    ∃ s : T.Period, s.vec = 0 ∧ ∀ i j, i ≠ j → exp ((s.arg i - s.arg j : ℝ) * I) ≠ 1 := by
  have hf : ∀ j : Fin n, ((j : ℕ) : ZMod n) = ZMod.finEquiv n j := fun j => by
    obtain _ | m := n
    · exact j.elim0
    · exact ZMod.natCast_zmod_val (n := m + 1) j
  let M : RelatorGroup g →* Multiplicative ℤ := PresentedGroup.toGroup
    (f := fun y => if y = (k, 1) then Multiplicative.ofAdd 1 else 1) (by
      rintro _ rfl
      exact Relator.map_surfaceWord_eq_one _)
  have hM : (Int.castAddHom (ZMod n)).toMultiplicative.comp M = exponentSum n (k, 1) :=
    PresentedGroup.ext fun y => by
      rw [exponentSum_of, MonoidHom.comp_apply, PresentedGroup.toGroup.of]
      split_ifs <;> simp
  obtain ⟨s, hs, h1⟩ := T.exists_period_zero (M := M) fun γ j => by
    rw [hf, hf, finEquiv_rotationHom, ← hM]
    rfl
  refine ⟨s, hs, fun i j hij h2 => hij ?_⟩
  obtain ⟨m, hm⟩ := exp_eq_one_iff.1 h2
  have h3 : s.arg i - s.arg j = m * (2 * π) := by simpa using congrArg im hm
  rw [h1, div_eq_iff (NeZero.ne (n : ℝ))] at h3
  have h4 : ((i : ℕ) : ℝ) - (j : ℕ) = m * n := mul_left_cancel₀ Real.two_pi_pos.ne' (by
    linear_combination h3)
  have h5 : ((i : ℕ) : ℤ) - (j : ℕ) = m * n := by exact_mod_cast h4
  refine Fin.ext (Nat.cast_injective (R := ℤ) (sub_eq_zero.1 ?_))
  refine Int.eq_zero_of_abs_lt_dvd ⟨m, h5.trans (mul_comm _ _)⟩ (abs_lt.2 ?_)
  omega

/-- **The periodic family of the torus of a Heisenberg representation**: for most tuples of points,
the vector fields with the product of their constants are zero if they vanish at the
representation. -/
theorem IsHeisenberg.dense_forall_eq_zero (hρ : IsHeisenberg k ρ₀) (hd : IsUnit d)
    (T : InducedTorus ι (rotationHom n (k, 1)) ρ₀) (hh : IsTeichmullerPoint h)
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hpc : IsProperCocompact ι) (l : ℕ) :
    letI := Q.charted
    Dense {x : Fin l → ℍ × {q : Fin n × Fin n // q.1 ≠ q.2} |
      ∀ τ, IsHolomorphicAlong (𝓡 (moduliDim g n)) (fun m => Q.complexStructure h hh m)
          (T.periodicFamily Q hh hι hpc).toFun τ →
        (T.periodicFamily Q hh hι hpc).IsQuasiPeriodic
          (fun s => ∏ m, (T.periodicFamily Q hh hι hpc).phase (x m) s) τ →
        τ 0 = 0 → ∀ a, τ a = 0} := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨B, hB, hτ⟩ := hρ.exists_countable_vector hd T Q.smooth_iff Q.two_le_genus hh
    (fun m => (Q.complexStructureData h hh m).2)
    (HasHolomorphicCoordinates.hasHolomorphicFunctionsAt
      (hasHolomorphicFamilies_charted Q.toPrequantumModuli).hasHolomorphicCoordinates hh) hι hpc
  refine (T.dense_forall_prod_phase_ne hpc (exists_rotationHom_eq (k, 1) 0)
    (fun i j hij => hρ.exists_form_ne Q.two_le_genus hd hpc T hij) T.exists_period_ne_one hB
    l).mono fun x hx => ?_
  refine hτ _ (fun s => ?_) fun y hy i j hij => hx y hy ⟨(i, j), hij⟩
  refine (norm_prod _ _).trans (Finset.prod_eq_one fun m _ => ?_)
  refine (norm_mul _ _).trans ?_
  rw [norm_exp_ofReal_mul_I, mul_one, phaseAt, norm_exp]
  simp

end FurtherTheory.Faithful
