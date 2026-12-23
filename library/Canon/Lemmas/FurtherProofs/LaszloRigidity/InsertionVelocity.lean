/-
Velocities of glued bundles when a factor is inserted in the word.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.ResiduePairing
import Canon.Lemmas.FurtherProofs.LaszloRigidity.PolarVelocity

/-!
# Velocities of insertions

A word makes a flat bundle from another one.  When `1 + ε X` is inserted before the word, for a
Laurent polynomial `X` in traceless matrices, the new bundle moves with a velocity that depends
linearly on `X`.

## Main definition

* `LaszloRigidity.IsInsertionVelocity`: the velocity.

## Main results

* `LaszloRigidity.IsInsertionVelocity.eq_zero_iff`: the insertions without velocity.
* `LaszloRigidity.IsInsertionVelocity.surjective`: every tangent vector is a velocity.
-/

open Complex Set Filter Topology FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LaszloHitchin LieAlgebra.SpecialLinear FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloRigidity

variable {g N : ℕ} {d : ZMod N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {u u' : List (RootFactor N)} {ρ₀ ρ : IrreducibleRep g N d} {r : ℝ}
  {A B Y : ℂ → Matrix (Fin N) (Fin N) ℂ}

theorem mul_adjugate_of_det {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.det = 1) :
    P * P.adjugate = 1 ∧ P.adjugate * P = 1 := by
  rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hP, one_smul]
  exact ⟨rfl, rfl⟩

theorem mul_adjugate_mul {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.det = 1)
    (M : Matrix (Fin N) (Fin N) ℂ) : P * (P.adjugate * M) = M ∧ P.adjugate * (P * M) = M := by
  rw [← mul_assoc, ← mul_assoc, (mul_adjugate_of_det hP).1, (mul_adjugate_of_det hP).2, one_mul]
  exact ⟨rfl, rfl⟩

/-- A modification carries the endomorphisms of the two bundles to each other. -/
theorem hasPeriods_conj (hA : IsModificationData (mirrorMarking h) (values (tuple ρ₀))
      (values (tuple ρ)) u r A B) :
    (HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) 0 Y →
      HasPeriods h (fun x => ρ₀.holonomy (FreeGroup.of x)) 0 fun z =>
        (A z).adjugate * Y z * A z) ∧
    (HasPeriods h (fun x => ρ₀.holonomy (FreeGroup.of x)) 0 Y →
      HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) 0 fun z =>
        A z * Y z * (A z).adjugate) := by
  have hm : ∀ {F G : ℂ → Matrix (Fin N) (Fin N) ℂ},
      (∀ i j, IsHolomorphicOffOrbit (mirrorMarking h) fun z => F z i j) →
      (∀ i j, IsHolomorphicOffOrbit (mirrorMarking h) fun z => G z i j) →
        ∀ i j, IsHolomorphicOffOrbit (mirrorMarking h) fun z => (F z * G z) i j :=
    fun hF hG i j => by
      simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun k _ => (hF i k).mul (hG k j)
  have hA' := LaszloLoops.differentiableOn_adjugate hA.isHolomorphicOffOrbit
  have hU := fun q : IrreducibleRep g N d => fun x => q.holonomy_mul_star (FreeGroup.of x)
  have hU' := fun q : IrreducibleRep g N d => fun x => mul_eq_one_comm.1 (hU q x)
  -- the matrices and their inverses under a generator
  have h1 : ∀ (x : Fin g × Fin 2) (z : UpperHalfPlane), (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      A ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) =
        ρ.holonomy (FreeGroup.of x) * (A z * star (ρ₀.holonomy (FreeGroup.of x))) ∧
      (A ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ)).adjugate =
        ρ₀.holonomy (FreeGroup.of x) * ((A z).adjugate * star (ρ.holonomy (FreeGroup.of x))) :=
    fun x z hz => by
      have hz' : ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) ∉
          markedOrbit (mirrorMarking h) := fun hm =>
        hz ((LaszloLoops.smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
      have h2 := hA.map_generator x z hz
      rw [values_tuple, values_tuple] at h2
      have h3 : A ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) =
          ρ.holonomy (FreeGroup.of x) * (A z * star (ρ₀.holonomy (FreeGroup.of x))) := by
        rw [← mul_assoc, ← h2, mul_assoc, hU, mul_one]
      refine ⟨h3, left_inv_eq_right_inv (mul_adjugate_of_det (hA.det_eq_one _ hz')).2 ?_⟩
      rw [h3]
      simp only [mul_assoc]
      rw [← mul_assoc (star (ρ₀.holonomy _)), hU', one_mul,
        (mul_adjugate_mul (hA.det_eq_one z hz) _).1, hU]
  refine ⟨fun hY => ⟨hm (hm hA' hY.isHolomorphicOffOrbit) hA.isHolomorphicOffOrbit,
    fun x z hz => ?_⟩, fun hY => ⟨hm (hm hA.isHolomorphicOffOrbit hY.isHolomorphicOffOrbit) hA',
      fun x z hz => ?_⟩⟩
  all_goals
    rw [(h1 x z hz).2, (h1 x z hz).1, hY.map_generator x z hz, Pi.zero_apply, zero_add, zero_add]
    simp only [mul_assoc]
    rw [← mul_assoc (star _) (IrreducibleRep.holonomy _ _) (_ * _), hU', one_mul,
      ← mul_assoc (star _) (IrreducibleRep.holonomy _ _) (_ * _), hU', one_mul]

theorem trace_laurentValue (X : ℤ →₀ sl (Fin N) ℂ) (s : ℂ) : (laurentValue s X).trace = 0 := by
  rw [laurentValue_apply, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Matrix.trace_smul, show (X n).1.trace = 0 from (X n).2, smul_zero]

/-- A meromorphic matrix function times a power. -/
theorem exists_analyticAt_pow_smul {G : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hG : ∀ i j, MeromorphicAt (fun s => G s i j) 0) :
    ∃ k : ℕ, AnalyticAt ℂ (fun s => s ^ k • G s) 0 := by
  choose n hn using hG
  refine ⟨∑ i, ∑ j, n i j, analyticAt_of_entries fun i j => ?_⟩
  have h1 : n i j ≤ ∑ i, ∑ j, n i j :=
    (Finset.single_le_sum (f := n i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, n i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h1
  refine ((analyticAt_id.pow k).mul (hn i j)).congr (.of_forall fun s => ?_)
  simp [hk, pow_add, mul_assoc]

/-- The product of a Laurent polynomial with a power. -/
theorem laurentValue_mapDomain (X : ℤ →₀ sl (Fin N) ℂ) (k : ℕ) {s : ℂ} (hs : s ≠ 0) :
    laurentValue s (X.mapDomain (· + (k : ℤ))) = s ^ k • laurentValue s X := by
  rw [laurentValue, Finsupp.lsum_apply, Finsupp.lsum_apply, Finsupp.sum_mapDomain_index (by simp)
    (by simp), Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [zpow_add₀ hs, smul_smul, mul_comm]

/-- The matrices of a modification by a word that differs by a holomorphic matrix. -/
theorem isModificationData_of_eq_mul {U R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ}
    (hAB : IsModificationData h U R u r A B) {k : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hk : ∀ i j, Differentiable ℂ fun s => k s i j)
    (he : ∀ s, s ≠ 0 → loopMatrix u' s = loopMatrix u s * k s) :
    IsModificationData h U R u' r A fun s => B s * k s := by
  have h1 : ∀ s, s ≠ 0 → (k s).det = 1 := fun s hs => by
    have h2 := congrArg Matrix.det (he s hs)
    rw [Matrix.det_mul, LaszloLoops.det_loopMatrix, LaszloLoops.det_loopMatrix, one_mul] at h2
    exact h2.symm
  have h2 : Continuous fun s => (k s).det := Continuous.matrix_det
    (continuous_matrix fun i j => (hk i j).continuous)
  have h3 := congrFun (h2.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const h1)
  refine ⟨hAB.isHolomorphicOffOrbit, hAB.det_eq_one, hAB.map_generator, fun i j => ?_,
    fun s hs => by rw [Matrix.det_mul, hAB.det_disc s hs, h3, one_mul], fun s hs hs0 => by
      rw [hAB.eq_mul s hs hs0, he s hs0, mul_assoc]⟩
  simp only [Matrix.mul_apply]
  exact DifferentiableOn.fun_sum fun l _ =>
    (hAB.differentiableOn_disc i l).mul (hk l j).differentiableOn

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g N))) (irreducibleModuli g N d)]
  {X X' : ℤ →₀ sl (Fin N) ℂ} {v v' : EuclideanSpace ℝ (Fin (moduliDim g N))}

/-- The tangent vector `v` is the velocity of the bundle of `ρ`, which the word `u` makes from that
of `ρ₀`, when `1 + ε X` is inserted before `u`. -/
def IsInsertionVelocity (h : SurfaceGroupExtension g →* SL(2, ℝ)) (ρ₀ : IrreducibleRep g N d)
    (u : List (RootFactor N)) (ρ : IrreducibleRep g N d) (X : ℤ →₀ sl (Fin N) ℂ)
    (v : EuclideanSpace ℝ (Fin (moduliDim g N))) : Prop :=
  ∀ (r : ℝ) (A B : ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < r →
    IsModificationData (mirrorMarking h) (values (tuple ρ₀)) (values (tuple ρ)) u r A B →
      IsPolarVelocity h ρ (fun s => A (I + s) * laurentValue s X * (A (I + s))⁻¹) v

namespace IsInsertionVelocity

theorem add (hv : IsInsertionVelocity h ρ₀ u ρ X v) (hv' : IsInsertionVelocity h ρ₀ u ρ X' v') :
    IsInsertionVelocity h ρ₀ u ρ (X + X') (v + v') := fun r A B hr hAB => by
  simpa only [map_add, mul_add, add_mul] using (hv r A B hr hAB).add (hv' r A B hr hAB)

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)

include hg hh

/-- Complex multiples of insertions. -/
theorem smul {J : EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ]
      EuclideanSpace ℝ (Fin (moduliDim g N))}
    (hJ : IsRotationBy (IsHarmonicPair h hh ρ.toModuli) J) (hv : IsInsertionVelocity h ρ₀ u ρ X v)
    (c : ℂ) : IsInsertionVelocity h ρ₀ u ρ (c • X) (c.re • v + c.im • J v) := by
  intro r A B hr hAB
  have h1 := hv r A B hr hAB
  convert (h1.real_smul c.re).add ((h1.I_smul hg hh hJ).real_smul c.im) using 2 with s
  rw [smul_smul, ← add_smul, re_add_im, map_smul, Matrix.mul_smul, Matrix.smul_mul]

variable (hr : 0 < r)
  (hAB : IsModificationData (mirrorMarking h) (values (tuple ρ₀)) (values (tuple ρ)) u r A B)

include hr hAB

/-- The velocity of an insertion is unique. -/
theorem unique (hv : IsInsertionVelocity h ρ₀ u ρ X v) (hv' : IsInsertionVelocity h ρ₀ u ρ X v') :
    v = v' :=
  (hv r A B hr hAB).unique hg hh (hv' r A B hr hAB)

/-- **The insertions without velocity** have, up to functions that are regular behind `u`, the polar
parts of endomorphisms of the given bundle. -/
theorem eq_zero_iff (hv : IsInsertionVelocity h ρ₀ u ρ X v) :
    v = 0 ↔ ∃ Y : ℂ → Matrix (Fin N) (Fin N) ℂ,
      HasPeriods h (fun x => ρ₀.holonomy (FreeGroup.of x)) 0 Y ∧ (∀ z, (Y z).trace = 0) ∧
        IsRegular fun s =>
          (loopMatrix u s).adjugate * (Y (I + s) + laurentValue s X) * loopMatrix u s := by
  have h1 := hv r A B hr hAB
  have hB : IsRegular B := .of_analyticAt (hAB.analyticAt_disc hr).1
  have hs : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (A (I + s)).det = 1 ∧ B s = A (I + s) * loopMatrix u s := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
      with s hs hs0
    have h2 := hAB.det_disc s hs
    rw [hAB.eq_mul s hs hs0, Matrix.det_mul, LaszloLoops.det_loopMatrix, mul_one] at h2
    exact ⟨h2, hAB.eq_mul s hs hs0⟩
  have hinv : ∀ {P : Matrix (Fin N) (Fin N) ℂ}, P.det = 1 → P⁻¹ = P.adjugate := fun hP => by
    rw [Matrix.inv_def, hP, Ring.inverse_one, one_smul]
  constructor
  · rintro rfl
    obtain ⟨Y, hY, htr, hreg⟩ := h1.exists_endomorphism (by
      filter_upwards [hs] with s hs
      rw [hinv hs.1, Matrix.trace_mul_cycle, (mul_adjugate_of_det hs.1).2, one_mul,
        trace_laurentValue])
    refine ⟨_, (hasPeriods_conj hAB).1 hY, fun z => ?_, ?_⟩
    · rw [Matrix.trace_mul_cycle, Matrix.mul_adjugate, Matrix.smul_mul, one_mul, Matrix.trace_smul,
        htr, smul_zero]
    · refine ((hB.adjugate.mul hreg).mul hB).congr ?_
      filter_upwards [hs] with s ⟨hs1, hs2⟩
      rw [hs2, hinv hs1, Matrix.adjugate_mul_distrib]
      simp only [mul_add, add_mul, mul_assoc, fun M => (mul_adjugate_mul hs1 M).2]
  · rintro ⟨Y, hY, -, hreg⟩
    refine h1.eq_zero_of_hasPeriods hg hh ((hasPeriods_conj hAB).2 hY) ?_
    refine ((hB.mul hreg).mul hB.adjugate).congr ?_
    filter_upwards [hs] with s ⟨hs1, hs2⟩
    rw [hs2, hinv hs1, Matrix.adjugate_mul_distrib]
    simp only [mul_add, add_mul, mul_assoc,
      fun M => (mul_adjugate_mul (LaszloLoops.det_loopMatrix u s) M).1]

/-- The velocity does not depend on the word. -/
theorem eq_of_eq_mul (hv : IsInsertionVelocity h ρ₀ u ρ X v)
    (hv' : IsInsertionVelocity h ρ₀ u' ρ X v') {k : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hk : ∀ i j, Differentiable ℂ fun s => k s i j)
    (he : ∀ s, s ≠ 0 → loopMatrix u' s = loopMatrix u s * k s) : v = v' :=
  (hv r A B hr hAB).unique hg hh (hv' r A _ hr (isModificationData_of_eq_mul hAB hk he))

/-- **Every tangent vector is the velocity of an insertion.** -/
theorem surjective {σ : (ℤ →₀ sl (Fin N) ℂ) → EuclideanSpace ℝ (Fin (moduliDim g N))}
    (hσ : ∀ X, IsInsertionVelocity h ρ₀ u ρ X (σ X)) : Function.Surjective σ := by
  obtain ⟨L, -, -, hL, -⟩ := id (hσ 0 r A B hr hAB)
  obtain ⟨J, hJ⟩ := exists_isRotationBy hg hL hh
  obtain ⟨f, -, hf, -⟩ := IsTangentForm.exists_holomorphic hL hg hh hJ
  have hp := isProperCocompact_markingHom hg hh
  obtain ⟨χ, hχ⟩ := exists_isCutoff hp
  have hadd : ∀ X X', σ (X + X') = σ X + σ X' := fun X X' =>
    (hσ _).unique hg hh hr hAB ((hσ X).add (hσ X'))
  have hsmul : ∀ (c : ℂ) X, σ (c • X) = c.re • σ X + c.im • J (σ X) := fun c X =>
    (hσ _).unique hg hh hr hAB ((hσ X).smul hg hh hJ c)
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin (moduliDim g N))) :=
    { carrier := range σ
      add_mem' := by
        rintro _ _ ⟨X, rfl⟩ ⟨X', rfl⟩
        exact ⟨_, hadd X X'⟩
      zero_mem' := ⟨0, by simpa using hsmul 0 0⟩
      smul_mem' := by
        rintro c _ ⟨X, rfl⟩
        exact ⟨(c : ℂ) • X, by rw [hsmul, ofReal_re, ofReal_im, zero_smul, add_zero]⟩ }
  suffices hS : S = ⊤ from fun v => (hS ▸ Submodule.mem_top : v ∈ S)
  by_contra hne
  obtain ⟨ℓ, hℓ0, hℓ⟩ := Submodule.exists_le_ker_of_lt_top S (lt_top_iff_ne_top.2 hne)
  obtain ⟨ψ, hψ, e⟩ := exists_formInner_eq (markingHom_of hg hh) hp hχ hg hh hL ℓ
  set F : ℂ → Matrix (Fin N) (Fin N) ℂ := fun s => A (I + s)
  set Ψ : ℂ → Matrix (Fin N) (Fin N) ℂ := fun s => star (ψ (mirror (I + s)))
  have hm : ∀ {G G' : ℂ → Matrix (Fin N) (Fin N) ℂ}, (∀ i j, MeromorphicAt (fun s => G s i j) 0) →
      (∀ i j, MeromorphicAt (fun s => G' s i j) 0) →
        ∀ i j, MeromorphicAt (fun s => (G s * G' s) i j) 0 := fun hG hG' i j => by
    simp only [Matrix.mul_apply]
    exact MeromorphicAt.fun_sum fun k _ => (hG i k).fun_mul (hG' k j)
  have hdet : ∀ᶠ s in 𝓝[≠] (0 : ℂ), (F s).det = 1 ∧ F s = B s * (loopMatrix u s).adjugate := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hr), self_mem_nhdsWithin]
      with s hs hs0
    have h2 := hAB.eq_mul s hs hs0
    have h3 := hAB.det_disc s hs
    rw [h2, Matrix.det_mul, LaszloLoops.det_loopMatrix, mul_one] at h3
    rw [h2, mul_assoc, loopMatrix_mul_adjugate, mul_one]
    exact ⟨h3, rfl⟩
  have hu : ∀ i j, MeromorphicAt (fun s => loopMatrix u s i j) 0 := by
    simpa [wordAt, Function.comp_def] using (loopMatrix_wordAt (x₀ := (0 : ℂ))
      (L := u.map fun f => (f.1, f.2.1, fun _ : ℂ => f.2.2)) (by
        simp only [List.forall_mem_map]
        exact fun _ _ => differentiableAt_const _)).2.1
  have hF : ∀ i j, MeromorphicAt (fun s => F s i j) 0 := fun i j =>
    (hm (fun i j => ((hAB.differentiableOn_disc i j).analyticAt
      (Metric.ball_mem_nhds 0 hr)).meromorphicAt) (meromorphicAt_adjugate hu) i j).congr
        (hdet.mono fun s hs => congrFun₂ hs.2.symm i j)
  have hF' : ∀ i j, MeromorphicAt (fun s => (F s)⁻¹ i j) 0 := fun i j =>
    (meromorphicAt_adjugate hF i j).congr (hdet.mono fun s hs => congrFun₂ (by
      rw [Matrix.inv_def, hs.1, Ring.inverse_one, one_smul] : _ = (F s)⁻¹) i j)
  have hΨ : AnalyticAt ℂ Ψ 0 := analyticAt_star_mirror hψ
  have h1 : ∀ X, TopologicalRecursion.residue (fun s =>
      (Ψ s * (F s * laurentValue s X * (F s)⁻¹)).trace) 0 = 0 := by
    have h2 : ∀ X, (TopologicalRecursion.residue (fun s =>
        (Ψ s * (F s * laurentValue s X * (F s)⁻¹)).trace) 0).re = 0 := fun X => by
      have h3 := congrArg re ((hσ X r A B hr hAB).formInner_eq hg hh hχ hψ (hf _)
        (hm (hm hF (meromorphicAt_laurentValue X)) hF'))
      rw [re_ofReal_mul, ← e _ _ (hf _), show ℓ (σ X) = 0 from hℓ ⟨X, rfl⟩] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_left Real.pi_ne_zero
    refine fun X => Complex.ext (h2 X) ?_
    have h3 := h2 (I • X)
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h3
    rw [TopologicalRecursion.residue_const_mul (meromorphicAt_trace_mul hΨ
      (hm (hm hF (meromorphicAt_laurentValue X)) hF')), I_mul_re, neg_eq_zero] at h3
    exact h3
  have hΨ' : ∀ i j, MeromorphicAt (fun s => Ψ s i j) 0 := fun i j =>
    (((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp
      hΨ).meromorphicAt
  obtain ⟨k, hk⟩ := exists_analyticAt_pow_smul (hm (hm hF' hΨ') hF)
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hc : Tendsto (fun s : ℂ => mirror (I + s)) (𝓝 0) (𝓝 I) := by
    have h4 : ContinuousAt (fun s : ℂ => mirror (I + s)) 0 := by fun_prop
    simpa [mirror_I] using h4.tendsto
  have h4 := eventuallyEq_zero_of_residue hk (by
    filter_upwards [hc.eventually_mem (isOpen_upperHalfPlaneSet.mem_nhds hI)] with s hs
    have h5 : (Ψ s).trace = 0 := (Matrix.trace_conjTranspose _).trans
      ((congrArg star (hψ.2.1 ⟨_, hs⟩)).trans (star_zero _))
    rw [Matrix.trace_smul, Matrix.trace_mul_cycle]
    by_cases hs' : IsUnit (F s).det
    · rw [Matrix.mul_nonsing_inv _ hs', one_mul, h5, smul_zero]
    · rw [Matrix.nonsing_inv_apply_not_isUnit _ hs', mul_zero, zero_mul, Matrix.trace_zero,
        smul_zero]) fun X => by
    refine (TopologicalRecursion.residue_congr ?_).trans (h1 (X.mapDomain (· + (k : ℤ))))
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [laurentValue_mapDomain X k hs, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, mul_assoc, mul_assoc,
      Matrix.trace_mul_comm, mul_assoc]
  have h6 : ∃ᶠ z in 𝓝[≠] I, ψ z = 0 := by
    have h8 : Tendsto (fun z => mirror z - I) (𝓝[≠] I) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using (tendsto_mirror.sub_const I).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with z hz h0
        exact hz (by rw [← mirror_mirror z, sub_eq_zero.1 h0, mirror_I]; rfl)
    refine Eventually.frequently ?_
    filter_upwards [h8.eventually hdet, h8.eventually (h4.filter_mono nhdsWithin_le_nhds),
      h8.eventually self_mem_nhdsWithin] with z hz hz' hz0
    have h9 := (smul_eq_zero.1 hz').resolve_left (pow_ne_zero k hz0)
    have h10 : IsUnit (F (mirror z - I)).det := hz.1 ▸ isUnit_one
    have h11 : Ψ (mirror z - I) = 0 := by
      rw [← Matrix.mul_nonsing_inv_cancel_left _ (Ψ _) h10,
        ← Matrix.mul_nonsing_inv_cancel_right _ (_ * Ψ _) h10, h9, zero_mul, mul_zero]
    have h12 : ψ (mirror (I + (mirror z - I))) = 0 := star_eq_zero.1 h11
    rwa [add_sub_cancel, mirror_mirror] at h12
  have h7 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    ((differentiableOn_of_isAdjointDifferential hψ).analyticOnNhd isOpen_upperHalfPlaneSet)
      (convex_halfSpace_im_gt 0).isPreconnected hI h6
  refine hℓ0 (LinearMap.ext fun v => ?_)
  have h8 := hχ.formInner_congr (ψ := f v) h7
  rw [e _ _ (hf v), ← conj_formInner, h8]
  simp [formInner]

end IsInsertionVelocity

end LaszloRigidity
