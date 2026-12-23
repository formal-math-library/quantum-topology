/-
Two points that determine the spinors with one pole.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.TwoPoles
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Family
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Zeros

/-!
# Separating pairs of points

For every flat bundle of rank two on a closed surface of genus two there are points `p` and `q` such
that a meromorphic spinor with at most a simple pole at `q` is zero if it vanishes at `p`.  The
condition is symmetric in `p` and `q`, by the residue theorem, and stays true for nearby bundles.

## Main definitions

* `FurtherTheory.Faithful.IsSeparatingPair`

## Main results

* `FurtherTheory.Faithful.IsSeparatingPair.symm`
* `FurtherTheory.Faithful.IsSpinorFamily.eventually_isSeparatingPair`
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

section Static

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {c d : Matrix (Fin 2) (Fin 2) ℂ} {u v : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q w z : ℂ}

/-- The determinant of a column of one matrix and a column of another one. -/
def columnWedge (k l : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ :=
  (ContinuousLinearMap.mul ℂ ℂ).bilinearComp (entryCLM 0 k) (entryCLM 1 l) -
    (ContinuousLinearMap.mul ℂ ℂ).bilinearComp (entryCLM 1 k) (entryCLM 0 l)

/-- A matrix whose columns have determinant zero with all vectors is zero. -/
theorem eq_zero_of_columnWedge {a : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : ∀ k l, columnWedge k l a 1 = 0) : a = 0 := by
  have h1 : ∀ k l, columnWedge k l a 1 = a 0 k * (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 l -
    a 1 k * (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 l := fun _ _ => rfl
  ext i k
  have h2 := ha k 0
  have h3 := ha k 1
  rw [h1] at h2 h3
  fin_cases i
  · simpa using h3
  · simpa using h2

/-- Off the pole an automorphic function is analytic. -/
theorem IsPoleForm.analyticAt {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {j : Γ → ℂ → A} {c : A} {u : ℂ → A} (hu : IsPoleForm ι j q c u) (h : IsProperCocompact ι)
    (hq : q ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) q ≠ z) :
    AnalyticAt ℂ u z :=
  analyticAt_iff_eventually_differentiableAt.2
    ((eventually_forall_moebius_ne_nhds h hq hz hne).mono fun y hy =>
      hu.differentiableAt y hy.1 hy.2)

/-- Off the poles an automorphic function with two poles is analytic. -/
theorem IsTwoPoleForm.analyticAt {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {j : Γ → ℂ → A} {c : A} {u : ℂ → A} (hu : IsTwoPoleForm ι j q c w u) (h : IsProperCocompact ι)
    (hq : q ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet)
    (hqz : ∀ γ, moebius (ι γ) q ≠ z) (hwz : ∀ γ, moebius (ι γ) w ≠ z) : AnalyticAt ℂ u z := by
  refine analyticAt_iff_eventually_differentiableAt.2 ?_
  filter_upwards [eventually_forall_moebius_ne_nhds h hq hz hqz,
    eventually_forall_moebius_ne_nhds h hw hz hwz] with y hy hy'
  exact hu.differentiableAt y hy.1 hy.2 hy'.2

/-- **The residue theorem** for a form with a pole at `q` that vanishes at `p` and one with poles at
`p` and `w` that vanishes at `q`. -/
theorem IsPoleForm.apply_eq_zero (hu : IsPoleForm ι (spinorFactor ι ρ) q c u) (hup : u p = 0)
    (hv : IsTwoPoleForm ι (spinorFactor ι ρ) p d w v) (hvq : v q = 0) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hqp : ∀ γ, moebius (ι γ) q ≠ p) (hwp : ∀ γ, moebius (ι γ) w ≠ p)
    (hqw : ∀ γ, moebius (ι γ) q ≠ w) : u w = 0 := by
  have hpq := moebius_ne_of_forall_ne hp hqp
  have hpw := moebius_ne_of_forall_ne hp hwp
  have hwq := moebius_ne_of_forall_ne hw hqw
  have hF : ∀ x ∈ ({p, q, w} : Finset ℂ), x ∈ upperHalfPlaneSet := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  refine eq_zero_of_columnWedge fun k l => ?_
  set r : ℂ → ℂ := fun x => if x = w then columnWedge k l (u w) 1 else 0 with hr
  have hne : ∀ {x}, (∀ γ, moebius (ι γ) x ≠ w) → x ∈ upperHalfPlaneSet → r x = 0 := fun hx hxU =>
    if_neg (by simpa [moebius_one hxU] using hx 1)
  have h1 : ∀ {x a}, HasResidue (fun z => columnWedge k l (u z) (v z)) x a → a = r x →
      ∃ s, AnalyticAt ℂ s x ∧ ∀ᶠ z in 𝓝[≠] x, columnWedge k l (u z) (v z) = r x / (z - x) + s z :=
    fun ⟨B, hB, hfB⟩ ha => ⟨B, hB, hfB.mono fun z hz => by
      beta_reduce at hz
      rw [hz, smul_eq_mul, div_eq_inv_mul, ha]⟩
  have h2 := sum_residue_eq_zero (F := {p, q, w}) (r := r)
    (q := fun z => columnWedge k l (u z) (v z)) h hF ?_ (fun z hz hne => ?_)
      (fun γ z hz hne => ?_) fun x hx => ?_
  · rwa [hr, Finset.sum_ite_eq', if_pos (by simp)] at h2
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) γ hγ
    exacts [hfree γ _ hp hγ, (hpq γ hγ).elim, (hpw γ hγ).elim, (hqp γ hγ).elim, hfree γ _ hq hγ,
      (hqw γ hγ).elim, (hwp γ hγ).elim, (hwq γ hγ).elim, hfree γ _ hw hγ]
  · have hqz := hne q (by simp)
    exact ((columnWedge k l).analyticAt_bilinear _).comp₂ (hu.analyticAt h hq hz hqz)
      (hv.analyticAt h hp hw hz (hne p (by simp)) (hne w (by simp)))
  · exact wedge_mul_deriv (s := fun z => columnCLM k (u z)) (t := fun z => columnCLM l (v z)) hz
      (hu.isAutomorphic.columnCLM_moebius k γ hz) (hv.isAutomorphic.columnCLM_moebius l γ hz)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · refine h1 (hv.hasResidue_left.clm₂ (columnWedge k l).flip (hu.analyticAt h hq hp hqp)) ?_
      rw [hne hpw hp, hup, map_zero]
    · refine h1 (hu.hasResidue.clm₂ (columnWedge k l) (hv.analyticAt h hp hw hq hpq hwq)) ?_
      rw [hne hqw hq, hvq, map_zero]
    · exact h1 (hv.hasResidue_right.clm₂ (columnWedge k l).flip (hu.analyticAt h hq hw hqw))
        (if_pos rfl).symm

/-- Spinors are determined by their values at `q`, and spinors with at most a simple pole at `q` by
their values at `p`. -/
structure IsSeparatingPair (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p q : ℂ) : Prop where
  left_mem : p ∈ upperHalfPlaneSet
  right_mem : q ∈ upperHalfPlaneSet
  moebius_ne : ∀ γ, moebius (ι γ) q ≠ p
  eq_zero_of_right : ∀ s, IsSpinor ι ρ s → s q = 0 → ∀ z ∈ upperHalfPlaneSet, s z = 0
  eq_zero_of_left : ∀ s : ℂ → Fin 2 → ℂ,
    (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → DifferentiableAt ℂ s z ∧
      ∀ γ, s (moebius (ι γ) z) = automorphyFactor (ι γ) z • (ρ γ).1.mulVec (s z)) →
    (∃ t, AnalyticAt ℂ t q ∧ ∀ᶠ z in 𝓝[≠] q, s z = (z - q)⁻¹ • t z) → s p = 0 →
    ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → s z = 0

/-- The matrix with two equal columns. -/
def columnsCLM : (Fin 2 → ℂ) →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Matrix.of fun i _ => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- A spinor as an automorphic function with values in matrices. -/
theorem spinorFactor_mul_columnsCLM {s : ℂ → Fin 2 → ℂ} {γ : Γ} (hz : z ∈ upperHalfPlaneSet)
    (hs : s (moebius (ι γ) z) = automorphyFactor (ι γ) z • (ρ γ).1.mulVec (s z)) :
    spinorFactor ι ρ γ z * columnsCLM (s (moebius (ι γ) z)) = columnsCLM (s z) := by
  rw [spinorFactor_mul_eq_iff hz, hs, map_smul]
  rfl

namespace IsSeparatingPair

/-- A matrix of spinors with at most a simple pole at `q` that vanishes at `p` is zero. -/
theorem hasNoTwistedForm (h : IsSeparatingPair ι ρ p q) :
    HasNoTwistedForm ι (spinorFactor ι ρ) p q := fun c u hu hup z hz hne =>
  Matrix.ext fun i k => by
    obtain ⟨B, hB, huB⟩ := hu.hasResidue
    refine congrFun (h.eq_zero_of_left (fun z => columnCLM k (u z)) (fun z hz hne =>
      ⟨?_, fun γ => hu.isAutomorphic.columnCLM_moebius k γ hz⟩)
      ⟨fun z => columnCLM k (c + (z - q) • B z), ?_, ?_⟩ ?_ z hz hne) i
    · exact (columnCLM k).differentiableAt.comp z (hu.differentiableAt z hz hne)
    · exact ((columnCLM k).analyticAt _).comp (analyticAt_const.add
        ((analyticAt_id.sub analyticAt_const).smul hB))
    · filter_upwards [huB, self_mem_nhdsWithin] with z hz hzq
      rw [hz, ← map_smul, smul_add, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 hzq), one_smul]
    · rw [hup, map_zero]

/-- **All values at `p` occur.** -/
theorem exists_isMeromorphicData (hpq : IsSeparatingPair ι ρ p q)
    (h : IsProperCocompact ι) (hfree : ∀ γ, moebius (ι γ) q = q → γ = 1) :
    (∀ φ, IsDualForm ι (spinorFactor ι ρ) φ → φ q = 0 → ∀ z ∈ upperHalfPlaneSet, φ z = 0) ∧
    ∃ V c, IsMeromorphicData ι (spinorFactor ι ρ) V (fun _ : Unit => q) (fun _ => c) ∧
      average ι (spinorFactor ι ρ) (poleFunction V (fun _ : Unit => q) fun _ => c) p = 1 := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have hj := isFactor_spinorFactor (ι := ι) (ρ := ρ)
  have hjh := differentiableOn_spinorFactor (ι := ι) (ρ := ρ)
  have hzero : ∀ φ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ, dualMatrix φ = 0 → φ = 0 := fun φ h0 =>
    ContinuousLinearMap.ext fun a =>
      LinearMap.congr_fun (injective_dualMatrix (h0.trans (map_zero _).symm)) a
  have hdual : ∀ φ, IsDualForm ι (spinorFactor ι ρ) φ → φ q = 0 →
      ∀ z ∈ upperHalfPlaneSet, φ z = 0 := fun φ hφ h0 z hz => by
    have h1 : ∀ k, columnCLM k (dualMatrix (φ q)) = 0 := fun k => by
      rw [h0]
      exact (congrArg (columnCLM k) (map_zero dualMatrix)).trans (map_zero _)
    exact hzero _ (Matrix.ext fun i k => congrFun (hpq.eq_zero_of_right _
      (hφ.isAutomorphic_dualMatrix.isSpinor (hφ.differentiableOn_linearMap dualMatrix) k)
        (h1 k) z hz) i)
  have hpq' : ∀ φ, IsDualForm ι (spinorFactor ι ρ) φ → (φ p = 0 ↔ φ q = 0) := fun φ hφ => by
    refine ⟨fun h0 => ?_, fun h0 => hdual φ hφ h0 p hp⟩
    have h1 : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ (fun z => dualMatrix (φ z)) z :=
      fun z hz => (hφ.differentiableOn_linearMap dualMatrix).differentiableAt
        (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have h2 : IsPoleForm ι (spinorFactor ι ρ) q 0 fun z => dualMatrix (φ z) :=
      ⟨hφ.isAutomorphic_dualMatrix, fun z hz _ => h1 z hz,
        hasResidue_zero ((isOpen_upperHalfPlaneSet.eventually_mem hq).mono h1)⟩
    refine hφ.eq_zero_of_eventually hp (fun a => ?_) hq
    filter_upwards [eventually_forall_moebius_ne_nhds h hq hp hpq.moebius_ne] with z hz
    have h3 := hzero (φ z) (hpq.hasNoTwistedForm _ _ h2 (by rw [h0]; exact map_zero dualMatrix) z
      hz.1 hz.2)
    rw [h3, zero_apply]
  obtain ⟨H, hH, hdim⟩ := exists_submodule_of_selfDual (p := p) (q := q) injective_dualMatrix
    (fun φ hφ => hφ.isAutomorphic_dualMatrix) hpq'
  refine ⟨hdual, exists_isMeromorphicData_apply_eq_one hj hjh h hp hq hdual (fun V c hV h0 => ?_) hH
    hdim⟩
  have h1 := hV.isPoleForm hj hjh h hfree
  have h2 := h1.hasResidue.eq_zero (by
    filter_upwards [eventually_moebius_ne h hq hq] with z hz
    exact hpq.hasNoTwistedForm _ _ h1 h0 z hz.1 (moebius_ne_of_forall_ne hq hz.2))
  exact (smul_eq_zero.1 h2).resolve_left (inv_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))

/-- The factor of spinors as a constant family. -/
theorem isTwistFamily (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    IsTwistFamily (univ : Set ℝ) 0 (fun _ => ι) (fun γ _ => moebius (ι γ))
      (fun γ _ => spinorFactor ι ρ γ) p q where
  isFactorFamily := isFactor_spinorFactor.isFactorFamily differentiableOn_spinorFactor h
  left_mem := hpq.left_mem
  right_mem := hpq.right_mem
  moebius_ne := hpq.moebius_ne
  eq_one_of_fixed := hfree
  eq_zero_of_apply := (hpq.exists_isMeromorphicData h fun γ => hfree γ q hpq.right_mem).1
  exists_data := (hpq.exists_isMeromorphicData h fun γ => hfree γ q hpq.right_mem).2

/-- **The form with a simple pole of residue one** at a given point and at most a simple pole at `q`
that vanishes at `p`. -/
theorem exists_isTwoPoleForm (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hw : w ∈ upperHalfPlaneSet) (hqw : ∀ γ, moebius (ι γ) q ≠ w)
    (hwp : ∀ γ, moebius (ι γ) w ≠ p) :
    ∃ u c, IsTwoPoleForm ι (spinorFactor ι ρ) q c w u ∧ u p = 0 := by
  obtain ⟨T, c, -, -, -, hT⟩ := (hpq.isTwistFamily h hfree).exists_isTwoPoleForm hw hqw hwp
  exact ⟨_, _, hT.self_of_nhdsWithin ⟨mem_univ _, mem_univ _⟩⟩

/-- The condition for the points in the other order. -/
theorem hasNoTwistedForm_symm (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    HasNoTwistedForm ι (spinorFactor ι ρ) q p := fun c u hu huq z hz hpz => by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  by_cases hqz : ∀ γ, moebius (ι γ) q ≠ z
  · obtain ⟨v, d, hv, hvp⟩ := hpq.exists_isTwoPoleForm h hfree hz hqz
      (moebius_ne_of_forall_ne hz hpz)
    exact hu.apply_eq_zero huq hv hvp h hfree hq hp hz (moebius_ne_of_forall_ne hp hpq.moebius_ne)
      (moebius_ne_of_forall_ne hz hqz) hpz
  · push Not at hqz
    obtain ⟨γ, rfl⟩ := hqz
    rw [(spinorFactor_mul_eq_iff hq).1 (hu.isAutomorphic γ q hq), huq, mul_zero, smul_zero]

end IsSeparatingPair

/-- The two conditions on functions with values in matrices suffice. -/
theorem isSeparatingPair_of_hasNoTwistedForm (h : IsProperCocompact ι) (hp : p ∈ upperHalfPlaneSet)
    (hq : q ∈ upperHalfPlaneSet) (hqp : ∀ γ, moebius (ι γ) q ≠ p)
    (h1 : HasNoTwistedForm ι (spinorFactor ι ρ) p q)
    (h2 : HasNoTwistedForm ι (spinorFactor ι ρ) q p) : IsSeparatingPair ι ρ p q where
  left_mem := hp
  right_mem := hq
  moebius_ne := hqp
  eq_zero_of_right s hs hsq z hz := by
    have h3 : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ s z := fun z hz =>
      hs.differentiableOn.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
    have h4 : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ (fun z => columnsCLM (s z)) z :=
      fun z hz => columnsCLM.differentiableAt.comp z (h3 z hz)
    have h5 : IsPoleForm ι (spinorFactor ι ρ) p 0 fun z => columnsCLM (s z) :=
      ⟨fun γ z hz => spinorFactor_mul_columnsCLM hz (hs.equivariant γ z hz), fun z hz _ => h4 z hz,
        hasResidue_zero ((isOpen_upperHalfPlaneSet.eventually_mem hp).mono h4)⟩
    have h6 : ∀ᶠ y in 𝓝[≠] z, s y = 0 := by
      filter_upwards [eventually_moebius_ne h hp hz] with y hy
      exact funext fun i => congrFun (congrFun (h2 _ _ h5 (by rw [hsq, map_zero]) y hy.1
        (moebius_ne_of_forall_ne hp hy.2)) i) 0
    exact tendsto_nhds_unique_of_eventuallyEq
      ((h3 z hz).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds h6
  eq_zero_of_left s hs := fun ⟨t, ht, hst⟩ hsp z hz hne => by
    classical
    set v : ℂ → Fin 2 → ℂ := fun z => if ∀ γ, moebius (ι γ) q ≠ z then s z else 0
    have hv : ∀ {z}, (∀ γ, moebius (ι γ) q ≠ z) → v z = s z := fun hne => if_pos hne
    have hv' : ∀ {z}, (¬ ∀ γ, moebius (ι γ) q ≠ z) → v z = 0 := fun hne => if_neg hne
    have h3 : ∀ {z}, z ∈ upperHalfPlaneSet → (∀ γ, moebius (ι γ) q ≠ z) → v =ᶠ[𝓝 z] s :=
      fun hz hne => (eventually_forall_moebius_ne_nhds h hq hz hne).mono fun y hy => hv hy.2
    have h4 : IsAutomorphic ι (spinorFactor ι ρ) fun z => columnsCLM (v z) := fun γ z hz => by
      refine spinorFactor_mul_columnsCLM hz ?_
      by_cases hne : ∀ δ, moebius (ι δ) q ≠ z
      · have h5 : ∀ δ, moebius (ι δ) q ≠ moebius (ι γ) z := fun δ e => hne (γ⁻¹ * δ) (by
          rw [map_mul, moebius_mul _ _ hq, e, map_inv, moebius_inv_moebius _ hz])
        rw [hv hne, hv h5]
        exact (hs z hz hne).2 γ
      · have h5 : ¬ ∀ δ, moebius (ι δ) q ≠ moebius (ι γ) z := fun h5 => hne fun δ e =>
          h5 (γ * δ) (by rw [map_mul, moebius_mul _ _ hq, e])
        rw [hv' hne, hv' h5, Matrix.mulVec_zero, smul_zero]
    have h5 : IsPoleForm ι (spinorFactor ι ρ) q (columnsCLM (t q)) fun z => columnsCLM (v z) := by
      refine ⟨h4, fun z hz hne => columnsCLM.differentiableAt.comp z
        ((hs z hz hne).1.congr_of_eventuallyEq (h3 hz hne)), HasResidue.clm columnsCLM ?_⟩
      refine (hasResidue_inv_smul (analyticAt_iff_eventually_differentiableAt.1 ht)).congr ?_
      filter_upwards [hst, eventually_moebius_ne h hq hq] with y hy hy'
      rw [← hy]
      exact (hv (moebius_ne_of_forall_ne hq hy'.2)).symm
    have h6 := h1 _ _ h5 (by rw [hv hqp, hsp, map_zero]) z hz hne
    rw [hv hne] at h6
    exact funext fun i => congrFun (congrFun h6 i) 0

/-- **The condition is symmetric.** -/
theorem IsSeparatingPair.symm (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    IsSeparatingPair ι ρ q p :=
  isSeparatingPair_of_hasNoTwistedForm h hpq.right_mem hpq.left_mem
    (moebius_ne_of_forall_ne hpq.left_mem hpq.moebius_ne) (hpq.hasNoTwistedForm_symm h hfree)
    hpq.hasNoTwistedForm

/-- Conjugate representations have the same separating pairs. -/
theorem IsSeparatingPair.conjugate {ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
    {k : Matrix (Fin 2) (Fin 2) ℂ} (hpq : IsSeparatingPair ι ρ p q) (hk : k * star k = 1)
    (hρ : ∀ γ, (ρ' γ).1 = k * (ρ γ).1 * star k) : IsSeparatingPair ι ρ' p q := by
  have hk' : star k * k = 1 := mul_eq_one_comm.1 hk
  have h0 : ∀ v, (star k).mulVec v = 0 → v = 0 := fun v hv => by
    rw [← Matrix.one_mulVec v, ← hk, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have h1 : ∀ γ (c : ℂ) v, (star k).mulVec (c • (ρ' γ).1.mulVec v) =
      c • (ρ γ).1.mulVec ((star k).mulVec v) := fun γ c v => by
    rw [hρ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc,
      ← mul_assoc, hk', one_mul]
  set L := (Matrix.mulVecLin (star k)).toContinuousLinearMap
  refine ⟨hpq.left_mem, hpq.right_mem, hpq.moebius_ne, fun s hs hsq z hz => h0 _
    (hpq.eq_zero_of_right (fun z => L (s z)) ⟨L.differentiable.comp_differentiableOn
      hs.differentiableOn, fun γ z hz => ?_⟩ (by rw [hsq, map_zero]) z hz),
    fun s hs ⟨t, ht, hst⟩ hsp z hz hne => h0 _ (hpq.eq_zero_of_left (fun z => L (s z))
      (fun z hz hne => ⟨L.differentiableAt.comp z (hs z hz hne).1, fun γ => ?_⟩)
      ⟨fun z => L (t z), (L.analyticAt _).comp ht, hst.mono fun z hz => ?_⟩
      (by rw [hsp, map_zero]) z hz hne)⟩
  · exact (congrArg L (hs.equivariant γ z hz)).trans (h1 γ _ _)
  · exact (congrArg L ((hs z hz hne).2 γ)).trans (h1 γ _ _)
  · rw [hz, map_smul]

/-- An automorphic function with one pole that vanishes near a point is zero. -/
theorem IsPoleForm.eq_zero_of_eventually {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {j : Γ → ℂ → A} {c : A} {u : ℂ → A} (hu : IsPoleForm ι j q c u)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hq : q ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet) (h0 : ∀ᶠ z in 𝓝 w, u z = 0)
    (hz : z ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) q ≠ z) : u z = 0 := by
  have h1 : ∀ {y a}, HasResidue u y a → MeromorphicAt u y := fun {y a} ⟨B, hB, huB⟩ => by
    have h2 : MeromorphicAt (fun z => (z - y)⁻¹ • a + B z) y :=
      (((MeromorphicAt.id y).sub (MeromorphicAt.const y y)).inv.smul (MeromorphicAt.const a y)).add
        hB.meromorphicAt
    exact h2.congr (huB.mono fun z hz => hz.symm)
  have h2 : MeromorphicOn u upperHalfPlaneSet := fun y hy => by
    by_cases hne : ∀ γ, moebius (ι γ) q ≠ y
    · exact (hu.analyticAt h hq hy hne).meromorphicAt
    · push Not at hne
      obtain ⟨γ, rfl⟩ := hne
      refine h1 (hu.isAutomorphic.hasResidue_of_moebius hj (moebius_mem _ hq) (γ := γ⁻¹)
        (c := c) ?_)
      rw [map_inv, moebius_inv_moebius _ hq]
      exact hu.hasResidue
  rcases eventually_eq_zero_or h2 with h3 | h3
  · exact tendsto_nhds_unique_of_eventuallyEq ((hu.differentiableAt z hz
      hne).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) tendsto_const_nhds (h3 z hz)
  · obtain ⟨y, hy, hy0⟩ := ((h3 w hw).and (h0.filter_mono nhdsWithin_le_nhds)).exists
    exact (hy hy0).elim

end Static

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {p q : ℂ}

namespace IsSpinorFamily

/-- The factors of spinors of a family near a bundle with a separating pair. -/
theorem exists_isTwistFamily (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q) :
    ∃ (m : Γ → E → ℂ → ℂ) (j : Γ → E → ℂ → Matrix (Fin 2) (Fin 2) ℂ),
      IsTwistFamily R x₀ ι m j p q ∧ ∀ x ∈ R, (fun γ => j γ x) = spinorFactor (ι x) (ρ x) := by
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isFactorFamily
  obtain ⟨h1, h2⟩ := hpq.exists_isMeromorphicData h.isProperCocompact fun γ =>
    hfree γ q hpq.right_mem
  exact ⟨m, j, ⟨hj, hpq.left_mem, hpq.right_mem, hpq.moebius_ne, hfree, hjR x₀ h.mem ▸ h1,
    hjR x₀ h.mem ▸ h2⟩, hjR⟩

/-- Near a bundle with a separating pair the forms with one pole are determined by one value. -/
theorem eventually_hasNoTwistedForm (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q) :
    ∀ᶠ x in 𝓝[R] x₀, HasNoTwistedForm (ι x) (spinorFactor (ι x) (ρ x)) p q := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  have h0 := h.isProperCocompact
  obtain ⟨w₀, ⟨hw₀, hwp⟩, -, hqw⟩ := ((eventually_moebius_ne h0 hp hp).and
    ((eventually_forall_moebius_ne_nhds h0 hq hp hpq.moebius_ne).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isTwistFamily hfree (hpq.symm h0 hfree)
  have hf := hj.isFactorFamily
  obtain ⟨T, c, -, -, -, hT⟩ := hj.exists_isTwoPoleForm hw₀ (moebius_ne_of_forall_ne hp hwp)
    (moebius_ne_of_forall_ne hw₀ hqw)
  obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
  have t : ∀ {f g : ℂ → ℂ}, Continuous f → Continuous g →
      Tendsto (fun y : E × ℂ => ((y.1, f y.2), g y.2)) (𝓝[R ×ˢ univ] (x₀, w₀))
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, f w₀), g w₀)) := fun hf hg =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) (x₀, w₀)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨hy.1, mem_univ _⟩, mem_univ _⟩)
  have h1 := ((hT.and ((t (f := fun _ => q) continuous_const continuous_id).eventually
    (hf.eventually_forall_moebius_ne hq hw₀ hqw))).and
      ((t (g := fun _ => p) continuous_id continuous_const).eventually
        (hf.eventually_forall_moebius_ne hw₀ hp hwp))).and
          ((t (f := fun _ => q) (g := fun _ => p) continuous_const continuous_const).eventually
            (hf.eventually_forall_moebius_ne hq hp hpq.moebius_ne))
  rw [nhdsWithin_prod_eq, nhdsWithin_univ] at h1
  filter_upwards [h1.curry, hN, hf.eventually_forall_eq_one hfree, self_mem_nhdsWithin]
    with x hx hxN hxf hxR c u hu hup z hz hne
  refine hu.eq_zero_of_eventually differentiableOn_spinorFactor hxN.1 hq hw₀ ?_ hz hne
  filter_upwards [hx, isOpen_upperHalfPlaneSet.eventually_mem hw₀] with w hw hwU
  exact hu.apply_eq_zero hup (hjR x hxR ▸ hw.1.1.1.1) hw.1.1.1.2 hxN.1 hxf hp hq hwU hw.2 hw.1.2
    hw.1.1.2

/-- **Nearby bundles have the same separating pairs.** -/
theorem eventually_isSeparatingPair (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q) :
    ∀ᶠ x in 𝓝[R] x₀, IsSeparatingPair (ι x) (ρ x) p q := by
  have hp := hpq.left_mem
  have hq := hpq.right_mem
  obtain ⟨m, j, hj, -⟩ := h.exists_isFactorFamily
  obtain ⟨N, -, -, hN⟩ := hj.exists_isCompact
  have t : Tendsto (fun x : E => ((x, q), p)) (𝓝[R] x₀) (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), p)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) x₀).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨⟨hx, mem_univ _⟩, mem_univ _⟩)
  filter_upwards [h.eventually_hasNoTwistedForm hfree hpq, h.eventually_hasNoTwistedForm hfree
    (hpq.symm h.isProperCocompact hfree), hN,
      t.eventually (hj.eventually_forall_moebius_ne hq hp hpq.moebius_ne)] with x h1 h2 hxN hx
  exact isSeparatingPair_of_hasNoTwistedForm hxN.1 hp hq hx h1 h2

end IsSpinorFamily

end FurtherTheory.Faithful

end
