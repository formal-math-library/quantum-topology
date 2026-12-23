/-
Automorphic functions with two poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Twisted

/-!
# Automorphic functions with two poles in families

Let `p` and `q` be points such that an automorphic function with at most a simple pole at `q` is
zero if it vanishes at `p`.  Then there is for every other point `w` exactly one automorphic
function with a simple pole of residue one at `w` and at most a simple pole at `q` that vanishes at
`p`.  It is smooth in families.

## Main definitions

* `FurtherTheory.Faithful.IsTwoPoleForm`
* `FurtherTheory.Faithful.HasNoTwistedForm`
* `FurtherTheory.Faithful.IsTwistFamily`

## Main results

* `FurtherTheory.Faithful.IsTwoPoleForm.eq`: uniqueness;
* `FurtherTheory.Faithful.IsTwistFamily.exists_isTwoPoleForm`: existence;
* `FurtherTheory.Faithful.IsTwistFamily.isSmoothWithin`: the smooth dependence.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

section Static

variable {Γ : Type*} [Group Γ] {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {ι : Γ →* SL(2, ℝ)}
  {j : Γ → ℂ → A} {c d r : A} {u v M : ℂ → A} {p q w z : ℂ}

/-- An automorphic function with simple poles at the orbits of `w` and `q`, with the residues `1` at
`w` and `c` at `q`. -/
structure IsTwoPoleForm (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (q : ℂ) (c : A) (w : ℂ) (u : ℂ → A) :
    Prop where
  isAutomorphic : IsAutomorphic ι j u
  differentiableAt : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) →
    (∀ γ, moebius (ι γ) w ≠ z) → DifferentiableAt ℂ u z
  hasResidue_left : HasResidue u q c
  hasResidue_right : HasResidue u w 1

/-- An automorphic function with at most a simple pole at `q` that vanishes at `p` is zero. -/
def HasNoTwistedForm (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (p q : ℂ) : Prop :=
  ∀ c u, IsPoleForm ι j q c u → u p = 0 →
    ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → u z = 0

variable [CompleteSpace A]

/-- Off its pole an automorphic function with one pole has residue zero. -/
theorem IsPoleForm.hasResidue_zero (hu : IsPoleForm ι j w c u) (h : IsProperCocompact ι)
    (hw : w ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z) :
    HasResidue u z 0 :=
  Faithful.hasResidue_zero ((eventually_forall_moebius_ne_nhds h hw hz hne).mono fun y hy =>
    hu.differentiableAt y hy.1 hy.2)

/-- A function with one pole. -/
theorem IsPoleForm.isTwoPoleForm (hu : IsPoleForm ι j w 1 u) (h : IsProperCocompact ι)
    (hw : w ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet) (hwq : ∀ γ, moebius (ι γ) w ≠ q) :
    IsTwoPoleForm ι j q 0 w u :=
  ⟨hu.isAutomorphic, fun z hz _ hne => hu.differentiableAt z hz hne, hu.hasResidue_zero h hw hq hwq,
    hu.hasResidue⟩

/-- A multiple of a function with a pole at `q` can be subtracted. -/
theorem IsTwoPoleForm.sub_mul (hu : IsTwoPoleForm ι j q c w u) (hM : IsPoleForm ι j q r M)
    (h : IsProperCocompact ι) (hq : q ∈ upperHalfPlaneSet) (hw : w ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι γ) q ≠ w) (b : A) :
    IsTwoPoleForm ι j q (c - r * b) w fun z => u z - M z * b where
  isAutomorphic γ z hz := by
    rw [mul_sub, ← mul_assoc, hu.isAutomorphic γ z hz, hM.isAutomorphic γ z hz]
  differentiableAt z hz hqz hwz :=
    (hu.differentiableAt z hz hqz hwz).sub ((hM.differentiableAt z hz hqz).mul_const b)
  hasResidue_left := hu.hasResidue_left.sub (hM.mul_const b).hasResidue
  hasResidue_right := by
    simpa using hu.hasResidue_right.sub ((hM.mul_const b).hasResidue_zero h hq hw hqw)

/-- **Uniqueness** of the automorphic functions with two poles. -/
theorem IsTwoPoleForm.eq (hu : IsTwoPoleForm ι j q c w u) (hv : IsTwoPoleForm ι j q d w v)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (h0 : HasNoTwistedForm ι j p q) (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hqp : ∀ γ, moebius (ι γ) q ≠ p) (hwp : ∀ γ, moebius (ι γ) w ≠ p)
    (hqw : ∀ γ, moebius (ι γ) q ≠ w) (huv : u p = v p) :
    c = d ∧ ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → (∀ γ, moebius (ι γ) w ≠ z) →
      u z = v z := by
  have h1 : IsAutomorphic ι j fun y => u y - v y := fun γ y hy => by
    rw [mul_sub, hu.isAutomorphic γ y hy, hv.isAutomorphic γ y hy]
  have hd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → (∀ γ, moebius (ι γ) w ≠ z) →
      DifferentiableAt ℂ (fun y => u y - v y) z := fun z hz hqz hwz =>
    (hu.differentiableAt z hz hqz hwz).sub (hv.differentiableAt z hz hqz hwz)
  have hw0 : HasResidue (fun y => u y - v y) w 0 := by
    simpa using hu.hasResidue_right.sub hv.hasResidue_right
  have hwq : ∀ᶠ z in 𝓝[≠] q, z ∈ upperHalfPlaneSet ∧ (∀ γ, moebius (ι γ) q ≠ z) ∧
      ∀ γ, moebius (ι γ) w ≠ z := by
    filter_upwards [eventually_moebius_ne h hq hq, (eventually_forall_moebius_ne_nhds h hw hq
      (moebius_ne_of_forall_ne hw hqw)).filter_mono nhdsWithin_le_nhds] with z hz hz'
    exact ⟨hz.1, moebius_ne_of_forall_ne hq hz.2, hz'.2⟩
  obtain ⟨f, hf, hfu, hfd⟩ := h1.exists_differentiableAt hj
  have h2 : IsPoleForm ι j q (c - d) f := by
    refine ⟨hf, fun z hz hqz => hfd z ?_, (hu.hasResidue_left.sub hv.hasResidue_left).congr ?_⟩
    · by_cases hwz : ∀ γ, moebius (ι γ) w ≠ z
      · refine Faithful.hasResidue_zero ?_
        filter_upwards [eventually_forall_moebius_ne_nhds h hq hz hqz,
          eventually_forall_moebius_ne_nhds h hw hz hwz] with y hy hy'
        exact hd y hy.1 hy.2 hy'.2
      · push Not at hwz
        obtain ⟨γ, rfl⟩ := hwz
        exact h1.hasResidue_moebius hj hw hw0 γ
    · exact hwq.mono fun z hz => (hfu z (hd z hz.1 hz.2.1 hz.2.2).continuousAt).symm
  have h3 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → (∀ γ, moebius (ι γ) w ≠ z) →
      u z - v z = 0 := fun z hz hqz hwz => by
    rw [← hfu z (hd z hz hqz hwz).continuousAt]
    refine h0 _ f h2 ?_ z hz hqz
    rw [hfu p (hd p hp hqp hwp).continuousAt, huv, sub_self]
  refine ⟨sub_eq_zero.1 ((hu.hasResidue_left.sub hv.hasResidue_left).eq_zero ?_),
    fun z hz hqz hwz => sub_eq_zero.1 (h3 z hz hqz hwz)⟩
  exact hwq.mono fun z hz => h3 z hz.1 hz.2.1 hz.2.2

end Static

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {p q w₀ : ℂ}

/-- Near given parameters and points that are not translates of each other the points are not
translates of each other. -/
theorem IsFactorFamily.eventually_forall_moebius_ne (h : IsFactorFamily R x₀ ι m j)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hne : ∀ γ, moebius (ι x₀ γ) w₀ ≠ z₀) :
    ∀ᶠ q : (E × ℂ) × ℂ in 𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), z₀),
      ∀ γ, moebius (ι q.1.1 γ) q.1.2 ≠ q.2 := by
  have hc : ContinuousAt (fun q : (E × ℂ) × ℂ => q.1.2) ((x₀, w₀), z₀) := by fun_prop
  have h1 : ∀ᶠ q : (E × ℂ) × ℂ in 𝓝 ((x₀, w₀), z₀), q.1.2 ≠ q.2 :=
    (hc.ne_iff_eventually_ne continuousAt_snd).1 (by simpa [moebius_one hw₀] using hne 1)
  filter_upwards [h.eventually_moebius_ne hw₀ hz₀ fun γ _ => hne γ,
    h1.filter_mono nhdsWithin_le_nhds, (hc.eventually
      (isOpen_upperHalfPlaneSet.eventually_mem hw₀)).filter_mono nhdsWithin_le_nhds]
    with q h2 h3 h4 γ
  by_cases hγ : γ = 1
  · rwa [hγ, map_one, moebius_one h4]
  · exact h2 γ hγ

/-- Near parameters for which the group acts freely it does so too. -/
theorem IsFactorFamily.eventually_forall_eq_one (h : IsFactorFamily R x₀ ι m j)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1) :
    ∀ᶠ x in 𝓝[R] x₀, ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x γ) z = z → γ = 1 := by
  obtain ⟨N, hN, hNU, hxN⟩ := h.exists_isCompact
  have h1 : ∀ᶠ x in 𝓝 x₀, ∀ z ∈ N, x ∈ R → ∀ γ ≠ 1, moebius (ι x γ) z ≠ z := by
    refine hN.eventually_forall_of_forall_eventually fun z hz => ?_
    have t : Tendsto (fun y : E × ℂ => (y, y.2)) (𝓝[R ×ˢ univ] (x₀, z))
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, z), z)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) (x₀, z)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun y hy => ⟨hy, mem_univ _⟩)
    exact (eventually_nhdsWithin_iff.1 (t.eventually (h.eventually_moebius_ne (hNU hz) (hNU hz)
      fun γ hγ e => hγ (hfree γ z (hNU hz) e)))).mono fun y hy hyR => hy ⟨hyR, mem_univ _⟩
  filter_upwards [hxN, h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with x hx hx1 hxR γ z hz e
  obtain ⟨δ, hδ⟩ := hx.2 z hz
  by_contra hγ
  refine hx1 _ hδ hxR (δ * γ * δ⁻¹) (by simpa [conj_eq_one_iff] using hγ) ?_
  rw [map_mul, map_inv, moebius_mul _ _ (moebius_mem _ hz), moebius_inv_moebius _ hz, map_mul,
    moebius_mul _ _ hz, e]

/-- A family of factors of automorphy near a parameter `x₀` for which the automorphic functions with
at most a simple pole at `q` have arbitrary values at `p`. -/
structure IsTwistFamily (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (m : Γ → E → ℂ → ℂ)
    (j : Γ → E → ℂ → A) (p q : ℂ) : Prop where
  isFactorFamily : IsFactorFamily R x₀ ι m j
  left_mem : p ∈ upperHalfPlaneSet
  right_mem : q ∈ upperHalfPlaneSet
  moebius_ne : ∀ γ, moebius (ι x₀ γ) q ≠ p
  eq_one_of_fixed : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1
  eq_zero_of_apply : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ → φ q = 0 →
    ∀ z ∈ upperHalfPlaneSet, φ z = 0
  exists_data : ∃ V c,
    IsMeromorphicData (ι x₀) (fun γ => j γ x₀) V (fun _ : Unit => q) (fun _ => c) ∧
      average (ι x₀) (fun γ => j γ x₀) (poleFunction V (fun _ : Unit => q) fun _ => c) p = 1

variable [FiniteDimensional ℂ A]

/-- Automorphic functions with two poles in families. -/
theorem IsFactorFamily.exists_isTwoPoleForm (h : IsFactorFamily R x₀ ι m j)
    (hq : q ∈ upperHalfPlaneSet) (hw₀ : w₀ ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w₀)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ → φ q = 0 →
      ∀ z ∈ upperHalfPlaneSet, φ z = 0) :
    ∃ (K : E × ℂ → ℂ → A) (c : E × ℂ → A), ContDiffAt ℝ ∞ c (x₀, w₀) ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) → (∀ γ, moebius (ι x₀ γ) w₀ ≠ z) →
        IsSmoothWithin (fun y : (E × ℂ) × ℂ => K y.1 y.2) ((R ×ˢ univ) ×ˢ univ) ((x₀, w₀), z)) ∧
      IsSmoothWithin (fun y : (E × ℂ) × ℂ => K y.1 y.2 - (y.2 - y.1.2)⁻¹ • (1 : A))
        ((R ×ˢ univ) ×ˢ univ) ((x₀, w₀), w₀) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, w₀),
        IsTwoPoleForm (ι y.1) (fun γ => j γ y.1) q (c y) y.2 (K y) ∧
          ∀ φ, IsDualForm (ι y.1) (fun γ => j γ y.1) φ → ∀ a, φ y.2 a + φ q (c y * a) = 0 := by
  have := FiniteDimensional.complete ℂ A
  have h' := h.prodMk w₀
  have hV : IsPoleFamily (x₀, w₀) (fun _ _ => (0 : A)) (fun (_ : Unit) q => q.2)
      fun _ _ => (π : ℂ) • (1 : A) :=
    ⟨fun y => contDiffAt_const, ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩,
      fun _ => contDiffAt_snd, fun _ => hw₀, fun _ => contDiffAt_const⟩
  obtain ⟨V, c, hV', hdata, -⟩ := h'.exists_isMeromorphicData_at hq hdual hV
    (Eventually.of_forall fun _ => contDiff_const)
  set P := Sum.elim (fun (_ : Unit) (y : E × ℂ) => y.2) fun (_ : Unit) _ => q with hP
  set B := Sum.elim (fun (_ : Unit) (_ : E × ℂ) => (π : ℂ) • (1 : A)) fun (_ : Unit) => c with hB
  have hwq := moebius_ne_of_forall_ne hw₀ hqw
  have hπ : ∀ a : A, (π : ℂ)⁻¹ • (π : ℂ) • a = a := fun a => by
    rw [smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero), one_smul]
  refine ⟨fun y => average (ι y.1) (fun γ => j γ y.1) (poleFunction (V y) (fun i => P i y)
    fun i => B i y), fun y => (π : ℂ)⁻¹ • c y, (hV'.contDiffAt_coeff (Sum.inr ())).const_smul _,
      fun z hz hqz hwz => ?_, ?_, ?_⟩
  · exact h'.isSmoothWithin_average_poleFunction hV' hz (Sum.rec
      (fun _ => moebius_ne_of_forall_ne hz hwz) fun _ => moebius_ne_of_forall_ne hz hqz)
  · have h1 := h'.isSmoothWithin_average_poleFunction_sub hV' (i := Sum.inl ()) (Sum.rec
      (fun _ γ hγ => ⟨hfree γ w₀ hw₀ hγ, rfl⟩) fun _ γ hγ => (hwq γ hγ).elim)
    refine h1.congr (Eventually.of_forall fun q => ?_)
    have h2 : (π * (q.2 - q.1.2) : ℂ)⁻¹ • (π : ℂ) • (1 : A) = (q.2 - q.1.2)⁻¹ • (1 : A) := by
      rw [mul_inv, mul_comm, mul_smul, hπ]
    exact congrArg (_ - ·) h2.symm
  · obtain ⟨N, -, -, hN⟩ := h'.exists_isCompact
    have t : ∀ f : E × ℂ → ℂ, Continuous f → Tendsto (fun y : E × ℂ => (y, f y))
        (𝓝[R ×ˢ univ] (x₀, w₀)) (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), f (x₀, w₀))) := fun f hf =>
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) (x₀, w₀)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun y hy => ⟨hy, mem_univ _⟩)
    have hU : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, w₀), y.2 ∈ upperHalfPlaneSet :=
      nhdsWithin_le_nhds (continuousAt_snd.eventually
        (isOpen_upperHalfPlaneSet.eventually_mem hw₀))
    filter_upwards [hdata, hN, self_mem_nhdsWithin, hU,
      (t (fun _ => q) continuous_const).eventually (h.eventually_forall_moebius_ne hw₀ hq hwq),
      (t Prod.snd continuous_snd).eventually (h.eventually_moebius_ne hw₀ hw₀ fun γ hγ e =>
        hγ (hfree γ w₀ hw₀ e)), h'.eventually_eq_one hq fun γ hγ => hfree γ q hq hγ]
      with y hy hyN hyR hyU hyq hyw hyf
    have hj := h.isFactor y.1 hyR.1
    have hjh := h.differentiableOn y.1 hyR.1
    have hqy := moebius_ne_of_forall_ne hq hyq
    have hy' : IsMeromorphicData (ι y.1) (fun γ => j γ y.1) (V y) (fun i => P i y) fun i => B i y :=
      ⟨hy.isTestFunction, Sum.rec (fun _ => hyU) fun _ => hq, fun z hz => by
        rw [← hy.average_eq_zero z hz]
        simp [average, poleFunctionBar, hP, hB]⟩
    refine ⟨⟨hy'.isAutomorphic hj hyN.1, fun z hz hqz hwz => hy'.differentiableAt hj hjh hyN.1 hz
      (Sum.rec (fun _ => moebius_ne_of_forall_ne hz hwz) fun _ => moebius_ne_of_forall_ne hz hqz),
      hy'.hasResidue hj hjh hyN.1 (i := Sum.inr ()) (Sum.rec (fun _ γ hγ => (hqy γ hγ).elim)
        fun _ γ hγ => ⟨hyf γ hγ, rfl⟩), ?_⟩, fun φ hφ a => ?_⟩
    · have h1 := hy'.hasResidue hj hjh hyN.1 (i := Sum.inl ()) (Sum.rec
        (fun _ γ hγ => ⟨by_contra fun hn => hyw γ hn hγ, rfl⟩) fun _ γ hγ => (hyq γ hγ).elim)
      exact hπ (1 : A) ▸ h1
    · have h1 := hy'.sum_residue_eq_zero (hφ.mulRight a) hj hjh hyN.1
      have h2 : (π : ℂ) * φ y.2 a + φ q (c y * a) = 0 := by
        simpa [Fintype.sum_sum_type, hP, hB] using h1
      have h3 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      rw [smul_mul_assoc, map_smul, smul_eq_mul]
      field_simp
      linear_combination h2

/-- **Automorphic functions with two poles in families**, with the value zero at `p`. -/
theorem IsTwistFamily.exists_isTwoPoleForm (h : IsTwistFamily R x₀ ι m j p q)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w₀)
    (hwp : ∀ γ, moebius (ι x₀ γ) w₀ ≠ p) :
    ∃ (T : E × ℂ → ℂ → A) (c : E × ℂ → A), IsSmoothWithin c (R ×ˢ univ) (x₀, w₀) ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) → (∀ γ, moebius (ι x₀ γ) w₀ ≠ z) →
        IsSmoothWithin (fun y : (E × ℂ) × ℂ => T y.1 y.2) ((R ×ˢ univ) ×ˢ univ) ((x₀, w₀), z)) ∧
      IsSmoothWithin (fun y : (E × ℂ) × ℂ => T y.1 y.2 - (y.2 - y.1.2)⁻¹ • (1 : A))
        ((R ×ˢ univ) ×ˢ univ) ((x₀, w₀), w₀) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, w₀),
        IsTwoPoleForm (ι y.1) (fun γ => j γ y.1) q (c y) y.2 (T y) ∧ T y p = 0 := by
  have := FiniteDimensional.complete ℂ A
  have hf := h.isFactorFamily
  have hq := h.right_mem
  obtain ⟨V, b, h₀, h₁⟩ := h.exists_data
  obtain ⟨M, r, hr, hM, hMr⟩ := hf.exists_isPoleForm h.left_mem hq h.moebius_ne
    (fun γ => h.eq_one_of_fixed γ q hq) h.eq_zero_of_apply h₀ h₁
  obtain ⟨K, c, hc, hKz, hKw, hK⟩ := hf.exists_isTwoPoleForm hq hw₀ hqw h.eq_one_of_fixed
    h.eq_zero_of_apply
  have hKp : IsSmoothWithin (fun y : E × ℂ => K y p) (R ×ˢ univ) (x₀, w₀) :=
    (hKz p h.left_mem h.moebius_ne hwp).comp (φ := fun y : E × ℂ => (y, p)) (by fun_prop)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨hy, mem_univ _⟩)
  have hMK : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) →
      IsSmoothWithin (fun y : (E × ℂ) × ℂ => M y.1.1 y.2 * K y.1 p) ((R ×ˢ univ) ×ˢ univ)
        ((x₀, w₀), z) := fun z hz hqz => by
    refine IsSmoothWithin.mul ?_ ?_
    · exact (hM z hz hqz).comp (z := ((x₀, w₀), z)) (φ := fun y : (E × ℂ) × ℂ => (y.1.1, y.2))
        (by fun_prop) (eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1.1, mem_univ _⟩)
    · exact hKp.comp (z := ((x₀, w₀), z)) (φ := fun y : (E × ℂ) × ℂ => y.1) contDiffAt_fst
        (eventually_mem_nhdsWithin.mono fun y hy => hy.1)
  refine ⟨fun y z => K y z - M y.1 z * K y p, fun y => c y - r y.1 * K y p,
    hc.isSmoothWithin.sub (IsSmoothWithin.mul ?_ hKp), fun z hz hqz hwz =>
      (hKz z hz hqz hwz).sub (hMK z hz hqz), ?_, ?_⟩
  · exact hr.comp (z := (x₀, w₀)) (φ := fun y : E × ℂ => y.1) contDiffAt_fst
      (eventually_mem_nhdsWithin.mono fun y hy => hy.1)
  · exact (hKw.sub (hMK w₀ hw₀ hqw)).congr (Eventually.of_forall fun y => sub_right_comm _ _ _)
  · obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
    have t1 : Tendsto Prod.fst (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, w₀)) (𝓝[R] x₀) := by
      rw [nhdsWithin_prod_eq]; exact tendsto_fst
    have t2 : Tendsto (fun y : E × ℂ => ((y.1, q), y.2)) (𝓝[R ×ˢ univ] (x₀, w₀))
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), w₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) (x₀, w₀)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨hy.1, mem_univ _⟩, mem_univ _⟩)
    have hU : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, w₀), y.2 ∈ upperHalfPlaneSet :=
      nhdsWithin_le_nhds (continuousAt_snd.eventually
        (isOpen_upperHalfPlaneSet.eventually_mem hw₀))
    filter_upwards [t1.eventually hMr, hK, t1.eventually hN, hU,
      t2.eventually (hf.eventually_forall_moebius_ne hq hw₀ hqw)] with y hy hyK hyN hyU hyq
    exact ⟨hyK.1.sub_mul hy.1 hyN.1 hq hyU hyq _, by rw [hy.2.1, one_mul, sub_self]⟩

variable {R' : Set E} {T : E → ℂ → ℂ → A} {c : E → ℂ → A}

/-- **The automorphic functions with two poles are smooth in families**, off the orbits and, up to
the pole, on the diagonal.  The parameters can be restricted to a subset. -/
theorem IsTwistFamily.isSmoothWithin (h : IsTwistFamily R x₀ ι m j p q) (hR : R' ⊆ R)
    (h0 : ∀ᶠ x in 𝓝[R'] x₀, HasNoTwistedForm (ι x) (fun γ => j γ x) p q)
    (hT : ∀ᶠ x in 𝓝[R'] x₀, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x γ) q ≠ w) →
      (∀ γ, moebius (ι x γ) w ≠ p) →
        IsTwoPoleForm (ι x) (fun γ => j γ x) q (c x w) w (fun z => T x z w) ∧ T x p w = 0)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w₀)
    (hwp : ∀ γ, moebius (ι x₀ γ) w₀ ≠ p) :
    IsSmoothWithin (fun y : E × ℂ => c y.1 y.2) (R' ×ˢ univ) (x₀, w₀) ∧
      (∀ z₀ ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z₀) →
        (∀ γ, moebius (ι x₀ γ) w₀ ≠ z₀) →
          IsSmoothWithin (fun y : E × ℂ × ℂ => T y.1 y.2.1 y.2.2) (R' ×ˢ univ) (x₀, z₀, w₀)) ∧
      ∃ B : E × ℂ × ℂ → A, ContDiffAt ℝ ∞ B (x₀, w₀, w₀) ∧
        ∀ᶠ y in 𝓝[R' ×ˢ univ] (x₀, w₀, w₀), y.2.1 ≠ y.2.2 →
          T y.1 y.2.1 y.2.2 = (y.2.1 - y.2.2)⁻¹ • 1 + B y := by
  have := FiniteDimensional.complete ℂ A
  have hf := h.isFactorFamily
  have hp := h.left_mem
  have hq := h.right_mem
  obtain ⟨K, d, hd, hKz, hKw, hK⟩ := h.exists_isTwoPoleForm hw₀ hqw hwp
  obtain ⟨N, -, -, hN⟩ := hf.exists_isCompact
  have hRx := nhdsWithin_mono x₀ hR
  have t1 : Tendsto Prod.fst (𝓝[R' ×ˢ (univ : Set ℂ)] (x₀, w₀)) (𝓝[R'] x₀) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  have t : ∀ {Y : Type} [TopologicalSpace Y] (y₀ : Y) {f g : Y → ℂ}, Continuous f → Continuous g →
      Tendsto (fun y : E × Y => ((y.1, f y.2), g y.2)) (𝓝[R' ×ˢ univ] (x₀, y₀))
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, f y₀), g y₀)) := fun y₀ f g hf hg =>
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) (x₀, y₀)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨hR hy.1, mem_univ _⟩, mem_univ _⟩)
  have hU : ∀ᶠ y : E × ℂ in 𝓝[R' ×ˢ univ] (x₀, w₀), y.2 ∈ upperHalfPlaneSet :=
    nhdsWithin_le_nhds (continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hw₀))
  have h1 : ∀ᶠ y in 𝓝[R' ×ˢ univ] (x₀, w₀), c y.1 y.2 = d y ∧ ∀ z ∈ upperHalfPlaneSet,
      (∀ γ, moebius (ι y.1 γ) q ≠ z) → (∀ γ, moebius (ι y.1 γ) y.2 ≠ z) →
        T y.1 z y.2 = K y z := by
    filter_upwards [t1.eventually h0, t1.eventually hT, t1.eventually (hRx hN),
      nhdsWithin_mono _ (prod_mono_left hR) hK,
      self_mem_nhdsWithin, hU, (t w₀ (f := fun _ => q) (g := fun _ => p) continuous_const
        continuous_const).eventually (hf.eventually_forall_moebius_ne hq hp h.moebius_ne),
      (t w₀ (g := fun _ => p) continuous_id continuous_const).eventually
        (hf.eventually_forall_moebius_ne hw₀ hp hwp),
      (t w₀ (f := fun _ => q) continuous_const continuous_id).eventually
        (hf.eventually_forall_moebius_ne hq hw₀ hqw)] with y hy0 hyT hyN hyK hyR hyU hqp hwp hqw
    have h2 := hyT y.2 hyU hqw hwp
    exact h2.1.eq hyK.1 (hf.differentiableOn y.1 (hR hyR.1)) hyN.1 hy0 hp hq hyU hqp hwp hqw
      (h2.2.trans hyK.2.symm)
  have h2 : ∀ z₀ ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z₀) →
      (∀ γ ≠ 1, moebius (ι x₀ γ) w₀ ≠ z₀) → ∀ᶠ y in 𝓝[R' ×ˢ univ] (x₀, z₀, w₀), y.2.1 ≠ y.2.2 →
        T y.1 y.2.1 y.2.2 = K (y.1, y.2.2) y.2.1 := fun z₀ hz₀ hqz hwz => by
    have t2 : Tendsto (fun y : E × ℂ × ℂ => (y.1, y.2.2)) (𝓝[R' ×ˢ univ] (x₀, z₀, w₀))
        (𝓝[R' ×ˢ univ] (x₀, w₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) (x₀, z₀, w₀)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun y hy => ⟨hy.1, mem_univ _⟩)
    have hU : ∀ᶠ y : E × ℂ × ℂ in 𝓝 (x₀, z₀, w₀),
        y.2.1 ∈ upperHalfPlaneSet ∧ y.2.2 ∈ upperHalfPlaneSet := by
      have h1 : IsOpen {y : E × ℂ × ℂ | y.2.1 ∈ upperHalfPlaneSet ∧ y.2.2 ∈ upperHalfPlaneSet} :=
        (isOpen_upperHalfPlaneSet.preimage (by fun_prop)).inter
          (isOpen_upperHalfPlaneSet.preimage (by fun_prop))
      exact h1.eventually_mem ⟨hz₀, hw₀⟩
    filter_upwards [t2.eventually h1, hU.filter_mono nhdsWithin_le_nhds,
      (t (z₀, w₀) (f := fun _ => q) continuous_const continuous_fst).eventually
        (hf.eventually_forall_moebius_ne hq hz₀ hqz),
      (t (z₀, w₀) continuous_snd continuous_fst).eventually (hf.eventually_moebius_ne hw₀ hz₀ hwz)]
      with y hy hyU hyq hyw hne
    refine hy.2 y.2.1 hyU.1 hyq fun γ => ?_
    by_cases hγ : γ = 1
    · rw [hγ, map_one, moebius_one hyU.2]
      exact hne.symm
    · exact hyw γ hγ
  refine ⟨(hd.mono (prod_mono_left hR)).congr (h1.mono fun y hy => hy.1),
    fun z₀ hz₀ hqz hwz => ?_, ?_⟩
  · have h3 : IsSmoothWithin (fun y : E × ℂ × ℂ => K (y.1, y.2.2) y.2.1) (R ×ˢ univ)
        (x₀, z₀, w₀) :=
      (hKz z₀ hz₀ hqz hwz).comp (z := (x₀, z₀, w₀))
        (φ := fun y : E × ℂ × ℂ => ((y.1, y.2.2), y.2.1)) (by fun_prop)
        (eventually_mem_nhdsWithin.mono fun y hy => ⟨⟨hy.1, mem_univ _⟩, mem_univ _⟩)
    have h4 : ∀ᶠ y : E × ℂ × ℂ in 𝓝 (x₀, z₀, w₀), y.2.1 ≠ y.2.2 :=
      (isOpen_ne_fun (by fun_prop) (by fun_prop)).eventually_mem
        (by simpa [moebius_one hw₀, eq_comm] using hwz 1)
    refine (h3.mono (prod_mono_left hR)).congr ?_
    filter_upwards [h2 z₀ hz₀ hqz fun γ _ => hwz γ, h4.filter_mono nhdsWithin_le_nhds]
      with y hy hne using hy hne
  · obtain ⟨B, hB, hKB⟩ := hKw
    refine ⟨fun y => B ((y.1, y.2.2), y.2.1), hB.comp (x₀, w₀, w₀)
      (f := fun y : E × ℂ × ℂ => ((y.1, y.2.2), y.2.1)) (by fun_prop), ?_⟩
    filter_upwards [h2 w₀ hw₀ hqw fun γ hγ e => hγ (h.eq_one_of_fixed γ w₀ hw₀ e),
      (t (w₀, w₀) continuous_snd continuous_fst).eventually hKB] with y hy hyB hne
    rw [hy hne, ← hyB]
    abel

end FurtherTheory.Faithful

end
