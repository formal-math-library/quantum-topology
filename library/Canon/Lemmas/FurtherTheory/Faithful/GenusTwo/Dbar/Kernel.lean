/-
The kernel of `∂̄` for a factor of automorphy on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.ResidueTheorem
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.TwoVariables

/-!
# The kernel of `∂̄`

If a factor of automorphy and its dual have no holomorphic forms, then for every point there is a
unique automorphic function with a simple pole of residue one at its orbit.  It is a holomorphic
function of both points, and it depends smoothly on parameters.

## Main definitions

* `FurtherTheory.Faithful.IsPoleForm`

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.exists_isLocalKernel`: existence;
* `FurtherTheory.Faithful.IsPoleForm.eq`: uniqueness;
* `FurtherTheory.Faithful.IsFactorFamily.isSmoothWithin_kernel`: the smooth dependence.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {A : Type} [NormedRing A] [NormedAlgebra ℂ A] {ι : Γ →* SL(2, ℝ)}
  {j : Γ → ℂ → A} {u v : ℂ → A} {z w : ℂ}

/-- There is no holomorphic automorphic function but zero. -/
def HasNoForm (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) : Prop :=
  ∀ v, DifferentiableOn ℂ v upperHalfPlaneSet → IsAutomorphic ι j v →
    ∀ y ∈ upperHalfPlaneSet, v y = 0

/-- There is no holomorphic form of the dual factor but zero. -/
def HasNoDualForm (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) : Prop :=
  ∀ φ, IsDualForm ι j φ → ∀ y ∈ upperHalfPlaneSet, φ y = 0

/-- The image of a form of the dual factor under a linear map is holomorphic. -/
theorem IsDualForm.differentiableOn_linearMap [FiniteDimensional ℂ A] {φ : ℂ → A →L[ℂ] ℂ}
    (hφ : IsDualForm ι j φ) (T : Module.Dual ℂ A →ₗ[ℂ] A) :
    DifferentiableOn ℂ (fun z => T (φ z)) upperHalfPlaneSet := by
  set b := Module.finBasis ℂ A
  have h1 : (fun z => T (φ z)) = fun z => ∑ k, φ z (b k) • T (b.coord k) := funext fun z => by
    rw [← b.sum_dual_apply_smul_coord (φ z : A →ₗ[ℂ] ℂ), map_sum]
    simp only [map_smul, ContinuousLinearMap.coe_coe]
  rw [h1]
  exact DifferentiableOn.fun_sum fun k _ => (hφ.differentiableOn (b k)).smul_const _

/-- An automorphic function that is holomorphic but for a simple pole at the orbit of `w`, with the
residue `c` at `w`. -/
structure IsPoleForm (ι : Γ →* SL(2, ℝ)) (j : Γ → ℂ → A) (w : ℂ) (c : A) (u : ℂ → A) : Prop where
  isAutomorphic : IsAutomorphic ι j u
  differentiableAt : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) → DifferentiableAt ℂ u z
  hasResidue : HasResidue u w c

/-- The points off an orbit form an open set. -/
theorem eventually_forall_moebius_ne_nhds (h : IsProperCocompact ι) (hw : w ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z) :
    ∀ᶠ y in 𝓝 z, y ∈ upperHalfPlaneSet ∧ ∀ γ, moebius (ι γ) w ≠ y := by
  have h1 := eventually_moebius_ne h hw hz
  refine (eventually_nhdsWithin_iff.1 h1).mono fun y hy => ?_
  rcases eq_or_ne y z with rfl | hyz
  · exact ⟨hz, hne⟩
  · refine ⟨(hy hyz).1, fun γ e => (hy hyz).2 γ⁻¹ ?_⟩
    rw [← e, map_inv, moebius_inv_moebius _ hw]

variable [CompleteSpace A]

/-- An automorphic function that is holomorphic off one orbit and regular at one point of it is
regular everywhere. -/
theorem IsAutomorphic.hasResidue_zero (hu : IsAutomorphic ι j u)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hw : w ∈ upperHalfPlaneSet)
    (hd : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) → DifferentiableAt ℂ u z)
    (h0 : HasResidue u w 0) (hz : z ∈ upperHalfPlaneSet) : HasResidue u z 0 := by
  by_cases hne : ∀ γ, moebius (ι γ) w ≠ z
  · exact Faithful.hasResidue_zero ((eventually_forall_moebius_ne_nhds h hw hz hne).mono fun y hy =>
      hd y hy.1 hy.2)
  · push Not at hne
    obtain ⟨γ, rfl⟩ := hne
    exact hu.hasResidue_moebius hj hw h0 γ

/-- **Uniqueness.** -/
theorem IsPoleForm.eq {c : A} (hu : IsPoleForm ι j w c u) (hv : IsPoleForm ι j w c v)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (h0 : HasNoForm ι j) (hw : w ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet)
    (hne : ∀ γ, moebius (ι γ) w ≠ z) : u z = v z := by
  have h1 : IsAutomorphic ι j fun y => u y - v y := fun γ y hy => by
    rw [mul_sub, hu.isAutomorphic γ y hy, hv.isAutomorphic γ y hy]
  have h2 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) w ≠ z) →
      DifferentiableAt ℂ (fun y => u y - v y) z := fun z hz hne =>
    (hu.differentiableAt z hz hne).sub (hv.differentiableAt z hz hne)
  have h3 : HasResidue (fun y => u y - v y) w 0 := by
    have := hu.hasResidue.sub hv.hasResidue
    rwa [sub_self] at this
  exact sub_eq_zero.1 (h1.eq_zero_of_hasResidue hj h0
    (fun y hy => h1.hasResidue_zero hj h hw h2 h3 hy) hz (h2 z hz hne).continuousAt)

omit [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- A point off the orbit of another one has an orbit that does not contain it. -/
theorem moebius_ne_of_forall_ne (hz : z ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι γ) w ≠ z)
    (γ : Γ) : moebius (ι γ) z ≠ w := fun e =>
  hne γ⁻¹ (by rw [← e, map_inv, moebius_inv_moebius _ hz])

section Family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {x₀ : E}
  {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {w₀ : ℂ}

/-- A family of automorphic functions with a pole, near given parameters and a given pole: it is
smooth in the parameters and both points. -/
structure IsLocalKernel (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (j : Γ → E → ℂ → A) (w₀ : ℂ)
    (K : E × ℂ → ℂ → A) : Prop where
  eventually : ∀ᶠ p in 𝓝[R ×ˢ univ] (x₀, w₀), IsPoleForm (ι p.1) (fun γ => j γ p.1) p.2 1 (K p)
  isSmoothWithin : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) w₀ ≠ z) →
    IsSmoothWithin (fun q : (E × ℂ) × ℂ => K q.1 q.2) ((R ×ˢ univ) ×ˢ univ) ((x₀, w₀), z)
  isSmoothWithin_sub : IsSmoothWithin
    (fun q : (E × ℂ) × ℂ => K q.1 q.2 - (q.2 - q.1.2)⁻¹ • (1 : A)) ((R ×ˢ univ) ×ˢ univ)
      ((x₀, w₀), w₀)

omit [CompleteSpace A] in
/-- Near given parameters and points no element but one moves the first point to the second. -/
theorem IsFactorFamily.eventually_moebius_ne (h : IsFactorFamily R x₀ ι m j)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hne : ∀ γ ≠ 1, moebius (ι x₀ γ) w₀ ≠ z₀) :
    ∀ᶠ q : (E × ℂ) × ℂ in 𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), z₀),
      ∀ γ ≠ 1, moebius (ι q.1.1 γ) q.1.2 ≠ q.2 := by
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := w₀))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hw₀)
  obtain ⟨L, hL, hLn, hLU⟩ := exists_compact_between (isCompact_singleton (x := z₀))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz₀)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU hL hLU
  have h1 : ∀ᶠ q : (E × ℂ) × ℂ in 𝓝 ((x₀, w₀), z₀), ∀ γ ∈ S, γ ≠ 1 → m γ q.1.1 q.1.2 ≠ q.2 := by
    refine (Filter.eventually_all_finset S).2 fun γ _ => ?_
    by_cases hγ : γ = 1
    · exact Eventually.of_forall fun q h1 => (h1 hγ).elim
    · have h2 : ContinuousAt (fun q : (E × ℂ) × ℂ => m γ q.1.1 q.1.2) ((x₀, w₀), z₀) :=
        ContinuousAt.comp (g := Function.uncurry (m γ)) (h.contDiffAt_moebius γ w₀ hw₀).continuousAt
          continuousAt_fst
      have h3 : m γ x₀ w₀ ≠ z₀ := by rw [h.eq_moebius x₀ h.mem γ w₀ hw₀]; exact hne γ hγ
      exact ((h2.ne_iff_eventually_ne continuousAt_snd).1 h3).mono fun q hq _ => hq
  have h4 : ∀ᶠ q : (E × ℂ) × ℂ in 𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), z₀),
      ((q.1.1 ∈ R ∧ ∀ z ∈ K, ∀ γ, moebius (ι q.1.1 γ) z ∈ L → γ ∈ S) ∧ q.1.2 ∈ K) ∧ q.2 ∈ L := by
    rw [nhdsWithin_prod_eq, nhdsWithin_prod_eq, nhdsWithin_univ, nhdsWithin_univ]
    exact ((eventually_mem_nhdsWithin.and hS).prod_mk
      (mem_interior_iff_mem_nhds.1 (hKn rfl))).prod_mk (mem_interior_iff_mem_nhds.1 (hLn rfl))
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h4] with q hq hq' γ hγ e
  obtain ⟨⟨⟨hR, hS⟩, hK⟩, hL⟩ := hq'
  refine hq γ (hS _ hK γ (e ▸ hL)) hγ ?_
  rw [h.eq_moebius _ hR γ _ (hKU hK), e]

/-- **Existence of the kernel in families.** -/
theorem IsFactorFamily.exists_isLocalKernel [ProperSpace A] (h : IsFactorFamily R x₀ ι m j)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hdual : HasNoDualForm (ι x₀) fun γ => j γ x₀)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) : ∃ K, IsLocalKernel R x₀ ι j w₀ K := by
  have h' := h.prodMk w₀
  set p : Unit → E × ℂ → ℂ := fun _ q => q.2 with hp
  set a : Unit → E × ℂ → A := fun _ _ => (π : ℂ) • 1 with ha
  have hV : IsPoleFamily (x₀, w₀) (fun _ _ => (0 : A)) p a :=
    ⟨fun y => contDiffAt_const, ⟨∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩,
      fun _ => contDiffAt_snd, fun _ => hw₀, fun _ => contDiffAt_const⟩
  obtain ⟨V, c, hV', hdata, -⟩ := h'.exists_isMeromorphicData (κ := Empty) (q := Empty.elim)
    (b := Empty.elim) (fun k => k.elim) (fun φ hφ _ => hdual φ hφ) hV
    (Eventually.of_forall fun _ => contDiff_const)
  set P := Sum.elim p fun (k : Empty) (_ : E × ℂ) => k.elim with hP
  set B := Sum.elim a fun (k : Empty) (q : E × ℂ) => c k q • (k.elim : A) with hB
  obtain ⟨N, -, -, hN⟩ := h'.exists_isCompact
  refine ⟨fun q => average (ι q.1) (fun γ => j γ q.1) (poleFunction (V q) (fun i => P i q)
    fun i => B i q), ?_, fun z hz hne => ?_, ?_⟩
  · have hU : ∀ᶠ q : E × ℂ in 𝓝[R ×ˢ univ] (x₀, w₀), q.2 ∈ upperHalfPlaneSet :=
      nhdsWithin_le_nhds (continuousAt_snd.eventually
        (isOpen_upperHalfPlaneSet.eventually_mem hw₀))
    have t : Tendsto (fun q : E × ℂ => (q, q.2)) (𝓝[R ×ˢ univ] (x₀, w₀))
        (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), w₀)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto (by fun_prop) (x₀, w₀)).mono_left nhdsWithin_le_nhds) ?_
      exact eventually_mem_nhdsWithin.mono fun q hq => ⟨hq, mem_univ _⟩
    filter_upwards [hdata, hN, self_mem_nhdsWithin, hU, t.eventually (h.eventually_moebius_ne hw₀
      hw₀ fun γ hγ e => hγ (hfree γ w₀ hw₀ e))] with q hq hqN hqR hqU hqf
    have e1 : (Sum.elim (fun i => p i q) Empty.elim : Unit ⊕ Empty → ℂ) = fun i => P i q :=
      funext (Sum.rec (fun _ => rfl) fun k => k.elim)
    have e2 : (Sum.elim (fun i => a i q) (fun k => c k q • Empty.elim k) : Unit ⊕ Empty → A) =
        fun i => B i q := funext (Sum.rec (fun _ => rfl) fun k => k.elim)
    rw [e1, e2] at hq
    have hj := h.isFactor q.1 hqR.1
    have hjh := h.differentiableOn q.1 hqR.1
    refine ⟨hq.isAutomorphic hj hqN.1, fun z hz hne => hq.differentiableAt hj hjh hqN.1 hz
      (Sum.rec (fun _ => moebius_ne_of_forall_ne hz hne) fun k => k.elim), ?_⟩
    have h1 := hq.hasResidue hj hjh hqN.1 (i := Sum.inl ()) (Sum.rec (fun _ γ hγ =>
      ⟨by_contra fun hγ1 => hqf γ hγ1 hγ, rfl⟩) fun k => k.elim)
    have h2 : (π : ℂ)⁻¹ • (π : ℂ) • (1 : A) = 1 := by
      rw [smul_smul, inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero), one_smul]
    exact h2 ▸ h1
  · exact h'.isSmoothWithin_average_poleFunction hV' hz
      (Sum.rec (fun _ => moebius_ne_of_forall_ne hz hne) fun k => k.elim)
  · have h1 := h'.isSmoothWithin_average_poleFunction_sub hV' (i := Sum.inl ()) (Sum.rec
      (fun _ γ hγ => ⟨hfree γ w₀ hw₀ hγ, rfl⟩) fun k => k.elim)
    refine h1.congr (Eventually.of_forall fun q => ?_)
    have h2 : (π * (q.2 - q.1.2) : ℂ)⁻¹ • (π : ℂ) • (1 : A) = (q.2 - q.1.2)⁻¹ • (1 : A) := by
      rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero),
        one_mul]
    exact congrArg (_ - ·) h2.symm

variable {S : E → ℂ → ℂ → A}

/-- Every family of automorphic functions with poles is near given points the local kernel. -/
theorem IsLocalKernel.eventuallyEq (h : IsFactorFamily R x₀ ι m j) {K : E × ℂ → ℂ → A}
    (hK : IsLocalKernel R x₀ ι j w₀ K)
    (hS : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ upperHalfPlaneSet, IsPoleForm (ι x) (fun γ => j γ x) w 1 fun z =>
      S x z w) (h0 : ∀ᶠ x in 𝓝[R] x₀, HasNoForm (ι x) fun γ => j γ x)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hne : ∀ γ ≠ 1, moebius (ι x₀ γ) w₀ ≠ z₀) :
    ∀ᶠ q : (E × ℂ) × ℂ in 𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), z₀),
      q.1.2 ≠ q.2 → S q.1.1 q.2 q.1.2 = K q.1 q.2 := by
  have t1 : Tendsto Prod.fst (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), z₀))
      (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, w₀)) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  have t2 : Tendsto Prod.fst (𝓝[R ×ˢ (univ : Set ℂ)] (x₀, w₀)) (𝓝[R] x₀) := by
    rw [nhdsWithin_prod_eq]; exact tendsto_fst
  obtain ⟨N, -, -, hN⟩ := h.exists_isCompact
  have hc : ContinuousAt (fun q : (E × ℂ) × ℂ => q.1.2) ((x₀, w₀), z₀) := by fun_prop
  have hU : ∀ᶠ q : (E × ℂ) × ℂ in 𝓝 ((x₀, w₀), z₀),
      q.1.2 ∈ upperHalfPlaneSet ∧ q.2 ∈ upperHalfPlaneSet :=
    (hc.eventually (isOpen_upperHalfPlaneSet.eventually_mem hw₀)).and
      (continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.eventually_mem hz₀))
  filter_upwards [t1.eventually hK.eventually, (t2.comp t1).eventually hS,
    (t2.comp t1).eventually h0, (t2.comp t1).eventually hN, hU.filter_mono nhdsWithin_le_nhds,
    h.eventually_moebius_ne hw₀ hz₀ hne, self_mem_nhdsWithin] with q h1 h2 h3 h4 h5 h6 h7 h8
  refine (h2 _ h5.1).eq h1 (h.differentiableOn _ h7.1.1) h4.1 h3 h5.1 h5.2 fun γ => ?_
  by_cases hγ : γ = 1
  · rwa [hγ, map_one, moebius_one h5.1]
  · exact h6 γ hγ

/-- **The kernel is smooth in the family**, off the orbits. -/
theorem IsFactorFamily.isSmoothWithin_kernel [ProperSpace A] (h : IsFactorFamily R x₀ ι m j)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hdual : HasNoDualForm (ι x₀) fun γ => j γ x₀)
    (hS : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ upperHalfPlaneSet, IsPoleForm (ι x) (fun γ => j γ x) w 1 fun z =>
      S x z w) (h0 : ∀ᶠ x in 𝓝[R] x₀, HasNoForm (ι x) fun γ => j γ x)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) {z₀ : ℂ} (hz₀ : z₀ ∈ upperHalfPlaneSet)
    (hne : ∀ γ, moebius (ι x₀ γ) w₀ ≠ z₀) :
    IsSmoothWithin (fun q : (E × ℂ) × ℂ => S q.1.1 q.2 q.1.2) ((R ×ˢ univ) ×ˢ univ)
      ((x₀, w₀), z₀) := by
  obtain ⟨K, hK⟩ := h.exists_isLocalKernel hfree hdual hw₀
  refine (hK.isSmoothWithin z₀ hz₀ hne).congr ?_
  have h1 : ∀ᶠ q : (E × ℂ) × ℂ in 𝓝 ((x₀, w₀), z₀), q.1.2 ≠ q.2 :=
    ((continuous_snd.comp continuous_fst).continuousAt.ne_iff_eventually_ne continuousAt_snd).1
      (by simpa [moebius_one hw₀] using hne 1)
  filter_upwards [hK.eventuallyEq h hS h0 hw₀ hz₀ fun γ _ => hne γ,
    h1.filter_mono nhdsWithin_le_nhds] with q h2 h3 using h2 h3

/-- **The kernel near the diagonal**: up to the pole it is smooth in the family. -/
theorem IsFactorFamily.exists_isSmoothWithin_kernel [ProperSpace A] (h : IsFactorFamily R x₀ ι m j)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hdual : HasNoDualForm (ι x₀) fun γ => j γ x₀)
    (hS : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ upperHalfPlaneSet, IsPoleForm (ι x) (fun γ => j γ x) w 1 fun z =>
      S x z w) (h0 : ∀ᶠ x in 𝓝[R] x₀, HasNoForm (ι x) fun γ => j γ x)
    (hw₀ : w₀ ∈ upperHalfPlaneSet) :
    ∃ B : (E × ℂ) × ℂ → A, ContDiffAt ℝ ∞ B ((x₀, w₀), w₀) ∧
      ∀ᶠ q in 𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w₀), w₀), q.1.2 ≠ q.2 →
        S q.1.1 q.2 q.1.2 = (q.2 - q.1.2)⁻¹ • 1 + B q := by
  obtain ⟨K, hK⟩ := h.exists_isLocalKernel hfree hdual hw₀
  obtain ⟨B, hB, hKB⟩ := hK.isSmoothWithin_sub
  refine ⟨B, hB, ?_⟩
  filter_upwards [hKB, hK.eventuallyEq h hS h0 hw₀ hw₀ fun γ hγ hγw =>
    hγ (hfree γ w₀ hw₀ hγw)] with q h1 h2 h3
  rw [h2 h3, ← h1, add_sub_cancel]

end Family

end FurtherTheory.Faithful

end
