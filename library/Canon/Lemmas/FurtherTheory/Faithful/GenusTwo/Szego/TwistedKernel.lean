/-
The Szegő kernel with a second pole.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.NearKernel
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.SeparatingPair

/-!
# The Szegő kernel with a second pole

Let `p` and `q` be a separating pair of points of a flat bundle of rank two, which may have spinors.
Then there is a kernel like that of Szegő, with an additional pole at `q` and the value zero at `p`.
It is smooth in families of bundles, and where there are no spinors it is
`S z w - S z q * (S p q)⁻¹ * S p w` with the Szegő kernel `S`.

## Main definitions

* `FurtherTheory.Faithful.IsTwistedKernel`

## Main results

* `FurtherTheory.Faithful.IsSeparatingPair.exists_isTwistedKernel`: existence;
* `FurtherTheory.Faithful.IsTwistedKernel.eq`: uniqueness;
* `FurtherTheory.Faithful.IsSpinorFamily.isSmoothWithin_twistedKernel` and
  `FurtherTheory.Faithful.IsSpinorFamily.exists_contDiffAt_twistedKernel`: the smooth dependence;
* `FurtherTheory.Faithful.IsSzegoKernel.isTwistedKernel`: the formula.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

section Static

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S T T' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q w z : ℂ}

/-- **The kernel with a second pole**: for every point `w` off the orbits of `p` and `q` the form
with a simple pole of residue one at `w` and at most a simple pole at `q` that vanishes at `p`. -/
structure IsTwistedKernel (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p q : ℂ) (T : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) : Prop where
  exists_isTwoPoleForm : ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ w) →
    (∀ γ, moebius (ι γ) w ≠ p) → ∃ c, IsTwoPoleForm ι (spinorFactor ι ρ) q c w fun z => T z w
  apply_left : ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ w) →
    (∀ γ, moebius (ι γ) w ≠ p) → T p w = 0

/-- **Existence.** -/
theorem IsSeparatingPair.exists_isTwistedKernel (hpq : IsSeparatingPair ι ρ p q)
    (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) :
    ∃ T, IsTwistedKernel ι ρ p q T := by
  have h1 : ∀ w, ∃ u : ℂ → Matrix (Fin 2) (Fin 2) ℂ, w ∈ upperHalfPlaneSet →
      (∀ γ, moebius (ι γ) q ≠ w) → (∀ γ, moebius (ι γ) w ≠ p) →
        (∃ c, IsTwoPoleForm ι (spinorFactor ι ρ) q c w u) ∧ u p = 0 := fun w => by
    by_cases hw : w ∈ upperHalfPlaneSet ∧ (∀ γ, moebius (ι γ) q ≠ w) ∧ ∀ γ, moebius (ι γ) w ≠ p
    · obtain ⟨u, c, hu, hup⟩ := hpq.exists_isTwoPoleForm h hfree hw.1 hw.2.1 hw.2.2
      exact ⟨u, fun _ _ _ => ⟨⟨c, hu⟩, hup⟩⟩
    · exact ⟨0, fun h1 h2 h3 => (hw ⟨h1, h2, h3⟩).elim⟩
  choose u hu using h1
  exact ⟨fun z w => u w z, fun w h1 h2 h3 => (hu w h1 h2 h3).1, fun w h1 h2 h3 => (hu w h1 h2 h3).2⟩

/-- **Uniqueness.** -/
theorem IsTwistedKernel.eq (hT : IsTwistedKernel ι ρ p q T) (hT' : IsTwistedKernel ι ρ p q T')
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι γ) q ≠ z) (hqw : ∀ γ, moebius (ι γ) q ≠ w)
    (hwp : ∀ γ, moebius (ι γ) w ≠ p) (hwz : ∀ γ, moebius (ι γ) w ≠ z) : T z w = T' z w := by
  obtain ⟨c, hc⟩ := hT.exists_isTwoPoleForm w hw hqw hwp
  obtain ⟨d, hd⟩ := hT'.exists_isTwoPoleForm w hw hqw hwp
  exact (hc.eq hd differentiableOn_spinorFactor h hpq.hasNoTwistedForm hpq.left_mem hpq.right_mem hw
    hpq.moebius_ne hwp hqw ((hT.apply_left w hw hqw hwp).trans
      (hT'.apply_left w hw hqw hwp).symm)).2 z hz hqz hwz

/-- The value of the Szegő kernel at a separating pair is invertible. -/
theorem IsSzegoKernel.isUnit_of_isSeparatingPair (hS : IsSzegoKernel ι ρ S)
    (hpq : IsSeparatingPair ι ρ p q) (h : IsProperCocompact ι) : IsUnit (S p q) := by
  have hq := hpq.right_mem
  refine (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 fun h0 => ?_)
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 : S p q * columnsCLM v = 0 := Matrix.ext fun i _ => congrFun hv0 i
  have h2 := (hS.isDbarKernel.isPoleForm q hq).mul_const (columnsCLM v)
  have h3 := h2.hasResidue.eq_zero (by
    filter_upwards [eventually_moebius_ne h hq hq] with z hz
    exact hpq.hasNoTwistedForm _ _ h2 h1 z hz.1 (moebius_ne_of_forall_ne hq hz.2))
  have h4 : columnsCLM v = 0 := (one_mul _).symm.trans h3
  exact hv (funext fun i => congrFun (congrFun h4 i) 0)

/-- **The formula** for the kernel where there are no spinors. -/
theorem IsSzegoKernel.isTwistedKernel (hS : IsSzegoKernel ι ρ S) (hpq : IsSeparatingPair ι ρ p q)
    (h : IsProperCocompact ι) :
    IsTwistedKernel ι ρ p q fun z w => S z w - S z q * (S p q)⁻¹ * S p w := by
  have h1 := Matrix.mul_nonsing_inv (S p q)
    ((Matrix.isUnit_iff_isUnit_det _).1 (hS.isUnit_of_isSeparatingPair hpq h))
  have h2 := hS.isDbarKernel.isPoleForm
  exact ⟨fun w hw hqw _ => ⟨_, (isTwoPoleForm_sub h2 h h1 hpq.right_mem hw hqw).1⟩,
    fun w hw hqw _ => (isTwoPoleForm_sub h2 h h1 hpq.right_mem hw hqw).2⟩

end Static

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {T : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {p q z w : ℂ}

namespace IsSpinorFamily

/-- The kernels with a second pole of a family are smooth, also as functions with values in a normed
space of matrices. -/
theorem isSmoothWithin_matrix (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x)) (hw : w ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w) (hwp : ∀ γ, moebius (ι x₀ γ) w ≠ p) :
    (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) → (∀ γ, moebius (ι x₀ γ) w ≠ z) →
      IsSmoothWithin (fun y : E × ℂ × ℂ => T y.1 y.2.1 y.2.2) (R ×ˢ univ) (x₀, z, w)) ∧
    ∃ B : E × ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffAt ℝ ∞ B (x₀, w, w) ∧
      ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, w, w), y.2.1 ≠ y.2.2 →
        T y.1 y.2.1 y.2.2 = (y.2.1 - y.2.2)⁻¹ • 1 + B y := by
  classical
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isTwistFamily hfree hpq
  set c : E → ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun x w =>
    if h : ∃ c, IsTwoPoleForm (ι x) (fun γ => j γ x) q c w fun z => T x z w then h.choose else 0
  refine (hj.isSmoothWithin (c := c) subset_rfl ?_ ?_ hw hqw hwp).2
  · filter_upwards [h.eventually_hasNoTwistedForm hfree hpq, self_mem_nhdsWithin] with x hx hxR
    exact hjR x hxR ▸ hx
  · filter_upwards [hT, self_mem_nhdsWithin] with x hx hxR w hw hqw hwp
    have h1 : ∃ c, IsTwoPoleForm (ι x) (fun γ => j γ x) q c w fun z => T x z w :=
      hjR x hxR ▸ hx.exists_isTwoPoleForm w hw hqw hwp
    have h2 : c x w = h1.choose := dif_pos h1
    exact ⟨h2 ▸ h1.choose_spec, hx.apply_left w hw hqw hwp⟩

/-- **The kernels with a second pole are smooth** in the parameter and both points, off the
orbits. -/
theorem isSmoothWithin_twistedKernel (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hqz : ∀ γ, moebius (ι x₀ γ) q ≠ z)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w) (hwp : ∀ γ, moebius (ι x₀ γ) w ≠ p)
    (hwz : ∀ γ, moebius (ι x₀ γ) w ≠ z) (i k : Fin 2) :
    IsSmoothWithin (fun y : E × ℂ × ℂ => T y.1 y.2.1 y.2.2 i k) (R ×ˢ univ) (x₀, z, w) := by
  obtain ⟨F, hF, hTF⟩ := (h.isSmoothWithin_matrix hfree hpq hT hw hqw hwp).1 z hz hqz hwz
  exact ⟨fun y => F y i k, ((entryCLM i k).restrictScalars ℝ).contDiff.contDiffAt.comp _ hF,
    hTF.mono fun y hy => congrArg (fun M => M i k) hy⟩

/-- **The kernels with a second pole near the diagonal**: up to the pole they are smooth in the
parameter and both points. -/
theorem exists_contDiffAt_twistedKernel (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (hpq : IsSeparatingPair (ι x₀) (ρ x₀) p q)
    (hT : ∀ᶠ x in 𝓝[R] x₀, IsTwistedKernel (ι x) (ρ x) p q (T x)) (hw : w ∈ upperHalfPlaneSet)
    (hqw : ∀ γ, moebius (ι x₀ γ) q ≠ w) (hwp : ∀ γ, moebius (ι x₀ γ) w ≠ p) :
    ∃ B : E × ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i k, ContDiffAt ℝ ∞ (fun y => B y i k) (x₀, w, w)) ∧
        ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, w, w), y.2.1 ≠ y.2.2 →
          T y.1 y.2.1 y.2.2 = (y.2.1 - y.2.2)⁻¹ • 1 + B y := by
  obtain ⟨B, hB, hTB⟩ := (h.isSmoothWithin_matrix hfree hpq hT hw hqw hwp).2
  exact ⟨B, fun i k => ((entryCLM i k).restrictScalars ℝ).contDiff.contDiffAt.comp _ hB, hTB⟩

end IsSpinorFamily

end FurtherTheory.Faithful

end
