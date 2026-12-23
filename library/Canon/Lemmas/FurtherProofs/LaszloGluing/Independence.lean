/-
Independent sections remain independent in smooth families.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Complement
import Canon.Lemmas.FurtherProofs.LaszloGluing.Extension

/-!
# Independence in families

If the columns but one of a section with poles are independent at every point, so they are for the
parameters nearby, in a smooth family.

## Main definitions

* `LaszloRoute.IsFlat`

## Main results

* `LaszloRoute.IsPolarFamily.eventually_gram_ne_zero`
-/

noncomputable section

open Set Filter Topology FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups ContDiff Matrix.Norms.L2Operator

namespace LaszloRoute

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}
  {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {μ : Γ → E → ℂ → ℂ}
  {j : Γ → E → ℂ → Matrix (Fin N) (Fin N) ℂ} {q z : ℂ} {r : ℝ} {n : ℕ}
  {F G : E → ℂ → Matrix (Fin N) (Fin N) ℂ} {i₀ : Fin N}

/-- The factor of automorphy has constant values in the special unitary group. -/
def IsFlat (j : Γ → ℂ → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  ∀ γ, ∃ U ∈ Matrix.specialUnitaryGroup (Fin N) ℂ, ∀ z ∈ upperHalfPlaneSet, j γ z = U

/-- The points off the orbit of `q` form an open set, in the family. -/
theorem eventually_off_orbit (h : IsFactorFamily R x₀ ι μ j) (hq : q ∈ upperHalfPlaneSet)
    (hz : z ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι x₀ γ) z ≠ q) :
    ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, z), ∀ γ, moebius (ι y.1 γ) y.2 ≠ q := by
  obtain ⟨K, hK, hKn, hKU⟩ := exists_compact_between (isCompact_singleton (x := z))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hz)
  obtain ⟨S, hS⟩ := h.exists_finset hK hKU isCompact_singleton (singleton_subset_iff.2 hq)
  have h1 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), ∀ γ ∈ S, μ γ y.1 y.2 ≠ q :=
    nhdsWithin_le_nhds ((eventually_all_finset S).2 fun γ _ =>
      (h.contDiffAt_moebius γ z hz).continuousAt.eventually_ne (y := q) (by
        rw [Function.uncurry_apply_pair, h.eq_moebius x₀ h.mem γ z hz]
        exact hne γ))
  have h2 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, z), (∀ z ∈ K, ∀ γ, moebius (ι y.1 γ) z ∈ ({q} : Set ℂ)
      → γ ∈ S) ∧ y.2 ∈ K := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact hS.prod_mk (mem_interior_iff_mem_nhds.1 (hKn rfl))
  filter_upwards [h1, h2, self_mem_nhdsWithin] with y hy1 hy2 hyR γ hγ
  refine hy1 γ (hy2.1 y.2 hy2.2 γ hγ) ?_
  rw [h.eq_moebius y.1 hyR.1 γ y.2 (hKU hy2.2), hγ]

/-- **Independence is open** in a family. -/
theorem IsPolarFamily.eventually_gram_ne_zero (hF : IsPolarFamily R x₀ ι j q r n F G)
    (h : IsFactorFamily R x₀ ι μ j) (hj : ∀ x ∈ R, IsFlat fun γ => j γ x) (hr0 : 0 < r)
    (h1 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) z ≠ q) → gram i₀ (F x₀ z) ≠ 0)
    (h2 : gram i₀ (G x₀ 0) ≠ 0) :
    ∀ᶠ x in 𝓝[R] x₀, gram i₀ (G x 0) ≠ 0 ∧
      ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x γ) z ≠ q) → gram i₀ (F x z) ≠ 0 := by
  have ho := isOpen_gram_ne_zero i₀
  have hx₀ : ∀ z, (x₀, z) ∈ R ×ˢ (univ : Set ℂ) := fun z => ⟨h.mem, mem_univ _⟩
  have h0 : ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, (0 : ℂ)), gram i₀ (G y.1 y.2) ≠ 0 :=
    ((hF.isSmoothNear_disc 0 (Metric.mem_ball_self hr0)).isSmoothWithin.continuousWithinAt
      (hx₀ 0)).eventually (ho.mem_nhds h2)
  have hinv : ∀ x ∈ R, IsAutomorphic (ι x) (fun γ => j γ x) (F x) → ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      gram i₀ (F x (moebius (ι x γ) z)) ≠ 0 → gram i₀ (F x z) ≠ 0 := fun x hx hF γ z hz hg => by
    obtain ⟨U, hU, hjU⟩ := hj x hx γ
    have h3 := (complete_smul_mul i₀ (F x (moebius (ι x γ) z)) hU one_ne_zero).1.2 hg
    rwa [one_smul, ← hjU z hz, hF γ z hz] at h3
  obtain ⟨M, hM, hMU, hxM⟩ := h.exists_isCompact
  have hloc : ∀ w ∈ M, ∀ᶠ y in 𝓝[R ×ˢ univ] (x₀, w),
      (∀ γ, moebius (ι y.1 γ) y.2 ≠ q) → gram i₀ (F y.1 y.2) ≠ 0 := fun w hw => by
    by_cases hwq : ∀ γ, moebius (ι x₀ γ) w ≠ q
    · exact (((hF.isSmoothNear w (hMU hw) hwq).isSmoothWithin.continuousWithinAt
        (hx₀ w)).eventually (ho.mem_nhds (h1 w (hMU hw) hwq))).mono fun _ h _ => h
    · push Not at hwq
      obtain ⟨γ, hγ⟩ := hwq
      have h3 : ContinuousAt (fun y : E × ℂ => (y.1, μ γ y.1 y.2 - q)) (x₀, w) :=
        continuousAt_fst.prodMk ((h.contDiffAt_moebius γ w (hMU hw)).continuousAt.sub_const q)
      have h4 : Tendsto (fun y : E × ℂ => (y.1, μ γ y.1 y.2 - q)) (𝓝[R ×ˢ univ] (x₀, w))
          (𝓝[R ×ˢ univ] (x₀, 0)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy =>
          ⟨hy.1, mem_univ _⟩⟩
        have h5 := h3.tendsto.mono_left (nhdsWithin_le_nhds (s := R ×ˢ univ))
        rwa [h.eq_moebius x₀ h.mem γ w (hMU hw), hγ, sub_self] at h5
      have h5 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, w),
          IsPolarSection (ι y.1) (fun γ => j γ y.1) q r n (F y.1) (G y.1) ∧
            y.2 ∈ upperHalfPlaneSet := by
        rw [nhdsWithin_prod_eq, nhdsWithin_univ]
        exact hF.eventually.prod_mk (isOpen_upperHalfPlaneSet.mem_nhds (hMU hw))
      have h6 : ∀ᶠ y : E × ℂ in 𝓝[R ×ˢ univ] (x₀, (0 : ℂ)), y.2 ∈ Metric.ball 0 r :=
        nhdsWithin_le_nhds (continuousAt_snd.eventually (Metric.ball_mem_nhds 0 hr0))
      filter_upwards [h4.eventually (h0.and h6), h5, self_mem_nhdsWithin] with y hy hyF hyR hyq
      have h7 := h.eq_moebius y.1 hyR.1 γ y.2 hyF.2
      have h8 : μ γ y.1 y.2 - q ≠ 0 := sub_ne_zero.2 (h7 ▸ hyq γ)
      refine hinv y.1 hyR.1 hyF.1.isAutomorphic γ y.2 hyF.2 ?_
      have h9 := hy.1
      rw [hyF.1.eq_smul _ hy.2 h8, add_sub_cancel, h7] at h9
      have h10 := (complete_smul_mul i₀ (F y.1 (moebius (ι y.1 γ) y.2))
        (one_mem (Matrix.specialUnitaryGroup (Fin N) ℂ)) (pow_ne_zero n h8)).1
      rw [one_mul, h7] at h10
      exact h10.1 h9
  have h3 : ∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ M, (∀ γ, moebius (ι x γ) w ≠ q) → gram i₀ (F x w) ≠ 0 := by
    have h5 := hM.eventually_forall_of_forall_eventually (x₀ := x₀) (P := fun x w => x ∈ R →
      (∀ γ, moebius (ι x γ) w ≠ q) → gram i₀ (F x w) ≠ 0) fun w hw =>
        (eventually_nhdsWithin_iff.1 (hloc w hw)).mono fun y hy hyR => hy ⟨hyR, mem_univ _⟩
    exact eventually_nhdsWithin_iff.2 (h5.mono fun x hx hxR w hw => hx w hw hxR)
  have h4 : ∀ᶠ x in 𝓝[R] x₀, gram i₀ (G x 0) ≠ 0 := by
    obtain ⟨δ, hδ, h5⟩ := eventually_prod_univ h0
    exact h5.mono fun x hx => hx 0 (Metric.mem_ball_self hδ)
  filter_upwards [h3, h4, hxM, hF.eventually, self_mem_nhdsWithin] with x hx hx0 hxM hxF hxR
  refine ⟨hx0, fun z hz hzq => ?_⟩
  obtain ⟨γ, hγ⟩ := hxM.2 z hz
  refine hinv x hxR hxF.isAutomorphic γ z hz (hx _ hγ fun δ hδ => hzq (δ * γ) ?_)
  rw [map_mul, moebius_mul _ _ hz, hδ]

end LaszloRoute

end
