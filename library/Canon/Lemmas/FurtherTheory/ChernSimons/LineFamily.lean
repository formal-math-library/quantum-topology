/-
Smooth unit vectors of the lines of invariant sections along families.
-/
import Canon.Lemmas.FurtherTheory.ChernSimons.TrivialisationChange
import Canon.Lemmas.FurtherTheory.ChernSimons.WessZuminoFamily

/-!
# The lines of invariant sections along smooth families

Along a smooth family of connections on a surface and of trivialisations over its boundary there
are smooth families of sections and of extensions of their boundary quotients, and the invariant
sections with value one at such a family depend smoothly on the parameters.

## Main results

* `FurtherTheory.BorderedField.exists_extension_family`: families of maps of the boundary to the
  group extend to the surface.
* `ChernSimons.UniversalData.exists_smooth_section`: the families of sections and extensions.
* `ChernSimons.UniversalData.exists_smooth_unit`: the unit vectors.
-/

open Bundle MulOpposite Manifold ChernSimons LieGroup
open FurtherTheory FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

/-- The phase `exp (2πi x)` depends smoothly on `x`. -/
theorem FurtherTheory.WessZuminoWitten.contDiff_phase : ContDiff ℝ ∞ phase := by
  have h : phase = fun x : ℝ => Complex.exp (2 * Real.pi * x * Complex.I) := funext fun x => by
    rw [phase, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    push_cast
    rw [div_one]
  rw [h]
  exact ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul contDiff_const).cexp

namespace FurtherTheory.BorderedField

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : BorderedField I G} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth family of maps of the boundary to the group that starts at the constant map one extends
to the surface. -/
theorem exists_extension_family {δ : V → W.circles.carrier → G}
    (hδ : ContMDiff (𝓘(ℝ, V).prod (𝓡 1)) I ∞ fun z : V × W.circles.carrier => δ z.1 z.2)
    (h0 : ∀ x, δ 0 x = 1) :
    ∃ Γ : V → W.carrier → G,
      ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ (fun z : V × W.carrier => Γ z.1 z.2) ∧
        ∀ v x, Γ v (W.incl x) = δ v x := by
  classical
  by_cases hS : Nonempty W.circles.carrier
  · obtain ⟨cs, hm, o, i, i', -, -, hj, hb, -⟩ :=
      W.isBoundary.exists_halfSpaceModel W.contMDiff_incl
    let _ := cs
    have := hm
    obtain ⟨N, r, hN, hjN, hr, hrj⟩ := exists_retraction_boundary hj hb.2.1.injective
      (fun x => (hb.2.2.1 ▸ Set.mem_range_self x : W.incl x ∈ (𝓡∂ 2).boundary W.carrier)) hb.2.2.2.1
    obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed W.IY (n := ⊤)
      (s := Nᶜ) (t := Set.range W.incl) hN.isClosed_compl
      (isCompact_range W.contMDiff_incl.continuous).isClosed
      (Set.disjoint_left.2 fun y hy ⟨x, hx⟩ => hy (hx ▸ hjN x))
    refine ⟨fun v y => if y ∈ N then δ (ρ y • v) (r y) else 1, ?_, fun v x => ?_⟩
    · rintro ⟨v, y⟩
      by_cases hy : y ∈ N
      · have hry : ContMDiffAt W.IY (𝓡 1) ∞ r y :=
          ((hr y hy).contMDiffAt (hN.mem_nhds hy)).comp y (i' y)
        have h1 : ContMDiffAt (𝓘(ℝ, V).prod W.IY) I ∞
            (fun z : V × W.carrier => δ (ρ z.2 • z.1) (r z.2)) (v, y) :=
          (hδ (ρ y • v, r y)).comp (v, y) (((ρ.contMDiff.contMDiffAt.comp (v, y)
            contMDiffAt_snd).smul contMDiffAt_fst).prodMk (hry.comp (v, y) contMDiffAt_snd))
        refine h1.congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.eventually (hN.mem_nhds hy)] with z hz
        exact if_pos hz
      · refine (contMDiffAt_const (c := (1 : G))).congr_of_eventuallyEq ?_
        filter_upwards [continuous_snd.continuousAt.eventually
          (hρ0.filter_mono (nhds_le_nhdsSet (Set.mem_compl hy)))] with z hz
        show (if z.2 ∈ N then δ (ρ z.2 • z.1) (r z.2) else 1) = 1
        rw [hz, zero_smul, h0, ite_self]
    · show (if W.incl x ∈ N then δ (ρ (W.incl x) • v) (r (W.incl x)) else 1) = δ v x
      rw [if_pos (hjN x), hrj, (hρ1.self_of_nhdsSet _ ⟨x, rfl⟩ : ρ (W.incl x) = 1), one_smul]
  · exact ⟨fun _ _ => 1, contMDiff_const, fun v x => absurd ⟨x⟩ hS⟩

end FurtherTheory.BorderedField

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SimplyConnectedSpace G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {W : BorderedField I G} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {η : V → W.bundle.connections I W.IQ W.isSmooth}
  {r : V → BoundarySection W}

omit [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G] [FiniteDimensional ℝ V] in
/-- Smooth families of sections and extensions of their boundary quotients exist. -/
theorem exists_smooth_section (h : IsSmoothFamily η r) :
    ∃ (q : ∀ v, Section (withData W (η v) (r v))) (Γ : ∀ v, (q v).Extension),
      ContMDiff (𝓘(ℝ, V).prod W.IY) W.IQ ∞ (fun z : V × W.carrier => @id W.bundle.E (q z.1 z.2)) ∧
      ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => (Γ z.1).1 z.2 := by
  obtain ⟨f, hf, hfp, hfi⟩ := exists_section_eq_boundarySection (withData W (η 0) (r 0))
  choose δ hδ using fun v x => W.bundle.exists_smul_eq
    (((r v).2.2 x).trans (hfp (W.incl x)).symm)
  have hδs : ContMDiff (𝓘(ℝ, V).prod (𝓡 1)) I ∞ fun z : V × W.circles.carrier => δ z.1 z.2 :=
    W.isSmooth.contMDiff_of_smul_eq h.2 (hf.comp (W.contMDiff_incl.comp contMDiff_snd))
      fun z => hδ z.1 z.2
  obtain ⟨Γ, hΓ, hΓi⟩ := exists_extension_family hδs fun x =>
    W.bundle.eq_one_of_smul_eq ((hδ 0 x).trans (hfi x))
  exact ⟨fun v => ⟨f, hf, hfp, δ v, fun x => (hδ v x).symm⟩,
    fun v => ⟨Γ v, hΓ.comp (contMDiff_const.prodMk contMDiff_id), funext (hΓi v)⟩,
    hf.comp contMDiff_snd, hΓ⟩

/-- Along a smooth family of connections and trivialisations there are unit vectors that depend
smoothly on the parameters. -/
theorem exists_smooth_unit (h : IsSmoothFamily η r) :
    ∃ x : ∀ v, InvariantLine (withData W (η v) (r v)) D.form, (∀ v, ‖x v‖ = 1) ∧
      InvariantLine.IsSmoothFamily x := by
  obtain ⟨q₀, Γ₀, hq₀, hΓ₀⟩ := exists_smooth_section h
  choose x hx using fun v => D.exists_value_eq_one (Γ₀ v)
  refine ⟨x, fun v => by rw [← norm_value (x v) (Γ₀ v), hx, norm_one], fun q Γ hq hΓ => ?_⟩
  choose g hg using fun v y => W.bundle.exists_smul_eq
    (((q₀ v).proj_toFun y).trans ((q v).proj_toFun y).symm)
  have hgs : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => g z.1 z.2 :=
    W.isSmooth.contMDiff_of_smul_eq hq₀ hq fun z => hg z.1 z.2
  have hgv : ∀ v, ContMDiff W.IY I ∞ (g v) := fun v =>
    hgs.comp (contMDiff_const.prodMk contMDiff_id)
  choose Γ' hΓ' using fun v => Section.exists_extension_mul (q := q₀ v) (q' := q v) (hgv v)
    (fun y => (hg v y).symm) (Γ₀ v)
  have hΓs : ContMDiff (𝓘(ℝ, V).prod W.IY) I ∞ fun z : V × W.carrier => (Γ' z.1).1 z.2 :=
    (hΓ₀.mul hgs).congr fun z => congrFun (hΓ' z.1) z.2
  obtain ⟨i⟩ := W.nonempty_index
  obtain ⟨t, ht, htκ⟩ := exists_contDiff_phase D.form hΓs hΓ fun v x =>
    congrFun ((Γ' v).2.2.trans (Γ v).2.2.symm) x
  have hval : ∀ v, (x v).value (q v) (Γ v) = phase (t v) * (phase (-chainIntegral W.IY
      (gaugeForm D.form (pullback W.IY I (Γ₀ v).1 (leftMaurerCartan I)) (g v)) i.surface.chain) *
        phase (chainIntegral W.IY (gaugeForm D.form (q₀ v).form (g v)) i.surface.chain)) := by
    intro v
    refine (htκ v _ ((x v).eval (q v)) (Γ' v) (Γ v) rfl rfl).trans (congrArg (_ * ·) ?_)
    refine (value_mul (x v) (hgv v) (fun y => (hg v y).symm) (hΓ' v) i.surface).trans ?_
    rw [hx, one_mul]
  simp_rw [hval]
  exact (contDiff_phase.comp ht).mul ((contDiff_phase.comp
    (contDiff_chainIntegral_maurerCartan D.form hΓ₀ hgs _).neg).mul
      (contDiff_phase.comp (contDiff_chainIntegral_section D.form h hq₀ hgs _)))

end ChernSimons.UniversalData
