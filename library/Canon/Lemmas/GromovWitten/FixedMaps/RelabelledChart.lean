/-
Relabellings of the moduli spaces of stable curves lift to charts.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ChartLifts
import Canon.Lemmas.GromovWitten.FixedMaps.Relabelling
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.NodeChart
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.IntegrationCycle
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Lift.Monodromy
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionAutomorphisms

/-!
# Relabellings lift to charts

The homeomorphism of `M̄_{g,n}` that permutes the numbers of the marked points lifts to orbifold
charts.  At a smooth curve it lifts because the relabelled curves are a family.  The curves with
nodes lie on hyperplanes of the chart, and lifts extend across these.

## Main results

* `GromovWitten.FixedMaps.exists_isLift_relabelHomeomorph`
-/

open Function Set Filter Topology Metric StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli IsBallFamily)

variable {g n n' d : ℕ}

/-- Relabelled curves have equally many automorphisms. -/
theorem card_automorphisms_relabelled {g' : ℕ} {C : StableNodalCurve g n}
    {D : StableNodalCurve g' n'} (σ : Fin n ≃ Fin n')
    (φ : RiemannSurface.Biholomorph C.carrier D.carrier)
    (hφ : Sym2.map φ.toEquiv '' C.nodePairs = D.nodePairs)
    (hm : ∀ x, D.mark (σ x) = φ.toEquiv (C.mark x)) :
    Nat.card (automorphisms D) = Nat.card (automorphisms C) := by
  have hD : IsPresented D C.nodePairs (C.mark ∘ σ.symm) :=
    ⟨φ, hφ, fun j => by rw [comp_apply, ← hm, σ.apply_symm_apply]⟩
  rw [natCard_automorphisms_eq_of_isPresented hD,
    natCard_automorphisms_eq_of_isPresented (isPresented_self C)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun τ => exists_congr fun a => ?_)
  rw [σ.symm.forall_congr_left]
  simp

/-- **The curves of a family with their marks permuted** are a family. -/
theorem exists_isBallFamily_relabelled (σ : Equiv.Perm (Fin n))
    {B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n} (h : IsBallFamily d B) :
    ∃ B' : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n, IsBallFamily d B' ∧
      ∀ b, Moduli.mk (B' b) = relabelHomeomorph g σ (.mk (B b)) := by
  obtain ⟨hnodes, E, i₁, i₂, i₃, i₄, π, s, i, hr, hπ, hsub, hK, hs, hi⟩ := h
  choose B' f hP hm hglue using fun b => exists_relabelled (B b) σ.symm
  refine ⟨B', ⟨fun b => ?_, E, i₁, i₂, i₃, i₄, π, fun j => s (σ.symm j),
    fun b => i b ∘ (f b).toEquiv.symm, hr, hπ, hsub, hK, fun j => hs _, fun b => ?_⟩,
    fun b => (relabelHomeomorph g σ).symm_apply_eq.1 (relabelMap_eq (hglue b))⟩
  · rw [← ncard_nodePairs, ← hP, ncard_image_of_injective _
      (Sym2.map.injective (f b).toEquiv.injective), ncard_nodePairs]
    exact hnodes b
  · obtain ⟨hid, hinj, hdinj, hrange, hmark⟩ := hi b
    refine ⟨hid.comp (f b).mdifferentiable_invFun, hinj.comp (f b).toEquiv.symm.injective,
      fun x => ?_, ((f b).toEquiv.symm.surjective.range_comp (i b)).trans hrange, fun j => ?_⟩
    · have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f b).toEquiv.symm x := (f b).mdifferentiable_invFun x
      change Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b ∘ (f b).toEquiv.symm) x)
      rw [mfderiv_comp x (hid _) h]
      exact (hdinj _).comp (injective_mfderiv_of_leftInverse ((f b).mdifferentiable_toFun _) h
        (.of_forall (f b).toEquiv.apply_symm_apply))
    · rw [hm]
      exact (congrArg (i b) ((f b).toEquiv.symm_apply_apply _)).trans (hmark _)

/-- Off independent hyperplanes that the group permutes, ball families of smooth curves centre at
every point of the domain. -/
def HasHyperplanes (c : OrbifoldChart d (Moduli g n)) : Prop :=
  ∃ (k : ℕ) (l : Fin k → (Fin d → ℂ) →L[ℂ] ℂ), Surjective (fun v i => l i v) ∧
    (∀ (γ : c.G) i, ∃ j, ∀ v, l i v = 0 → l j (c.act γ v) = 0) ∧
    ∀ v ∈ c.source, (∀ i, l i v ≠ 0) → ∃ r > (0 : ℝ),
      ∃ B : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n, IsBallFamily d B ∧
        ∀ b, Moduli.mk (B b) = c.toFun (v + (r : ℂ) • b.1)

/-- Every stable curve is the centre of a chart with hyperplanes. -/
theorem exists_chart_hasHyperplanes (hg : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ∃ c : OrbifoldChart (3 * g + n - 3) (Moduli g n), c.toFun 0 = Moduli.mk C ∧
      (∀ v ∈ c.source, ∀ C', Moduli.mk C' = c.toFun v →
        Nat.card (automorphisms C') = c.stabilizerCard v) ∧
      HasFamilies c ∧ LiftsFamilies c ∧ HasHyperplanes c := by
  obtain ⟨c, l, hc0, hcard, hfam, hlifts, hl, hperm, -, F, hN, w, -, hwd, hw⟩ :=
    exists_nodeChart hg C
  refine ⟨c, hc0, hcard, hfam, hlifts, _, l, hl, hperm, fun v hv hlv => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((c.isOpen_source.eventually_mem
    hv).and (eventually_all.2 fun k => (l k).continuous.continuousAt.eventually_ne (hlv k)))
  have hmem : ∀ b ∈ ball (0 : Fin (3 * g + n - 3) → ℂ) 1, v + (r : ℂ) • b ∈ ball v r :=
    fun b hb => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      exact mul_lt_of_lt_one_right hr (mem_ball_zero_iff.1 hb)
  have hF : F.IsSmoothingFamily fun b => w (v + (r : ℂ) • b) :=
    { analyticAt := analyticOnNhd_of_differentiableOn isOpen_ball (hwd.comp (by fun_prop)
        fun b hb => (hball _ (hmem b hb)).1)
      norm_lt := fun b hb => (hw _ (hball _ (hmem b hb)).1).1
      smoothed := fun b hb k h =>
        (hball _ (hmem b hb)).2 k (((hw _ (hball _ (hmem b hb)).1).2.2 k).2 h) }
  exact ⟨r, hr, _, F.isBallFamily_curve hF hN, fun b =>
    ((hw _ (hball _ (hmem b b.2)).1).2.1).symm⟩

/-- **Relabellings lift to charts**, at curves with nodes too. -/
theorem exists_isLift_relabelHomeomorph {c c' : OrbifoldChart d (Moduli g n)}
    (hcard : ∀ v ∈ c.source, ∀ C, Moduli.mk C = c.toFun v →
      Nat.card (automorphisms C) = c.stabilizerCard v)
    (hcard' : ∀ v ∈ c'.source, ∀ C, Moduli.mk C = c'.toFun v →
      Nat.card (automorphisms C) = c'.stabilizerCard v)
    (hc : HasHyperplanes c) (hc' : LiftsFamilies c') (σ : Equiv.Perm (Fin n))
    (h0 : c'.toFun 0 = relabelHomeomorph g σ (c.toFun 0)) :
    ∃ φ, c.IsLift c' (relabelHomeomorph g σ) φ := by
  obtain ⟨k, l, hl, hperm, hfam⟩ := hc
  suffices h : ∃ U ∈ 𝓝 0, ∃ φ, c'.IsLiftOn (relabelHomeomorph g σ ∘ c.toFun) U φ ∧ φ 0 = 0 by
    obtain ⟨U, hU, φ, hφ, hφ0⟩ := h
    exact ⟨φ, hφ0, (eventually_mem_nhds_iff.2 hU).mono fun _ =>
      hφ.differentiableOn.differentiableAt, mem_of_superset hU hφ.eqOn⟩
  refine OrbifoldChart.exists_isLiftOn_center (c := c.mapHomeomorph (relabelHomeomorph g σ))
    (c' := c') h0.symm (fun v hv w hw hvw => ?_) hl hperm ?_
  · obtain ⟨C, hC⟩ := exists_mk_eq (c.toFun v)
    obtain ⟨D, hD⟩ := exists_mk_eq (c'.toFun w)
    obtain ⟨φ, hφ, hm⟩ := (relabelModuli_mk_eq_iff rfl σ (C := C) (D := D)).1 (by
      rw [hC, hD]
      exact hvw)
    exact (hcard v hv C hC).symm.trans
      ((card_automorphisms_relabelled σ φ hφ hm).symm.trans (hcard' w hw D hD))
  · have hev : ∀ᶠ v in 𝓝 0, v ∈ c.source ∩ (relabelHomeomorph g σ ∘ c.toFun) ⁻¹' c'.target :=
      (((relabelHomeomorph g σ).continuous.comp_continuousOn c.continuousOn).isOpen_inter_preimage
        c.isOpen_source c'.isOpen_target).mem_nhds ⟨c.zero_mem, by
          rw [mem_preimage, comp_apply, ← h0]
          exact c'.center_mem_target⟩
    filter_upwards [hev] with v ⟨hv, w, hw, hwv⟩ hlv
    obtain ⟨r, hr, B, hB, hBv⟩ := hfam v hv hlv
    obtain ⟨B', hB', hBB'⟩ := exists_isBallFamily_relabelled σ hB
    obtain ⟨ρ, hρ, ψ, hψd, hψm, -, hψ⟩ := hc' B' hB' w hw (by
      rw [hwv, hBB', hBv]
      simp)
    let A : (Fin d → ℂ) → Fin d → ℂ := fun u => (r : ℂ)⁻¹ • (u - v)
    have hA : Differentiable ℂ A := by fun_prop
    refine ⟨A ⁻¹' (ball 0 ρ ∩ ball 0 1),
      ((isOpen_ball.inter isOpen_ball).preimage hA.continuous).mem_nhds (by simp [A, hρ]), ψ ∘ A,
      hψd.comp hA.differentiableOn fun u hu => hu.1, fun u hu => hψm hu.1, fun u hu => ?_⟩
    refine (hψ _ hu.2 hu.1).trans ?_
    rw [hBB', hBv]
    simp [A, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hr.ne')]
    rfl

end GromovWitten.FixedMaps
