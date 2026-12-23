/-
Lifts to prequantum line bundles where the moduli space has reducible classes.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.BundleIso
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.PhaseFunctions
import Canon.Lemmas.FurtherTheory.Faithful.Relator.Moduli

/-!
# Lifts over a moduli space with reducible classes

## Main results

* `FurtherTheory.Faithful.isParallelOn_extendMap`: local lifts over the irreducible locus preserve
  parallel transport.
* `FurtherTheory.Faithful.HasPhaseFunctions.nonempty_bundleIso`: the lifts of symplectomorphisms
  that extend to the reducible classes.
-/

open FlatConnection Filter QuantumRep.SUn Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q Q' : QuantumModuli g n d}
  {f : centralHolonomyVariety g _ (specialUnitaryCentre n d) →
    centralHolonomyVariety g _ (specialUnitaryCentre n d)}

attribute [local instance] irrAction

open scoped Classical in
/-- The map of the circle bundles given over the irreducible locus by a local lift; elsewhere any
point of the fibre over the same class. -/
def extendMap (Q Q' : QuantumModuli g n d) (σ : irreducibleModuli g n d → IrrTotal Q)
    (τ : irreducibleModuli g n d → IrrTotal Q') (p : Q.Total) : Q'.Total :=
  if hp : Q.proj p ∈ irreducibleModuli g n d then (liftMap Q.projIrr σ τ ⟨p, hp⟩).1
  else Function.surjInv Q'.isQuotientMap_proj.surjective (Q.proj p)

theorem extendMap_coe (σ : irreducibleModuli g n d → IrrTotal Q)
    (τ : irreducibleModuli g n d → IrrTotal Q') (p : IrrTotal Q) :
    extendMap Q Q' σ τ p.1 = (liftMap Q.projIrr σ τ p).1 :=
  dif_pos p.2

/-- **Local lifts over the irreducible locus preserve parallel transport.** -/
theorem isParallelOn_extendMap {φ : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d}
    (hf : ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ))
    {ψ : irreducibleModuli g n d → irreducibleModuli g n d} (hψ : ∀ m, (ψ m).1 = φ m.1)
    {σ : irreducibleModuli g n d → IrrTotal Q} {τ : irreducibleModuli g n d → IrrTotal Q'}
    {U : Set (irreducibleModuli g n d)} (hU : IsOpen U)
    (hp : letI := Q.charted; ∀ x ∈ U, IsLiftPair (EuclideanSpace ℝ (Fin (moduliDim g n))) Q.projIrr
      Q.θ Q'.projIrr Q'.θ ψ σ τ x) :
    IsParallelOn Q Q' f φ (Subtype.val '' U) (extendMap Q Q' σ τ) := by
  let := Q.charted
  have := Q.isManifold
  have h : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : IrrTotal Q) => Circle.exp t • p) Q.projIrr Q.θ :=
    isCircleConnection Q.toPrequantumModuli
  have h' := isCircleConnection_of_charted Q Q'
  have hmem : ∀ p : Q.Total, Q.proj p ∈ Subtype.val '' U → ∃ q : IrrTotal Q,
      q.1 = p ∧ Q.projIrr q ∈ U ∧ ∃ c : Circle, c • σ (Q.projIrr q) = q := by
    rintro p ⟨x, hx, hxp⟩
    obtain ⟨q, rfl⟩ : ∃ q : IrrTotal Q, q.1 = p := ⟨⟨p, hxp ▸ x.2⟩, rfl⟩
    obtain rfl : Q.projIrr q = x := Subtype.ext hxp.symm
    exact ⟨q, rfl, hx, (h.proj_eq_iff_smul _ _).1 (hp _ hx).proj_section.self_of_nhds⟩
  have hπ : Continuous Q.projIrr := h.contMDiff_proj.continuous
  refine ⟨fun p hpU => ?_, fun c p hpU => ?_, fun p hpU => ?_, fun γ c c' hc hc' t ht => ?_⟩
  · obtain ⟨q, rfl, hq, -⟩ := hmem p hpU
    have hval : IsOpenEmbedding (Subtype.val : IrrTotal Q → Q.Total) :=
      (isOpen_irreducibleModuli.preimage Q.isQuotientMap_proj.continuous).isOpenEmbedding_subtypeVal
    have h1 : ContinuousOn (fun p : IrrTotal Q => (σ (Q.projIrr p)).1) (Q.projIrr ⁻¹' U) :=
      fun p hp' => (continuous_subtype_val.continuousAt.comp
        ((hp _ hp').contMDiffAt_section.continuousAt.comp hπ.continuousAt)).continuousWithinAt
    have h2 : ContinuousOn (fun p : IrrTotal Q => (τ (Q.projIrr p)).1) (Q.projIrr ⁻¹' U) :=
      fun p hp' => (continuous_subtype_val.continuousAt.comp
        ((hp _ hp').contMDiffAt_lift.continuousAt.comp hπ.continuousAt)).continuousWithinAt
    have h3 := (ContinuousOn.circlePhase Q.proj_eq_iff Q.free h1
      continuous_subtype_val.continuousOn fun p hp' => congrArg Subtype.val
        (hp _ hp').proj_section.self_of_nhds).smul h2
    refine (hval.continuousAt_iff.1 ((h3.continuousAt ((hU.preimage hπ).mem_nhds hq)).congr
      ?_)).continuousWithinAt
    filter_upwards [(hU.preimage hπ).mem_nhds hq] with p hp'
    obtain ⟨c, hc⟩ := (h.proj_eq_iff_smul _ _).1 (hp _ hp').proj_section.self_of_nhds
    have h4 : circlePhase (σ (Q.projIrr p)).1 p.1 = c :=
      circle_eq_of_smul_eq Q.free (p := (σ (Q.projIrr p)).1)
        ((circlePhase_smul ⟨c, congrArg Subtype.val hc⟩).trans (congrArg Subtype.val hc).symm)
    have h5 := (hp _ hp').liftMap_smul h c
    rw [hc] at h5
    show circlePhase (σ (Q.projIrr p)).1 p.1 • (τ (Q.projIrr p)).1 = extendMap Q Q' σ τ p.1
    rw [h4, extendMap_coe, h5]
    rfl
  · obtain ⟨q, rfl, hq, c', hc'⟩ := hmem p hpU
    have h1 := (hp _ hq).liftMap_smul h
    rw [show c • q.1 = (c • q).1 from rfl, extendMap_coe, extendMap_coe, ← hc', ← mul_smul, h1, h1,
      mul_smul]
    rfl
  · obtain ⟨q, rfl, hq, c', hc'⟩ := hmem p hpU
    have h1 := (hp _ hq).liftMap_smul h c'
    rw [hc'] at h1
    have h2 := congrArg Subtype.val ((h'.proj_smul c' _).trans (hp _ hq).proj_lift.self_of_nhds)
    rw [extendMap_coe, h1]
    exact h2.trans (hψ _)
  · obtain ⟨q, hq⟩ := hc.exists_curve ht.2
    have h1 : ∀ s, Q'.proj (c' s) = φ (Q.proj (c s)) := fun s => by
      rw [hc.proj_eq, hf, hc'.proj_eq]
    obtain ⟨q', hq'⟩ := hc'.exists_curve (t := t) (by
      rw [h1, ← hψ ⟨_, ht.2⟩]
      exact (ψ _).2)
    have ht' : Q.projIrr (q t) ∈ U := by
      obtain ⟨x, hx, hxp⟩ := ht.1
      rwa [show Q.projIrr (q t) = x from Subtype.ext
        ((congrArg Q.proj hq.self_of_nhds.1).trans hxp.symm)]
    obtain ⟨a, k, hak⟩ := IsLiftPair.exists_angles_of_isHorizontalAt h h' (by simp) (φ := ψ)
      (σ := σ) (τ := τ) (Γ := fun s => Q.projIrr (q s)) (t := t)
      (eventually_of_mem (hU.mem_nhds ht') hp)
      (hq.mono fun s hs => hs.2) (hq'.mono fun s hs => hs.2) (Eventually.of_forall fun s => rfl) (by
        filter_upwards [hq, hq'] with s hs hs'
        refine Subtype.ext ?_
        rw [hψ]
        show Q'.proj (q' s).1 = φ (Q.proj (q s).1)
        rw [hs.1, hs'.1, h1])
    refine ⟨(Circle.exp k)⁻¹, ?_⟩
    filter_upwards [hak, hq, hq', (hπ.continuousAt.comp hq.self_of_nhds.2.1.continuousAt).eventually
      (hU.mem_nhds ht')] with s hs h2 h3 h4
    have h5 := (hp (Q.projIrr (q s)) h4).liftMap_smul h (Circle.exp (a s))
    have h6 : Circle.exp k • Circle.exp (a s) • τ (Q.projIrr (q s)) = q' s := by
      rw [← mul_smul, ← Circle.exp_add, hs.2]
    rw [hs.1] at h5
    rw [← h2.1, ← h3.1, extendMap_coe, ← h6, h5]
    exact (inv_smul_smul (Circle.exp k) (Circle.exp (a s) • τ (Q.projIrr (q s))).1).symm

/-- **Lifts of symplectomorphisms over a moduli space with reducible classes.**  A homeomorphism of
the moduli space that comes from a map of representations and is a symplectomorphism of the
irreducible locus is covered by an isomorphism between any two prequantum line bundles with their
connections. -/
theorem HasPhaseFunctions.nonempty_bundleIso (h : HasPhaseFunctions g n d)
    (Q' : QuantumModuli g n d)
    (hfs : ∀ γ, IsSmoothCurve γ → IsSmoothCurve fun t => f (γ t))
    (φ : SpecialUnitaryModuli g n d ≃ SpecialUnitaryModuli g n d) (hφ : Continuous φ)
    (hf : ∀ ρ, φ (Quotient.mk'' ρ) = Quotient.mk'' (f ρ))
    (ψ : irreducibleModuli g n d ≃ irreducibleModuli g n d) (hψφ : ∀ m, (ψ m).1 = φ m.1)
    (hψ : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ ψ)
    (hψ' : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ∞ ψ.symm)
    (hψΩ : letI := Q.charted; ∀ m (v w : EuclideanSpace ℝ (Fin (moduliDim g n))),
      Q.form (ψ m) (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ψ m v)
        (mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n)) ψ m w) = Q.form m v w)
    {R : SpecialUnitaryModuli g n d → SpecialUnitaryModuli g n d → Prop} (hR : ∀ m, R m (φ m)) :
    Nonempty (BundleIso Q Q' R) := by
  let _ := Q.charted
  have := Q.isManifold
  have := t2Space_moduli (g := g) (n := n) (d := d)
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have := h.locallyConnectedSpace
  have hc : IsCircleConnection (E := EuclideanSpace ℝ (Fin (moduliDim g n)))
      (fun (t : ℝ) (p : IrrTotal Q) => Circle.exp t • p) Q.projIrr Q.θ :=
    isCircleConnection Q.toPrequantumModuli
  have hc' := isCircleConnection_of_charted Q Q'
  -- local lifts over the irreducible locus
  have hloc : ∀ m : irreducibleModuli g n d, ∃ (σ : irreducibleModuli g n d → IrrTotal Q)
      (τ : irreducibleModuli g n d → IrrTotal Q'), ∀ᶠ x in 𝓝 m, IsLiftPair
        (EuclideanSpace ℝ (Fin (moduliDim g n))) Q.projIrr Q.θ Q'.projIrr Q'.θ ψ σ τ x :=
    exists_isLiftPair hc hc' (surjective_projIrr Q) (surjective_projIrr Q') (Ω := Q.form)
      Q.curvature (hasCurvatureForm_of_charted Q Q') hψ hψΩ
  choose σ τ hστ using hloc
  choose U hU hUo hmU using fun m => eventually_nhds_iff.1 (hστ m)
  have hV : ∀ m, IsParallelOn Q Q' f φ (Subtype.val '' U m) (extendMap Q Q' (σ m) (τ m)) := fun m =>
    isParallelOn_extendMap hf hψφ (hUo m) (hU m)
  have hVm : ∀ m : irreducibleModuli g n d, Subtype.val '' U m ∈ 𝓝 m.1 := fun m =>
    (isOpen_irreducibleModuli.isOpenMap_subtype_val _ (hUo m)).mem_nhds ⟨m, hmU m, rfl⟩
  -- local lifts near every class, glued
  choose O Ψ hO hmO hΨ using h.exists_isParallelOn hfs hφ hf fun m hm =>
    ⟨_, _, hVm ⟨m, hm⟩, hV ⟨m, hm⟩⟩
  obtain ⟨Φ, h1, h2, h3⟩ := exists_glued_lift (isFlatAcyclic_moduli Q.two_le_genus Q.rank_pos)
    Q.isQuotientMap_proj.surjective Q'.isQuotientMap_proj.surjective Q.proj_eq_iff Q'.proj_eq_iff
    Q.free Q'.free hO hmO (fun m => (hΨ m).map_smul)
    (fun m => (hΨ m).proj_eq) fun m m' x hx => h.exists_smul hfs (hΨ m) (hΨ m')
      ((hO m).mem_nhds hx.1) ((hO m').mem_nhds hx.2)
  have hΦ : IsParallelOn Q Q' f φ univ Φ := isParallelOn_of_forall_exists fun m _ => by
    obtain ⟨k, hk⟩ := h3 m
    exact ⟨_, Ψ m, k, inter_mem hk ((hO m).mem_nhds (hmO m)), (hΨ m).mono inter_subset_right,
      fun p hp => hp.1 p rfl⟩
  have hΦc : Continuous Φ := by simpa [continuousOn_univ] using hΦ.continuousOn
  have hb : Function.Bijective Φ := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨c, rfl⟩ := (Q.proj_eq_iff p q).1 (φ.injective (by rw [← h2, ← h2, hpq]))
      rw [h1] at hpq
      rw [Q'.free c _ hpq.symm, one_smul]
    · obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective (φ.symm (Q'.proj q))
      obtain ⟨c, hc⟩ := (Q'.proj_eq_iff (Φ p) q).1 (by rw [h2, hp, φ.apply_symm_apply])
      exact ⟨c • p, by rw [h1, hc]⟩
  -- the restriction to the irreducible locus
  let Φ' : IrrTotal Q → IrrTotal Q' := fun p => ⟨Φ p.1, by
    rw [h2, ← hψφ ⟨_, p.2⟩]
    exact (ψ _).2⟩
  have hb' : Function.Bijective Φ' := by
    refine ⟨fun p q hpq => Subtype.ext (hb.1 (congrArg Subtype.val hpq)), fun q => ?_⟩
    obtain ⟨p, hp⟩ := hb.2 q.1
    have h4 : Q.proj p = (ψ.symm (Q'.projIrr q)).1 := φ.injective (by
      rw [← hψφ, ψ.apply_symm_apply, ← h2, hp]
      rfl)
    exact ⟨⟨p, h4 ▸ (ψ.symm _).2⟩, Subtype.ext hp⟩
  have hcomm : ∀ (c : Circle) p, Φ' (c • p) = c • Φ' p := fun c p => Subtype.ext (h1 c p.1)
  have hlift : ∀ m, ∃ (σ : irreducibleModuli g n d → IrrTotal Q)
      (τ : irreducibleModuli g n d → IrrTotal Q'), ∀ᶠ x in 𝓝 m, IsLiftPair
        (EuclideanSpace ℝ (Fin (moduliDim g n))) Q.projIrr Q.θ Q'.projIrr Q'.θ ψ σ τ x ∧
          Φ' (σ x) = τ x := by
    intro m
    obtain ⟨k, hk⟩ := h.exists_smul hfs hΦ (hV m) univ_mem (hVm m)
    refine ⟨σ m, fun x => k • τ m x, ?_⟩
    filter_upwards [continuous_subtype_val.continuousAt.eventually hk, hστ m] with x hx hx'
    refine ⟨hx'.smul hc' k, Subtype.ext ?_⟩
    have h4 := hx'.liftMap_smul hc 1
    rw [one_smul, one_smul] at h4
    rw [show (Φ' (σ m x)).1 = Φ (σ m x).1 from rfl,
      hx _ (congrArg Subtype.val hx'.proj_section.self_of_nhds), extendMap_coe, h4]
    rfl
  obtain ⟨h4, h5⟩ := contMDiff_of_isLiftPair hc hc' (by simp) hcomm hlift
  exact ⟨{
    toHomeomorph := hΦc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Φ hb)
    map_smul := h1
    rel_proj := fun p => (congrArg (R (Q.proj p)) (h2 p)).mpr (hR _)
    restrict := Equiv.ofBijective Φ' hb'
    restrict_apply := fun p => rfl
    contMDiff_restrict := h4
    contMDiff_restrict_symm := contMDiff_inverse_of_isLiftPair hc hc' (by simp) hcomm hlift hψ'
      ψ.apply_symm_apply (Equiv.ofBijective Φ' hb').symm_apply_apply
    map_θ := h5 }⟩

end FurtherTheory.Faithful
