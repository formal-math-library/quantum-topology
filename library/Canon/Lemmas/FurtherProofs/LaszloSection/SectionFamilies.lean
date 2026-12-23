/-
Families of sections over open sets of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.LocalFrame
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeCharts
import Canon.Lemmas.FurtherProofs.LaszloSection.Comparison

/-!
# Families of sections over open sets of the moduli space

## Main results

* `FurtherProofs.LaszloSection.IsSectionFamilyOn.differentiableAt`: they are differentiable in the
  parameter over reducible classes too.
* `FurtherProofs.LaszloSection.isSectionFamilyOn_of_forall`: they may be given near every class,
  up to smooth functions of the parameter.
* `FurtherProofs.LaszloSection.IsSectionFamilyOn.mem_globalSections`,
  `FurtherProofs.LaszloSection.IsSectionFamilyOn.hasContinuousExtension`: families over the whole
  moduli space.
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Filter Set Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {Q : QuantumModuli g N 0}
  {k : ℕ+} {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ t, IsTeichmullerPoint (h t)}
  {U V : Set T} {O O' : Set (SpecialUnitaryModuli g N 0)} {F : T → Q.Total → ℂ}

/-- Families of sections over smaller sets. -/
theorem IsSectionFamilyOn.mono (hF : IsSectionFamilyOn Q k h hh U O F) (hV : V ⊆ U) (hO : O' ⊆ O) :
    IsSectionFamilyOn Q k h hh V O' F :=
  ⟨hF.1.mono (prod_mono hV (preimage_mono hO)), fun t ht c p hp => hF.2 t (hV ht) c p (hO hp),
    fun t ht p hp => hF.3 t (hV ht) p (hO hp), fun t ht p hp => hF.4 t (hV ht) p (hO hp),
    hF.5.mono (prod_mono hV (preimage_mono hO))⟩

omit [NormedSpace ℝ T] in
/-- Points over an open set of the moduli space. -/
theorem prod_preimage_mem_nhds (hU : IsOpen U) (hO : IsOpen O) {t : T} (ht : t ∈ U) {p : Q.Total}
    (hp : Q.proj p ∈ O) : U ×ˢ (Q.proj ⁻¹' O) ∈ 𝓝 (t, p) :=
  prod_mem_nhds (hU.mem_nhds ht)
    ((hO.preimage Q.isQuotientMap_proj.continuous).mem_nhds hp)

/-- A family of sections is smooth in the parameter over the irreducible locus. -/
theorem IsSectionFamilyOn.contDiffAt (hF : IsSectionFamilyOn Q k h hh U O F) {t : T} (ht : t ∈ U)
    {p : IrrTotal Q} (hp : Q.proj p.1 ∈ O) : ContDiffAt ℝ ∞ (fun t => F t p.1) t :=
  ((hF.contMDiffAt t ht p hp).comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt

/-- The sections of a family are smooth over the irreducible locus. -/
theorem IsSectionFamilyOn.contMDiffAt_right (hF : IsSectionFamilyOn Q k h hh U O F) {t : T}
    (ht : t ∈ U) {p : IrrTotal Q} (hp : Q.proj p.1 ∈ O) :
    ContMDiffAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : IrrTotal Q => F t q.1) p :=
  (hF.contMDiffAt t ht p hp).comp p (contMDiffAt_const.prodMk contMDiffAt_id)

/-- A family of sections is differentiable in the parameter at every point. -/
theorem IsSectionFamilyOn.differentiableAt (hF : IsSectionFamilyOn Q k h hh U O F) (hU : IsOpen U)
    (hO : IsOpen O) {t : T} (ht : t ∈ U) {p : Q.Total} (hp : Q.proj p ∈ O) :
    DifferentiableAt ℝ (fun t => F t p) t := by
  have hirr : Dense (irreducibleModuli g N 0) :=
    (LaszloCone.hasConeCharts Q.two_le_genus Q.rank_pos).dense
  let l : Filter (IrrTotal Q) := comap Subtype.val (𝓝 p)
  have : l.NeBot := mem_closure_iff_comap_neBot.1
    (((isOpenQuotientMap_proj Q).dense_preimage_iff.2 hirr) p)
  have hl' : Tendsto (fun q : IrrTotal Q => q.1) l (𝓝 p) := tendsto_comap
  have hsw : Tendsto (fun q : IrrTotal Q × T => (q.2, q.1.1)) (l ×ˢ 𝓝 t) (𝓝 (t, p)) :=
    tendsto_snd.prodMk_nhds (hl'.comp tendsto_fst)
  have h1 : ContinuousAt (fun q : T × Q.Total => fderiv ℝ (fun t => F t q.2) q.1) (t, p) :=
    hF.5.continuousAt (prod_preimage_mem_nhds hU hO ht hp)
  refine (hasFDerivAt_of_tendstoUniformlyOnFilter (l := l) (f := fun q t => F t q.1)
    (f' := fun q t => fderiv ℝ (fun t => F t q.1) t) (g' := fun t => fderiv ℝ (fun t => F t p) t)
    ?_ ?_ ?_).differentiableAt
  · exact (((h1.comp (f := fun t => (t, p)) (Continuous.prodMk_left p).continuousAt).tendsto.comp
      tendsto_snd).prodMk_nhds (h1.tendsto.comp hsw)).mono_right (nhds_le_uniformity _)
  · filter_upwards [hsw.eventually (prod_preimage_mem_nhds hU hO ht hp)] with q hq
    exact ((hF.contDiffAt hq.1 hq.2).differentiableAt (by simp)).hasFDerivAt
  · filter_upwards [hU.mem_nhds ht] with y hy
    exact (hF.1.continuousAt (prod_preimage_mem_nhds hU hO hy hp)).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds hl')

/-- A function that is near every class a smooth multiple of a family of sections is one. -/
theorem isSectionFamilyOn_of_forall (hU : IsOpen U) (hF : ∀ x ∈ O, ∃ O' F', ∃ a : T → ℂ,
    IsOpen O' ∧ x ∈ O' ∧ IsSectionFamilyOn Q k h hh U O' F' ∧ (∀ t ∈ U, ContDiffAt ℝ ∞ a t) ∧
      ∀ t ∈ U, ∀ p, Q.proj p ∈ O' → F t p = a t * F' t p) : IsSectionFamilyOn Q k h hh U O F := by
  have hπ (c : Circle) (p : Q.Total) : Q.proj (c • p) = Q.proj p :=
    ((Q.proj_eq_iff p _).2 ⟨c, rfl⟩).symm
  refine ⟨fun ⟨t, p⟩ ⟨ht, hp⟩ => ?_, fun t ht c p hp => ?_, fun t ht p hp => ?_,
    fun t ht p hp v w hvw => ?_, fun ⟨t, p⟩ ⟨ht, hp⟩ => ?_⟩ <;>
    obtain ⟨O', F', a, hO', hx, hF', ha, he⟩ := hF _ hp
  · refine ContinuousAt.continuousWithinAt ((((ha t ht).continuousAt.comp_of_eq continuousAt_fst
      rfl).mul (hF'.1.continuousAt (prod_preimage_mem_nhds hU hO' ht hx))).congr ?_)
    filter_upwards [prod_preimage_mem_nhds hU hO' ht hx] with q hq
    exact (he _ hq.1 _ hq.2).symm
  · rw [he t ht _ (by rwa [hπ]), he t ht p hx, mul_assoc, hF'.smul_mul t ht c p hx]
  · have h1 : ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g N + 1))) 𝓘(ℝ, ℂ) ∞
        (fun q : T × IrrTotal Q => a q.1) (t, p) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, T)) (g := a) (f := Prod.fst) (t, p) (ha t ht).contMDiffAt
        contMDiffAt_fst
    refine ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contDiffAt.contMDiffAt.comp (t, p)
      (h1.prodMk_space (hF'.contMDiffAt t ht p hx))).congr_of_eventuallyEq ?_
    filter_upwards [(Continuous.prodMap continuous_id continuous_subtype_val).continuousAt
      (prod_preimage_mem_nhds hU hO' ht hx)] with q hq
    exact he _ hq.1 _ hq.2
  · have h1 : (fun q : IrrTotal Q => F t q.1) =ᶠ[𝓝 p] fun q => a t * F' t q.1 := by
      filter_upwards [((hO'.preimage Q.isQuotientMap_proj.continuous).preimage
        continuous_subtype_val).mem_nhds hx] with q hq
      exact he t ht _ hq
    have h2 : MDifferentiableAt (𝓡 (moduliDim g N + 1)) 𝓘(ℝ, ℂ)
        (fun q : IrrTotal Q => F' t q.1) p :=
      (hF'.contMDiffAt_right ht hx).mdifferentiableAt (by simp)
    have h3 (v) : covDeriv (𝓡 (moduliDim g N + 1)) Q.θ k (fun q => F t q.1) p v =
        a t * covDeriv (𝓡 (moduliDim g N + 1)) Q.θ k (fun q => F' t q.1) p v :=
      (Disproofs.covDeriv_congr Q.θ h1 _ v).trans (covDeriv_const_mul Q.θ _ _ h2 v)
    rw [h3, h3, hF'.isHolomorphicAt t ht p hx v w hvw, mul_left_comm]
  · have h1 := prod_preimage_mem_nhds hU hO' ht hx
    have h2 : ContinuousAt (fun q : T × Q.Total => a q.1 • fderiv ℝ (fun t => F' t q.2) q.1 +
        F' q.1 q.2 • fderiv ℝ a q.1) (t, p) :=
      (((ha t ht).continuousAt.comp_of_eq continuousAt_fst rfl).smul (hF'.5.continuousAt h1)).add
        ((hF'.1.continuousAt h1).smul ((((ha t ht).fderiv_right (m := 0)
          (by simp)).continuousAt).comp_of_eq continuousAt_fst rfl))
    refine ContinuousAt.continuousWithinAt (h2.congr ?_)
    filter_upwards [h1] with q hq
    have h3 : (fun t => F t q.2) =ᶠ[𝓝 q.1] fun t => a t * F' t q.2 := by
      filter_upwards [hU.mem_nhds hq.1] with s hs
      exact he s hs _ hq.2
    rw [h3.fderiv_eq, fderiv_fun_mul ((ha _ hq.1).differentiableAt (by simp))
      (hF'.differentiableAt hU hO' hq.1 hq.2)]

/-- Families of sections over the whole moduli space consist of global sections. -/
theorem IsSectionFamilyOn.mem_globalSections (hF : IsSectionFamilyOn Q k h hh U univ F) {t : T}
    (hU : IsOpen U) (ht : t ∈ U) : F t ∈ Q.globalSections k (h t) (hh t) := by
  have hc : Continuous (F t) := continuous_iff_continuousAt.2 fun p =>
    (hF.1.continuousAt (prod_preimage_mem_nhds hU isOpen_univ ht (mem_univ _))).comp
      (f := fun p => (t, p)) (Continuous.prodMk_right t).continuousAt
  refine ⟨hc, ⟨fun p => ?_, fun c p q hpq => ?_⟩, fun p => hF.isHolomorphicAt t ht p (mem_univ _),
    F t, hc, fun p => rfl⟩
  · exact hF.contMDiffAt_right ht (mem_univ _)
  · change F t q.1 * _ = F t p.1
    rw [← hpq, hF.smul_mul t ht c p (mem_univ _)]

/-- The derivatives of a family of sections in the parameter extend continuously. -/
theorem IsSectionFamilyOn.hasContinuousExtension (hF : IsSectionFamilyOn Q k h hh U univ F) {t : T}
    (hU : IsOpen U) (ht : t ∈ U) (e : T) : HasContinuousExtension (fun p : IrrTotal Q => p.1)
      fun p => deriv (fun τ : ℝ => F (t + τ • e) p.1) 0 := by
  refine ⟨fun p => fderiv ℝ (fun t => F t p) t e, continuous_iff_continuousAt.2 fun p => ?_,
    fun p => ?_⟩
  · exact ((hF.5.continuousAt (prod_preimage_mem_nhds hU isOpen_univ ht (mem_univ _))).comp
      (f := fun p => (t, p)) (Continuous.prodMk_right t).continuousAt).clm_apply continuousAt_const
  · exact ((hF.contDiffAt ht (mem_univ _)).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt
      e |>.deriv.symm

end FurtherProofs.LaszloSection
