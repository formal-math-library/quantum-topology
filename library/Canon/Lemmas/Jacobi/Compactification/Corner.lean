/-
Corner parametrisations of the compactified configurations on a knot.
-/
import Canon.Lemmas.Jacobi.Compactification.Clusters
import Canon.Lemmas.Jacobi.Compactification.Slice

/-!
# Corners of the compactification

Positive scales give configurations and the configurations near a limit have positive scales, the
coordinates being inverse to one another; by continuity the closure is near the limit the image of
the quadrant.

## Main results

* `Jacobi.Compactification.Clusters.exists_slice`
* `Jacobi.Compactification.exists_cornerSlice`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Topology ContDiff Classical

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {t s : ℕ} {γ : ℝ → Space} {z₀ : BlowupSpace t s}

attribute [local instance] ConeChart.fintype

namespace Clusters

variable (K : Clusters γ z₀)

/-- Positive scales give configurations with the given coordinates. -/
theorem isBlowupPoint_param {u : K.Coord → ℝ} (hu : u ∈ K.domain)
    (hup : ∀ j ∈ K.boundary, 0 < u j) :
    IsBlowupPoint γ (K.param u) ∧ K.read (K.param u) = u := by
  have hch := fun r : {r // r ∈ bigSet K.anc} =>
    (K.cone r).of_pos _ (K.restrict_mem (K.domain_subDomain hu) r)
      fun j hj => hup (Sum.inr ⟨r, some j⟩) hj
  have hXF : ∀ (r : {r // r ∈ bigSet K.anc}), ∀ i ∈ clusterSet K.anc r.1, K.local' u i =
      K.base u r.1 + u (Sum.inr ⟨r, none⟩) • (K.cone r).v (K.restrict r u) i := by
    rintro ⟨r, hr⟩ i hi
    obtain rfl := mem_clusterSet.1 hi
    simp only [local', dif_pos hr]
    split
    · rename_i hia
      have h0 : (K.cone ⟨K.anc i, hr⟩).v (K.restrict _ u) i = 0 :=
        (congrArg ((K.cone ⟨K.anc i, hr⟩).v (K.restrict _ u)) hia).trans
          (hch ⟨K.anc i, hr⟩).1.anchor
      rw [h0, smul_zero]
    · rfl
  have hXR : ∀ r ∈ anchorSet K.anc, K.local' u r = K.base u r := fun r hr => by
    simp only [local', K.anc_of_mem hr]
    split <;> simp
  have hsupp : ∀ i k, k ∉ axes i → K.local' u i k = 0 := by
    intro i k hk
    have hb : K.base u (K.anc i) k = 0 := by
      simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
      rw [dif_neg]
      exact fun h => hk (K.axes_anc i i rfl (Finset.mem_sigma.1 h).2)
    simp only [local', PiLp.add_apply, hb, zero_add]
    split
    · split
      · rfl
      · rw [PiLp.smul_apply, (hch ⟨K.anc i, ‹_›⟩).1.support i (mem_clusterSet.2 rfl) k hk,
          smul_zero]
    · rfl
  have hψ : ∀ i, (K.coord (K.anc i)).ψ (K.place u i) = K.local' u i := fun i =>
    ((K.coord _).φ_mem _ (K.local'_mem hu i)).2.1
  have hψF : ∀ {r i}, i ∈ clusterSet K.anc r →
      (K.coord r).ψ (K.place u i) = K.local' u i := fun {r i} hi => by
    rw [← mem_clusterSet.1 hi]
    exact hψ i
  have hinj : Function.Injective (K.place u) := by
    intro i j hij
    by_cases h : K.anc i = K.anc j
    · by_contra hne
      have hr := K.anc_mem_bigSet hne h
      have hXeq : K.local' u i = K.local' u j := by
        rw [← hψ i, ← hψF (r := K.anc i) (i := j) (mem_clusterSet.2 h.symm), hij]
      rw [hXF ⟨_, hr⟩ i (mem_clusterSet.2 rfl), hXF ⟨_, hr⟩ j (mem_clusterSet.2 h.symm),
        add_right_inj] at hXeq
      exact hne ((hch ⟨_, hr⟩).1.injOn (mem_clusterSet.2 rfl) (mem_clusterSet.2 h.symm)
        (smul_right_injective _ (hup (Sum.inr ⟨⟨_, hr⟩, none⟩) trivial).ne' hXeq))
    · exact absurd hij (K.place_ne hu h)
  have hsubX : ∀ (r : {r // r ∈ bigSet K.anc}) (C : Finset (Option (Fin t ⊕ Fin s))),
      C ⊆ clusterSet K.anc r.1 → ∀ i ∈ C, ∀ j ∈ C, K.local' u i - K.local' u j =
        u (Sum.inr ⟨r, none⟩) •
          ((K.cone r).v (K.restrict r u) i - (K.cone r).v (K.restrict r u) j) := by
    intro r C hC i hi j hj
    rw [hXF r i (hC hi), hXF r j (hC hj), add_sub_add_left_eq_sub, smul_sub]
  have hblow : IsBlowupPoint γ (K.param u) := by
    refine ⟨fun i => ((K.coord _).φ_mem _ (K.local'_mem hu i)).2.2 i (mem_clusterSet.2 rfl)
      (hsupp i), hinj, funext fun C => ?_⟩
    change (if C.card ≤ 1 then 0 else _) = direction C (K.place u)
    by_cases hC : C.card ≤ 1
    · rw [if_pos hC, direction_of_card_le_one hC]
    rw [if_neg hC]
    by_cases hx : ∃ i ∈ C, ∃ j ∈ C, K.anc i ≠ K.anc j
    · rw [if_pos hx]
    · have hr := K.exists_cluster (by omega) hx
      rw [if_neg hx, dif_pos hr, pushed, (hch hr.choose).2.2.2 C hr.choose_spec (by omega)]
      refine ((K.coord hr.choose.1).pushOut_of_sub (by omega)
        (hup (Sum.inr ⟨hr.choose, none⟩) trivial)
        ((hch hr.choose).1.exists_ne hr.choose_spec (by omega))
        (hsubX hr.choose C hr.choose_spec)).trans (direction_congr fun i hi => ?_)
      rw [place, mem_clusterSet.1 (hr.choose_spec hi)]
  refine ⟨hblow, funext fun j => ?_⟩
  rcases j with ⟨⟨r, k⟩, hp⟩ | ⟨r, o⟩
  · have hr : r ∈ anchorSet K.anc := (Finset.mem_sigma.1 hp).1
    simp only [read, param, hψF (K.self_mem hr), hXR r hr, base, WithLp.equiv_symm_apply,
      PiLp.toLp_apply]
    rw [dif_pos hp]
  · have hr := K.self_mem (bigSet_subset _ r.2)
    rcases o with _ | j
    · simp only [read, param, hψF (K.cone r).top_mem, hψF hr]
      rw [hXF r _ (K.cone r).top_mem, hXF r _ hr, (hch r).1.anchor, smul_zero, add_zero,
        add_sub_cancel_left, PiLp.smul_apply, smul_eq_mul, mul_left_comm, (hch r).2.1, mul_one]
    · simp only [read]
      rw [(K.cone r).congr ((K.coord r.1).pullBack (K.param u))
        ((K.cone r).e (K.restrict r u)) fun C hC hC2 => ?_, (hch r).2.2.1]
      · rfl
      rw [(K.coord r.1).pullBack_of_blowupPoint hblow hC hC2, (hch r).2.2.2 C hC hC2]
      refine direction_eq_of_sub (hup (Sum.inr ⟨r, none⟩) trivial) fun a ha b hb => ?_
      change (K.coord r.1).ψ (K.place u a) - (K.coord r.1).ψ (K.place u b) = _
      rw [hψF (hC ha), hψF (hC hb)]
      exact hsubX r C hC a ha b hb

/-- The configurations near the limit have positive scales and are restored. -/
theorem param_read {z : BlowupSpace t s} (hzO : z ∈ K.source) (hz : IsBlowupPoint γ z)
    (hzU : K.read z ∈ K.domain) :
    (∀ j ∈ K.boundary, 0 < K.read z j) ∧ K.param (K.read z) = z := by
  have hψk : ∀ {r v}, v ∈ clusterSet K.anc r →
      (K.coord r).φ ((K.coord r).ψ (z.1 v)) = z.1 v ∧
        ∀ k, k ∉ axes v → (K.coord r).ψ (z.1 v) k = 0 :=
    fun hv => ((K.coord _).ψ_mem _ hv _ (K.mem_W hzO hv) (hz.1 _)).2
  have hprop : ∀ r : {r // r ∈ bigSet K.anc}, 0 < K.read z (Sum.inr ⟨r, none⟩) ∧
      (∀ j ∈ (K.cone r).boundary, 0 < K.read z (Sum.inr ⟨r, some j⟩)) ∧
      ∀ i ∈ clusterSet K.anc r.1, K.read z (Sum.inr ⟨r, none⟩) •
          (K.cone r).v (K.restrict r (K.read z)) i =
        (K.coord r.1).ψ (z.1 i) - (K.coord r.1).ψ (z.1 r.1) := by
    intro r
    have hrR := bigSet_subset _ r.2
    have hr := K.self_mem hrR
    have hcard : 2 ≤ (clusterSet K.anc r.1).card := (Finset.mem_filter.1 r.2).2
    obtain ⟨h1, h2, h3⟩ := (K.cone r).of_mem ((K.coord r.1).pullBack z)
      ⟨(mem_iInter.1 hzO.2 r).2, (K.coord r.1).pullBack_mem_relativeDirections hz
        (fun v hv => K.mem_W hzO hv) hr (fun v hv => K.axes_subset hrR hv)⟩
    set y := fun i => (K.coord r.1).ψ (z.1 i) with hy
    have hyne : ∃ i ∈ clusterSet K.anc r.1, ∃ j ∈ clusterSet K.anc r.1, y i ≠ y j := by
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hcard
      refine ⟨i, hi, j, hj, fun h => hz.2.1.ne hij ?_⟩
      rw [← (hψk hi).1, ← (hψk hj).1]
      exact congrArg (K.coord r.1).φ h
    have hs := spread_pos hyne
    rw [(K.coord r.1).pullBack_of_blowupPoint hz subset_rfl hcard, ← hy] at h2 h3
    have hscale : gaugeScale (K.cone r).top (K.cone r).face (K.cone r).σ r.1
        (direction (clusterSet K.anc r.1) y) = (spread (clusterSet K.anc r.1) y)⁻¹ *
          gaugeScale (K.cone r).top (K.cone r).face (K.cone r).σ r.1 y := by
      rw [gaugeScale, gaugeScale, direction_sub (K.cone r).top_mem hr, PiLp.smul_apply,
        smul_eq_mul]
      ring
    rw [hscale] at h2
    have hpos : 0 < gaugeScale (K.cone r).top (K.cone r).face (K.cone r).σ r.1 y :=
      pos_of_mul_pos_right h2 (inv_nonneg.2 hs.le)
    refine ⟨hpos, h1, fun i hi => ?_⟩
    have h3' : (K.cone r).v (K.restrict r (K.read z)) i =
        gauge (K.cone r).top (K.cone r).face (K.cone r).σ r.1 y i :=
      (h3 i hi).trans (gauge_eq_of_sub (inv_ne_zero hs.ne')
        (direction_sub (K.cone r).top_mem hr) (direction_sub hi hr))
    rw [h3', gauge, smul_smul]
    rw [show K.read z (Sum.inr ⟨r, none⟩) =
      gaugeScale (K.cone r).top (K.cone r).face (K.cone r).σ r.1 y from rfl,
      mul_inv_cancel₀ hpos.ne', one_smul]
  have hposz : ∀ j ∈ K.boundary, 0 < K.read z j := by
    rintro (p | ⟨r, _ | j⟩) hj
    · exact hj.elim
    · exact (hprop r).1
    · exact (hprop r).2.1 j hj
  refine ⟨hposz, ?_⟩
  have hXz : ∀ i, K.local' (K.read z) i = (K.coord (K.anc i)).ψ (z.1 i) := by
    intro i
    have hb : K.base (K.read z) (K.anc i) = (K.coord (K.anc i)).ψ (z.1 (K.anc i)) :=
      PiLp.ext fun k => by
        simp only [base, WithLp.equiv_symm_apply, PiLp.toLp_apply]
        split
        · rfl
        · rename_i hnf
          exact ((hψk (K.self_mem (K.anc_mem i))).2 k fun hk =>
            hnf (Finset.mem_sigma.2 ⟨K.anc_mem i, hk⟩)).symm
    simp only [local', hb]
    by_cases hi : i = K.anc i
    · simp only [if_pos hi, dite_eq_ite, ite_self, add_zero]
      rw [← hi]
    · have hr := K.anc_mem_bigSet hi (K.anc_anc i).symm
      rw [dif_pos hr, if_neg hi, (hprop ⟨_, hr⟩).2.2 i (mem_clusterSet.2 rfl), add_sub_cancel]
  have hPz : K.place (K.read z) = z.1 := funext fun i => by
    rw [place, hXz]
    exact (hψk (mem_clusterSet.2 rfl)).1
  refine Prod.ext hPz ?_
  rw [(K.isBlowupPoint_param hzU hposz).1.2.2, hz.2.2]
  change (fun A => direction A (K.place (K.read z))) = _
  rw [hPz]

/-- On the closure the coordinates are nonnegative and restore the point. -/
theorem param_read_of_closure (hper : Function.Periodic γ (2 * Real.pi)) {z : BlowupSpace t s}
    (hzC : z ∈ knotCompactification t s γ) (hzO : z ∈ K.source ∩ K.read ⁻¹' K.domain) :
    K.param (K.read z) = z ∧ ∀ j ∈ K.boundary, 0 ≤ K.read z j := by
  set O := K.source ∩ K.read ⁻¹' K.domain
  have hOo : IsOpen O :=
    K.contDiffOn_read.continuousOn.isOpen_inter_preimage K.isOpen_source K.isOpen_domain
  have hcl : z ∈ closure (O ∩ {w | IsBlowupPoint γ w}) := hOo.inter_closure
    ⟨hzO, closure_mono (fun w hw => (mem_blowup_image_iff hper).1 hw) hzC⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hg : ContinuousOn K.read O := K.contDiffOn_read.continuousOn.mono inter_subset_left
  have he : ContinuousOn (fun w => K.param (K.read w)) O :=
    K.contDiffOn_param.continuousOn.comp hg fun w hw => hw.2
  refine ⟨tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[O ∩ {w | IsBlowupPoint γ w}] z)
    ((he z hzO).mono inter_subset_left) ((continuous_id.tendsto z).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun w hw => (K.param_read hw.1.1 hw.2 hw.1.2).2),
    fun j hj => ?_⟩
  exact ge_of_tendsto ((continuous_apply j).continuousAt.tendsto.comp
    ((hg z hzO).mono inter_subset_left : Tendsto K.read (𝓝[O ∩ {w | IsBlowupPoint γ w}] z) _))
    (eventually_nhdsWithin_of_forall fun w hw => ((K.param_read hw.1.1 hw.2 hw.1.2).1 j hj).le)

/-- Nonnegative scales give points of the closure with the given coordinates. -/
theorem read_param_of_nonneg (hper : Function.Periodic γ (2 * Real.pi)) {u : K.Coord → ℝ}
    (hu : u ∈ K.domain) (hup : ∀ j ∈ K.boundary, 0 ≤ u j) :
    K.param u ∈ knotCompactification t s γ ∧
      (K.param u ∈ K.source → K.read (K.param u) = u) := by
  let δ : ℝ → K.Coord → ℝ := fun ε j => u j + ε
  have hδc : Continuous δ := continuous_pi fun j => continuous_const.add continuous_id
  have hδ : Tendsto δ (𝓝[>] 0) (𝓝 u) := by
    have h := hδc.tendsto 0
    rw [show δ 0 = u by funext j; simp [δ]] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      IsBlowupPoint γ (K.param (δ ε)) ∧ K.read (K.param (δ ε)) = δ ε := by
    filter_upwards [hδ.eventually (K.isOpen_domain.mem_nhds hu), self_mem_nhdsWithin]
      with ε hεU hε
    exact K.isBlowupPoint_param hεU fun j hj => add_pos_of_nonneg_of_pos (hup j hj) hε
  have he : Tendsto (fun ε => K.param (δ ε)) (𝓝[>] 0) (𝓝 (K.param u)) :=
    (K.contDiffOn_param.continuousOn.continuousAt (K.isOpen_domain.mem_nhds hu)).tendsto.comp hδ
  refine ⟨mem_closure_of_tendsto he (hev.mono fun ε h => (mem_blowup_image_iff hper).2 h.1),
    fun hO => ?_⟩
  exact tendsto_nhds_unique_of_eventuallyEq
    ((K.contDiffOn_read.continuousOn.continuousAt (K.isOpen_source.mem_nhds hO)).tendsto.comp he)
    hδ (hev.mono fun ε h => h.2)

/-- A corner parametrisation about the limit reads the scales, and the other coordinates as one
at the limit. -/
theorem exists_slice (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hz₀ : z₀ ∈ knotCompactification t s γ) :
    ∃ (S : CornerSlice (t * 3 + s) (knotCompactification t s γ) z₀)
      (idx : K.Coord ≃ Fin (t * 3 + s)),
        (∀ j, S.g z₀ (idx j) = if j ∈ K.boundary then K.center j else 1) ∧
          S.O ⊆ K.source ∩ K.read ⁻¹' K.domain ∧
          ∀ z, ∀ j ∈ K.boundary, S.g z (idx j) = K.read z j := by
  let idx : K.Coord ≃ Fin (t * 3 + s) := Fintype.equivFinOfCardEq K.card_coord
  let shift : K.Coord → ℝ := fun j => if j ∈ K.boundary then 0 else 1 - K.center j
  let fromVec : EuclideanSpace ℝ (Fin (t * 3 + s)) → K.Coord → ℝ := fun w j =>
    w (idx j) - shift j
  let toVec : (K.Coord → ℝ) → EuclideanSpace ℝ (Fin (t * 3 + s)) := fun u =>
    (WithLp.equiv 2 _).symm fun i => u (idx.symm i) + shift (idx.symm i)
  have htoVec : ∀ u j, toVec u (idx j) = u j + shift j := fun u j => by simp [toVec]
  have hfrom_to : ∀ u, fromVec (toVec u) = u := fun u => funext fun j => by
    simp [fromVec, htoVec]
  have hfromc : ContDiff ℝ ∞ fromVec := contDiff_pi.2 fun j => by
    simp only [fromVec]
    fun_prop
  have htoc : ContDiff ℝ ∞ toVec := contDiff_euclidean.2 fun i => by
    simp only [toVec, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    fun_prop
  refine ⟨{
    g := fun z => toVec (K.read z)
    e := fun w => K.param (fromVec w)
    O := K.source ∩ K.read ⁻¹' K.domain
    U := fromVec ⁻¹' (K.domain ∩ K.param ⁻¹' K.source)
    isOpen_O := K.contDiffOn_read.continuousOn.isOpen_inter_preimage K.isOpen_source K.isOpen_domain
    mem_O := ⟨K.mem_source hγ hper hz₀, K.center_mem_domain⟩
    isOpen_U := (K.contDiffOn_param.continuousOn.isOpen_inter_preimage K.isOpen_domain
      K.isOpen_source).preimage hfromc.continuous
    contDiffOn_g := htoc.comp_contDiffOn (K.contDiffOn_read.mono inter_subset_left)
    contDiffOn_e := K.contDiffOn_param.comp hfromc.contDiffOn fun w hw => hw.1
    g_mem := ?_
    e_g := fun z hz => by rw [hfrom_to]; exact (K.param_read_of_closure hper hz.1 hz.2).1
    e_mem := ?_ }, idx, fun j => ?_, subset_rfl, fun z j hj => ?_⟩
  · intro z hz
    obtain ⟨heq, hge⟩ := K.param_read_of_closure hper hz.1 hz.2
    refine ⟨?_, fun i => ?_⟩
    · change fromVec (toVec (K.read z)) ∈ K.domain ∩ K.param ⁻¹' K.source
      rw [hfrom_to]
      exact ⟨hz.2.2, by rw [mem_preimage, heq]; exact hz.2.1⟩
    · obtain ⟨j, rfl⟩ := idx.surjective i
      rw [htoVec]
      by_cases hj : j ∈ K.boundary
      · simpa [shift, hj] using hge j hj
      · have := K.lt_of_notMem_boundary hz.2.2 hj
        simp only [shift, if_neg hj]
        linarith
  · intro w hw hwpos
    obtain ⟨hC, hg⟩ := K.read_param_of_nonneg hper hw.1 fun j hj => by
      simpa [fromVec, shift, hj] using hwpos (idx j)
    have hg' := hg hw.2
    refine ⟨⟨hC, hw.2, by rw [mem_preimage, hg']; exact hw.1⟩, ?_⟩
    rw [hg']
    ext i
    obtain ⟨j, rfl⟩ := idx.surjective i
    simp [htoVec, fromVec]
  · rw [htoVec, show K.read z₀ j = K.center j from rfl]
    by_cases hj : j ∈ K.boundary <;> simp [shift, hj]
  · rw [htoVec]
    simp [shift, hj]

end Clusters

/-- Corner parametrisations exist about every point, with positive coordinates at its centre
exactly when the vertices are at distinct places. -/
theorem exists_cornerSlice (hγ : ContDiff ℝ ∞ γ) (hper : Function.Periodic γ (2 * Real.pi))
    (hγ' : ∀ u, deriv γ u ≠ 0)
    (hinj : ∀ u v, γ u = γ v → ∃ k : ℤ, u - v = k * (2 * Real.pi))
    (hz₀ : z₀ ∈ knotCompactification t s γ) :
    ∃ S : CornerSlice (t * 3 + s) (knotCompactification t s γ) z₀,
      (∀ i, 0 < S.g z₀ i) ↔ Function.Injective z₀.1 := by
  obtain ⟨K⟩ := nonempty_clusters hγ hper hγ' hinj hz₀
  obtain ⟨S, idx, hS, -⟩ := K.exists_slice hγ hper hz₀
  refine ⟨S, fun hall i j hij => ?_, fun hinjz i => ?_⟩
  · by_contra hne
    have hr := K.anc_mem_bigSet hne (K.anc_congr _ _ hij)
    have hmem : (Sum.inr ⟨⟨_, hr⟩, none⟩ : K.Coord) ∈ K.boundary := trivial
    have h := hall (idx (Sum.inr ⟨⟨_, hr⟩, none⟩))
    rw [hS, if_pos hmem, K.center_scale] at h
    exact lt_irrefl _ h
  · obtain ⟨j, rfl⟩ := idx.surjective i
    rw [hS]
    split_ifs with hj
    · rcases j with p | ⟨r, o⟩
      · exact hj.elim
      · exfalso
        obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (Finset.mem_filter.1 r.2).2
        exact hab (hinjz ((K.place_eq ha).trans (K.place_eq hb).symm))
    · exact one_pos

end Jacobi.Compactification
