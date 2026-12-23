import Canon.Lemmas.HigherFusion.Ribbon.Bun.Atlas
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Link maps are local

A proper map between spaces over the parameters that are embedded as families of manifolds with
walls is a link map if it is one in the pieces of which these spaces consist.

## Main results

* `HigherFusion.WalledFamily.isLinkMap_of_pieces`: link maps are local.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledFamily

variable {Q Q' : ParameterSpace} {Y Y' : Type*} [TopologicalSpace Y] [TopologicalSpace Y']

/-- A change of the positions that is smooth both ways takes the tangent spaces of the strata to
each other. -/
theorem fderiv_mem_tangent {V W : WalledFamily Q} {e : Y → Fin V.dim → ℝ} {f : Y → Fin W.dim → ℝ}
    {base : Y → Q.Point} {y : Y}
    (hV : map (fun z => (e z, base z)) (𝓝 y) = 𝓝[V.space] (e y, base y))
    (hW : ∀ᶠ z in 𝓝 y, (f z, base z) ∈ W.space)
    (hw : ∀ᶠ z in 𝓝 y, (e z, base z) ∈ V.wall ↔ (f z, base z) ∈ W.wall)
    {F : (Fin V.dim → ℝ) × Q.Vec → Fin W.dim → ℝ} {G : (Fin W.dim → ℝ) × Q.Vec → Fin V.dim → ℝ}
    (hF : DifferentiableAt ℝ (fun u => F (u, Q.vec (base y))) (e y))
    (hG : DifferentiableAt ℝ (fun u => G (u, Q.vec (base y))) (f y))
    (hfF : ∀ᶠ z in 𝓝 y, f z = F (e z, Q.vec (base z)))
    (heG : ∀ᶠ z in 𝓝 y, e z = G (f z, Q.vec (base z))) {v : Fin V.dim → ℝ}
    (hv : v ∈ V.tangent (e y, base y)) :
    fderiv ℝ (fun u => F (u, Q.vec (base y))) (e y) v ∈ W.tangent (f y, base y) ∧
      fderiv ℝ (fun u => G (u, Q.vec (base y))) (f y)
        (fderiv ℝ (fun u => F (u, Q.vec (base y))) (e y) v) = v := by
  have hy : F (e y, Q.vec (base y)) = f y := hfF.self_of_nhds.symm
  have hwy := hw.self_of_nhds
  have h1 : (fun z => (e z, base z)) '' {z | f z = F (e z, Q.vec (base z)) ∧
      e z = G (f z, Q.vec (base z)) ∧ (f z, base z) ∈ W.space ∧
        ((e z, base z) ∈ V.wall ↔ (f z, base z) ∈ W.wall)} ∈ 𝓝[V.space] (e y, base y) := by
    rw [← hV]
    exact image_mem_map (hfF.and (heG.and (hW.and hw)))
  have h2 : ∀ᶠ u in 𝓝 (e y), u ∈ V.stratum (e y, base y) →
      F (u, Q.vec (base y)) ∈ W.stratum (f y, base y) ∧
        G (F (u, Q.vec (base y)), Q.vec (base y)) = u := by
    have hc : ContinuousAt (fun u : Fin V.dim → ℝ => (u, base y)) (e y) :=
      (continuous_id.prodMk continuous_const).continuousAt
    filter_upwards [hc.eventually (mem_nhdsWithin_iff_eventually.1 h1)] with u hu hus
    obtain ⟨z, ⟨hz1, hz2, hz3, hz4⟩, hz⟩ := hu hus.1
    obtain ⟨rfl, hzb⟩ := Prod.mk.inj hz
    rw [hzb] at hz1 hz2 hz3 hz4
    rw [← hz1]
    exact ⟨⟨hz3, hz4.symm.trans (hus.2.trans hwy)⟩, hz2.symm⟩
  have h3 : V.tangent (e y, base y) = tangentConeAt ℝ (V.stratum (e y, base y) ∩ {u |
      u ∈ V.stratum (e y, base y) → F (u, Q.vec (base y)) ∈ W.stratum (f y, base y) ∧
        G (F (u, Q.vec (base y)), Q.vec (base y)) = u}) (e y) :=
    (tangentConeAt_inter_nhds h2).symm
  rw [h3] at hv
  refine ⟨?_, ?_⟩
  · have h4 := hF.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv
    beta_reduce at h4
    rw [hy] at h4
    refine tangentConeAt_mono ?_ h4
    rintro _ ⟨u, hu, rfl⟩
    exact (hu.2 hu.1).1
  · rw [← hy] at hG
    have h5 := (hG.hasFDerivAt.comp (e y) hF.hasFDerivAt).hasFDerivWithinAt.unique_on
      (((hasFDerivWithinAt_id (𝕜 := ℝ) (e y) _).congr (fun u hu => (hu.2 hu.1).2) ?_)) hv
    · rw [hy] at h5
      exact h5
    · exact (congrArg (fun u => G (u, Q.vec (base y))) hy).trans heG.self_of_nhds.symm

/-- **Link maps are local.**  A proper map between spaces that are embedded as families of manifolds
with walls is a link map if, near every point, it is one between other such families. -/
theorem isLinkMap_of_pieces {V : WalledFamily Q} {V' : WalledFamily Q'} {ρ : Q.Point → Q'.Point}
    {C : Set Q.Point} {e : Y → Fin V.dim → ℝ} {base : Y → Q.Point} {e' : Y' → Fin V'.dim → ℝ}
    {base' : Y' → Q'.Point}
    (hρ : ParameterSpace.IsSmooth ρ) (hV : V.wall ⊆ V.space)
    (he : IsEmbedding fun y => (e y, base y)) (hr : range (fun y => (e y, base y)) = V.space)
    (he' : IsEmbedding fun y => (e' y, base' y)) (hr' : range (fun y => (e' y, base' y)) = V'.space)
    {l : {y // base y ∈ C} → Y'} (hl : IsProperMap l) (hb : ∀ y, base' (l y) = ρ (base y.1))
    (H : ∀ y : {y // base y ∈ C}, ∃ (W : WalledFamily Q) (W' : WalledFamily Q')
      (k : Q.Points W.dim → Fin W'.dim → ℝ) (f : Y → Fin W.dim → ℝ) (f' : Y' → Fin W'.dim → ℝ),
      W.IsLinkMap W' ρ C k ∧
      map (fun z => (f z, base z)) (𝓝 y.1) = 𝓝[W.space] (f y, base y) ∧
      map (fun z => (f' z, base' z)) (𝓝 (l y)) = 𝓝[W'.space] (f' (l y), base' (l y)) ∧
      (∀ᶠ z in 𝓝 y.1, (e z, base z) ∈ V.wall ↔ (f z, base z) ∈ W.wall) ∧
      (∀ᶠ z in 𝓝 (l y), (e' z, base' z) ∈ V'.wall ↔ (f' z, base' z) ∈ W'.wall) ∧
      Q.IsSmoothAlong base f e y ∧ Q.IsSmoothAlong base e f y ∧
      Q'.IsSmoothAlong base' f' e' (l y) ∧ Q'.IsSmoothAlong base' e' f' (l y) ∧
      ∀ᶠ z in 𝓝 y, f' (l z) = k (f z, base z)) :
    ∃ k : Q.Points V.dim → Fin V'.dim → ℝ, V.IsLinkMap V' ρ C k ∧
      ∀ y : {y // base y ∈ C}, k (e y, base y) = e' (l y) := by
  classical
  have hmem : ∀ y, (e y, base y) ∈ V.space := fun y => hr.le (mem_range_self y)
  have hmem' : ∀ y, (e' y, base' y) ∈ V'.space := fun y => hr'.le (mem_range_self y)
  let k : Q.Points V.dim → Fin V'.dim → ℝ := fun w =>
    if h : ∃ y : {y // base y ∈ C}, (e y, base y) = w then e' (l h.choose) else 0
  have hk : ∀ y : {y // base y ∈ C}, k (e y, base y) = e' (l y) := fun y => by
    have h : ∃ z : {y // base y ∈ C}, (e z, base z) = (e y, base y) := ⟨y, rfl⟩
    have h1 : h.choose = y := Subtype.ext (he.injective h.choose_spec)
    simp only [k, dif_pos h, h1]
  -- near the position of a point all positions are those of near points
  have hnear : ∀ (y : {y // base y ∈ C}) (p : {y // base y ∈ C} → Prop), (∀ᶠ z in 𝓝 y, p z) →
      ∀ᶠ w in 𝓝 (e y, base y), w ∈ V.space → w.2 ∈ C →
        ∃ z : {y // base y ∈ C}, p z ∧ (e z, base z) = w := fun y p hp => by
    rw [nhds_subtype_eq_comap, eventually_comap, he.isInducing.nhds_eq_comap,
      eventually_comap] at hp
    filter_upwards [hp] with w hw hwV hwC
    obtain ⟨z, rfl⟩ := hr.ge hwV
    exact ⟨⟨z, hwC⟩, hw z rfl _ rfl, rfl⟩
  refine ⟨k, ⟨⟨fun w hw => dif_neg ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, hk⟩
  · rintro ⟨y, rfl⟩
    exact hw ⟨hmem y, y.2⟩
  · intro w hw hwC
    obtain ⟨y, rfl⟩ := hr.ge hw
    rw [hk ⟨y, hwC⟩, ← hb ⟨y, hwC⟩]
    exact hmem' _
  · intro w hw hwC
    obtain ⟨y, rfl⟩ := hr.ge (hV hw)
    obtain ⟨W, W', k', f, f', hk', -, -, h1, h2, -, -, -, -, h3⟩ := H ⟨y, hwC⟩
    rw [hk ⟨y, hwC⟩, ← hb ⟨y, hwC⟩]
    refine h2.self_of_nhds.2 ?_
    rw [h3.self_of_nhds, hb ⟨y, hwC⟩]
    exact hk'.mapsTo_wall _ (h1.self_of_nhds.1 hw) hwC
  · intro v hv
    obtain ⟨y, hy⟩ := hr.ge hv.1
    have hv1 : v.1 = e y := (congrArg Prod.fst hy).symm
    have hv2 : Q.retract v.2 = base y := (congrArg Prod.snd hy).symm
    have hyC : base y ∈ C := hv2 ▸ hv.2
    obtain ⟨W, W', k', f, f', hk', h1, -, -, -, -, ⟨F, hF, hfF⟩, ⟨G', hG', heG'⟩, -, h3⟩ :=
      H ⟨y, hyC⟩
    have hfW : ∀ᶠ z in 𝓝 y, (f z, base z) ∈ W.space :=
      Tendsto.eventually (f := fun z => (f z, base z)) h1.le eventually_mem_nhdsWithin
    have hr1 : ContDiff ℝ ∞ fun u : (Fin V.dim → ℝ) × Q.Vec => Q.vec (Q.retract u.2) :=
      Q.contDiff_vec_retract.comp contDiff_snd
    have hρ1 : ContDiff ℝ ∞ fun u : (Fin V.dim → ℝ) × Q.Vec => Q'.vec (ρ (Q.retract u.2)) :=
      ContDiff.comp (g := fun u => Q'.vec (ρ (Q.retract u))) hρ contDiff_snd
    have hF1 : ContDiffAt ℝ ∞ (fun u : (Fin V.dim → ℝ) × Q.Vec =>
        (F (u.1, Q.vec (Q.retract u.2)), u.2)) v := by
      refine ContDiffAt.prodMk (ContDiffAt.comp (g := F) v ?_
        (contDiffAt_fst.prodMk hr1.contDiffAt)) contDiffAt_snd
      rw [hv1, hv2]
      exact hF.self_of_nhds
    have hnear' : ∀ p : {y // base y ∈ C} → Prop, (∀ᶠ z in 𝓝 ⟨y, hyC⟩, p z) →
        ∀ᶠ u in 𝓝[Q.ofVec ⁻¹' {w ∈ V.space | w.2 ∈ C}] v, ∃ z : {y // base y ∈ C}, p z ∧
          e z = u.1 ∧ base z = Q.retract u.2 := fun p hp => by
      have h4 := hnear ⟨y, hyC⟩ p hp
      rw [show (e y, base y) = Q.ofVec v from hy] at h4
      have h5 := ParameterSpace.continuous_ofVec.continuousAt.eventually h4
      filter_upwards [nhdsWithin_le_nhds h5, self_mem_nhdsWithin] with u hu hus
      obtain ⟨z, hz, hzu⟩ := hu hus.1 hus.2
      exact ⟨z, hz, congrArg Prod.fst hzu, congrArg Prod.snd hzu⟩
    have hk1 : ContDiffWithinAt ℝ ∞ (fun u : (Fin V.dim → ℝ) × Q.Vec =>
        k' (Q.ofVec (F (u.1, Q.vec (Q.retract u.2)), u.2)))
          (Q.ofVec ⁻¹' {w ∈ V.space | w.2 ∈ C}) v := by
      refine (hk'.contDiffOn _ ?_).comp_of_preimage_mem_nhdsWithin v hF1.contDiffWithinAt ?_
      · refine ⟨?_, hv.2⟩
        change (F (v.1, Q.vec (Q.retract v.2)), Q.retract v.2) ∈ W.space
        rw [hv1, hv2, ← hfF.self_of_nhds]
        exact hfW.self_of_nhds
      · filter_upwards [hnear' _ (continuous_subtype_val.continuousAt.eventually (hfF.and hfW)),
          self_mem_nhdsWithin] with u ⟨z, ⟨hz1, hz2⟩, hz3, hz4⟩ hu
        refine ⟨?_, hu.2⟩
        change (F (u.1, Q.vec (Q.retract u.2)), Q.retract u.2) ∈ W.space
        rw [← hz3, ← hz4, ← hz1]
        exact hz2
    have hG1 : ContDiffWithinAt ℝ ∞ (fun u : (Fin V.dim → ℝ) × Q.Vec =>
        G' (k' (Q.ofVec (F (u.1, Q.vec (Q.retract u.2)), u.2)), Q'.vec (ρ (Q.retract u.2))))
          (Q.ofVec ⁻¹' {w ∈ V.space | w.2 ∈ C}) v := by
      refine ContDiffAt.comp_contDiffWithinAt (g := G') v ?_
        (hk1.prodMk hρ1.contDiffAt.contDiffWithinAt)
      change ContDiffAt ℝ ∞ G' (k' (F (v.1, Q.vec (Q.retract v.2)), Q.retract v.2),
        Q'.vec (ρ (Q.retract v.2)))
      rw [hv1, hv2, ← hfF.self_of_nhds, ← h3.self_of_nhds, ← hb ⟨y, hyC⟩]
      exact hG'.self_of_nhds
    refine hG1.congr_of_eventuallyEq_of_mem ?_ hv
    filter_upwards [hnear' _ ((continuous_subtype_val.continuousAt.eventually hfF).and
      (h3.and (hl.continuous.continuousAt.eventually heG')))] with u ⟨z, ⟨hz1, hz2, hz3⟩, hz4, hz5⟩
    change k (u.1, Q.retract u.2) = G' (k' (F (u.1, Q.vec (Q.retract u.2)), Q.retract u.2),
      Q'.vec (ρ (Q.retract u.2)))
    rw [← hz4, ← hz5, hk z, ← hz1, ← hz2, ← hb z]
    exact hz3
  · intro w hw hwC
    obtain ⟨y, rfl⟩ := hr.ge hw
    obtain ⟨W, W', k', f, f', hk', h1, h2, h3, h4, ⟨G, hG, heG⟩, ⟨F, hF, hfF⟩, ⟨G', hG', heG'⟩,
      ⟨F', hF', hfF'⟩, h5⟩ := H ⟨y, hwC⟩
    have hfW : ∀ᶠ z in 𝓝 y, (f z, base z) ∈ W.space :=
      Tendsto.eventually (f := fun z => (f z, base z)) h1.le eventually_mem_nhdsWithin
    have hfW' : ∀ᶠ z in 𝓝 (l ⟨y, hwC⟩), (f' z, base' z) ∈ W'.space :=
      Tendsto.eventually (f := fun z => (f' z, base' z)) h2.le eventually_mem_nhdsWithin
    have hb0 : base' (l ⟨y, hwC⟩) = ρ (base y) := hb ⟨y, hwC⟩
    have hdF : DifferentiableAt ℝ (fun u => F (u, Q.vec (base y))) (e y) :=
      (hF.self_of_nhds.differentiableAt (by simp)).comp (e y)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hdG : DifferentiableAt ℝ (fun u => G (u, Q.vec (base y))) (f y) :=
      (hG.self_of_nhds.differentiableAt (by simp)).comp (f y)
        (differentiableAt_id.prodMk (differentiableAt_const _))
    have hdF' : DifferentiableAt ℝ (fun u => F' (u, Q'.vec (base' (l ⟨y, hwC⟩))))
        (e' (l ⟨y, hwC⟩)) := (hF'.self_of_nhds.differentiableAt (by simp)).comp (e' (l ⟨y, hwC⟩))
          (differentiableAt_id.prodMk (differentiableAt_const _))
    have hdG' : DifferentiableAt ℝ (fun u => G' (u, Q'.vec (base' (l ⟨y, hwC⟩))))
        (f' (l ⟨y, hwC⟩)) := (hG'.self_of_nhds.differentiableAt (by simp)).comp (f' (l ⟨y, hwC⟩))
          (differentiableAt_id.prodMk (differentiableAt_const _))
    obtain ⟨L, hL, hLt⟩ := hk'.submersion _ hfW.self_of_nhds hwC
    refine ⟨(fderiv ℝ (fun u => G' (u, Q'.vec (base' (l ⟨y, hwC⟩)))) (f' (l ⟨y, hwC⟩))).comp
      (L.comp (fderiv ℝ (fun u => F (u, Q.vec (base y))) (e y))), ?_, fun v' hv' => ?_⟩
    · have hnear' : ∀ p : {y // base y ∈ C} → Prop, (∀ᶠ z in 𝓝 ⟨y, hwC⟩, p z) →
          ∀ᶠ u in 𝓝[{u | (u, base y) ∈ V.space}] (e y), ∃ z : {y // base y ∈ C}, p z ∧
            e z = u ∧ base z = base y := fun p hp => by
        have h6 : ContinuousAt (fun u : Fin V.dim → ℝ => (u, base y)) (e y) :=
          (continuous_id.prodMk continuous_const).continuousAt
        filter_upwards [nhdsWithin_le_nhds (h6.eventually (hnear ⟨y, hwC⟩ p hp)),
          self_mem_nhdsWithin] with u hu hus
        obtain ⟨z, hz, hzu⟩ := hu hus hwC
        exact ⟨z, hz, Prod.mk.inj hzu⟩
      have h6 : HasFDerivWithinAt (fun u => k' (u, base y)) L {u | (u, base y) ∈ W.space}
          (F (e y, Q.vec (base y))) := hfF.self_of_nhds ▸ hL
      have h7 := HasFDerivWithinAt.comp_of_tendsto (e y) h6 (hdF.hasFDerivAt.hasFDerivWithinAt
        (s := {u | (u, base y) ∈ V.space})) (tendsto_nhdsWithin_iff.2
          ⟨hdF.continuousAt.continuousWithinAt, by
            filter_upwards [hnear' _ (continuous_subtype_val.continuousAt.eventually
              (hfF.and hfW))] with u ⟨z, ⟨hz1, hz2⟩, hz3, hz4⟩
            change (F (u, Q.vec (base y)), base y) ∈ W.space
            rw [← hz3, ← hz4, ← hz1]
            exact hz2⟩)
      have h8 : f' (l ⟨y, hwC⟩) = k' (F (e y, Q.vec (base y)), base y) :=
        h5.self_of_nhds.trans (congrArg (fun u => k' (u, base y)) hfF.self_of_nhds)
      have h9 := hdG'.hasFDerivAt
      rw [h8] at h9 ⊢
      have h10 : (fun u => k (u, base y)) =ᶠ[𝓝[{u | (u, base y) ∈ V.space}] e y]
          fun u => G' (k' (F (u, Q.vec (base y)), base y), Q'.vec (base' (l ⟨y, hwC⟩))) := by
        filter_upwards [hnear' _ ((continuous_subtype_val.continuousAt.eventually hfF).and
          (h5.and (hl.continuous.continuousAt.eventually heG')))]
        rintro u ⟨z, ⟨hz1, hz2, hz3⟩, hz4, hz5⟩
        have hz6 : base' (l ⟨y, hwC⟩) = base' (l z) := by rw [hb0, hb z, hz5]
        rw [← hz4, ← hz5, hk z, ← hz1, ← hz2, hz6]
        exact hz3
      have h11 := HasFDerivAt.comp_hasFDerivWithinAt
        (g := fun u => G' (u, Q'.vec (base' (l ⟨y, hwC⟩)))) (e y) h9 h7
      exact h11.congr_of_eventuallyEq h10 (h10.eq_of_nhdsWithin hw)
    · rw [hk ⟨y, hwC⟩, ← hb0] at hv'
      obtain ⟨h6, h7⟩ := fderiv_mem_tangent (hr' ▸ he'.isInducing.map_nhds_eq _) hfW' h4 hdF' hdG'
        hfF' heG' hv'
      have h8 : f' (l ⟨y, hwC⟩) = k' (f y, base y) := h5.self_of_nhds
      obtain ⟨s, hs, hLs⟩ := hLt (by
        rw [← h8, ← hb0]
        exact h6)
      obtain ⟨h9, h10⟩ := fderiv_mem_tangent h1 (.of_forall hmem) (h3.mono fun _ h => h.symm) hdG
        hdF heG hfF hs
      refine ⟨_, h9, ?_⟩
      simp only [ContinuousLinearMap.comp_apply]
      rw [h10]
      exact (congrArg _ hLs).trans h7
  · intro K hK hKc
    have := Q.t2Space
    have h1 : IsCompact ((fun y => (e' y, base' y)) ⁻¹' ((fun z => (z.1, ρ z.2)) '' K)) := by
      refine (he'.isInducing.isCompact_preimage_iff ?_).2
        (hKc.image (continuous_fst.prodMk (hρ.continuous.comp' continuous_snd)))
      rw [hr']
      exact image_subset_iff.2 fun z hz => (hK hz).1
    have hg : Continuous fun y : {y // base y ∈ C} => (e' (l y), base y) :=
      (he'.continuous.fst.comp' hl.continuous).prodMk
        (he.continuous.snd.comp' continuous_subtype_val)
    have h2 := ((hl.isCompact_preimage h1).inter_right (hKc.isClosed.preimage hg)).image
      (he.continuous.comp' continuous_subtype_val)
    refine (congrArg IsCompact (Set.ext fun w => ⟨?_, fun hw => ?_⟩)).mp h2
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      refine ⟨hmem y, y.2, ?_⟩
      rw [hk y]
      exact hy
    · obtain ⟨y, rfl⟩ := hr.ge hw.1
      have hy : (e' (l ⟨y, hw.2.1⟩), base y) ∈ K := hk ⟨y, hw.2.1⟩ ▸ hw.2.2
      exact ⟨⟨y, hw.2.1⟩, ⟨⟨_, hy, Prod.ext rfl (hb ⟨y, hw.2.1⟩).symm⟩, hy⟩, rfl⟩

end HigherFusion.WalledFamily

end
