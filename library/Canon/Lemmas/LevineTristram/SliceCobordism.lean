/-
A slice surface as a cobordism from the empty link to a knot of `ℝ³`.
-/
import Canon.Lemmas.Knot.LevelBordism
import Canon.Lemmas.LevineTristram.BandSurface
import Canon.Lemmas.LevineTristram.ConcordanceCobordism
import Canon.Lemmas.LevineTristram.SpaceTime
import Canon.Lemmas.LevineTristram.SurfaceFrame

/-!
# The cobordism of a slice surface

A slice surface gives a level surface over a knot of `ℝ³`.  Pulled back by a change of heights
that is constant near the height `1`, the level surface becomes a link cobordism from the empty
link to the knot, homeomorphic to the slice surface.

## Main results

* `Knot.IsLevelSurface.exists_linkCobordism`: the cobordism of a level surface.
* `Knot.IsSliceSurface.exists_slabSurface`: the slab surface of a slice surface.
-/

open Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace Knot

/-- A level chart at a point below the level gives a parametrization of the surface near it. -/
theorem IsLevelSurface.exists_param {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set SpaceTime}
    (hF : IsLevelSurface F k) {b : ℝ} (hb : b ≤ 1) {q : SpaceTime} (hq : q ∈ F) (hqb : q.2 < b) :
    ∃ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → SpaceTime), IsOpen V ∧ IsPreconnected V ∧ ContDiffOn ℝ ∞ ψ V ∧
      InjOn ψ V ∧ (∀ v ∈ V, ψ v ∈ F ∧ (ψ v).2 < b) ∧
      (∀ v ∈ V, Function.Injective (fderiv ℝ ψ v)) ∧ q ∈ ψ '' V ∧
      ∀ V' ⊆ V, IsOpen V' → ∃ O : Set SpaceTime, IsOpen O ∧ O ⊆ {p | p.2 < b} ∧
          ψ '' V' = F ∩ O := by
  obtain ⟨φ, hφ, hqφ⟩ := hF.chart q hq
  set ψ : ℝ × ℝ → SpaceTime := fun y => φ.symm (levelPlane y) with hψ
  set π : SpaceTime → ℝ × ℝ := fun x => ((φ x) 0, (φ x) 1) with hπ
  set D : Set (ℝ × ℝ) :=
    levelPlane ⁻¹' (φ.target ∩ φ.symm ⁻¹' {p | p.2 < b}) ∩ {y | 0 < y.1} with hD
  have hDo : IsOpen D := ((φ.continuousOn_symm.isOpen_inter_preimage φ.open_target
    (isOpen_Iio.preimage continuous_snd)).preimage levelPlane.continuous).inter
      (isOpen_Ioi.preimage continuous_fst)
  have hqF := hφ.apply_of_mem hqφ hq
  have hιq : levelPlane (π q) = φ q := levelPlane_eq hqF.2.1 hqF.2.2
  have hq0 : 0 < (π q).1 := by
    refine lt_of_le_of_ne hqF.1 fun h => ?_
    have h1 := hφ.snd_symm_eq (φ.map_source hqφ) h.symm
    rw [φ.left_inv hqφ] at h1
    linarith
  have hqD : π q ∈ D := ⟨⟨by rw [hιq]; exact φ.map_source hqφ, by
    show (φ.symm (levelPlane (π q))).2 < b
    rw [hιq, φ.left_inv hqφ]
    exact hqb⟩, hq0⟩
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hDo _ hqD
  have hinv : ∀ y ∈ D, π (ψ y) = y := fun y hy => by
    simp only [π, ψ, φ.right_inv hy.1.1, levelPlane_apply_zero, levelPlane_apply_one, Prod.mk.eta]
  have hsm : ContDiffOn ℝ ∞ ψ D :=
    hφ.contDiffOn_symm.comp levelPlane.contDiff.contDiffOn fun y hy => hy.1.1
  refine ⟨Metric.ball (π q) r, ψ, Metric.isOpen_ball, (convex_ball _ _).isPreconnected,
    hsm.mono hrD, fun x hx y hy h => by rw [← hinv x (hrD hx), ← hinv y (hrD hy), h],
    fun y hy => ⟨hφ.symm_mem (hrD hy).1.1 (by simpa using (hrD hy).2.le) (by simp) (by simp),
      (hrD hy).1.2⟩, fun y hy => ?_, ⟨π q, Metric.mem_ball_self hr, ?_⟩, fun V' hV' hV'o => ?_⟩
  · have hyD := hrD hy
    have hψd : DifferentiableAt ℝ ψ y :=
      (hsm.differentiableOn (by simp) y hyD).differentiableAt (hDo.mem_nhds hyD)
    have hsrc : ψ y ∈ φ.source := φ.map_target hyD.1.1
    have hφd : DifferentiableAt ℝ φ (ψ y) :=
      (hφ.contDiffOn.contDiffAt (φ.open_source.mem_nhds hsrc)).differentiableAt (by simp)
    have hπd : DifferentiableAt ℝ π (ψ y) :=
      (((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
        ).comp (ψ y) hφd).prodMk
      (((EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).differentiableAt
        ).comp (ψ y) hφd)
    have hid : π ∘ ψ =ᶠ[𝓝 y] id := eventually_of_mem (hDo.mem_nhds hyD) hinv
    have h1 : (fderiv ℝ π (ψ y)).comp (fderiv ℝ ψ y) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      rw [← fderiv_comp y hπd hψd, hid.fderiv_eq, fderiv_id]
    exact fun u w huw => by
      have h2 := congrArg (fderiv ℝ π (ψ y)) huw
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1] at h2
      exact h2
  · show φ.symm (levelPlane (π q)) = q
    rw [hιq, φ.left_inv hqφ]
  · refine ⟨(φ.source ∩ φ ⁻¹' {z | (z 0, z 1) ∈ V'}) ∩ {p | p.2 < b},
      (φ.continuousOn.isOpen_inter_preimage φ.open_source (hV'o.preimage
        ((EuclideanSpace.proj (0 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous.prodMk
          (EuclideanSpace.proj (1 : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).continuous))).inter
        (isOpen_Iio.preimage continuous_snd), inter_subset_right, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      have hyD := hrD (hV' hy)
      refine ⟨hφ.symm_mem hyD.1.1 (by simpa using hyD.2.le) (by simp) (by simp),
        ⟨φ.map_target hyD.1.1, ?_⟩, hyD.1.2⟩
      show π (ψ y) ∈ V'
      rwa [hinv y hyD]
    · rintro p ⟨hpF, ⟨hps, hpV⟩, -⟩
      refine ⟨π p, hpV, ?_⟩
      have h1 := hφ.apply_of_mem hps hpF
      show φ.symm (levelPlane (π p)) = p
      rw [levelPlane_eq h1.2.1 h1.2.2, φ.left_inv hps]

/-- **The cobordism of a level surface**: the surface flattened at the top, from the empty link
to the knot. -/
theorem IsLevelSurface.exists_linkCobordism {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    {F : Set SpaceTime} (hF : IsLevelSurface F k) {g : ℕ} (hg : Surface.IsOfType F g 1 0)
    (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    ∃ S : LinkCobordism L₀ k, Surface.IsOfType S.surface g (0 + 1) 0 := by
  classical
  obtain ⟨cs, hman, hsd, hinj, -⟩ := hF.exists_chartedSpace
  let _ := cs
  have _ := hman
  have ho : Manifold.IsOrientableB (𝓡∂ 2) F := hg.isOrientable
  obtain ⟨o⟩ := ho
  obtain ⟨ε, β, U, hε, hUo, hβ, hper, hβ0, hmem, hβinj, hloc⟩ :=
    exists_levelStripCoordinates (fun x hx => hF.snd_le_one hx) hF.mem
      fun t => hF.chart _ (hF.mem t)
  have hkcar : ∀ x, x ∈ k.carrier ↔ (x, (1 : ℝ)) ∈ F := fun x => by
    have h := Set.ext_iff.1 hF.top (x, 1)
    simp only [mem_inter_iff, mem_ofPred_eq, and_true, mem_range, Prod.mk.injEq] at h
    simp only [Link.carrier, mem_iUnion, Fin.exists_fin_one, mem_range]
    exact h.symm
  -- the surface away from the strip stays below a height less than `1`
  obtain ⟨η, hη, hηε, hη1, hηU⟩ : ∃ η : ℝ, 0 < η ∧ η < ε ∧ η < 1 ∧
      ∀ x ∈ F, 1 - η ≤ x.2 → x ∈ U := by
    obtain ⟨c, hc, hle⟩ := (hF.isCompact.diff hUo).exists_forall_le'
        (f := fun x : SpaceTime => 1 - x.2)
      (continuous_const.sub continuous_snd).continuousOn (a := 0) fun x hx => by
      refine sub_pos.2 (lt_of_le_of_ne (hF.snd_le_one hx.1) fun h1 => hx.2 ?_)
      obtain ⟨t, ht⟩ := (Set.ext_iff.1 hF.top x).1 ⟨hx.1, h1⟩
      obtain ⟨⟨-, hu⟩, -⟩ := hmem 0 t le_rfl hε
      rw [hβ0] at hu
      exact (show (k 0 t, (1 : ℝ)) = x from ht) ▸ hu
    refine ⟨min (min c ε) 1 / 2, by positivity, ?_, ?_, fun x hx h => ?_⟩
    · linarith [min_le_left (min c ε) 1, min_le_right c ε]
    · linarith [min_le_right (min c ε) 1]
    · by_contra hxU
      linarith [hle x ⟨hx, hxU⟩, min_le_left (min c ε) 1, min_le_left c ε]
  obtain ⟨m, hm, hmF⟩ := hF.isCompact.exists_forall_le' (f := fun x : SpaceTime => x.2)
    continuous_snd.continuousOn (a := 0) hF.pos
  obtain ⟨τ, hτs, hτid, hτone, hτ1, hτa⟩ := exists_heightFlattening hη
  obtain ⟨B, hB, hBs, hBflat, hBper, hBinj, hBsurj, hBopen⟩ :=
    exists_band_parametrization (F := F) (U := U) (a := 1 - η) hβ hper hmem hβinj hloc
      (fun x hx h => hηU x hx h.le) hτs hτ1 hτa (by linarith)
  set low : ℝ := 1 - η / 2 with hlow
  set C : Set SpaceTime := {p | (p.1, τ p.2) ∈ F} with hC
  have hCF : ∀ p : SpaceTime, p.2 ≤ low → (p ∈ C ↔ p ∈ F) := fun p hp => by
    simp only [hC, mem_ofPred_eq, hτid p.2 hp, Prod.mk.eta]
  -- the orientation of the overlap of the band with the surface
  set Vo : Set (ℝ × ℝ) := univ ×ˢ Ioo (1 - η) low with hVo
  have hVoF : ∀ v ∈ Vo, B v ∈ F := fun v hv => by
    have h := (hBflat v hv.2.1).2
    rwa [hτid v.2 hv.2.2.le, show ((B v).1, v.2) = B v from
      Prod.ext rfl (by rw [hB])] at h
  obtain ⟨c, hc, hcpos⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ v (hv : v ∈ Vo),
      0 < wedge (surfaceFrame o c ⟨B v, hVoF v hv⟩)
        (fderiv ℝ B v (1, 0)) (fderiv ℝ B v (0, 1)) := by
    rcases wedge_surfaceFrame_pos_or_neg hsd hinj o one_ne_zero (isOpen_univ.prod isOpen_Ioo)
      (isPreconnected_univ.prod isPreconnected_Ioo) (hBs.mono fun v hv => ⟨hv.1, hv.2.1⟩) hVoF
      (fun v hv => hBinj v hv.2.1) with h | h
    · exact ⟨1, one_ne_zero, h⟩
    · refine ⟨-1, by norm_num, fun v hv => ?_⟩
      have h' := h v hv
      simp only [surfaceFrame, wedge, smul_apply, smul_eq_mul] at h' ⊢
      linarith
  -- the coframe
  let bandForms : ℝ × ℝ → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun v =>
    (sqForm (fderiv ℝ B v (1, 0)), sqForm (fderiv ℝ B v (0, 1)))
  let cf : SpaceTime → (SpaceTime →L[ℝ] ℝ) × (SpaceTime →L[ℝ] ℝ) := fun p =>
    if p.2 < low then (if h : p ∈ F then surfaceFrame o c ⟨p, h⟩ else 0)
    else if h : ∃ w : ℝ × ℝ, B w = p then bandForms h.choose else 0
  have hcfband : ∀ v : ℝ × ℝ, low ≤ v.2 → cf (B v) = bandForms v := by
    intro v hv
    have hh : (B v).2 = v.2 := by rw [hB]
    have he : ∃ w : ℝ × ℝ, B w = B v := ⟨v, rfl⟩
    simp only [cf, if_neg (not_lt.2 (hh.symm ▸ hv)), dif_pos he]
    have hs := he.choose_spec
    have h2 : he.choose.2 = v.2 :=
      ((congrArg Prod.snd (hB he.choose)).symm.trans (congrArg Prod.snd hs)).trans hh
    have he' : he.choose = (he.choose.1, v.2) := Prod.ext rfl h2
    rw [he'] at hs
    obtain ⟨-, -, hd⟩ := hBper _ v.1 v.2 (by linarith) hs
    rw [he']
    simp only [bandForms, hd]
  -- charts
  have hBpos : ∀ v : ℝ × ℝ, 1 - η < v.2 →
      0 < wedge (cf (B v)) (fderiv ℝ B v (1, 0)) (fderiv ℝ B v (0, 1)) := by
    intro v hv
    rcases lt_or_ge v.2 low with h | h
    · have hvo : v ∈ Vo := ⟨mem_univ _, hv, h⟩
      have hh : (B v).2 < low := by rw [hB]; exact h
      simp only [cf, if_pos hh, dif_pos (hVoF v hvo)]
      exact hcpos v hvo
    · rw [hcfband v h]
      refine wedge_sqForm_pos (areaSq_pos fun x y hxy => ?_)
      rw [← continuousLinearMap_apply_prodMk] at hxy
      have h0 := hBinj v hv (hxy.trans (map_zero _).symm)
      exact ⟨congrArg Prod.fst h0, congrArg Prod.snd h0⟩
  have hchart : ∀ p ∈ C, ∃ V φ, IsPositiveChart C cf V φ ∧ p ∈ φ '' V := by
    intro p hp
    rcases lt_or_ge (1 - η) p.2 with hpa | hpa
    · obtain ⟨t, ht⟩ := hBsurj p hpa hp
      refine ⟨Ioo (t - Real.pi) (t + Real.pi) ×ˢ Ioi (1 - η), B,
        ⟨isOpen_Ioo.prod isOpen_Ioi, hBs.mono (prod_mono (subset_univ _) subset_rfl),
          fun x hx y hy hxy => ?_, fun V' hV' hV'o =>
            hBopen V' hV'o (hV'.trans (prod_mono (subset_univ _) subset_rfl)),
          fun v hv => hBpos v hv.2⟩,
        (t, p.2), ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hpa⟩, ht⟩
      have h2 : x.2 = y.2 := by
        have := congrArg Prod.snd hxy
        rwa [hB, hB] at this
      obtain ⟨j, hj, -⟩ := hBper x.1 y.1 x.2 hx.2 (hxy.trans (by rw [h2]))
      have h3 : |(j : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> nlinarith [hx.1.1, hx.1.2, hy.1.1, hy.1.2, Real.pi_pos]
      rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |j| < 1), Int.cast_zero, zero_mul,
        add_zero] at hj
      exact Prod.ext hj h2
    · have hpl : p.2 < low := by linarith
      obtain ⟨V, ψ, hVo, hVc, hψ, hψi, hψF, hψd, ⟨v₀, hv₀, hv₀p⟩, hψo⟩ :=
        hF.exists_param (b := low) (by linarith) ((hCF p hpl.le).1 hp) hpl
      have hcf : ∀ v (hv : v ∈ V), cf (ψ v) = surfaceFrame o c ⟨ψ v, (hψF v hv).1⟩ := fun v hv => by
        simp only [cf, if_pos (hψF v hv).2, dif_pos (hψF v hv).1]
      have himg : ∀ V' ⊆ V, IsOpen V' → ∃ O : Set SpaceTime, IsOpen O ∧ ψ '' V' = C ∩ O := by
        intro V' hV' hV'o
        obtain ⟨O, hO, hOb, hOeq⟩ := hψo V' hV' hV'o
        refine ⟨O, hO, hOeq.trans ?_⟩
        ext x
        exact and_congr_left fun hx => (hCF x (hOb hx).le).symm
      rcases wedge_surfaceFrame_pos_or_neg hsd hinj o hc hVo hVc hψ (fun v hv => (hψF v hv).1)
        hψd with h | h
      · exact ⟨V, ψ, ⟨hVo, hψ, hψi, himg, fun v hv => by rw [hcf v hv]; exact h v hv⟩,
          v₀, hv₀, hv₀p⟩
      · refine ⟨_, _, isPositiveChart_comp_swap hVo hψ hψi himg (fun v hv => by
          rw [wedge_swap, hcf v hv]
          exact neg_pos.2 (h v hv)), v₀.swap, by simpa using hv₀, ?_⟩
        simp [hv₀p]
  -- the homeomorphism with the surface
  have hUF : ∀ x ∈ F, x ∈ U → ∃ t, β (1 - x.2, t) = x := fun x hx hxU => by
    obtain ⟨-, -, N, hN, θ, -, hθ⟩ := hloc x ⟨hx, hxU⟩
    exact ⟨θ x, hθ x ⟨hx, mem_of_mem_nhds hN⟩⟩
  let G : F → SpaceTime := fun x =>
    if h : 1 - η < (x : SpaceTime).2 then
      B ((hUF x x.2 (hηU x x.2 h.le)).choose, (x : SpaceTime).2)
    else x
  have hG1 : ∀ (x : F) (t : ℝ), 1 - η < (x : SpaceTime).2 → β (1 - (x : SpaceTime).2, t) = x →
      G x = B (t, (x : SpaceTime).2) := by
    intro x t h ht
    simp only [G, dif_pos h]
    have hspec := (hUF x x.2 (hηU x x.2 h.le)).choose_spec
    have hx0 : 0 ≤ 1 - (x : SpaceTime).2 := sub_nonneg.2 (hF.snd_le_one x.2)
    obtain ⟨j, hj⟩ := hβinj _ _ t hx0 (by linarith) (hspec.trans ht.symm)
    rw [hB, hB]
    refine Prod.ext ?_ rfl
    show (β (1 - τ (x : SpaceTime).2, _)).1 = (β (1 - τ (x : SpaceTime).2, t)).1
    have hp : Function.Periodic (fun t => β (1 - τ (x : SpaceTime).2, t)) (2 * Real.pi) := fun t =>
      hper _ t
    have h' : (hUF x x.2 (hηU x x.2 h.le)).choose = t + j * (2 * Real.pi) := by linarith
    rw [h']
    exact congrArg Prod.fst ((hp.int_mul j) t)
  have hG2 : ∀ x : F, (x : SpaceTime).2 < low → G x = x := by
    intro x hx
    rcases lt_or_ge (1 - η) (x : SpaceTime).2 with h | h
    · obtain ⟨t, ht⟩ := hUF x x.2 (hηU x x.2 h.le)
      rw [hG1 x t h ht, hB, hτid _ hx.le]
      exact Prod.ext (congrArg Prod.fst ht :) rfl
    · simp only [G, dif_neg (not_lt.2 h)]
  have hGsnd : ∀ x : F, (G x).2 = (x : SpaceTime).2 := fun x => by
    simp only [G]
    split_ifs
    · rw [hB]
    · rfl
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => by
    rcases lt_or_ge (x : SpaceTime).2 low with h | h
    · exact continuousAt_subtype_val.congr (eventually_of_mem
        ((isOpen_Iio.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds h)
        fun y hy => (hG2 y hy).symm)
    · have ha : 1 - η < (x : SpaceTime).2 := by linarith
      obtain ⟨-, -, N, hN, θ, hθs, hθ⟩ := hloc x ⟨x.2, hηU x x.2 ha.le⟩
      have hev : ∀ᶠ y : F in 𝓝 x, (y : SpaceTime) ∈ N ∧ 1 - η < (y : SpaceTime).2 :=
        (show ∀ᶠ y : F in 𝓝 x, (y : SpaceTime) ∈ N from
          continuous_subtype_val.continuousAt.preimage_mem_nhds hN).and
          ((isOpen_Ioi.preimage (continuous_snd.comp continuous_subtype_val)).mem_nhds ha)
      refine ContinuousAt.congr ?_ (hev.mono fun y hy =>
        (hG1 y (θ y) hy.2 (hθ y ⟨y.2, hy.1⟩)).symm)
      refine ContinuousAt.comp (g := B) (f := fun y : F => (θ y, (y : SpaceTime).2)) ?_ ?_
      · exact hBs.continuousOn.continuousAt
          ((isOpen_univ.prod isOpen_Ioi).mem_nhds ⟨mem_univ _, ha⟩)
      · exact (ContinuousAt.comp (g := θ) (f := fun y : F => (y : SpaceTime))
          (hθs.continuousOn.continuousAt hN) continuousAt_subtype_val).prodMk
          (continuous_snd.comp continuous_subtype_val).continuousAt
  have hGinj : Function.Injective G := by
    intro x y hxy
    have hh : (x : SpaceTime).2 = (y : SpaceTime).2 := by rw [← hGsnd x, ← hGsnd y, hxy]
    rcases lt_or_ge (x : SpaceTime).2 low with h | h
    · rw [hG2 x h, hG2 y (hh ▸ h)] at hxy
      exact Subtype.ext hxy
    · have ha : 1 - η < (x : SpaceTime).2 := by linarith
      obtain ⟨t, ht⟩ := hUF x x.2 (hηU x x.2 ha.le)
      obtain ⟨t', ht'⟩ := hUF y y.2 (hηU y y.2 (hh ▸ ha.le))
      rw [hG1 x t ha ht, hG1 y t' (hh ▸ ha) ht', ← hh] at hxy
      obtain ⟨j, hj, -⟩ := hBper t t' _ ha hxy
      have hp : Function.Periodic (fun s => β (1 - (x : SpaceTime).2, s)) (2 * Real.pi) := fun s =>
        hper _ s
      rw [hj, show β (1 - (x : SpaceTime).2, t' + j * (2 * Real.pi)) = β (1 - (x : SpaceTime).2,
          t') from
        (hp.int_mul j) t', hh, ht'] at ht
      exact Subtype.ext ht.symm
  have hrange : range G = C ∩ {p : SpaceTime | 0 ≤ p.2 ∧ p.2 ≤ 1} := by
    ext p
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, by rw [mem_ofPred_eq, hGsnd]; exact ⟨(hF.pos x x.2).le, hF.snd_le_one x.2⟩⟩
      rcases lt_or_ge (x : SpaceTime).2 low with h | h
      · rw [hG2 x h]
        exact (hCF x h.le).2 x.2
      · have ha : 1 - η < (x : SpaceTime).2 := by linarith
        obtain ⟨t, ht⟩ := hUF x x.2 (hηU x x.2 ha.le)
        rw [hG1 x t ha ht]
        show ((B (t, (x : SpaceTime).2)).1, τ (B (t, (x : SpaceTime).2)).2) ∈ F
        rw [show (B (t, (x : SpaceTime).2)).2 = (x : SpaceTime).2 by rw [hB]]
        exact (hBflat (t, (x : SpaceTime).2) ha).2
    · rintro ⟨hp, hp0, hp1⟩
      rcases lt_or_ge p.2 low with h | h
      · exact ⟨⟨p, (hCF p h.le).1 hp⟩, hG2 ⟨p, (hCF p h.le).1 hp⟩ h⟩
      · have ha : 1 - η < p.2 := by linarith
        obtain ⟨t, ht⟩ := hBsurj p ha hp
        obtain ⟨⟨hxF, -⟩, hxh⟩ := hmem (1 - p.2) t (sub_nonneg.2 hp1) (by linarith)
        have hx2 : (β (1 - p.2, t)).2 = p.2 := by linarith
        refine ⟨⟨_, hxF⟩, ?_⟩
        rw [hG1 ⟨_, hxF⟩ t (by rw [hx2]; exact ha) (by rw [hx2]), hx2, ht]
  let S : LinkCobordism L₀ k :=
    { carrier := C
      coframe := cf
      exists_chart' := hchart
      isCompact' := hrange ▸ haveI := isCompact_iff_compactSpace.1 hF.isCompact
        isCompact_range hGc
      bottom' := by
        refine ⟨min m (1 - η), lt_min hm (by linarith), fun t ht => ⟨fun x => ?_, fun i => i.elim0⟩⟩
        have htl : t ≤ low := by linarith [ht.trans_le (min_le_right m (1 - η))]
        rw [hCF (x, t) htl]
        constructor
        · intro h
          exact absurd (hmF _ h) (not_le.2 (ht.trans_le (min_le_left _ _)))
        · intro h
          simp [Link.carrier] at h
      top' := by
        refine ⟨η / 4, by positivity, fun t ht => ⟨fun x => ?_, fun i s => ?_⟩⟩
        · show (x, τ t) ∈ F ↔ _
          rw [hτone t ht.le, hkcar]
        · obtain rfl : i = 0 := Subsingleton.elim i 0
          have hev : B =ᶠ[𝓝 (s, t)] fun q : ℝ × ℝ => (k 0 q.1, q.2) :=
            eventually_of_mem ((isOpen_Ioi.preimage continuous_snd).mem_nhds
              (show (s, t).2 ∈ Ioi (1 - η / 4) from ht)) fun q hq => by
                rw [hB, hτone q.2 (le_of_lt hq), sub_self, hβ0]
          rw [show ((k 0 s, t) : SpaceTime) = B (s, t) from hev.self_of_nhds.symm,
            hcfband (s, t) (by show low ≤ t; linarith)]
          simp only [bandForms, hev.fderiv_eq]
          rw [k.fderiv_cylinderMap_fst, k.fderiv_cylinderMap_snd, collarCoframe_eq_sqForm] }
  refine ⟨S, ?_⟩
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.isCompact
  have h : S.surface = range G := hrange.symm
  rw [h]
  exact hg.of_homeomorph (hGc.isClosedEmbedding hGinj).isEmbedding.toHomeomorph

/-- **The slab surface of a slice surface.**  A knot of the 3-sphere with a slice surface of genus
`g` is isotopic to the image of a knot of `ℝ³` which is, with the empty link, the boundary of a
slab surface of genus `g`. -/
theorem IsSliceSurface.exists_slabSurface
    {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {S : Set (EuclideanSpace ℝ (Fin 4))} {g : ℕ} (h : IsSliceSurface K S g) :
    ∃ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
      (L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0),
      K.IsotopicB k.toSphere ∧ Nonempty (SlabSurface L₀ k g) := by
  obtain ⟨k, F, hF, hK, -, hg⟩ := h.exists_isLevelSurface
  let L₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 }
  obtain ⟨C, hC⟩ := hF.exists_linkCobordism hg L₀
  exact ⟨k, L₀, hK, C.nonempty_slabSurface hC⟩

end Knot
