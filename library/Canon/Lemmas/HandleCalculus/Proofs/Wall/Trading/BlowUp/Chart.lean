/-
Coordinates along a field at a point of a cut.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Basic

/-!
# Coordinates along a field at a point of a cut

A parametrisation of the cut near one of its points, pushed along the flow and measured by the
cut, gives coordinates in which the cut is the last one and the field is a positive multiple of
the last coordinate direction.

## Main results

* `HandleCalculus.Wall.BlowUp.exists_flowChart`: the coordinates.
-/

open Set Function Filter Topology Metric Module Canon
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall.BlowUp

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {Γ : E3 → M}

/-- The differential of a surface of points moved along the flow, at time zero. -/
private theorem mfderiv_flowOut (hφ : IsFlowOf φ X) {x₀ : E3}
    (hΓ : ContMDiffAt (𝓡 3) (𝓡 4) ∞ Γ x₀) (a : E3) (b : ℝ) :
    (mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) (fun p : E3 × ℝ => φ p.2 (Γ p.1)) (x₀, 0) (a, b) :
        EuclideanSpace ℝ (Fin 4)) =
      @HAdd.hAdd (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)) _ _
        (mfderiv (𝓡 3) (𝓡 4) Γ x₀ a) (b • X (Γ x₀)) := by
  have hG : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ)) (𝓡 4) (fun p : E3 × ℝ => φ p.2 (Γ p.1))
      (x₀, (0 : ℝ)) :=
    (hφ.contMDiff.contMDiffAt.comp (x₀, (0 : ℝ))
      (contMDiffAt_snd.prodMk (hΓ.comp (x₀, (0 : ℝ)) contMDiffAt_fst))).mdifferentiableAt (by simp)
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine (mfderiv_prod_eq_add_apply hG).trans ?_
  have h1 : (fun z : E3 => φ 0 (Γ z)) = Γ := funext fun z => hφ.map_zero _
  have h2 := (hφ.isIntegralCurve (Γ x₀) 0).mfderiv
  show mfderiv (𝓡 3) (𝓡 4) (fun z : E3 => φ 0 (Γ z)) x₀ a +
    mfderiv 𝓘(ℝ) (𝓡 4) (fun t : ℝ => φ t (Γ x₀)) 0 b = _
  rw [h1, h2]
  show _ + b • X (φ 0 (Γ x₀)) = _
  rw [hφ.map_zero]

/-- **Coordinates along the field at a point of the cut.** -/
theorem exists_flowChart
    (hX : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M))
    (hφ : IsFlowOf φ X) (hh : IsFlowCut X h) {x₀ : E3}
    (hΓ : ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡 3) (𝓡 4) ∞ Γ x) (hΓ0 : ∀ᶠ x in 𝓝 x₀, h (Γ x) = 0)
    (hΓd : Injective (mfderiv (𝓡 3) (𝓡 4) Γ x₀)) {U : Set M} (hU : U ∈ 𝓝 (Γ x₀)) :
    ∃ (Θ : E3 × ℝ → M) (r : ℝ), 0 < r ∧
      (∀ p ∈ ball ((x₀, 0) : E3 × ℝ) r, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × ℝ) (𝓡 4) ∞ Θ p) ∧
      InjOn Θ (ball (x₀, 0) r) ∧ MapsTo Θ (ball (x₀, 0) r) U ∧
      (∀ p ∈ ball ((x₀, 0) : E3 × ℝ) r, h (Θ p) = p.2 ∧ ∃ ρ : ℝ, 0 < ρ ∧
        mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ p ((0 : E3), (1 : ℝ)) = ρ • X (Θ p)) ∧
      ∀ x, (x, (0 : ℝ)) ∈ ball ((x₀, 0) : E3 × ℝ) r → Θ (x, 0) = Γ x := by
  set G : E3 × ℝ → M := fun p => φ p.2 (Γ p.1) with hG_def
  set K : E3 × ℝ → E3 × ℝ := fun p => (p.1, h (G p))
  set c : E3 × ℝ := (x₀, 0)
  have hG0 : G c = Γ x₀ := hφ.map_zero _
  have hGs : ∀ᶠ p in 𝓝 c, ContMDiffAt 𝓘(ℝ, E3 × ℝ) (𝓡 4) ∞ G p := by
    filter_upwards [continuous_fst.continuousAt.eventually hΓ] with p hp
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hφ.contMDiff.contMDiffAt.comp p (contMDiffAt_snd.prodMk (hp.comp p contMDiffAt_fst))
  have hGc : ContMDiffAt 𝓘(ℝ, E3 × ℝ) (𝓡 4) ∞ G c := hGs.self_of_nhds
  have hpos : 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀) (X (Γ x₀)) :=
    hh.pos _ hΓ0.self_of_nhds
  have hdh : ∀ a, mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀) (mfderiv (𝓡 3) (𝓡 4) Γ x₀ a) = 0 := fun a => by
    have hc := mfderiv_comp x₀ (hh.contMDiff.mdifferentiableAt (by simp))
      (hΓ.self_of_nhds.mdifferentiableAt (by simp))
    have hz : h ∘ Γ =ᶠ[𝓝 x₀] fun _ => 0 := hΓ0
    rw [hz.mfderiv_eq, mfderiv_const] at hc
    exact (DFunLike.congr_fun hc a).symm
  have hDh : ∀ (a : E3) (b : ℝ),
      mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h (G c) (mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) G c (a, b)) =
        b * differential (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀) (X (Γ x₀)) := fun a b => by
    rw [mfderiv_flowOut hφ hΓ.self_of_nhds, hG0]
    refine ((differential (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀)).map_add _ (b • X (Γ x₀))).trans ?_
    have e1 : differential (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀) (mfderiv (𝓡 3) (𝓡 4) Γ x₀ a) = 0 := hdh a
    rw [e1, map_smul, zero_add, smul_eq_mul]
  have hfr : finrank ℝ (E3 × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hGb : Bijective (mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) G c) := by
    let D : E3 × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) G c
    have hD : Injective D := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hab
      have hb := hDh a b
      rw [show mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) G c (a, b) = 0 from hab, map_zero] at hb
      obtain rfl : b = 0 := (mul_eq_zero.1 hb.symm).resolve_right hpos.ne'
      have ha := mfderiv_flowOut hφ hΓ.self_of_nhds a 0
      have ha' : (mfderiv (𝓡 3) (𝓡 4) Γ x₀ a : EuclideanSpace ℝ (Fin 4)) = 0 := by
        have h0 := ha.symm.trans hab
        exact (add_zero (M := EuclideanSpace ℝ (Fin 4)) _).symm.trans
          ((congrArg _ (zero_smul ℝ (X (Γ x₀))).symm).trans h0)
      exact Prod.ext (hΓd (ha'.trans (map_zero _).symm)) rfl
    exact ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr
      (f := D.toLinearMap)).1 hD⟩
  have hKs : ∀ᶠ p in 𝓝 c, ContMDiffAt 𝓘(ℝ, E3 × ℝ) 𝓘(ℝ, E3 × ℝ) ∞ K p := by
    filter_upwards [hGs] with p hp
    exact contDiffAt_fst.contMDiffAt.prodMk_space (hh.contMDiff.contMDiffAt.comp p hp)
  have hKb : Bijective (mfderiv 𝓘(ℝ, E3 × ℝ) 𝓘(ℝ, E3 × ℝ) K c) := by
    rw [mfderiv_eq_fderiv]
    show Bijective (fderiv ℝ K c : E3 × ℝ → E3 × ℝ)
    have hd : ∀ v : E3 × ℝ, fderiv ℝ K c v =
        (v.1, v.2 * differential (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀) (X (Γ x₀))) := fun v => by
      have hc := mfderiv_comp c (hh.contMDiff.mdifferentiableAt (by simp))
        (hGc.mdifferentiableAt (by simp))
      have hdiff : DifferentiableAt ℝ (h ∘ G) c :=
        ((hh.contMDiff.contMDiffAt.comp c hGc).mdifferentiableAt (by simp)).differentiableAt
      rw [show K = fun p => (p.1, (h ∘ G) p) from rfl,
        DifferentiableAt.fderiv_prodMk differentiableAt_fst hdiff, fderiv_fst]
      refine Prod.ext rfl ?_
      show fderiv ℝ (h ∘ G) c v = _
      rw [← mfderiv_eq_fderiv, hc]
      exact hDh v.1 v.2
    refine ⟨fun v w hvw => ?_, fun w =>
      ⟨(w.1, w.2 / differential (𝓡 4) 𝓘(ℝ, ℝ) h (Γ x₀) (X (Γ x₀))), ?_⟩⟩
    · have e := (hd v).symm.trans ((congrArg id hvw).trans (hd w))
      exact Prod.ext (Prod.ext_iff.1 e).1 (mul_right_cancel₀ hpos.ne' (Prod.ext_iff.1 e).2)
    · exact (hd _).trans (Prod.ext rfl (div_mul_cancel₀ _ hpos.ne'))
  have hGl := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hGs hGb
  have hKl := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hKs hKb
  have hKc : K c = c := Prod.ext rfl (by show h (G c) = 0; rw [hG0]; exact hΓ0.self_of_nhds)
  set L := hKl.localInverse
  have hLc : L c = c := by
    have h1 := hKl.localInverse_left_inv hKl.localInverse_mem_target
    rwa [hKc] at h1
  have hcs : c ∈ L.source := by simpa [hKc] using hKl.localInverse_mem_source
  have hLt : ContinuousAt L c :=
    (hKc ▸ hKl.localInverse_contMDiffAt).continuousAt
  have hev : ∀ᶠ p in 𝓝 c, p ∈ L.source ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E3 × ℝ) 𝓘(ℝ, E3 × ℝ) ∞ L p ∧
      IsLocalDiffeomorphAt 𝓘(ℝ, E3 × ℝ) (𝓡 4) ∞ G (L p) ∧ G (L p) ∈ U ∧
      0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (G (L p)) (X (G (L p))) := by
    have hUG : G ⁻¹' U ∈ 𝓝 c := hGc.continuousAt.preimage_mem_nhds (hG0.symm ▸ hU)
    obtain ⟨Φ, hcΦ, hΦ⟩ := hGl
    have h3 : ∀ᶠ q in 𝓝 c, IsLocalDiffeomorphAt 𝓘(ℝ, E3 × ℝ) (𝓡 4) ∞ G q ∧ G q ∈ U ∧
        0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (G q) (X (G q)) := by
      have hp : ∀ᶠ q in 𝓝 c, 0 < differential (𝓡 4) 𝓘(ℝ, ℝ) h (G q) (X (G q)) :=
        ((continuous_differential_apply hX hh.contMDiff).continuousAt.comp
          hGc.continuousAt).eventually (lt_mem_nhds (show 0 <
            differential (𝓡 4) 𝓘(ℝ, ℝ) h (G c) (X (G c)) by rw [hG0]; exact hpos))
      filter_upwards [Φ.open_source.mem_nhds hcΦ, hUG, hp] with q hq hqU hqs
      exact ⟨⟨Φ, hq, hΦ⟩, hqU, hqs⟩
    filter_upwards [L.open_source.mem_nhds hcs,
      (hLt.tendsto.eventually (hLc.symm ▸ h3) : ∀ᶠ p in 𝓝 c, _)] with p hp hq
    exact ⟨hp, ⟨L, hp, fun _ _ => rfl⟩, hq.1, hq.2.1, hq.2.2⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨Φ, hcΦ, hΦ⟩ := hGl
  obtain ⟨r₁, hr₁, hball'⟩ := Metric.mem_nhds_iff.1
    (inter_mem (L.open_source.mem_nhds hcs)
      (hLt.preimage_mem_nhds (hLc.symm ▸ Φ.open_source.mem_nhds hcΦ)))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.1 hΓ0
  set r := min (min r₀ r₁) r₂
  have hzero : ∀ x, (x, (0 : ℝ)) ∈ ball c r → h (Γ x) = 0 := fun x hx => hball₂ x <| by
    rw [mem_ball, Prod.dist_eq, max_lt_iff] at hx
    exact mem_ball.2 (hx.1.trans_le (min_le_right _ _))
  have hb₀ : ball c r ⊆ ball c r₀ := ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
  have hb₁ : ball c r ⊆ ball c r₁ := ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
  have hLr : ∀ p ∈ L.source, (L p).1 = p.1 ∧ h (G (L p)) = p.2 := fun p hp => by
    have h1 : ((L p).1, h (G (L p))) = p := hKl.localInverse_right_inv hp
    exact ⟨(Prod.ext_iff.1 h1).1, (Prod.ext_iff.1 h1).2⟩
  refine ⟨G ∘ L, r, lt_min (lt_min hr₀ hr₁) hr₂, fun p hp => ?_, fun p hp q hq e => ?_,
    fun p hp => (hball p (hb₀ hp)).2.2.2.1, fun p hp => ⟨(hLr p (hball p (hb₀ hp)).1).2, ?_⟩,
    fun x hx => ?_⟩
  · obtain ⟨-, hLp, hGp, -⟩ := hball p (hb₀ hp)
    exact hLp.comp (𝓡 4) M hGp
  · obtain ⟨hpL, hpΦ⟩ := hball' (hb₁ hp)
    obtain ⟨hqL, hqΦ⟩ := hball' (hb₁ hq)
    have e' : Φ (L p) = Φ (L q) := (hΦ hpΦ).symm.trans (e.trans (hΦ hqΦ))
    exact L.injOn hpL hqL (Φ.toPartialEquiv.injOn hpΦ hqΦ e')
  · obtain ⟨hpL, hLp, hGp, -, hposp⟩ := hball p (hb₀ hp)
    -- along the last coordinate only the time changes
    set Θ := G ∘ L
    have hline : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, E3 × ℝ) (fun κ : ℝ => (p.1, κ)) p.2
        (ContinuousLinearMap.inr ℝ E3 ℝ) :=
      ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)).hasMFDerivAt.congr_mfderiv
        (by ext <;> simp)
    set τ : ℝ → ℝ := fun κ => (L (p.1, κ)).2
    have hτ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) τ p.2 := by
      have h1 : MDifferentiableAt 𝓘(ℝ, E3 × ℝ) 𝓘(ℝ, E3 × ℝ) L (p.1, p.2) :=
        hLp.mdifferentiableAt (by simp)
      exact (contDiff_snd.contMDiff.mdifferentiableAt (n := ∞) (by simp)).comp p.2
        (h1.comp p.2 hline.mdifferentiableAt)
    have hΘl : Θ ∘ (fun κ : ℝ => (p.1, κ)) =ᶠ[𝓝 p.2]
        (fun t => φ t (Γ p.1)) ∘ τ := by
      filter_upwards [(Continuous.prodMk_right p.1).continuousAt.preimage_mem_nhds
        (L.open_source.mem_nhds hpL)] with κ hκ
      show φ (L (p.1, κ)).2 (Γ (L (p.1, κ)).1) = _
      rw [(hLr _ hκ).1]
      rfl
    have hΘp : MDifferentiableAt 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ p :=
      (hLp.comp (𝓡 4) M hGp).mdifferentiableAt (by simp)
    have hc1 : (mfderiv 𝓘(ℝ) (𝓡 4) (Θ ∘ fun κ : ℝ => (p.1, κ)) p.2 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 4)) = mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ p ((0 : E3), (1 : ℝ)) := by
      rw [mfderiv_comp p.2 hΘp hline.mdifferentiableAt, hline.mfderiv]
      rfl
    have hφd := hφ.isIntegralCurve (Γ p.1) (τ p.2)
    have hend : φ (τ p.2) (Γ p.1) = Θ p := by
      show φ (L p).2 (Γ p.1) = φ (L p).2 (Γ (L p).1)
      rw [(hLr p hpL).1]
    have hc2 : (mfderiv 𝓘(ℝ) (𝓡 4) (Θ ∘ fun κ : ℝ => (p.1, κ)) p.2 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 4)) =
          (show ℝ from mfderiv 𝓘(ℝ) 𝓘(ℝ) τ p.2 (1 : ℝ)) • X (Θ p) := by
      rw [hΘl.mfderiv_eq, mfderiv_comp p.2 hφd.mdifferentiableAt hτ, hφd.mfderiv]
      show (show ℝ from mfderiv 𝓘(ℝ) 𝓘(ℝ) τ p.2 (1 : ℝ)) • X (φ (τ p.2) (Γ p.1)) = _
      rw [hend]
    set ρ : ℝ := mfderiv 𝓘(ℝ) 𝓘(ℝ) τ p.2 (1 : ℝ)
    refine ⟨ρ, ?_, hc1.symm.trans hc2⟩
    have hone : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h (Θ p)
        (mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ p ((0 : E3), (1 : ℝ))) = (1 : ℝ) := by
      have hid : h ∘ Θ =ᶠ[𝓝 p] Prod.snd := by
        filter_upwards [L.open_source.mem_nhds hpL] with q hq
        exact (hLr q hq).2
      have hc := mfderiv_comp p (hh.contMDiff.mdifferentiableAt (by simp)) hΘp
      rw [hid.mfderiv_eq, mfderiv_eq_fderiv, fderiv_snd] at hc
      exact (DFunLike.congr_fun hc ((0 : E3), (1 : ℝ))).symm
    have hpos' : 0 < ρ * differential (𝓡 4) 𝓘(ℝ, ℝ) h (Θ p) (X (Θ p)) := by
      rw [show mfderiv 𝓘(ℝ, E3 × ℝ) (𝓡 4) Θ p ((0 : E3), (1 : ℝ)) = ρ • X (Θ p) from
        hc1.symm.trans hc2] at hone
      have e := (differential (𝓡 4) 𝓘(ℝ, ℝ) h (Θ p)).map_smul ρ (X (Θ p))
      exact lt_of_lt_of_eq one_pos (hone.symm.trans e)
    exact pos_of_mul_pos_left hpos' hposp.le
  · obtain ⟨hxL, -⟩ := hball (x, 0) (hb₀ hx)
    obtain ⟨h1, h2⟩ := hLr (x, 0) hxL
    show φ (L (x, 0)).2 (Γ (L (x, 0)).1) = Γ x
    simp only at h1 h2
    have h3 : h (φ (L (x, 0)).2 (Γ x)) = 0 := by
      rw [show Γ x = Γ (L (x, 0)).1 from congrArg Γ h1.symm]
      exact h2
    rw [h1, hh.eq_of_zero hφ h3 (by rw [hφ.map_zero]; exact hzero x hx), hφ.map_zero]

end HandleCalculus.Wall.BlowUp

end
