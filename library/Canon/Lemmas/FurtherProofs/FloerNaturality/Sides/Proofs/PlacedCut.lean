/-
The circles of an official stabilisation as a cut of the new surface with a dual circle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SewnBase
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.PlumbingMarking
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialDisc
import Canon.Lemmas.FurtherProofs.FloerNaturality.Summand.Proofs.TorusDiffeomorph

/-!
# The cut of a placed stabilisation

The connected sum of a stabilisation is a surface sewn to the torus of two angles, and the new
circles are the coordinate circles of the torus. So surgery on the new lower circle gives the old
surface back, by a diffeomorphism that moves nothing off the disc of the sum, and the new upper
circle is dual to it.

## Main results

* `FurtherProofs.FloerNaturality.exists_sumMarking`: the connected sum as a sewn surface.
* `FurtherProofs.FloerNaturality.exists_placedCut`: the cut, the dual circle and the old surface.
-/

noncomputable section

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.PairBlend
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

/-- **A connected sum with a torus** is a surface sewn to the torus of two angles. -/
theorem exists_sumMarking {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
    {J : D.StructurePath} (K : StabilisationDatum D J) (ε : Ioo (0 : ℝ) (1 / 4)) :
    ∃ (c : BoundaryCoordinates D.Surface 1)
      (φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ K.ConnectedSum ε),
      (c.coord 0).target = ball 0 4 ∧ (c.coord 0).source ⊆ K.chart.symm '' closedBall 0 1 ∧
      IsOrientationPreservingOn φ univ ∧
      (∀ x ∉ K.chart.symm '' closedBall 0 1, φ (oldMap c x) = K.oldPart ε x) ∧
      (φ ∘ newMap c) '' range torusLower = K.newPart ε '' range K.lowerCircle ∧
      (φ ∘ newMap c) '' range torusUpper = K.newPart ε '' range K.upperCircle := by
  obtain ⟨ψ, hψ, hψl, hψu, hψw⟩ := exists_torus_diffeomorph K.isOfType
    K.isSmoothEmbedding_lowerCircle K.isSmoothEmbedding_upperCircle K.inter_eq K.positive
    K.torusChart_mem K.closedBall_subset_torusChart K.disjoint_torusDisc (r := 3) (by norm_num)
    Real.pi_gt_three
  obtain ⟨c₀, ht, hs₀, hc₀⟩ := exists_coordinates_chart K
  obtain ⟨hε, hε'⟩ := ε.2
  obtain ⟨c, hc, -⟩ := exists_isShrunkCoordinate c₀ ht hε (by linarith : (ε : ℝ) ≤ 1)
  obtain ⟨σ, _, hσ, -, hfix, -, hmem, hexp, hσo⟩ := exists_stretchFlow c₀ ht
    (a := 8 * ε + 2) (b := 4 * ε + 3) (by linarith) (by linarith) (by linarith)
  have hσ0 : ∀ x, σ 0 x = x := fun x =>
    (σ 0).injective ((hσ 0 0 x).symm.trans (congrArg (σ · x) (add_zero 0)))
  obtain ⟨φ, hφ, hold, hnew⟩ := exists_plumbingMarking (K.isPlumbing ε) K.closedBall_subset
    K.closedBall_subset_torusChart ε.2 (k := 48) (by norm_num) rfl hc hs₀ (fun x _ => hc₀ x)
    (ψ := ψ) (fun y _ => hψ y) hψw (s := σ (-Real.log 48)) (hσo _) fun v hv => by
      have hv' := mem_closedBall_zero_iff.1 hv
      have hn : ‖((48 : ℝ) : ℂ) * v‖ ≤ 4 * ε := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        linarith
      have hvt : v ∈ K.chart.target := K.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith))
      have hnt : ((48 : ℝ) : ℂ) * v ∈ K.chart.target :=
        K.closedBall_subset (mem_closedBall_zero_iff.2 (by linarith))
      have hx : K.chart.symm (((48 : ℝ) : ℂ) * v) ∈ (c₀.coord 0).source :=
        hs₀ ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith))
      have hx4 := hc₀ (K.chart.symm (((48 : ℝ) : ℂ) * v))
      rw [K.chart.right_inv hnt] at hx4
      have key := hexp (Real.log 48) (Real.log_nonneg (by norm_num)) _ hx (by
        rw [hx4, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
        linarith)
      have hxv : σ (Real.log 48) (K.chart.symm (((48 : ℝ) : ℂ) * v)) = K.chart.symm v := by
        refine (c₀.coord 0).injOn (hmem _ _ hx).1
          (hs₀ ▸ mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith))) (key.trans ?_)
        rw [hx4, hc₀, K.chart.right_inv hvt, Real.exp_neg, Real.exp_log (by norm_num)]
        push_cast
        ring
      rw [← hxv, ← hσ, neg_add_cancel, hσ0]
  have hnorm : ∀ {y : AngleTorus}, y ∉ (torusCoordinates.coord 0).source →
      3 / 4 < ‖centredLift y‖ := fun {y} hy => by
    rw [mem_torusCoordinates_source, not_lt] at hy
    linarith
  obtain ⟨hl, hu⟩ := forall_and.1 mk_notMem_torusCoord_source
  have hsub : (c.coord 0).source ⊆ K.chart.symm '' closedBall 0 1 := fun x hx =>
    image_mono ball_subset_closedBall (hs₀ ▸ ((hc.mem_source x).1 hx).1)
  refine ⟨c, φ, hc.target, hsub, hφ, fun x hx => ?_, ?_, ?_⟩
  · rw [(hold x ?_).2, hfix _ x (.inl fun h => hx (image_mono ball_subset_closedBall (hs₀ ▸ h)))]
    rw [oldMap_source]
    exact notMem_small_disc c fun h => hx (hsub h)
  · rw [← hψl, ← image_comp]
    exact image_congr fun y ⟨t, ht⟩ => (hnew y (hnorm (ht ▸ hl t))).2
  · rw [← hψu, ← image_comp]
    exact image_congr fun y ⟨t, ht⟩ => (hnew y (hnorm (ht ▸ hu t))).2

/-- **The circles of a placed stabilisation**: surgery on the new lower circle gives the old surface
back, and the new upper circle is dual to it. -/
theorem exists_placedCut {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
    {J : D.StructurePath} {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)}
    {J' : D'.StructurePath} {h : K.ConnectedSum ε ≃ₜ D'.Surface} (hp : K.IsPlacedBy ε D' J' h)
    {F F' : BasedSurface} {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn D.basepoint d)
    {d' : D'.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} (hd' : F'.IsReadOn D'.basepoint d') :
    ∃ (L : Cut F') (e : L.Dual) (β : Diffeo F L.base),
      L.curve.range = (fun t => d' (h (K.newPart ε (K.lowerCircle t)))) '' univ ∧
      e.curve.range = (fun t => d' (h (K.newPart ε (K.upperCircle t)))) '' univ ∧
      ∀ x ∉ K.chart.symm '' closedBall 0 1,
        β (d x) = L.cap.toFun (d' (h (K.oldPart ε x))) := by
  obtain ⟨hh, hh', -, -, -, hw, -⟩ := hp
  obtain ⟨c, φ, hc, hsub, hφ, hold, hl, hu⟩ := exists_sumMarking K ε
  let e : K.ConnectedSum ε ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface :=
    ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩
  let e' : K.ConnectedSum ε ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface :=
    ⟨h.toEquiv, BP.contMDiff_biholomorphism e, BP.contMDiff_biholomorphism e.symm⟩
  have hb : D.basepoint ∉ K.chart.symm '' closedBall 0 1 := fun hb =>
    disjoint_left.1 K.disjoint_disc hb (.inr rfl)
  have hread : F'.IsReadOn (oldMap c D.basepoint) (φ.trans (e'.trans d')) :=
    (hold _ hb ▸ (hw ▸ hd' : F'.IsReadOn (e' (K.oldPart ε D.basepoint)) d').comp
      (BP.isOrientationPreservingOn_biholomorphism e) :
        F'.IsReadOn (φ (oldMap c D.basepoint)) (e'.trans d')).comp hφ
  have hbc : D.basepoint ∉ (c.coord 0).source := fun h => hb (hsub h)
  obtain ⟨L, hL⟩ := Cut.exists_torusLower hc hbc hread
  obtain ⟨δ, hδ⟩ := Cut.exists_dual_torusUpper hc hbc hread hL
  obtain ⟨β, hβ⟩ := exists_sewnBase hc hbc hread hL hd
  have hr : ∀ {a : Circle → AngleTorus} {b : Circle → K.Torus},
      (φ ∘ newMap c) '' range a = K.newPart ε '' range b →
      φ.trans (e'.trans d') '' (newMap c '' range a) =
        (fun t => d' (h (K.newPart ε (b t)))) '' univ := by
    intro a b hab
    have h1 : φ.trans (e'.trans d') '' (newMap c '' range a) =
        (d' ∘ h) '' ((φ ∘ newMap c) '' range a) := by
      rw [image_comp φ, ← image_comp _ φ]
      rfl
    rw [h1, hab, ← image_comp, ← image_univ, ← image_comp]
    rfl
  refine ⟨L, δ, β, hL.trans (hr hl), hδ.trans (hr hu), fun x hx => ?_⟩
  rw [hβ x fun h => hx (hsub h), ← hold x hx]
  rfl

end FurtherProofs.FloerNaturality

end
