/-
The path of a stabilisation as a path of the data of a short neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.JoinedPaths
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.NeckData

/-!
# The path of a stabilisation

The connected sum of a stabilisation is a marking of the sewn surface of a short neck.  The product
region of its path, off the open set of the data of the diagram, is the image of tuples off the
standard open set of the neck.  So its path is a path of the data of the neck.

## Main results

* `FurtherProofs.FloerNaturality.isPath_official`: the path is a path of the data.
-/

open Set Metric Function Filter FloerAnalysis FloerAnalysis.Stab HeegaardFloer SymmetricProductSpace
open FloerAnalysis.PairBlend FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology NNReal

namespace FurtherProofs.FloerNaturality

section Tuples

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c : BoundaryCoordinates S 1} (hc : (c.coord 0).target = ball 0 4)

include hc in
/-- **The tuples off the standard open set** of a neck: one point far from the puncture of the torus
and the others off the coordinate disc, forming a tuple off the given set. -/
theorem appendPoint_notMem_neckNearDiagonal {d : ℕ} {V : Set (SymmetricProductSpace S d)}
    {x : SymmetricProductSpace S d} (hx : x ∉ V) (hxc : ∀ a ∈ points x, a ∉ (c.coord 0).source)
    {y : AngleTorus} (hy : 1 ≤ ‖centredLift y‖) :
    appendPoint (SymmetricProductSpace.map (oldMap c) x, newMap c y) ∉ neckNearDiagonal c V := by
  have hyc : newMap c y ∈ torusCore c := by
    refine mem_image_of_mem _ fun h => ?_
    have := (mem_torusDisc_iff (by norm_num) y).1 (image_mono ball_subset_closedBall h)
    linarith
  have hw : ∀ a ∈ points x, a ∈ wideCore c := fun a ha hn => by
    obtain ⟨v, hv, rfl⟩ := hn
    exact hxc _ ha ((c.coord 0).map_target (hc ▸ ball_subset_ball (by norm_num) hv))
  rintro (h | ⟨⟨x', e⟩, ⟨⟨hV, -⟩, hs⟩, he⟩)
  · exact h ⟨(x, newMap c y), ⟨hw, hyc⟩, rfl⟩
  · have hs' : (x, newMap c y) ∈ (splitChart (d := d) (oldPiece c) (isOpen_torusBand c)
        (disjoint_oldPiece_torusBand c)).source :=
      (mem_splitChart_source _ _ _).2
        ⟨fun a ha => wideCore_subset c (hw a ha), torusCore_subset_band c hc hyc⟩
    obtain ⟨rfl, -⟩ := Prod.mk.inj ((splitChart _ _ _).injOn hs hs' he)
    exact hx hV

end Tuples

variable {X : BasedThreeManifold} {n : AnalyticDiagram X.orientation} {hd : 0 < n.genus + 1 - 1}
  {J : n.StructurePath} (M : StabilisationDatum n J) (N : NeckPlace (AnalyticBridge.pointed n hd))
  (hN : (N.coord.coord 0).source = M.chart.symm '' ball 0 1 ∧
    ∀ x ∈ (N.coord.coord 0).source, N.coord.coord 0 x = 4 * M.chart x)
  {K : ℝ≥0} {l : ℝ} {c : BoundaryCoordinates n.Surface 1} (hc : IsShrunkCoordinate c N.coord l)
  {A' : AnalyticData (N.model hc)} {ε : Ioo (0 : ℝ) (1 / 4)}
  {ψ : AngleTorus ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Torus}
  (hψw : ∀ ζ ∈ closedBall (0 : ℂ) 1, ψ (centredProj ((3 : ℝ) * ζ)) = M.torusChart.symm ζ)
  {h : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.ConnectedSum ε}
  (ho : IsOrientationPreservingOn h univ)

include hN hψw in
/-- **The path of a stabilisation is a path of the data of the neck.** -/
theorem isPath_official (hl : 64 * l ≤ 1) (hA' : IsNeckData N hc (AnalyticBridge.data n hd) K A')
    (hV : A'.nearDiagonal = neckNearDiagonal c n.nearDiagonal)
    (hold : ∀ x ∉ (N.coord.coord 0).source, h (oldMap c x) = M.oldPart ε x)
    (hnew : ∀ y, 3 / 4 < ‖centredLift y‖ →
      ψ y ∈ (M.newPart ε).source ∧ h (newMap c y) = M.newPart ε (ψ y)) :
    (markedData (D := N.model hc) ⟨M.ConnectedSum ε, h, ho⟩ A').IsPath (M.path ε) := by
  set X' : MarkedSurface (ModelSurface c) := ⟨M.ConnectedSum ε, h, ho⟩
  set B := markedData (D := N.model hc) X' A'
  have hVK : ∀ x : SymmetricProductSpace n.Surface (n.genus + 1 - 1),
      (∃ a ∈ points x, a ∈ M.chart.symm '' closedBall 0 1) → x ∈ n.nearDiagonal := by
    rintro x ⟨a, ha, hax⟩
    obtain ⟨p, rfl⟩ := mk_surjective x
    obtain ⟨k, rfl⟩ := mem_points_mk.1 ha
    exact M.mem_nearDiagonal p ⟨k, hax⟩
  have hns : ∀ a ∉ M.chart.symm '' closedBall 0 1, a ∉ (N.coord.coord 0).source := fun a ha h =>
    ha (image_mono ball_subset_closedBall (hN.1 ▸ h))
  have hnc : ∀ a ∉ (N.coord.coord 0).source, a ∉ (c.coord 0).source := fun a ha h =>
    ha ((hc.mem_source a).1 h).1
  refine isNearlySymmetricPathFor_of_isJoinedPath (d := n.genus + 1 - 1) M.closedBall_subset
    M.closedBall_subset_torusChart ε.2 (M.isPlumbing ε) (M.isJoinedPath ε)
    M.isNearlySymmetric_interp M.interp_of_le_half hVK
    (AnalyticBridge.data n hd).isData.2.2.2.1 B.isData.2.2.2.1 ?_ ?_
  · refine disjoint_left.2 ?_
    rintro _ hq ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    rw [nearDiagonal_markedData, hV] at hq
    obtain ⟨q, hq, he⟩ := hq
    have hxs : ∀ a ∈ points x, a ∉ (N.coord.coord 0).source := fun a ha =>
      hns a fun h => hx (hVK x ⟨a, ha, h⟩)
    obtain ⟨y, rfl⟩ := ψ.surjective y
    have hy1 : 1 ≤ ‖centredLift y‖ := by
      by_contra! hlt
      have h3 : ‖centredLift y / 3‖ < 1 / 2 := by
        rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
        linarith
      refine hy ⟨centredLift y / 3, mem_ball_zero_iff.2 h3, ?_⟩
      rw [← hψw _ (mem_closedBall_zero_iff.2 (by linarith)), Complex.ofReal_ofNat,
        mul_div_cancel₀ _ three_ne_zero, centredProj_centredLift]
      rfl
    refine appendPoint_notMem_neckNearDiagonal hc.target hx (fun a ha => hnc a (hxs a ha)) hy1 ?_
    suffices symmetricHomeomorph h
        (appendPoint (SymmetricProductSpace.map (oldMap c) x, newMap c y)) =
      appendPoint (SymmetricProductSpace.map (M.oldPart ε) x, M.newPart ε (ψ y)) from
      (symmetricHomeomorph h).injective (this.trans he.symm) ▸ hq
    obtain ⟨p, rfl⟩ := mk_surjective x
    rw [map_mk, map_mk, appendPoint_mk, appendPoint_mk]
    refine (symmetricMap_mk h _).trans (congrArg SymmetricProductSpace.mk (funext fun i => ?_))
    refine Fin.cases ?_ (fun k => ?_) i
    · exact (hnew y (by linarith)).2
    · exact hold (p k) (hxs _ (mem_points_mk.2 ⟨k, rfl⟩))
  · intro x hx v u
    have hxs := hns x hx
    have hxo : x ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c (hnc x hxs)
    have hsq : 4 * l ≤ 2 * √l := by
      have h1 := Real.mul_self_sqrt hc.pos.le
      have h2 := Real.sqrt_nonneg l
      have h3 : √l ≤ 1 / 2 := by nlinarith
      nlinarith
    have hin : oldMap c x ∉ innerSide c N.coord (2 * √l) := fun hin =>
      hxs ((hc.oldMap_mem_innerSide_iff hsq hxo).1 hin).1
    have hev : h ∘ oldMap c =ᶠ[𝓝 x] M.oldPart ε := by
      have hcl : IsClosed (M.chart.symm '' closedBall 0 1) :=
        ((isCompact_closedBall _ _).image_of_continuousOn
          (M.chart.continuousOn_symm.mono M.closedBall_subset)).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with a ha using hold a (hns a ha)
    have hd1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (oldMap c) x :=
      ((contMDiffOn_oldMap c).1.mdifferentiableOn (by simp)).mdifferentiableAt
        ((oldMap c).open_source.mem_nhds hxo)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (oldMap c) x :=
      ((contMDiffOn_real (contMDiffOn_oldMap c).1).mdifferentiableOn (by simp)).mdifferentiableAt
        ((oldMap c).open_source.mem_nhds hxo)
    have hD : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h (oldMap c x)
        (planeDeriv (oldMap c) x v)) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.oldPart ε) x v := fun v => by
      have h1 := mfderiv_comp x (h.mdifferentiable (by simp) (oldMap c x)) hd2
      rw [hev.mfderiv_eq] at h1
      exact (DFunLike.congr_fun h1 v).symm
    have key := metric_markedData (D := N.model hc) X' A' (oldMap c x)
      (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x u)
    have h1 := hA'.metric_old x hxo hin (Complex.I * v) u
    have h2 : (planeDeriv (oldMap c) x (Complex.I * v) : ℂ) =
        Complex.I * planeDeriv (oldMap c) x v := ModuliTransport.mfderiv_real_smul_I hd1 v
    have h3 : ∀ p : M.ConnectedSum ε, h (oldMap c x) = p → ∀ a a' b b' : ℂ, a = a' → b = b' →
        B.metric.inner p (Complex.I * a' : ℂ) b' =
          B.metric.inner (h (oldMap c x)) (Complex.I * a : ℂ) b := by
      rintro _ rfl a _ b _ rfl rfl
      rfl
    rw [h2] at h1
    exact (h3 _ hev.self_of_nhds _ _ _ _ (hD v) (hD u)).trans (key.trans h1)

end FurtherProofs.FloerNaturality
