/-
Generators of a sutured diagram with one structure are joined by a class of disks.
-/
import Canon.Lemmas.FloerAnalysis.CLS.CornersFromLogs
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.RealisedDomain
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.BoundaryHomotopy
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Crossings
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.GeneratorFields
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.LogOffCores
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.TurnLogs
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Zone

/-!
# Generators of one structure are joined

Let two generators of a connected balanced diagram have the same relative `Spin^c` structure.  The
turn of a homotopy between their fields is a function on the surface that winds once round each
point of one generator that is not one of the other, and has logarithms off the lower and off the
upper circles, zero near the boundary.  Their difference is a domain of compact support with the
corners of the generators, so there is a class of disks between them.

## Main results

* `FurtherNotions.SuturedTransfer.nonempty_whitneyClass_of_isGeneratorSpinc`: the class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Topology Metric Sutured Sutured.CountedSpinc HeegaardFloer FloerAnalysis
  PoleDegree

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ}

/-- The circles of one family of a diagram are the cores of positive bands. -/
theorem exists_isBandFamily [T2Space D.Surface] {c : Fin D.size → Circle → D.Surface}
    (hc : CurveFamily.IsCurveFamily c)
    (he : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) : ∃ G, IsBandFamily c G := by
  have := D.secondCountableTopology_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨G, h1, h2, h3, -, h5⟩ := exists_positive_bands hc (fun k => (he k).contMDiff)
    (fun k u => by
      rw [RegionIndex.curveVelocity_comp_exp (hc.contMDiff k)]
      exact hc.velocity_ne_zero k _) isOpen_univ fun _ => subset_univ _
  exact ⟨G, ⟨h1, h2, h3, h5⟩⟩

/-- The multiplicity of a point in a tuple of distinct points. -/
theorem count_points_mk {S : Type*} [TopologicalSpace S] {d : ℕ} [DecidableEq S] {p : Fin d → S}
    (hp : Injective p) (z : S) [Decidable (z ∈ range p)] :
    (SymmetricProductSpace.points (SymmetricProductSpace.mk p)).count z =
      if z ∈ range p then 1 else 0 := by
  rw [Multiset.count_eq_of_nodup (by
    rw [SymmetricProductSpace.points_mk, Multiset.coe_nodup, List.nodup_ofFn]; exact hp)]
  refine if_congr ?_ rfl rfl
  rw [SymmetricProductSpace.points_mk, Multiset.mem_coe, List.mem_ofFn, Set.mem_range]

/-- **Generators of one structure are joined** by a class of disks. -/
theorem nonempty_whitneyClass_of_isGeneratorSpinc [ConnectedSpace D.Surface] (hd : 2 ≤ D.size)
    {x y : D.Generator} {S : γ.Spinc} (hx : D.IsGeneratorSpinc x S) (hy : D.IsGeneratorSpinc y S) :
    Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      (x : D.SymProduct) y) := by
  classical
  have := D.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  have ha := D.isCurveFamily_lower
  have hb := D.isCurveFamily_upper
  obtain ⟨v, Θ, s, h, H, H'⟩ := exists_isDiagramFlow_sides D (by omega)
  -- the points of the generators
  obtain ⟨p, hpl, hp⟩ := x.2.1
  obtain ⟨q, hql, hq⟩ := y.2.1
  obtain ⟨-, σ, -, hpu, hpi⟩ := D.exists_perm_mem_circles hp
  obtain ⟨-, τ', -, hqu, hqi⟩ := D.exists_perm_mem_circles hq
  have hfin : (range p ∪ range q).Finite := (finite_range p).union (finite_range q)
  have hlow : ∀ z ∈ range p ∪ range q, z ∈ Manifold3.circleSet D.lower := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [mem_iUnion.2 ⟨k, hpl k⟩, mem_iUnion.2 ⟨k, hql k⟩]
  have hupp : ∀ z ∈ range p ∪ range q, z ∈ Manifold3.circleSet D.upper := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [mem_iUnion.2 ⟨_, hpu k⟩, mem_iUnion.2 ⟨_, hqu k⟩]
  -- the bands
  obtain ⟨G, hG⟩ := exists_isBandFamily ha D.lower_isSmoothEmbedding
  obtain ⟨G', hG'⟩ := exists_isBandFamily hb D.upper_isSmoothEmbedding
  have hopen : ∀ {c : Fin D.size → Circle → D.Surface} {G}, IsBandFamily c G →
      IsClosed (⋃ k, G k '' {r : ℝ × ℝ | |r.2| < 1 / 2})ᶜ := fun hG =>
    (isOpen_iUnion fun k => (hG.isBand k).isOpen_image
      (isOpen_lt (continuous_snd.abs) continuous_const) fun r hr =>
        lt_trans hr (by norm_num)).isClosed_compl
  have hoff : ∀ {c : Fin D.size → Circle → D.Surface} {G}, IsBandFamily c G →
      ∀ w ∈ (⋃ k, G k '' {r : ℝ × ℝ | |r.2| < 1 / 2})ᶜ, w ∉ Manifold3.circleSet c :=
    fun hG w hw hwc => by
      obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hwc
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      exact hw (mem_iUnion.2 ⟨k, (θ, 0), by simp, hG.core k θ⟩)
  -- the zone and the fields
  obtain ⟨Z, L, hZ, hL, hLi, hLZ, hAZ, hAZ', hPZ⟩ :=
    exists_zone h H H' (hopen hG) (hoff hG) (hopen hG') (hoff hG') hfin hlow hupp
  obtain ⟨u₀, u₁, hu₀, hu₁, W, ξ, r, hg₀, hg₁, huZ, hξ, hξ0, hopp, hr⟩ :=
    exists_generator_fields h hp hq hpl hql hZ (fun k => hPZ _ (Or.inl ⟨k, rfl⟩))
      fun k => hPZ _ (Or.inr ⟨k, rfl⟩)
  -- the homotopy
  have hom : γ.AreHomologousFields u₀ u₁ := (SuturedManifold.Spinc.mk_eq_mk_iff hu₀ hu₁).1
    (((D.existsUnique_isGeneratorSpinc x).unique hg₀ hx).trans
      ((D.existsUnique_isGeneratorSpinc y).unique hg₁ hy).symm)
  set i₀ : Fin D.size := ⟨0, by omega⟩
  obtain ⟨F, hF, hF0, hF01, L', hL', hLi', hFL⟩ := exists_homotopy_eq_off_compact D.tori_eq_empty
    hu₀ hu₁ hom hL hLi (fun q hq => (huZ q (hLZ q hq)).1.trans (huZ q (hLZ q hq)).2.symm)
    (H.mem_interior i₀)
  have hJ : ∀ x, flowMap D Θ x ∈ connectedComponent (D.lowerZero i₀) \ {D.lowerZero i₀} := by
    refine fun x => ⟨?_, fun e => h.field_flowMap_ne_zero x ?_⟩
    · refine IsPreconnected.subset_connectedComponent ((isPreconnected_range
        h.continuous_flowMap).subset_closure (subset_insert (D.lowerZero i₀) _)
          (insert_subset ?_ subset_closure)) (mem_insert _ _) (Or.inr (mem_range_self x))
      exact mem_closure_of_tendsto ((h.mem_lower_iff i₀ (D.lower i₀ 1)).1 (mem_range_self 1))
        (Eventually.of_forall fun t => mem_range_self _)
    · rw [mem_singleton_iff.1 e]
      exact (h.eq_zero_iff _).2 (Or.inr ((D.isGradientLike.2.2.2.1 _).2 (Or.inl ⟨i₀, rfl⟩)))
  have hZF : ∀ x, flowMap D Θ x ∈ Z → ∀ c : ℝ, 0 < c →
      F 1 (flowMap D Θ x) ≠ -(c • F 0 (flowMap D Θ x)) := fun x hx c hc e => by
    rw [(hF01 _ (hJ x)).1, (hF01 _ (hJ x)).2, (huZ _ hx).1.trans (huZ _ hx).2.symm] at e
    exact ne_neg_smul_self (hu₁.2.1 _) hc e
  -- its turn
  obtain ⟨K, τ, g, l, l', K₀, hτ, hBK, hg, hg0, hK₀, ⟨hl, hle⟩, ⟨hl', hle'⟩, hl0⟩ :=
    exists_turn_logs h H H' (hF.mono (prod_mono subset_rfl (range_subset_iff.2 hJ)))
      (fun t ht x => hF0 t ht _ (hJ x)) hL' hLi'
      (fun t ht x hx => (hFL t ht _ (hJ x) hx).trans (hF01 _ (hJ x)).1.symm)
      (hopen hG) (hoff hG) (hopen hG') (hoff hG') (fun w hw t ht => hZF _ (hAZ w hw t ht))
      (fun w hw t ht => hZF _ (hAZ' w hw t ht))
      (B := ⋃ z ∈ range p ∪ range q, (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) (r z))
      (hfin.isCompact_biUnion fun z hz => (isCompact_closedBall _ _).image_of_continuousOn
        ((chartAt ℂ z).continuousOn_symm.mono (hr z hz).2.1))
  have hgz : ∀ w, g w = 0 → ¬(w ∈ range p ↔ w ∈ range q) := fun w hw => by
    obtain ⟨c, hc, e⟩ := hg0 w hw
    rw [(hF01 _ (hJ _)).1, (hF01 _ (hJ _)).2] at e
    exact hopp w c hc e
  have hgz' : ∀ w, g w = 0 → w ∈ range p ∪ range q := fun w hw => by
    by_contra hn
    exact hgz w hw ⟨fun h1 => absurd (Or.inl h1) hn, fun h1 => absurd (Or.inr h1) hn⟩
  -- the logarithms
  obtain ⟨lA, hlA, heA, hlAl⟩ := exists_log_off_cores hG hg.continuousOn
    (fun w hw h0 => hw (hlow w (hgz' w h0))) hl hle
  obtain ⟨lB, hlB, heB, hlBl⟩ := exists_log_off_cores hG' hg.continuousOn
    (fun w hw h0 => hw (hupp w (hgz' w h0))) hl' hle'
  -- the turns round the crossings
  have hturn : ∀ z, ∃ ρ : ℝ, 0 < ρ ∧ closedBall (chartAt ℂ z z) ρ ⊆ (chartAt ℂ z).target ∧
      (∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) ρ, g w = 0 → w = z) ∧
      Winds (fun θ => g ((chartAt ℂ z).symm (chartAt ℂ z z + ρ * rim θ)))
        ((if z ∈ range q then 1 else 0) - if z ∈ range p then 1 else 0) := fun z => by
    by_cases hpq : z ∈ range p ↔ z ∈ range q
    · have hev : ∀ᶠ u in 𝓝 (chartAt ℂ z z),
          u ∈ (chartAt ℂ z).target ∧ g ((chartAt ℂ z).symm u) ≠ 0 :=
        ((chartAt ℂ z).open_target.eventually_mem (mem_chart_target ℂ z)).and
          (((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z)).eventually
            (hg.continuousAt.eventually_ne fun h0 => hgz z h0 hpq))
      obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hev
      have hne : ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) ρ, g w ≠ 0 := by
        rintro _ ⟨u, hu, rfl⟩
        exact (hsub hu).2
      refine ⟨ρ, hρ, fun u hu => (hsub hu).1, fun w hw h0 => absurd h0 (hne w hw), ?_⟩
      have := winds_chart_of_ne_zero hρ (fun u hu => (hsub hu).1) hg.continuousOn hne
      simpa only [hpq, sub_self] using this
    · have hz : z ∈ range p ∪ range q := by
        by_contra hn
        exact hpq ⟨fun h1 => absurd (Or.inl h1) hn, fun h1 => absurd (Or.inr h1) hn⟩
      obtain ⟨hρ, hρt, hfor⟩ := hr z hz
      have hWK := fun w hw => And.intro (hfor w hw).1 (hBK w (mem_biUnion hz hw)).1
      have hgτ : (fun θ => g ((chartAt ℂ z).symm (chartAt ℂ z z + r z * rim θ))) =
          fun θ => τ (0, (chartAt ℂ z).symm (chartAt ℂ z z + r z * rim θ)) := funext fun θ =>
        (hBK _ (mem_biUnion hz (mem_image_of_mem _ (add_mul_rim_mem hρ θ)))).2
      have hF0' := fun w hw => (hF01 _ (hJ (0, w))).1.trans (hfor w hw).2.1
      have hF1' := fun w hw => (hF01 _ (hJ (0, w))).2.trans (hfor w hw).2.2
      refine ⟨r z, hρ, hρt, ?_⟩
      rw [hgτ]
      by_cases h1 : z ∈ range p
      · have h2 : z ∉ range q := fun h2 => hpq ⟨fun _ => h2, fun _ => h1⟩
        simp only [if_pos h1, if_neg h2] at hF0' hF1' ⊢
        obtain ⟨h3, h4⟩ := hτ.winds_first h hξ hξ0 hρ hρt hWK fun w hw => ⟨hF0' w hw, hF1' w hw⟩
        exact ⟨fun w hw h0 => h3 w hw ((hBK w (mem_biUnion hz hw)).2.symm.trans h0),
          by simpa using h4⟩
      · have h2 : z ∈ range q := hz.resolve_left h1
        simp only [if_neg h1, if_pos h2] at hF0' hF1' ⊢
        obtain ⟨h3, h4⟩ := hτ.winds_last h hξ hξ0 hρ hρt hWK fun w hw => ⟨hF0' w hw, hF1' w hw⟩
        exact ⟨fun w hw h0 => h3 w hw ((hBK w (mem_biUnion hz hw)).2.symm.trans h0),
          by simpa using h4⟩
  -- the domain
  obtain ⟨f, hf0, hf, hc⟩ := DomainBoundary.exists_hasCorners_of_logs (x := (x : D.SymProduct))
    (y := y) ha hb D.crosses hlA heA hlB heB (ε := -1) (Or.inr rfl) (fun z hz Ψ hΨ hΨa hΨb => by
      obtain ⟨ρ, hρ, hρt, hz0, hw⟩ := hturn z
      have := SpinClass.winds_straightening one_ne_zero hΨ hρ hρt hg.continuousOn (fun w hw h0 => by
        refine hw.2 (hw.1.elim (fun hw => hz0 w hw h0) fun hw => ?_)
        refine Ψ.injOn hw hΨ.mem_source ((Complex.ext ?_ ?_ : Ψ w = 0).trans hΨ.map_self.symm)
        · exact (hΨb w hw).1 (hupp w (hgz' w h0))
        · exact (hΨa w hw).1 (hlow w (hgz' w h0))) hw
      rw [← hp, ← hq, count_points_mk hpi, count_points_mk hqi]
      convert this using 1
      push_cast
      ring)
  obtain ⟨φ, -⟩ := exists_isDomain_of_corners hd hf
    (K := K₀ ∪ ((⋃ k, G k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))) ∪
      ⋃ k, G' k '' (univ ×ˢ Icc (-(1 / 2)) (1 / 2))))
    (hK₀.union ((isCompact_iUnion fun k => isCompact_middle (hG.isBand k)).union
      (isCompact_iUnion fun k => isCompact_middle (hG'.isBand k)))) (fun z _ hz => by
        simp only [mem_union, not_or] at hz
        have hsub : {r : ℝ × ℝ | |r.2| < 1 / 2} ⊆ univ ×ˢ Icc (-(1 / 2)) (1 / 2) := fun r hr =>
          ⟨mem_univ _, (abs_lt.1 hr).1.le, (abs_lt.1 hr).2.le⟩
        refine hf0 z ?_
        rw [hlAl z fun hm => hz.2.1 (iUnion_mono (fun k => image_mono hsub) hm),
          hlBl z fun hm => hz.2.2 (iUnion_mono (fun k => image_mono hsub) hm), (hl0 z hz.1).1,
          (hl0 z hz.1).2]) hc
  exact ⟨φ⟩

end FurtherNotions.SuturedTransfer

end
