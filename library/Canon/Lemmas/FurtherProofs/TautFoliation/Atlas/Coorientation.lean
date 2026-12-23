/-
Co-orientations of foliations with a continuous field of tangent planes.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.FurtherProofs.TautFoliation.Atlas.Field

/-!
# Co-orientations and the line bundle across the leaves

A foliation `F` of codimension one is co-orientable when some of its charts agree on the transverse
direction.  If the leaves are continuously differentiable, with a continuous field `TF` of tangent
planes, this says that the line bundle `TM / TF` is orientable.  No smoothness across the leaves is
needed.

## Main definitions

* `FurtherProofs.TautFoliation.tangentPlane`: the tangent plane of a plaque.

## Main results

* `FurtherProofs.TautFoliation.isCoorientable_tfae`: a foliation `F` of a three-manifold is
  co-orientable, the line bundle `TM / TF` is orientable, and a continuous vector field is nowhere
  tangent to the leaves: these are equivalent.
-/

open Set Filter Topology.Pseudogroup
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- If a function rises at a point in a direction, it rises near the point in the directions
near this one. -/
theorem Rises.eventually_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ}
    {a v : E} (h : Rises c a v) : ∀ᶠ p in 𝓝 (a, v), Rises c p.1 p.2 := by
  rw [nhds_prod_eq]
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 h
  obtain ⟨r, hr, s, hs, hrs⟩ := eventually_prod_iff.1 hq
  filter_upwards [hp.eventually_nhds.prod_mk hs.eventually_nhds] with z hz
  exact eventually_prod_iff.2 ⟨p, hz.1, q, eventually_prod_iff.2 ⟨r, hr, s, hz.2, hrs⟩, hpq⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {F : CodimensionFoliation 3 1 M} {φ ψ : OpenPartialHomeomorph M (Plane × Line)} {x : M}

/-- The tangent plane at `x` of the plaque of the chart `φ`. -/
def tangentPlane (φ : OpenPartialHomeomorph M (Plane × Line)) (x : M) : Set Space3 :=
  range fun u : Plane =>
    (mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, (φ x).2)) (φ x).1 u : Space3)

/-- The derivative at `x` of the plaque of `φ`, read in the chart of the manifold at `x`. -/
theorem hasFDerivAt_plaque (hL : IsLeafwiseC1Chart (𝓡 3) φ) (hx : x ∈ φ.source) :
    HasFDerivAt (fun u => extChartAt (𝓡 3) x (φ.symm (u, (φ x).2)))
      (show Plane →L[ℝ] Space3 from
        mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => φ.symm (u, (φ x).2)) (φ x).1) (φ x).1 := by
  have h := (hL.1 (φ x) (φ.map_source hx)).1.hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps, Prod.mk.eta, φ.left_inv hx] at h
  exact hasFDerivWithinAt_univ.1 h

/-- A transverse coordinate does not rise in the directions of the leaves. -/
theorem not_rises_of_mem (hφ : φ ∈ F.charts) (hL : IsLeafwiseC1Chart (𝓡 3) φ) (hx : x ∈ φ.source)
    (hψ : ψ ∈ F.charts) (hxψ : x ∈ ψ.source) {v : Space3} (hv : v ∈ tangentPlane φ x) :
    ¬ Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v := by
  obtain ⟨u, rfl⟩ := hv
  intro hr
  obtain ⟨g, -, he⟩ := eventually_snd_transition hφ hψ hx hxψ
  let κ : ℝ → M := fun t => φ.symm ((φ x).1 + t • u, (φ x).2)
  let γ : ℝ → Space3 := fun t => extChartAt (𝓡 3) x (κ t)
  have h1 : HasDerivAt (fun t : ℝ => (φ x).1 + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (φ x).1
  have h2 := (hasFDerivAt_plaque hL hx).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
  replace h2 := HasDerivAt.tendsto_slope_zero_right (f := γ) h2
  simp only [zero_add] at h2
  have hκ : ContinuousAt κ 0 := by
    refine ContinuousAt.comp (f := fun t : ℝ => ((φ x).1 + t • u, (φ x).2)) ?_ (by fun_prop)
    exact φ.continuousAt_symm (by simpa using φ.map_source hx)
  have hκ0 : κ 0 = x := by simp [κ, φ.left_inv hx]
  have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), (κ t ∈ (extChartAt (𝓡 3) x).source ∧ (ψ (κ t)).2 = g (φ (κ t)).2) ∧
      ((φ x).1 + t • u, (φ x).2) ∈ φ.target :=
    (hκ.eventually (by rw [hκ0]; exact inter_mem (extChartAt_source_mem_nhds (I := 𝓡 3) x) he)).and
      ((show ContinuousAt (fun t : ℝ => ((φ x).1 + t • u, (φ x).2)) 0 by fun_prop).eventually
        (φ.open_target.mem_nhds (by simpa using φ.map_source hx)))
  obtain ⟨t, ht, ht0, h4, h5⟩ := (((tendsto_const_nhds.prodMk (tendsto_id.prodMk h2)).eventually
    hr).and ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (h3.filter_mono nhdsWithin_le_nhds))).exists
  have h6 : heightInChart ψ x (extChartAt (𝓡 3) x x) = g (φ x).2 0 := by
    rw [heightInChart, extChartAt_to_inv, he.self_of_nhds]
  have h7 : heightInChart ψ x (extChartAt (𝓡 3) x (κ t)) = g (φ x).2 0 := by
    rw [heightInChart, (extChartAt (𝓡 3) x).left_inv h4.1, h4.2,
      (Prod.ext_iff.1 (φ.right_inv h5)).2]
  refine ht.ne (h6.trans (h7.symm.trans (congrArg _ ?_)))
  simp only [id_eq, smul_inv_smul₀ (ne_of_gt (mem_Ioi.1 ht0)), γ, hκ0, add_sub_cancel]

/-- A transverse coordinate rises or falls in each direction across the leaves. -/
theorem rises_or_falls (hφ : φ ∈ F.charts)
    (hL : IsLeafwiseC1Chart (𝓡 3) φ) (hxφ : x ∈ φ.source) (hψ : ψ ∈ F.charts) (hx : x ∈ ψ.source)
    {v : Space3} (hv : v ∉ tangentPlane φ x) :
    Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v ∨
      Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) (-v) := by
  obtain ⟨D, hDv, hD, happ⟩ := hL.exists_approx hxφ
  refine rises_or_rises_neg_of_notMem hφ hxφ hψ hx hD happ ?_
  rintro ⟨u, hu⟩
  refine hv ⟨u, ?_⟩
  rw [← hu, hDv, Manifold.mfderiv_extChartAt_eq_tangentCoordChange (mem_chart_source _ x)]
  exact (tangentCoordChange_self (mem_extChartAt_source x)).symm

/-- The tangent planes do not depend on the chart of the foliation. -/
theorem tangentPlane_subset (hφ : φ ∈ F.charts) (hL : IsLeafwiseC1Chart (𝓡 3) φ)
    (hx : x ∈ φ.source) (hψ : ψ ∈ F.charts) (hL' : IsLeafwiseC1Chart (𝓡 3) ψ)
    (hx' : x ∈ ψ.source) : tangentPlane φ x ⊆ tangentPlane ψ x := fun v hv => by
  by_contra h
  refine (rises_or_falls hψ hL' hx' hφ hx h).elim (not_rises_of_mem hφ hL hx hφ hx hv)
    (not_rises_of_mem hφ hL hx hφ hx ?_)
  obtain ⟨u, rfl⟩ := hv
  exact ⟨-u, map_neg (show Plane →L[ℝ] Space3 from _) u⟩

/-- The tangent vectors along which the transverse coordinate of a chart rises form an open set. -/
theorem isOpen_setOf_rises (φ : OpenPartialHomeomorph M (Plane × Line)) :
    IsOpen {p : TangentBundle (𝓡 3) M | p.1 ∈ φ.source ∧
      Rises (heightInChart φ p.1) (extChartAt (𝓡 3) p.1 p.1) p.2} := by
  refine isOpen_iff_eventually.2 fun p₀ ⟨h₀, h⟩ => ?_
  set t := trivializationAt Space3 (TangentSpace (𝓡 3)) p₀.1
  have h1 : ContinuousAt (fun p : TangentBundle (𝓡 3) M => (extChartAt (𝓡 3) p₀.1 p.1, (t p).2))
      p₀ :=
    ((continuousAt_extChartAt p₀.1).comp (FiberBundle.continuous_proj _ _).continuousAt).prodMk
      (continuous_snd.continuousAt.comp (t.continuousAt (t.mem_source.2
        (FiberBundle.mem_baseSet_trivializationAt' p₀.1))))
  have ht : ∀ p : TangentBundle (𝓡 3) M, (t p).2 = tangentCoordChange (𝓡 3) p.1 p₀.1 p.1 p.2 :=
    fun p => rfl
  have h2 : ((t p₀).2 : Space3) = p₀.2 :=
    (ht p₀).trans (tangentCoordChange_self (mem_extChartAt_source p₀.1))
  have h3 : ∀ᶠ p in 𝓝 p₀, Rises (heightInChart φ p₀.1) (extChartAt (𝓡 3) p₀.1 p.1) (t p).2 :=
    h1.eventually (p := fun q : Space3 × Space3 => Rises (heightInChart φ p₀.1) q.1 q.2)
      (by simp only [h2]; exact h.eventually_prod)
  have h4 : ∀ᶠ p : TangentBundle (𝓡 3) M in 𝓝 p₀,
      p.1 ∈ φ.source ∧ p.1 ∈ (extChartAt (𝓡 3) p₀.1).source :=
    (FiberBundle.continuous_proj Space3 (TangentSpace (𝓡 3))).continuousAt.eventually
      (inter_mem (φ.open_source.mem_nhds h₀) (extChartAt_source_mem_nhds p₀.1))
  filter_upwards [h3, h4] with p h3 h4
  refine ⟨h4.1, ?_⟩
  exact (congrArg (Rises _ _) ((congrArg _ (ht p)).trans ((tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source p.1, h4.2⟩, mem_extChartAt_source p.1⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source p.1))))).mp (rises_tangentCoordChange h4.2 h3)

omit [IsManifold (𝓡 3) ∞ M] in
/-- If the transverse coordinates of two charts of a foliation rise in a common direction at a
point, the change between the charts keeps the transverse direction near the point. -/
theorem exists_forall_lt_of_rises (hφ : φ ∈ F.charts) (hψ : ψ ∈ F.charts) (hxφ : x ∈ φ.source)
    (hxψ : x ∈ ψ.source) {v : Space3}
    (h : Rises (heightInChart φ x) (extChartAt (𝓡 3) x x) v)
    (h' : Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ y' ∈ U, (φ y).2 0 < (φ y').2 0 → (ψ y).2 0 < (ψ y').2 0 := by
  obtain ⟨g, hg, he⟩ := eventually_snd_transition hφ hψ hxφ hxψ
  set c := (φ x).2 0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (coordOne.continuous.continuousAt.preimage_mem_nhds (x := c)
      (g.open_source.mem_nhds (by rwa [coordOne_apply_zero])))
  rw [Real.ball_eq_Ioo] at hball
  have hcoord : Continuous fun y : Line => y 0 := PiLp.continuous_apply 2 _ 0
  have hG := ContinuousOn.strictMonoOn_of_injOn_Ioo (f := fun y => g (coordOne y) 0)
    (show c - r < c + r by linarith)
    (hcoord.comp_continuousOn (g.continuousOn.comp coordOne.continuous.continuousOn hball))
    fun a ha b hb hab => coordOne.injective (g.injOn (hball ha) (hball hb) (by
      rw [← coordOne_apply_zero (g (coordOne a)), ← coordOne_apply_zero (g (coordOne b))]
      exact congrArg coordOne hab))
  have hU : ∀ᶠ y in 𝓝 x, (ψ y).2 0 = g (coordOne ((φ y).2 0)) 0 ∧
      (φ y).2 0 ∈ Ioo (c - r) (c + r) :=
    (he.mono fun y hy => by rw [coordOne_apply_zero, hy]).and
      ((hcoord.continuousAt.comp (continuous_snd.continuousAt.comp (φ.continuousAt hxφ))).eventually
        (Ioo_mem_nhds (show c - r < c by linarith) (show c < c + r by linarith)))
  rcases hG with hG | hG
  · refine ⟨_, hU, fun y hy y' hy' hlt => ?_⟩
    rw [hy.1, hy'.1]
    exact hG hy.2 hy'.2 hlt
  · have hsymm := continuousAt_extChartAt_symm (I := 𝓡 3) x
    rw [ContinuousAt, extChartAt_to_inv] at hsymm
    have : (shortSegments (extChartAt (𝓡 3) x x) v).NeBot :=
      inferInstanceAs (𝓝 (extChartAt (𝓡 3) x x) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝 v).NeBot
    obtain ⟨p, h1, h2, h3, h4⟩ := (h.and (h'.and (((tendsto_start _ v).eventually
      (hsymm.eventually hU)).and ((tendsto_end _ v).eventually (hsymm.eventually hU))))).exists
    refine absurd (hG h3.2 h4.2 h1) (lt_asymm ?_)
    simp only [← h3.1, ← h4.1]
    exact h2

/-- If a function falls in a direction, its negative rises. -/
theorem Rises.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : E → ℝ} {a v : E}
    (h : Rises c a (-v)) : Rises (fun z => -c z) a v := by
  have hlim : Tendsto (fun p : E × ℝ × E => (p.1 + p.2.1 • p.2.2, p.2.1, -p.2.2))
      (shortSegments a v) (shortSegments a (-v)) :=
    (tendsto_end a v).prodMk ((tendsto_length a v).prodMk
      ((continuous_neg.tendsto v).comp (tendsto_direction a v)))
  refine (hlim.eventually h).mono fun p hp => ?_
  simpa using hp

/-- A foliation with a continuous vector field that is nowhere tangent to the leaves is
co-orientable. -/
theorem isCoorientable_of_field (hF : HasContinuousTangentField (𝓡 3) F)
    {X : (x : M) → TangentSpace (𝓡 3) x}
    (hX : Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (h : ∀ φ ∈ F.charts, IsLeafwiseC1Chart (𝓡 3) φ → ∀ x ∈ φ.source, X x ∉ tangentPlane φ x) :
    IsCoorientable F := by
  refine ⟨{φ | φ ∈ F.charts ∧ ∀ x ∈ φ.source,
    Rises (heightInChart φ x) (extChartAt (𝓡 3) x x) (X x)}, fun φ hφ => hφ.1, fun x => ?_,
    fun φ hφ ψ hψ z hz => ?_⟩
  · obtain ⟨φ, hφ, hx, hL⟩ := hF x
    obtain ⟨χ, hχ, hxχ, hr⟩ : ∃ χ ∈ F.charts, x ∈ χ.source ∧
        Rises (heightInChart χ x) (extChartAt (𝓡 3) x x) (X x) := by
      rcases rises_or_falls hφ hL hx hφ hx (h φ hφ hL x hx) with h1 | h1
      · exact ⟨φ, hφ, hx, h1⟩
      · have hT : (transverseReflection 3).toHomeomorph.toOpenPartialHomeomorph ∈
            horizontal Plane Line := fun z _ =>
          ⟨(Homeomorph.neg _).toOpenPartialHomeomorph, mem_univ _, mem_univ _,
            Eventually.of_forall fun q => rfl⟩
        exact ⟨_, restr_trans_mem_charts F hφ isOpen_univ hT, ⟨⟨hx, mem_univ _⟩, mem_univ _⟩,
          h1.neg⟩
    have hU : IsOpen {y | y ∈ χ.source ∧
        Rises (heightInChart χ y) (extChartAt (𝓡 3) y y) (X y)} :=
      (isOpen_setOf_rises χ).preimage hX
    refine ⟨χ.restrOpen _ hU, ⟨mem_charts_of_symm_trans_mem F fun χ' hχ' z hz => ?_,
      fun y hy => hy.2.2⟩, hxχ, hxχ, hr⟩
    obtain ⟨g, hg, hzg, he⟩ := F.symm_trans_mem hχ' hχ z ⟨hz.1, hz.2.1⟩
    exact ⟨g, hg, hzg, he⟩
  · have hxφ : φ.symm z ∈ φ.source := φ.map_target hz.1
    have hxψ : φ.symm z ∈ ψ.source := hz.2
    obtain ⟨U, hU, hlt⟩ := exists_forall_lt_of_rises hφ.1 hψ.1 hxφ hxψ (hφ.2 _ hxφ) (hψ.2 _ hxψ)
    refine ⟨φ.target ∩ φ.symm ⁻¹' U, inter_mem (φ.open_target.mem_nhds hz.1)
      ((φ.continuousAt_symm hz.1) hU), fun p hp q hq hpq => hlt _ hp.2 _ hq.2 ?_⟩
    change (φ (φ.symm p)).2 0 < (φ (φ.symm q)).2 0
    rwa [φ.right_inv hp.1, φ.right_inv hq.1]

/-- The directions in which the transverse coordinate of a chart rises at a point form one of the
two sides of the tangent plane of the leaf. -/
theorem exists_rises_iff (hF : HasContinuousTangentField (𝓡 3) F) (hψ : ψ ∈ F.charts)
    (hx : x ∈ ψ.source) : ∃ l : Space3 →ₗ[ℝ] ℝ,
      (∀ v, Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v ↔ 0 < l v) ∧
      ∀ φ ∈ F.charts, IsLeafwiseC1Chart (𝓡 3) φ → x ∈ φ.source →
        ∀ v, l v = 0 ↔ v ∈ tangentPlane φ x := by
  obtain ⟨v₀, hv₀⟩ := exists_rises hF hψ hx
  obtain ⟨χ, hχ, hxχ, hL⟩ := hF x
  let D : Plane →ₗ[ℝ] Space3 := (show Plane →L[ℝ] Space3 from
    mfderiv 𝓘(ℝ, Plane) (𝓡 3) (fun u => χ.symm (u, (χ x).2)) (χ x).1 : Plane →L[ℝ] Space3)
  have hD : Module.finrank ℝ (LinearMap.range D) = 2 :=
    (LinearMap.finrank_range_of_inj (f := D) (hL.1 (χ x) (χ.map_source hxχ)).2).trans
      finrank_euclideanSpace_fin
  obtain ⟨f, hf0, hf⟩ := (LinearMap.range D).exists_le_ker_of_lt_top
    (Submodule.lt_top_of_finrank_lt_finrank (by rw [hD]; simp))
  have hfD : LinearMap.range D = LinearMap.ker f := by
    refine Submodule.eq_of_le_of_finrank_eq hf ?_
    have h1 := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hf0), finrank_top, Module.finrank_self,
      finrank_euclideanSpace_fin] at h1
    omega
  have hker : ∀ v, f v = 0 ↔ v ∈ tangentPlane χ x := fun v =>
    (LinearMap.mem_ker (f := f)).symm.trans (by rw [← hfD]; exact Iff.rfl)
  have hnot : ∀ v, f v = 0 → ¬ Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v := fun v hv =>
    not_rises_of_mem hχ hL hxχ hψ hx ((hker v).1 hv)
  have hfv : f v₀ ≠ 0 := fun h => hnot _ h hv₀
  obtain ⟨l, hl0, hl⟩ : ∃ l : Space3 →ₗ[ℝ] ℝ, 0 < l v₀ ∧ ∀ v, l v = 0 ↔ f v = 0 := by
    rcases hfv.lt_or_gt with h | h
    · exact ⟨-f, neg_pos.2 h, fun v => neg_eq_zero⟩
    · exact ⟨f, h, fun v => Iff.rfl⟩
  have hside : ∀ v, l v < 0 → ¬ Rises (heightInChart ψ x) (extChartAt (𝓡 3) x x) v := fun v hv h =>
    hnot (l v₀ • v + (-l v) • v₀) ((hl _).1 (by simp [mul_comm])) (h.add hv₀ hl0 (neg_pos.2 hv))
  refine ⟨l, fun v => ⟨fun h => ?_, fun h => ?_⟩, fun φ hφ hLφ hxφ v => ?_⟩
  · rcases lt_trichotomy (l v) 0 with h1 | h1 | h1
    · exact absurd h (hside v h1)
    · exact absurd h (hnot v ((hl v).1 h1))
    · exact h1
  · exact (rises_or_falls hχ hL hxχ hψ hx fun hv => h.ne' ((hl v).2
      ((hker v).2 hv))).resolve_right (hside (-v) (by rwa [map_neg, neg_lt_zero]))
  · rw [hl, hker]
    exact ⟨fun h => tangentPlane_subset hχ hL hxχ hφ hLφ hxφ h,
      fun h => tangentPlane_subset hφ hLφ hxφ hχ hL hxχ h⟩

/-- **Co-orientations of foliations with continuous tangent planes.**  Let `F` be a foliation of
codimension one of a three-manifold, with `C¹` leaves and a continuous tangent plane field `TF`.
The following are equivalent: `F` is co-orientable; the line bundle `TM / TF` is orientable, that
is, the tangent vectors on one side of the leaves form an open set; there is a continuous vector
field that is nowhere tangent to the leaves. -/
theorem isCoorientable_tfae (hF : HasContinuousTangentField (𝓡 3) F) :
    [IsCoorientable F,
      ∃ P : Set (TangentBundle (𝓡 3) M), IsOpen P ∧ ∀ x, ∃ l : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ,
        (∀ v, (⟨x, v⟩ : TangentBundle (𝓡 3) M) ∈ P ↔ 0 < l v) ∧
        ∀ φ ∈ F.charts, IsLeafwiseC1Chart (𝓡 3) φ → x ∈ φ.source →
          ∀ v, l v = 0 ↔ v ∈ tangentPlane φ x,
      ∃ X : (x : M) → TangentSpace (𝓡 3) x,
        (Continuous fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
        ∀ φ ∈ F.charts, IsLeafwiseC1Chart (𝓡 3) φ → ∀ x ∈ φ.source,
          X x ∉ tangentPlane φ x].TFAE := by
  tfae_have 1 → 2 := by
    rintro ⟨S, hS, hcov, hpres⟩
    refine ⟨⋃ φ ∈ S, {p : TangentBundle (𝓡 3) M | p.1 ∈ φ.source ∧
      Rises (heightInChart φ p.1) (extChartAt (𝓡 3) p.1 p.1) p.2},
      isOpen_biUnion fun φ _ => isOpen_setOf_rises φ, fun x => ?_⟩
    obtain ⟨ψ, hψ, hx⟩ := hcov x
    obtain ⟨l, hl, hker⟩ := exists_rises_iff hF (hS hψ) hx
    refine ⟨l, fun v => ?_, hker⟩
    refine Iff.trans ?_ (hl v)
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨φ, hφ, hxφ, h⟩ =>
      rises_of_preservesTransverseDirection (hpres φ hφ ψ hψ) hxφ hx h, fun h => ⟨ψ, hψ, hx, h⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨P, hP, h⟩
    have := F.t2Space
    have := F.secondCountableTopology
    have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Space3 M
    let t : ∀ x : M, Set (TangentSpace (𝓡 3) x) := fun x =>
      {v | (⟨x, v⟩ : TangentBundle (𝓡 3) M) ∈ P}
    have hconv : ∀ x, Convex ℝ (t x) := fun x => by
      obtain ⟨l, hl, -⟩ := h x
      simp only [t, hl]
      exact convex_halfSpace_gt l.isLinear 0
    have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ X : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) U ∧
        ∀ x ∈ U, X x ∈ t x := fun x₀ => by
      obtain ⟨l, hl, hker⟩ := h x₀
      obtain ⟨χ, hχ, hxχ, hL⟩ := hF x₀
      obtain ⟨w, hw⟩ := exists_rises hF hχ hxχ
      have hlw : l w ≠ 0 := fun h0 =>
        not_rises_of_mem hχ hL hxχ hχ hxχ ((hker χ hχ hL hxχ w).1 h0) hw
      obtain ⟨v, hv⟩ : ∃ v : Space3, 0 < l v := hlw.lt_or_gt.elim
        (fun h => ⟨-w, (neg_pos.2 h).trans_eq (map_neg l w).symm⟩) fun h => ⟨w, h⟩
      set e := trivializationAt Space3 (TangentSpace (𝓡 3)) x₀
      have hX : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun x =>
          (⟨x, tangentCoordChange (𝓡 3) x₀ x x v⟩ : TangentBundle (𝓡 3) M)) e.baseSet := by
        refine e.contMDiffOn_section_baseSet_iff.2
          ((contMDiffOn_const (c := v)).congr fun x hx => ?_)
        have hx' : x ∈ (extChartAt (𝓡 3) x₀).source := by rwa [extChartAt_source]
        exact (tangentCoordChange_comp ⟨⟨hx', mem_extChartAt_source x⟩, hx'⟩).trans
          (tangentCoordChange_self hx')
      have hb : e.baseSet ∈ 𝓝 x₀ :=
        e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)
      refine ⟨_, inter_mem hb ((hX.continuousOn.continuousAt hb) (hP.mem_nhds ?_)), _,
        hX.mono inter_subset_left, fun x hx => hx.2⟩
      have hv' : tangentCoordChange (𝓡 3) x₀ x₀ x₀ v = v :=
        tangentCoordChange_self (mem_extChartAt_source x₀)
      exact (hl _).2 (hv.trans_eq (congrArg l hv').symm)
    obtain ⟨X, hX⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := (⊤ : ℕ∞))
      (F_fiber := Space3) (TangentSpace (𝓡 3) : M → Type _) t hconv hloc
    refine ⟨X, X.contMDiff.continuous, fun φ hφ hL x hx hm => ?_⟩
    obtain ⟨l, hl, hker⟩ := h x
    exact ((hl _).1 (hX x)).ne' ((hker φ hφ hL hx _).2 hm)
  tfae_have 3 → 1 := fun ⟨X, hX, h⟩ => isCoorientable_of_field hF hX h
  tfae_finish

end FurtherProofs.TautFoliation
