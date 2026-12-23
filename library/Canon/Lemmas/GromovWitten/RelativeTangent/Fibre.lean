/-
The relative tangent line on the fibres of the map that forgets the last mark.
-/
import Canon.Lemmas.GromovWitten.RelativeTangent.Basic
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMarkContinuity

/-!
# The relative tangent line on a fibre

The fibre of the map that forgets the last mark over the class of a smooth curve is made of the
points of the curve: the curve with this point as further mark, or with a sphere glued on at a mark.
On it the relative tangent line is the tangent bundle of the curve.

## Main results

* `GromovWitten.exists_continuous_tangentBundle`.
-/

open Set Metric Filter Topology Function StableMappingClass.Moduli StableMappingClass.Recon
  RiemannSurface
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

variable {g m : ℕ} {C' D' : StableNodalCurve g (m + 2)} {C D : StableNodalCurve g (m + 1)}
  {i₀ : C.carrier → C'.carrier} {j₀ : D.carrier → D'.carrier}

/-- A stabilisation with the last mark in its range is an isomorphism. -/
theorem exists_biholomorph_of_mem_range {n : ℕ} {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} {i₀ : C.carrier → C'.carrier} (h : IsStabilisationMap C' C i₀)
    (hl : C'.mark (Fin.last n) ∈ range i₀) :
    ∃ d : Biholomorph C.carrier C'.carrier, ⇑d.toEquiv = i₀ :=
  exists_biholomorph_of_bijective h.1 h.2.1 ⟨h.2.1.injective, by
    obtain ⟨-, -, ⟨hs, -⟩ | ⟨P, rfl, -, -, hr, -⟩⟩ := h
    exacts [hs, absurd mem_connectedComponent (hr.subset hl)]⟩

/-- **Isomorphisms extend** to curves with the last marks at corresponding places. -/
theorem exists_isNodalIso_of_apply_eq (hC : IsStabilisationMap C' C i₀)
    (hD : IsStabilisationMap D' D j₀) {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {x : C.carrier} (hx : i₀ x = verticalPoint C') (hx' : j₀ (e.toEquiv x) = verticalPoint D') :
    ∃ f, IsNodalIso C' D' f ∧ ∀ y, f.toEquiv (i₀ y) = j₀ (e.toEquiv y) := by
  by_cases ht : ∃ p, IsTailPoint C' p
  · obtain ⟨p, hp⟩ := ht
    obtain ⟨hl, i, hi, rfl⟩ := hC.exists_of_isTailPoint hp
    obtain rfl := hC.2.1.injective (hx.trans hp.verticalPoint_eq)
    by_cases ht' : ∃ p, IsTailPoint D' p
    · obtain ⟨p', hp'⟩ := ht'
      obtain ⟨hl', i', hi', rfl⟩ := hD.exists_of_isTailPoint hp'
      rw [← he.2] at hx'
      obtain rfl := D.injective_mark (hD.2.1.injective (hx'.trans hp'.verticalPoint_eq))
      exact exists_isNodalIso_of_stabilisation hC hi hl hD hi' hl' he
    · rw [verticalPoint_eq_mark (not_exists.1 ht')] at hx'
      exact absurd (.inr ⟨i, he.2 i⟩) (notMem_special_of_apply_eq_last hD hx')
  · rw [verticalPoint_eq_mark (not_exists.1 ht)] at hx
    have hxs := notMem_special_of_apply_eq_last hC hx
    have ht' : ∀ p, ¬IsTailPoint D' p := fun p hp => by
      obtain ⟨-, i, -, rfl⟩ := hD.exists_of_isTailPoint hp
      have := hD.2.1.injective (hx'.trans hp.verticalPoint_eq)
      rw [he.2, e.toEquiv.injective.eq_iff] at this
      exact hxs (.inr ⟨i, this.symm⟩)
    rw [verticalPoint_eq_mark ht'] at hx'
    obtain ⟨d, rfl⟩ := exists_biholomorph_of_mem_range hC ⟨x, hx⟩
    obtain ⟨d', rfl⟩ := exists_biholomorph_of_mem_range hD ⟨_, hx'⟩
    obtain ⟨hn, hm⟩ := image_nodePairs_and_mark_eq hC
    obtain ⟨hn', hm'⟩ := image_nodePairs_and_mark_eq hD
    have hf : ∀ y, (biholTrans (biholTrans (biholSymm d) e) d').toEquiv (d.toEquiv y) =
        d'.toEquiv (e.toEquiv y) := fun y =>
      congrArg (fun y => d'.toEquiv (e.toEquiv y)) (d.toEquiv.symm_apply_apply y)
    refine ⟨_, ⟨?_, fun j => ?_⟩, hf⟩
    · rw [← hn, ← image_comp, ← hn', ← he.1, ← image_comp]
      refine image_congr' fun z => ?_
      rw [comp_apply, comp_apply, Sym2.map_map, Sym2.map_map]
      exact congrArg (Sym2.map · z) (funext hf)
    · induction j using Fin.lastCases with
      | last => rw [← hx, hf, hx']
      | cast j => rw [hm, hf, hm', he.2]

/-- The last mark is its own place when the stabilisation has it in its range. -/
theorem verticalPoint_of_mem_range {n : ℕ} {C' : StableNodalCurve g (n + 1)}
    {C : StableNodalCurve g n} {i₀ : C.carrier → C'.carrier} (h : IsStabilisationMap C' C i₀)
    (hl : C'.mark (Fin.last n) ∈ range i₀) : verticalPoint C' = C'.mark (Fin.last n) :=
  verticalPoint_eq_mark fun _ hp => (h.exists_of_isTailPoint hp).1 hl

/-- **The curve over a point** of a smooth curve. -/
theorem exists_isStabilisationMap_extraMark (hg : 2 < 2 * g + (m + 1)) (hC : C.nodes = 0)
    (x : C.carrier) : ∃ (C' : StableNodalCurve g (m + 2)) (i₀ : C.carrier → C'.carrier),
      IsStabilisationMap C' C i₀ ∧ i₀ x = verticalPoint C' ∧
        StableNodalCurve.Moduli.mk C' = extraMarkClass C x := by
  by_cases hx : x ∈ range C.mark
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨q⟩ : Nonempty (StableNodalCurve.Moduli 0 3) := ⟨.mk exists_threePointedSphere.choose⟩
    obtain ⟨C', i₀, hC', h, hi, hl⟩ := exists_isStabilisationMap_moduliSection hg i q C
    exact ⟨C', i₀, h, (h.isTailPoint hi hl).verticalPoint_eq.symm,
      hC'.trans (extraMarkClass_mark C i q).symm⟩
  · obtain ⟨C', -, ⟨e, he, hm⟩, hx'⟩ := exists_presented_extraMark hC hx hg
    have h : IsStabilisationMap C' C e.toEquiv := ⟨e.mdifferentiable_toFun,
      (biholHomeomorph e).isOpenEmbedding, .inl ⟨e.toEquiv.surjective, by
        rw [← he, nodePairs_eq_empty hC], fun j => by rw [hm, Fin.snoc_castSucc]⟩⟩
    have hl : e.toEquiv x = C'.mark (Fin.last (m + 1)) := by rw [hm, Fin.snoc_last]
    exact ⟨C', _, h, hl.trans (verticalPoint_of_mem_range h ⟨x, hl⟩).symm, hx'.symm⟩

/-- The vector of the relative tangent line does not depend on how the curve is given. -/
theorem relativeTangent_mk_eq (hg : 2 < 2 * g + (m + 1)) (hC : IsStabilisationMap C' C i₀)
    (hD : IsStabilisationMap D' D j₀) {e : Biholomorph C.carrier D.carrier} (he : IsNodalIso C D e)
    {x : C.carrier} (hx : i₀ x = verticalPoint C') (hx' : j₀ (e.toEquiv x) = verticalPoint D')
    (v : ℂ) : CurveBundle.Total.mk (V := relativeTangent hg) (C := C') (curveDeriv i₀ x v : ℂ) =
      CurveBundle.Total.mk (V := relativeTangent hg) (C := D')
        (curveDeriv j₀ (e.toEquiv x) (curveDeriv e.toEquiv x v) : ℂ) := by
  obtain ⟨f, hf, hfe⟩ := exists_isNodalIso_of_apply_eq hC hD he hx hx'
  refine CurveBundle.Total.mk_eq_mk_iff.2 ⟨f, hf, ?_⟩
  change curveDeriv f.toEquiv (verticalPoint C') (curveDeriv i₀ x v) = _
  rw [← hx]
  refine (curveDeriv_comp_at (f' := ⇑f.toEquiv) (f.mdifferentiable_toFun _) (hC.1 x) v).symm.trans
    (Eq.trans ?_ (curveDeriv_comp_at (f := ⇑e.toEquiv) (hD.1 _) (e.mdifferentiable_toFun x) v))
  exact congrArg (fun F => curveDeriv F x v) (funext hfe)

/-! ### Discs in one curve -/

/-- A constant sequence of curves converges. -/
theorem isNearLimit_const {n : ℕ} (C : StableNodalCurve g n) :
    IsNearLimit C (fun _ => C) fun _ => id := by
  have := C.compactSpace
  obtain ⟨z, hz⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  exact ⟨z, hz, fun r hr ε hε => Eventually.of_forall fun _ =>
    isNearlyWithinBy_id hz hr.1 hr.2 hε.le⟩

/-- The discs of a chart. -/
theorem isDisc_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    (x₀ : X) {w : ℂ} {ρ : ℝ} (h : ball w ρ ⊆ (chartAt ℂ x₀).target) :
    IsDisc ρ fun z => (chartAt ℂ x₀).symm (w + z) := by
  have hadd : ∀ z : ℂ, ‖z‖ < ρ → w + z ∈ (chartAt ℂ x₀).target := fun z hz =>
    h (by simpa [mem_ball, dist_eq_norm] using hz)
  refine ⟨?_, fun z hz => ?_⟩
  · let j : ball (0 : ℂ) ρ → (chartAt ℂ x₀).target := fun u =>
      ⟨w + u, hadd u (mem_ball_zero_iff.1 u.2)⟩
    have hj : IsOpenEmbedding j := IsOpenEmbedding.of_comp _
      (chartAt ℂ x₀).open_target.isOpenEmbedding_subtypeVal
      ((Homeomorph.addLeft w).isOpenEmbedding.comp isOpen_ball.isOpenEmbedding_subtypeVal)
    exact (chartAt ℂ x₀).symm.isOpenEmbedding_restrict.comp hj
  · exact MDifferentiableAt.comp (f := fun z => w + z) z
      (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x₀) (hadd z hz))
      (differentiableAt_id.const_add _).mdifferentiableAt

/-- **Discs centred at converging points** of one curve converge. -/
theorem exists_isDiscLimit_const {n : ℕ} {C : StableNodalCurve g n} {x₀ : C.carrier}
    {x : ℕ → C.carrier} (hx : Tendsto x atTop (𝓝 x₀)) :
    ∃ ρ, IsDiscLimit (D := fun _ => C) (fun _ => id) ρ
      (fun k z => (chartAt ℂ x₀).symm (chartAt ℂ x₀ (x k) + z))
      fun z => (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + z) := by
  set χ := chartAt ℂ x₀
  have hw : χ x₀ ∈ χ.target := χ.map_source (mem_chart_source ℂ x₀)
  have hχ : Tendsto (fun k => χ (x k)) atTop (𝓝 (χ x₀)) :=
    (χ.continuousAt (mem_chart_source ℂ x₀)).tendsto.comp hx
  have hfin : ((C.branchSet ∪ range C.mark) \ {x₀}).Finite :=
    ((finite_branchSet C).union (finite_range _)).sdiff
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 (inter_mem (χ.open_target.mem_nhds hw)
    ((χ.continuousAt_symm hw).preimage_mem_nhds (hfin.isClosed.isOpen_compl.mem_nhds (by
      rw [χ.left_inv (mem_chart_source ℂ x₀)]
      exact fun h => h.2 rfl))))
  have hadd : ∀ z : ℂ, ‖z‖ < ε / 2 → χ x₀ + z ∈ ball (χ x₀) ε := fun z hz => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    linarith
  refine ⟨ε / 2, half_pos hε, ?_, isDisc_chart x₀ fun z hz =>
    (hεs (ball_subset_ball (by linarith) hz)).1, fun z hz hzρ hs => ?_, fun z hz hzρ V hV => ?_⟩
  · filter_upwards [hχ.eventually (ball_mem_nhds _ (half_pos hε))] with k hk
    refine isDisc_chart x₀ fun z hz => (hεs ?_).1
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z (χ (x k)) (χ x₀)]
  · have h1 := hεs (hadd z hzρ)
    refine h1.2 ⟨hs, fun h => hz ?_⟩
    have := congrArg χ (mem_singleton_iff.1 h)
    rwa [χ.right_inv h1.1, add_eq_left] at this
  · have h1 := (χ.continuousAt_symm (hεs (hadd z hzρ)).1).preimage_mem_nhds hV
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨ball z (δ / 2), ball_mem_nhds _ (half_pos hδ), ?_⟩
    filter_upwards [hχ.eventually (ball_mem_nhds _ (half_pos hδ))] with k hk v hv
    refine ⟨_, hδV ?_, rfl⟩
    rw [dist_eq_norm] at hk
    rw [mem_ball, dist_eq_norm] at hv ⊢
    calc ‖χ (x k) + v - (χ x₀ + z)‖ = ‖(χ (x k) - χ x₀) + (v - z)‖ := by ring_nf
      _ ≤ _ := norm_add_le _ _
      _ < δ := by linarith

/-- Points of one curve which tend to a point by maps that tend to an automorphism: it fixes the
point. -/
theorem apply_eq_of_tendsToPoint {n : ℕ} {C : StableNodalCurve g n} {f : ℕ → C.carrier → C.carrier}
    (hf : IsNearLimit C (fun _ => C) f) {δ : Biholomorph C.carrier C.carrier}
    (hδ : IsNodalIso C C δ)
    (hl : TendsToIsoBy (D := fun _ => C) (fun _ => id) f (fun _ => id) ⇑δ.toEquiv) {i : Fin n}
    {x : ℕ → C.carrier} {x₀ : C.carrier} (hx : Tendsto x atTop (𝓝 x₀))
    (hp : TendsToPoint (D := fun _ => C) i f x x₀) : δ.toEquiv x₀ = x₀ := by
  obtain ⟨hs, hp⟩ | ⟨rfl, -⟩ := hp
  swap
  · exact (hδ.2 i).symm
  by_contra hne
  have := C.compactSpace
  have hS : IsOpen (C.branchSet ∪ range C.mark)ᶜ :=
    ((finite_branchSet C).union (finite_range _)).isClosed.isOpen_compl
  have hs' : δ.toEquiv x₀ ∈ (C.branchSet ∪ range C.mark)ᶜ := by
    rw [← hδ.image_special, mem_compl_iff, δ.toEquiv.injective.mem_set_image]
    exact hs
  obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := t2_separation hne
  obtain ⟨K, hK, hxK, hKs⟩ := exists_compact_subset (hS.inter hU) ⟨hs', hxU⟩
  obtain ⟨L, hL, hxL, hLs⟩ := exists_compact_subset (hS.inter hV) ⟨hs, hxV⟩
  obtain ⟨N, hN, hev⟩ := hl x₀ hs K (mem_interior_iff_mem_nhds.1 hxK)
  obtain ⟨k, h₁, h₂, h₃, h₄⟩ := ((hf.eventually_injOn (hK.union hL) (disjoint_left.2 fun y hy =>
    hy.elim (fun h => (hKs h).1) fun h => (hLs h).1)).and (hev.and ((hx.eventually hN).and
      (hp L (mem_interior_iff_mem_nhds.1 hxL))))).exists
  obtain ⟨u, hu, hux⟩ := h₂ h₃
  obtain ⟨v, hv, hvx⟩ := h₄
  obtain rfl := h₁.2 (.inl hu) (.inr hv) (hux.trans hvx.symm)
  exact disjoint_left.1 hUV (hKs hu).2 (hLs hv).2

/-- **The relative tangent line on the fibre** over a smooth curve: its vectors, as tangent vectors
of this curve, depend continuously on them. -/
theorem tendsto_relativeTangent_fibre (hg : 2 < 2 * g + (m + 1)) (hC : C.nodes = 0)
    {x : ℕ → C.carrier} {x₀ : C.carrier} (hx : Tendsto x atTop (𝓝 x₀)) {t : ℕ → ℂ} {t₀ : ℂ}
    (ht : Tendsto t atTop (𝓝 t₀)) {D' : ℕ → StableNodalCurve g (m + 2)}
    {j : ∀ k, C.carrier → (D' k).carrier} (hj : ∀ k, IsStabilisationMap (D' k) C (j k))
    (hjx : ∀ k, j k (x k) = verticalPoint (D' k)) (h₀ : IsStabilisationMap C' C i₀)
    (hx₀ : i₀ x₀ = verticalPoint C') :
    Tendsto (fun k => CurveBundle.Total.mk (V := relativeTangent hg) (C := D' k)
      (curveDeriv (j k) (x k) (t k * curveDeriv (fun z => (chartAt ℂ x₀).symm
        (chartAt ℂ x₀ (x k) + z)) 0 1) : ℂ)) atTop
      (𝓝 (CurveBundle.Total.mk (V := relativeTangent hg) (C := C') (curveDeriv i₀ x₀
        (t₀ * curveDeriv (fun z => (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + z)) 0 1) : ℂ))) := by
  have hcl : ∀ {D : StableNodalCurve g (m + 2)} {j : C.carrier → D.carrier} {x},
      IsStabilisationMap D C j → j x = verticalPoint D →
        StableNodalCurve.Moduli.mk D = extraMarkClass C x := fun hj hjx => by
    obtain ⟨D₁, j₁, h₁, hx₁, hD₁⟩ := exists_isStabilisationMap_extraMark hg hC _
    obtain ⟨f, hf, -⟩ := exists_isNodalIso_of_apply_eq hj h₁ (isNodalIso_refl C) hjx hx₁
    exact (mk_eq_mk_iff.2 ⟨f, hf⟩).trans hD₁
  have hlim : Tendsto (fun k => StableNodalCurve.Moduli.mk (D' k)) atTop (𝓝 (.mk C')) := by
    rw [hcl h₀ hx₀]
    exact (((continuous_extraMarkClass hC hg).tendsto x₀).comp hx).congr
      fun k => (hcl (hj k) (hjx k)).symm
  obtain ⟨h, H⟩ := exists_isNearLimit_of_tendsto_mk hlim
  refine tendsto_of_strictMono fun φ hφ => ?_
  obtain ⟨i, hi⟩ : ∃ i : Fin (m + 1), x₀ ∉ C.branchSet ∪ range C.mark ∨ x₀ = C.mark i := by
    by_cases hx₀ : x₀ ∈ range C.mark
    · exact hx₀.imp fun i hi => .inr hi.symm
    · refine ⟨0, .inl fun h => h.elim (fun hb => ?_) hx₀⟩
      obtain ⟨z, hz, -⟩ := mem_branchSet_iff.1 hb
      exact (nodePairs_eq_empty hC ▸ hz : z ∈ (∅ : Set _))
  obtain ⟨ψ, hψ, f, hf, hfol, hp⟩ := exists_follows hg h₀ (H.comp hφ) (fun k => hj (φ k)) hx₀ hi
    fun k => hjx (φ k)
  obtain ⟨χ, hχ, δ, hδ, hl⟩ := (isNearLimit_const C).exists_subseq hf (fun _ => biholRefl C.carrier)
    fun _ => isNodalIso_refl C
  have hφ' := hφ.comp (hψ.comp hχ)
  have hx' := hx.comp hφ'.tendsto_atTop
  have hδx : δ.toEquiv x₀ = x₀ := apply_eq_of_tendsToPoint (hf.comp hχ) hδ hl hx' (hp.comp hχ)
  refine ⟨fun k => ψ (χ k), hψ.comp hχ, ?_⟩
  obtain ⟨ρ, HP⟩ := exists_isDiscLimit_const hx'
  have hR : (chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + 0) = x₀ := by
    rw [add_zero, (chartAt ℂ x₀).left_inv (mem_chart_source ℂ x₀)]
  have HQ := (hfol.comp hχ).isDiscLimit hg h₀ (fun k => hj _) (HP.comp_iso hδ hl) fun z hz hzρ h =>
      by
    have h1 := hx₀.trans (verticalPoint_of_mem_range h₀ ⟨_, h⟩)
    refine hz ((disc_spec HP.isDisc_limit.isOpenEmbedding).2.1 (mem_ball_zero_iff.2 hzρ)
      (mem_ball_self HP.pos) (δ.toEquiv.injective ?_))
    exact (h₀.2.1.injective (h.trans h1.symm)).trans ((congrArg δ.toEquiv hR).trans hδx).symm
  have hP0 : ∀ᶠ k in atTop, (chartAt ℂ x₀).symm (chartAt ℂ x₀ (x (φ (ψ (χ k)))) + 0) =
      x (φ (ψ (χ k))) := by
    filter_upwards [hx'.eventually ((chartAt ℂ x₀).open_source.mem_nhds (mem_chart_source ℂ x₀))]
      with k hk
    rw [add_zero]
    exact (chartAt ℂ x₀).left_inv hk
  have hR' : i₀ (δ.toEquiv ((chartAt ℂ x₀).symm (chartAt ℂ x₀ x₀ + 0))) = verticalPoint C' := by
    rw [hR, hδx, hx₀]
  have key := tendsto_relativeTangent_mk hg (H.comp hφ') HQ
    (hP0.mono fun k hk => (congrArg (j _) hk).trans (hjx _)) hR' (ht.comp hφ'.tendsto_atTop)
  have hlin : ∀ {D : StableNodalCurve g (m + 2)} {j : C.carrier → D.carrier} {P : ℂ → C.carrier}
      {y : C.carrier}, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j → IsDisc ρ P → P 0 = y → ∀ t : ℂ,
        t * curveDeriv (j ∘ P) 0 1 = curveDeriv j y (t * curveDeriv P 0 1) :=
    fun hj hP h t => by
      rw [curveDeriv_comp_at (hj _) (hP.mdifferentiableAt 0 (by simpa using HP.pos)), h,
        ← smul_eq_mul, ← map_smul, smul_eq_mul]
  refine (key.congr' ((hP0.and HP.isDisc).mono fun k hk => ?_)).mono_right
    (le_of_eq (congrArg 𝓝 ?_))
  · exact congrArg (fun v : ℂ => CurveBundle.Total.mk (V := relativeTangent hg) v)
      (hlin (hj _).1 hk.2 hk.1 _)
  · refine (congrArg (fun v : ℂ => CurveBundle.Total.mk (V := relativeTangent hg) (C := C') v)
      (hlin (h₀.comp_isNodalIso hδ).1 HP.isDisc_limit hR t₀)).trans ?_
    refine (relativeTangent_mk_eq hg (h₀.comp_isNodalIso hδ) h₀ (isNodalIso_refl C)
      ((congrArg i₀ hδx).trans hx₀) hx₀ _).trans ?_
    exact congrArg (fun v : ℂ => CurveBundle.Total.mk (V := relativeTangent hg) (C := C')
      (curveDeriv i₀ x₀ v : ℂ)) (DFunLike.congr_fun (curveDeriv_id x₀) _)

/-- The trivialisation of the tangent bundle by the discs of a chart. -/
theorem trivializationAt_symm_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (x₀ : X) {x : X} (hx : x ∈ (chartAt ℂ x₀).source) (s : ℂ) :
    (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x₀).toOpenPartialHomeomorph.symm (x, s) = ⟨x, (s *
      curveDeriv (fun z => (chartAt ℂ x₀).symm (chartAt ℂ x₀ x + z)) 0 1 : ℂ)⟩ := by
  have hb : x ∈ (trivializationAt ℂ (TangentSpace 𝓘(ℂ)) x₀).baseSet := hx
  rw [← Bundle.Trivialization.mk_symm _ hb, ← Bundle.Trivialization.symmL_apply (R := ℂ) _ hb,
    TangentBundle.symmL_trivializationAt hx]
  refine congrArg (fun v : ℂ => (⟨x, v⟩ : TangentBundle 𝓘(ℂ) X)) ?_
  have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x₀).symm (chartAt ℂ x₀ x + 0) :=
    mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x₀)
      (by simpa using (chartAt ℂ x₀).map_source hx)
  have hT : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℂ => chartAt ℂ x₀ x + z) 0
      (ContinuousLinearMap.id ℂ ℂ) :=
    ((hasFDerivAt_id (𝕜 := ℂ) (0 : ℂ)).const_add _).hasMFDerivAt
  have h1 := DFunLike.congr_fun (HasMFDerivAt.comp (0 : ℂ) hd.hasMFDerivAt hT).mfderiv (1 : ℂ)
  have h2 : ∀ y : ℂ, y = chartAt ℂ x₀ x → curveDeriv (chartAt ℂ x₀).symm (chartAt ℂ x₀ x) s =
      s * curveDeriv (chartAt ℂ x₀).symm y 1 := by
    rintro _ rfl
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine Eq.trans ?_ ((h2 _ (add_zero _)).trans (congrArg (s * ·) h1).symm)
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ]
  rfl

/-- **On the fibre over a smooth curve** the relative tangent line is the tangent bundle of the
curve: its vectors at the point `x` are the vectors at the last mark of the curve with `x` as last
mark, and at a mark `x` those at the node where a sphere is glued on, continuously. -/
theorem exists_continuous_tangentBundle (hg : 2 < 2 * g + (m + 1)) (hC : C.nodes = 0) :
    ∃ τ : TangentBundle 𝓘(ℂ) C.carrier → (relativeTangent hg).Total, Continuous τ ∧
      ∀ (C' : StableNodalCurve g (m + 2)) (i₀ : C.carrier → C'.carrier),
        IsStabilisationMap C' C i₀ → ∀ (x : C.carrier) (v : TangentSpace 𝓘(ℂ) x),
          i₀ x = verticalPoint C' → τ ⟨x, v⟩ =
            @CurveBundle.Total.mk g (m + 2) _ _ (relativeTangent hg) C' (curveDeriv i₀ x v) := by
  choose D j hj hjx _ using exists_isStabilisationMap_extraMark hg hC
  let τ : TangentBundle 𝓘(ℂ) C.carrier → (relativeTangent hg).Total := fun p =>
    CurveBundle.Total.mk (V := relativeTangent hg) (C := D p.1) (curveDeriv (j p.1) p.1 p.2 : ℂ)
  refine ⟨τ, continuous_iff_continuousAt.2 fun p₀ => ?_, fun C' i₀ h₀ x v hx => ?_⟩
  · have := C.compactSpace
    have := ChartedSpace.secondCountable_of_sigmaCompact ℂ C.carrier
    set e := trivializationAt ℂ (TangentSpace 𝓘(ℂ)) p₀.1
    have hp₀ : p₀ ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
    rw [e.toOpenPartialHomeomorph.symm.continuousAt_iff_continuousAt_comp_right hp₀]
    refine tendsto_of_seq_tendsto fun u hu => ?_
    have h1 : Tendsto (fun k => (u k).1) atTop (𝓝 p₀.1) := by
      have := (continuous_fst.tendsto _).comp hu
      rwa [show (e.toOpenPartialHomeomorph.symm.symm p₀).1 = p₀.1 from e.coe_fst hp₀] at this
    have h2 : Tendsto (fun k => (u k).2) atTop (𝓝 (e p₀).2) := (continuous_snd.tendsto _).comp hu
    have key := tendsto_relativeTangent_fibre hg hC h1 h2 (fun k => hj (u k).1) (fun k => hjx _)
      (hj p₀.1) (hjx _)
    have h0 : e.toOpenPartialHomeomorph.symm (e p₀) = p₀ :=
      e.toOpenPartialHomeomorph.left_inv hp₀
    refine (key.congr' ?_).mono_right (le_of_eq (congrArg 𝓝 ?_))
    · filter_upwards [h1.eventually ((chartAt ℂ p₀.1).open_source.mem_nhds
        (mem_chart_source ℂ p₀.1))] with k hk
      exact congrArg τ (trivializationAt_symm_eq p₀.1 hk _).symm
    · exact congrArg τ (trivializationAt_symm_eq p₀.1 (mem_chart_source ℂ p₀.1) _).symm
  · refine (relativeTangent_mk_eq hg (hj x) h₀ (isNodalIso_refl C) (hjx x) hx _).trans ?_
    exact congrArg (fun v : ℂ => CurveBundle.Total.mk (V := relativeTangent hg) (C := C')
      (curveDeriv i₀ x v : ℂ)) (DFunLike.congr_fun (curveDeriv_id x) _)

end GromovWitten
