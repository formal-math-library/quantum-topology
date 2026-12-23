/-
The vertically framed links of drawn links, alone and side by side.
-/
import Canon.Lemmas.Diagram.BlackboardWitness
import Canon.Lemmas.Diagram.LinkVelocity
import Canon.Lemmas.FurtherTheory.TreeChart.Basic
import Canon.Lemmas.Lasagna.SphereSquare.SupportBound.Isotopy

/-!
# The vertically framed links of drawn links

The link of a drawn link has a vertically framed copy in the 3-sphere.  The copy of two drawn links
side by side is the union of their copies, with its directions and its framing: the segments of the
common diagram run along the components in the same direction as before.

## Main results

* `FurtherTheory.TreeChart.exists_isVerticalLink`: the vertically framed copy of a drawn link.
* `FurtherTheory.TreeChart.IsPair.tangents_framing`: the copy of two drawn links side by side.
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open scoped ContDiff Topology Manifold

noncomputable section

namespace FurtherTheory.TreeChart

/-- The link of a drawn link has a vertically framed copy in the sphere. -/
theorem exists_isVerticalLink (X : DrawnLink) : ∃ K, IsVerticalLink K X.link := by
  obtain ⟨-, ⟨P, hP⟩, -⟩ := X.draws
  obtain ⟨K, hK⟩ := exists_isSphereImage
    (FramedLink.blackboard X.link _root_.Diagram.vertical hP.vertical_ne_smul_deriv)
  refine ⟨K, ?_, hK.2⟩
  simp only [toSphere_velocity]
  exact hK.1

/-- Two curves that run through the same points in the same direction have parallel velocities. -/
theorem exists_deriv_eq_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {γ δ : ℝ → E}
    {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hu' : StrictMonoOn u (Icc 0 1))
    (hv : ContinuousOn v (Icc 0 1)) (hv' : StrictMonoOn v (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ (u s) = δ (v s)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hγ : deriv γ (u s) ≠ 0) (hδ : deriv δ (v s) ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ deriv γ (u s) = c • deriv δ (v s) := by
  have key : ∀ {f : ℝ → E} {w : ℝ → ℝ}, ContinuousOn w (Icc 0 1) → StrictMonoOn w (Icc 0 1) →
      deriv f (w s) ≠ 0 →
      Tendsto (fun r => slope f (w s) (w r)) (𝓝[Icc 0 1 \ {s}] s) (𝓝 (deriv f (w s))) := by
    intro f w hw hw' hf
    refine (hasDerivAt_iff_tendsto_slope.1
      (differentiableAt_of_deriv_ne_zero hf).hasDerivAt).comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨(hw s hs).mono_left (nhdsWithin_mono _ sdiff_subset), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact fun e => hr.2 (hw'.injOn hr.1 hs e)
  have hne : (𝓝[Icc (0 : ℝ) 1 \ {s}] s).NeBot :=
    accPt_principal_iff_nhdsWithin.1
      (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc one_pos s hs))
  have hray : ∀ᶠ r in 𝓝[Icc 0 1 \ {s}] s,
      ‖slope γ (u s) (u r)‖ • slope δ (v s) (v r) =
        ‖slope δ (v s) (v r)‖ • slope γ (u s) (u r) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hc : 0 < (v r - v s) / (u r - u s) := by
      rcases lt_or_gt_of_ne hr.2 with hlt | hlt
      · exact div_pos_of_neg_of_neg (sub_neg.2 (hv' hr.1 hs hlt)) (sub_neg.2 (hu' hr.1 hs hlt))
      · exact div_pos (sub_pos.2 (hv' hs hr.1 hlt)) (sub_pos.2 (hu' hs hr.1 hlt))
    have e : slope γ (u s) (u r) = ((v r - v s) / (u r - u s)) • slope δ (v s) (v r) := by
      have h0 : v r - v s ≠ 0 := fun h0 => hc.ne' (by rw [h0, zero_div])
      rw [slope_def_module, slope_def_module, h r hr.1, h s hs, smul_smul, div_mul_eq_mul_div,
        mul_inv_cancel₀ h0, one_div]
    rw [e]
    exact (SameRay.sameRay_pos_smul_left _ hc).norm_smul_eq
  have hlim := tendsto_nhds_unique_of_eventuallyEq
    ((key hu hu' hγ).norm.smul (key hv hv' hδ)) ((key hv hv' hδ).norm.smul (key hu hu' hγ)) hray
  obtain ⟨c, hc, e⟩ := (sameRay_iff_norm_smul_eq.2 hlim).exists_pos_right hγ hδ
  exact ⟨c, hc, e⟩

/-- Two links over the same plane curve agree along it when one is a part of the other. -/
theorem eqOn_of_planeProj_eq {m n : ℕ} {L : Link (𝓡 3) Space m} {L' : Link (𝓡 3) Space n}
    (hL : L.carrier ⊆ L'.carrier) {P : _root_.Diagram.PlaneDiagram n} (hP : P.IsProjectionOf L')
    {a b : ℝ × ℝ} (hab : a ≠ b) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) {i : Fin m} {j : Fin n} {u v : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 1)) (hv : ContinuousOn v (Icc 0 1))
    (hu' : ∀ s ∈ Icc (0 : ℝ) 1, planeProj (L i (u s)) = h (AffineMap.lineMap a b s))
    (hv' : ∀ s ∈ Icc (0 : ℝ) 1, planeProj (L' j (v s)) = h (AffineMap.lineMap a b s)) :
    EqOn (fun s => L i (u s)) (fun s => L' j (v s)) (Icc 0 1) := by
  set c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s =>
    !₂[(h (AffineMap.lineMap a b s)).1, (h (AffineMap.lineMap a b s)).2]
  have hc : Injective c := fun s t e => by
    have h0 : (h (AffineMap.lineMap a b s)).1 = (h (AffineMap.lineMap a b t)).1 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) e
    have h1 : (h (AffineMap.lineMap a b s)).2 = (h (AffineMap.lineMap a b t)).2 :=
      congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) e
    exact AffineMap.lineMap_injective ℝ hab (h.injective (Prod.ext h0 h1))
  have hB : (c ⁻¹' P.crossings).Finite := P.finite_crossings.preimage hc.injOn
  refine EqOn.of_subset_closure (s := Ioo 0 1 ∩ (c ⁻¹' P.crossings)ᶜ) ?_
    ((L.contDiff i).continuous.comp_continuousOn hu)
    ((L'.contDiff j).continuous.comp_continuousOn hv)
    (inter_subset_left.trans Ioo_subset_Icc_self) ?_
  · rintro s ⟨hs, hsB⟩
    have hs' := Ioo_subset_Icc_self hs
    obtain ⟨k, θ, e⟩ := mem_iUnion.1 (hL (mem_iUnion.2 ⟨i, u s, rfl⟩))
    have hpc : ∀ {x : Space}, planeProj x = h (AffineMap.lineMap a b s) →
        _root_.Diagram.vertProj x = c s := fun {x} hx => by
      simp only [c, ← hx]
      rfl
    have h1 : P k θ = c s := (hP.1 k θ).trans (hpc ((congrArg planeProj e).trans (hu' s hs')))
    have h2 : P j (v s) = c s := (hP.1 j (v s)).trans (hpc (hv' s hs'))
    obtain ⟨rfl, l, hl⟩ := not_not.1 fun hne => hsB ⟨k, j, θ, v s, h1, h2, hne⟩
    refine e.symm.trans (.trans ?_ ((L'.periodic k).int_mul l (v s)))
    rw [← hl, add_sub_cancel]
  · rw [← closure_Ioo (zero_ne_one' ℝ)]
    exact closure_minimal ((hB.countable.dense_compl ℝ).open_subset_closure_inter isOpen_Ioo)
      isClosed_closure

/-- The velocities of a part of a drawn link agree in direction with those of the whole. -/
theorem exists_velocity {X Z : DrawnLink} (hL : X.link.carrier ⊆ Z.link.carrier)
    (hc : EqOn Z.chart X.chart (diagramSupport X.diagram))
    (hf : ∀ e, ∃ e', Z.diagram.tail e' = X.diagram.tail e ∧ Z.diagram.head e' = X.diagram.head e)
    (i : Fin X.numComponents) (t : ℝ) :
    ∃ j s, ∃ c : ℝ, 0 < c ∧ Z.link j s = X.link i t ∧
      deriv (X.link i) t = c • deriv (Z.link j) s := by
  obtain ⟨-, -, comp, u, hu, -, hcov, -⟩ := X.draws
  obtain ⟨-, ⟨P, hP⟩, comp', u', hu', -, -, -⟩ := Z.draws
  obtain ⟨e, s, hs, hst⟩ := hcov i t
  obtain ⟨e', ht, hh⟩ := hf e
  have heq := eqOn_of_planeProj_eq hL hP (X.diagram.tail_ne_head e) X.chart (hu e).1 (hu' e').1
    (hu e).2.2 fun r hr => by
      rw [(hu' e').2.2 r hr, ht, hh]
      refine hc (mem_iUnion.2 ⟨e, ?_⟩)
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ hr
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_smul (hu e).1 (hu e).2.1 (hu' e').1 (hu' e').2.1 heq hs
    (X.link.deriv_ne_zero _ _) (Z.link.deriv_ne_zero _ _)
  refine ⟨comp' e', u' e' s, c, hc, (heq hs).symm.trans hst.symm, ?_⟩
  rw [← hd]
  exact _root_.Diagram.deriv_link_eq_of_sameParam X.link (X.link.injective hst)

/-- The directions of a part of a vertically framed link are those of the whole over it. -/
theorem tangents_eq_of_velocity {X Z : DrawnLink} {K M : SphereLink} (hK : IsVerticalLink K X.link)
    (hM : IsVerticalLink M Z.link) (h : ∀ i t, ∃ j s, ∃ c : ℝ, 0 < c ∧ Z.link j s = X.link i t ∧
      deriv (X.link i) t = c • deriv (Z.link j) s) :
    K.tangents = {v ∈ M.tangents | v.proj ∈ stereoInv '' X.link.carrier} := by
  rw [hK.1, hM.1]
  simp only [toSphere_velocity]
  refine Set.ext fun v => ⟨?_, ?_⟩
  · rintro ⟨i, t, a, ha, rfl⟩
    obtain ⟨j, s, c, hc, e, hd⟩ := h i t
    exact ⟨⟨j, s, a * c, mul_pos ha hc, by rw [e, hd, smul_smul]⟩,
      mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩)⟩
  · rintro ⟨⟨j, s, a, ha, rfl⟩, x, hx, e⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨j', s', c, hc, e', hd⟩ := h i t
    have hx' : Z.link j' s' = Z.link j s := e'.trans (stereoInv_injective e)
    refine ⟨i, t, a / c, div_pos ha hc, ?_⟩
    rw [hd, smul_smul, div_mul_cancel₀ _ hc.ne', ← e', hx',
      _root_.Diagram.deriv_link_eq_of_sameParam Z.link (Z.link.injective hx')]

/-- **The vertically framed link of two drawn links side by side** is the union of theirs, with its
directions and its framing. -/
theorem IsPair.tangents_framing {X Y Z : DrawnLink} (h : IsPair X Y Z) {K K' M : SphereLink}
    (hK : IsVerticalLink K X.link) (hK' : IsVerticalLink K' Y.link)
    (hM : IsVerticalLink M Z.link) :
    M.tangents = K.tangents ∪ K'.tangents ∧ M.framing = K.framing ∪ K'.framing := by
  obtain ⟨-, -, f, hf, -⟩ := h.joined
  have hcar : ∀ {W : DrawnLink} {L : SphereLink}, IsVerticalLink L W.link → L.framing =
      (fun x : Space => tangentMap (𝓡 3) (𝓡 3) stereoInv
        (⟨x, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟩ : TangentBundle (𝓡 3) Space)) ''
          W.link.carrier := fun {W L} hL => by
    rw [hL.2]
    ext v
    simp [Link.carrier, eq_comm]
  refine ⟨?_, ?_⟩
  · rw [tangents_eq_of_velocity hK hM (exists_velocity (h.carrier ▸ subset_union_left) h.chart_left
        fun e => ⟨_, hf (.inl e)⟩),
      tangents_eq_of_velocity hK' hM (exists_velocity (h.carrier ▸ subset_union_right)
        h.chart_right fun e => ⟨_, hf (.inr e)⟩), ← sep_or]
    refine (sep_eq_self_iff_mem_true.2 fun v hv => ?_).symm
    rw [hM.1] at hv
    obtain ⟨i, t, a, -, rfl⟩ := hv
    have hx : Z.link i t ∈ Z.link.carrier := mem_iUnion.2 ⟨i, t, rfl⟩
    rw [h.carrier] at hx
    exact hx.imp (mem_image_of_mem stereoInv) (mem_image_of_mem stereoInv)
  · rw [hcar hK, hcar hK', hcar hM, h.carrier, image_union]

end FurtherTheory.TreeChart

end
