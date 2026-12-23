/-
Riemannian manifolds with bundles glued along isomorphisms of the bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend

/-!
# Bundles glued along isomorphisms

Let a manifold be covered by the images of two others, which carry metrics and bundles of quaternion
algebras, and let the bundles be isomorphic over the overlap.  Then the manifold carries a metric
and a bundle which is isomorphic to the given ones.  The metrics and the connections need not agree.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsCovered.trans`: isomorphisms compose.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_paste`: the glued bundle.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ G K} {W : Type*} [TopologicalSpace W] [ChartedSpace K W]
  [IsManifold J ∞ W] {n : ℕ}

namespace MetricBundle.IsCovered

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : MetricFrame I M n}
  {T' : MetricFrame I' M' n} {T₁ : MetricFrame J W n} {F : MetricBundle T V}
  {F' : MetricBundle T' V} {F₁ : MetricBundle T₁ V} {j : OpenPartialHomeomorph M M'} {i : OpenPartialHomeomorph M' W}
  {U U' : M → V ≃ₗᵢ[ℝ] V} {R : M' → V ≃ₗᵢ[ℝ] V}

/-- Isomorphisms compose. -/
theorem trans (h : F.IsCovered F' j U) (h' : F'.IsCovered F₁ i R)
    (hj : ContMDiffOn I I' ∞ j j.source) :
    F.IsCovered F₁ (j.trans i) fun x => (U x).trans (R (j x)) := fun k l x hx hk hl => by
  have hm := T'.mem_source_index (j x)
  have h1 := (h' k _ (j x) hx.2 hk hm).comp x (hj.contMDiffAt (j.open_source.mem_nhds hx.1))
  refine (h1.clm_comp (h _ l x hx.1 hm hl)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  exact ContinuousLinearMap.ext fun p => by simp [readMap]

/-- The inverse of an isomorphism is one. -/
theorem symm [FiniteDimensional ℝ V] (h : F.IsCovered F' j U)
    (hj : ContMDiffOn I' I ∞ j.symm j.target) :
    F'.IsCovered F j.symm fun y => (U (j.symm y)).symm := by
  intro l k y hy hl hk
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
  rw [j.left_inv hx] at hl
  have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V)
      (F.readMap F' j U k l x) := contDiffAt_map_inverse _
  refine ((h1.comp_contMDiffAt (h k l x hx hk hl)).comp_of_eq
    (hj.contMDiffAt (j.open_target.mem_nhds hy)) (j.left_inv hx)).congr_of_eventuallyEq ?_
  filter_upwards [j.open_target.mem_nhds hy] with z hz
  refine ContinuousLinearMap.ext fun p => ?_
  show _ = ContinuousLinearMap.inverse (F.readMap F' j U k l (j.symm z)) p
  rw [readMap, readMap, ContinuousLinearMap.inverse_equiv, j.right_inv hz]
  rfl

/-- An isomorphism is one near each point. -/
theorem of_forall (h : ∀ x ∈ j.source, ∃ U', U' =ᶠ[𝓝 x] U ∧ ∃ j' : OpenPartialHomeomorph M M',
    x ∈ j'.source ∧ j' =ᶠ[𝓝 x] j ∧ F.IsCovered F' j' U') : F.IsCovered F' j U := by
  intro k l x hx hk hl
  obtain ⟨U', hU, j', hx', hj, h1⟩ := h x hx
  refine (h1 k l x hx' (hj.eq_of_nhds ▸ hk) hl).congr_of_eventuallyEq ?_
  filter_upwards [hU, hj] with y h2 h3
  rw [readMap, readMap, h2, h3]

end MetricBundle.IsCovered

/-- An identification is covered by the identity. -/
theorem MetricBundle.IsIdentification.isCovered {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
    {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph M M'}
    (h : F.IsIdentification F' j) : F.IsCovered F' j fun _ => .refl ℝ V :=
  fun _ _ _ hx hk hl => h.contMDiffAt_transition hx hk hl

/-- **Bundles glued along isomorphisms.** -/
theorem QuaternionBundle.exists_paste [CompleteSpace E] [FiniteDimensional ℝ E'] [T2Space M']
    [SigmaCompactSpace M'] [NormalSpace W] {T : MetricFrame I M n} {T' : MetricFrame I' M' n}
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph M W}
    {j' : OpenPartialHomeomorph M' W} (hj : ContMDiffOn I J ∞ j j.source)
    (hj₁ : ContMDiffOn J I ∞ j.symm j.target) (hj' : ContMDiffOn I' J ∞ j' j'.source)
    (hj'₁ : ContMDiffOn J I' ∞ j'.symm j'.target) (hsource : j'.source = univ)
    (hW : j.target ∪ j'.target = univ) (hpos : T.IsPositive T' (j.trans j'.symm))
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hmul : ∀ x p q, U x (p * q) = U x p * U x q)
    (hU : F.IsCovered F'.toMetricBundle (j.trans j'.symm) U) :
    ∃ (T₁ : MetricFrame J W n) (F₁ : QuaternionBundle T₁) (R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (R' : M' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T.IsPositive T₁ j ∧ T'.IsPositive T₁ j' ∧
        F.IsCovered F₁.toMetricBundle j R ∧ F'.IsCovered F₁.toMetricBundle j' R' ∧
          (∀ x p q, R x (p * q) = R x p * R x q) ∧ (∀ x p q, R' x (p * q) = R' x p * R' x q) ∧
            ∀ x ∈ (j.trans j'.symm).source, R x = (U x).trans (R' (j'.symm (j x))) := by
  classical
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed j.open_target.isClosed_compl
    j'.open_target.isClosed_compl (disjoint_left.2 fun y h h' =>
      (hW.ge (mem_univ y)).elim h h')
  have hO : IsOpen {y | 1 / 3 < f y} := isOpen_lt continuous_const f.continuous
  have hO' : IsOpen {y | f y < 2 / 3} := isOpen_lt f.continuous continuous_const
  have hOj {y : W} (hy : 1 / 3 ≤ f y) : y ∈ j.target := not_not.1 fun h => by
    have := hf0 h
    simp only [Pi.zero_apply] at this
    linarith
  have hOj' {y : W} (hy : f y ≤ 2 / 3) : y ∈ j'.target := not_not.1 fun h => by
    have := hf1 h
    simp only [Pi.one_apply] at this
    linarith
  have hc : Continuous j' := continuousOn_univ.1 (hsource ▸ j'.continuousOn)
  have hC : IsClosed (j' ⁻¹' {y | 1 / 3 ≤ f y ∧ f y ≤ 2 / 3}) :=
    ((isClosed_le continuous_const f.continuous).inter
      (isClosed_le f.continuous continuous_const)).preimage hc
  set d := j.trans j'.symm with hd
  obtain ⟨T₂, F₂, R₂, s, hs, -, -, ⟨hT₂, hR₂, hm₂, hR₂'⟩, hCs, -, h₀, -⟩ :=
    QuaternionBundle.exists_extension hpos hmul hU hC fun y hy =>
      ⟨show y ∈ j'.source from hsource ▸ mem_univ y, hOj hy.1⟩
  -- the two parts of the overlap
  set j₁ := j.restrOpen _ (j.isOpen_inter_preimage hO)
  set j₂ := j'.restrOpen _ (j'.isOpen_inter_preimage hO')
  have hs₁ {x : M} (hx : x ∈ j.source) (h1 : 1 / 3 ≤ f (j x)) (h2 : f (j x) ≤ 2 / 3) :
      x ∈ (d.restrOpen s hs).source := by
    have h3 : j'.symm (j x) ∈ j' ⁻¹' {y | 1 / 3 ≤ f y ∧ f y ≤ 2 / 3} := by
      rw [mem_preimage, j'.right_inv (hOj' h2)]
      exact ⟨h1, h2⟩
    have h4 := (d.restrOpen s hs).map_target (hCs h3)
    have h5 : (d.restrOpen s hs).symm (j'.symm (j x)) = x := by
      show j.symm (j' (j'.symm (j x))) = x
      rw [j'.right_inv (hOj' h2), j.left_inv hx]
    rwa [h5] at h4
  have hd₁ : (j₁.trans j₂.symm).source =
      {x | x ∈ j.source ∧ 1 / 3 < f (j x) ∧ f (j x) < 2 / 3} := by
    ext x
    constructor
    · rintro ⟨⟨hx, -, h1⟩, h2, -, h3⟩
      exact ⟨hx, h1, (congrArg f (j'.right_inv h2)).symm.trans_lt h3⟩
    · rintro ⟨hx, h1, h2⟩
      exact ⟨⟨hx, hx, h1⟩, hOj' h2.le, j'.map_target (hOj' h2.le),
        (congrArg f (j'.right_inv (hOj' h2.le))).trans_lt h2⟩
  have hF : F.IsIdentification F₂.toMetricBundle (j₁.trans j₂.symm) := by
    refine (h₀.restrOpen (j₁.trans j₂.symm).open_source).of_eqOnSource ⟨?_, fun x _ => rfl⟩
    refine (inter_eq_right.2 fun x hx => ?_).symm
    rw [hd₁] at hx
    exact hs₁ hx.1 hx.2.1.le hx.2.2.le
  have h : T.IsUnion J T₂ j₁ j₂ := by
    refine ⟨hj.mono inter_subset_left, hj₁.mono inter_subset_left, hj'.mono inter_subset_left,
      hj'₁.mono inter_subset_left, eq_univ_of_forall fun y => ?_, hF.toIsIdentification⟩
    rcases lt_or_ge (1 / 3) (f y) with h1 | h1
    · exact Or.inl ⟨hOj h1.le, j.map_target (hOj h1.le), by
        rwa [mem_preimage, j.right_inv (hOj h1.le)]⟩
    · have h2 : f y < 2 / 3 := by linarith
      exact Or.inr ⟨hOj' h2.le, j'.map_target (hOj' h2.le), by
        rwa [mem_preimage, j'.right_inv (hOj' h2.le)]⟩
  have hl := MetricBundle.isIdentification_union_left h hF
  have hr := MetricBundle.isIdentification_union_right h hF
  -- the maps near a point
  have hfj {x : M} (hx : x ∈ j.source) (c : ℝ) (hc : f (j x) < c) : ∀ᶠ y in 𝓝 x, f (j y) < c :=
    (f.continuous.continuousAt.comp (j.continuousAt hx)).eventually (gt_mem_nhds hc)
  have hfj' (y : M') (c : ℝ) (hc' : c < f (j' y)) : ∀ᶠ z in 𝓝 y, c < f (j' z) :=
    (f.continuous.comp hc).continuousAt.eventually (lt_mem_nhds hc')
  have e₁ {x : M} (hx : x ∈ j.source) (h1 : 1 / 3 < f (j x)) : x ∈ j₁.source := ⟨hx, hx, h1⟩
  have e₂ {y : M'} (h1 : f (j' y) < 2 / 3) : y ∈ j₂.source :=
    ⟨hsource ▸ mem_univ y, hsource ▸ mem_univ y, h1⟩
  have e₃ {x : M} (hx : x ∈ j.source) (h1 : f (j x) < 2 / 3) : x ∈ (d.trans j₂).source := by
    have h2 : j' (d x) = j x := j'.right_inv (hOj' h1.le)
    exact ⟨⟨hx, hOj' h1.le⟩, show d x ∈ j₂.source from e₂ (h2 ▸ h1)⟩
  have e₄ {y : M'} (h1 : 1 / 3 < f (j' y)) : y ∈ (d.symm.trans j₁).source := by
    have h2 : j (d.symm y) = j' y := j.right_inv (hOj h1.le)
    have h3 : y ∈ d.target := ⟨show y ∈ j'.source from hsource ▸ mem_univ y, hOj h1.le⟩
    exact ⟨h3, show d.symm y ∈ j₁.source from e₁ (j.map_target (hOj h1.le)) (h2 ▸ h1)⟩
  have e₅ {x : M} (hx : x ∈ j.source) (h1 : f (j x) < 2 / 3) : d.trans j₂ =ᶠ[𝓝 x] j := by
    filter_upwards [hfj hx _ h1] with y hy using j'.right_inv (hOj' hy.le)
  have e₆ {y : M'} (h1 : 1 / 3 < f (j' y)) : d.symm.trans j₁ =ᶠ[𝓝 y] j' := by
    filter_upwards [hfj' y _ h1] with z hz using j.right_inv (hOj hz.le)
  have hfj₁ {x : M} (hx : x ∈ j.source) (c : ℝ) (hc : c < f (j x)) : ∀ᶠ y in 𝓝 x, c < f (j y) :=
    (f.continuous.continuousAt.comp (j.continuousAt hx)).eventually (lt_mem_nhds hc)
  have hfj'₁ (y : M') (c : ℝ) (hc' : f (j' y) < c) : ∀ᶠ z in 𝓝 y, f (j' z) < c :=
    (f.continuous.comp hc).continuousAt.eventually (gt_mem_nhds hc')
  have hone {x : M} (hx : x ∈ j.source) (h1 : 1 / 3 ≤ f (j x)) (h2 : f (j x) ≤ 2 / 3) :
      (U x).trans (R₂ (d x)) = .refl ℝ ℍ[ℝ] := by
    rw [show R₂ (d x) = (U x).symm from hR₂' x (hs₁ hx h1 h2), LinearIsometryEquiv.self_trans_symm]
  have hr₂ := hR₂.trans hr.isCovered contMDiff_id.contMDiffOn
  rw [OpenPartialHomeomorph.refl_trans] at hr₂
  have hl₂ := hU.trans hr₂ hpos.contMDiffOn
  have hr₁ := (hU.symm hpos.contMDiffOn_symm).trans hl.isCovered hpos.contMDiffOn_symm
  refine ⟨h.union, F.union h F₂ hF, fun x => if 1 / 3 < f (j x) then .refl ℝ ℍ[ℝ] else
    (U x).trans (R₂ (j'.symm (j x))), fun y => if f (j' y) < 2 / 3 then R₂ y else
      (U (j.symm (j' y))).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine .of_forall hj hj₁ fun x hx => ?_
    rcases lt_or_ge (1 / 3) (f (j x)) with h1 | h1
    · exact ⟨j₁, e₁ hx h1, .rfl, hl.toIsIdentification.isPositive⟩
    · have h2 : f (j x) < 2 / 3 := by linarith
      refine ⟨d.trans j₂, e₃ hx h2, e₅ hx h2, ?_⟩
      have h3 := hpos.trans (hT₂.symm.trans hr.toIsIdentification.isPositive)
      rwa [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h3
  · refine .of_forall hj' hj'₁ fun y _ => ?_
    rcases lt_or_ge (f (j' y)) (2 / 3) with h1 | h1
    · have h3 := hT₂.symm.trans hr.toIsIdentification.isPositive
      rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans] at h3
      exact ⟨j₂, e₂ h1, .rfl, h3⟩
    · have h2 : 1 / 3 < f (j' y) := by linarith
      exact ⟨d.symm.trans j₁, e₄ h2, e₆ h2, hpos.symm.trans hl.toIsIdentification.isPositive⟩
  · refine .of_forall fun x hx => ?_
    rcases lt_or_ge (1 / 3) (f (j x)) with h1 | h1
    · refine ⟨fun _ => .refl ℝ ℍ[ℝ], ?_, j₁, e₁ hx h1, .rfl, hl.isCovered⟩
      filter_upwards [hfj₁ hx _ h1] with y hy using (if_pos hy).symm
    · have h2 : f (j x) < 2 / 3 := by linarith
      refine ⟨_, ?_, _, e₃ hx h2, e₅ hx h2, hl₂⟩
      filter_upwards [hfj hx _ h2, j.open_source.mem_nhds hx] with y hy hys
      split_ifs with h3
      · exact hone hys h3.le hy.le
      · rfl
  · refine .of_forall fun y _ => ?_
    rcases lt_or_ge (f (j' y)) (2 / 3) with h1 | h1
    · refine ⟨_, ?_, j₂, e₂ h1, .rfl, hr₂⟩
      filter_upwards [hfj'₁ y _ h1] with z hz
      rw [if_pos hz]
      rfl
    · have h2 : 1 / 3 < f (j' y) := by linarith
      refine ⟨_, ?_, _, e₄ h2, e₆ h2, hr₁⟩
      filter_upwards [hfj' y _ h2] with z hz
      split_ifs with h3
      · have h5 := j.right_inv (hOj hz.le)
        have h4 := hR₂' _ (hs₁ (j.map_target (hOj hz.le)) (h5.symm ▸ hz.le) (h5.symm ▸ h3.le))
        rw [show d (j.symm (j' z)) = z from
          d.right_inv ⟨show z ∈ j'.source from hsource ▸ mem_univ z, hOj hz.le⟩] at h4
        exact h4.symm
      · rfl
  · intro x p q
    dsimp only
    split_ifs
    · rfl
    · simp only [LinearIsometryEquiv.trans_apply, hmul, hm₂]
  · intro y p q
    dsimp only
    split_ifs
    · exact hm₂ y p q
    · refine (U (j.symm (j' y))).injective ?_
      simp only [hmul, LinearIsometryEquiv.apply_symm_apply]
  · intro x hx
    dsimp only
    rw [show j' (j'.symm (j x)) = j x from j'.right_inv hx.2]
    split_ifs with h1 h2 h2
    · exact (hone hx.1 h1.le h2.le).symm
    · rw [j.left_inv hx.1, LinearIsometryEquiv.self_trans_symm]
    · rfl
    · linarith

end FurtherProofs.InstantonKnot
