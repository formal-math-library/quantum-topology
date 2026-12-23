/-
Explicit fields of two generators in one frame of the surface.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.FieldIndependence.Matched
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.SurfaceTurn

/-!
# Fields of two generators

The structures of two generators of a balanced diagram have fields that are, near the surface, that
of the diagram but for bubbles on discs about their points.  With common discs and one frame the
fields are equal about the common points, and opposite at most at the others.

## Main results

* `FurtherNotions.SuturedTransfer.exists_generator_field`: the field of one generator.
* `FurtherNotions.SuturedTransfer.exists_generator_fields`: the fields of two.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Function Topology Metric Sutured Sutured.CountedSpinc FarFloer.Sutured

noncomputable section

namespace FurtherNotions.SuturedTransfer

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {Θ : ℝ → M → M} {s : ℝ} {ξ : D.Surface → ℂ}

/-- A vector is not opposite to itself. -/
theorem ne_neg_smul_self {V : Type*} [AddCommGroup V] [Module ℝ V] {u : V} (hu : u ≠ 0) {c : ℝ}
    (hc : 0 < c) : u ≠ -(c • u) := fun e => by
  refine smul_ne_zero (show 1 + c ≠ 0 by positivity) hu ?_
  rw [add_smul, one_smul]
  exact add_eq_zero_iff_eq_neg.2 e

/-- The vector of a pair on the surface. -/
theorem readout_zero (h : IsDiagramFlow D v Θ s) (w : D.Surface) (c : ℝ) (z : ℂ) :
    (readout D Θ ξ (0, w) (c, z) : E3) = c • (D.field (D.inclusion w) : E3) +
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion w (z * ξ w) : E3) := by
  have h0 : ∀ w, flowMap D Θ (0, w) = D.inclusion w := fun w => by simp [flowMap, h.flow.map_zero]
  have hz : ∀ z : ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡∂ 3) (flowMap D Θ) (0, w)
      ((0 : ℝ), z) : E3) = (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion w z : E3) := fun z => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (fun y : D.Surface => ((0 : ℝ), y)) w
        ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
      (hasMFDerivAt_const (0 : ℝ) w).prodMk (hasMFDerivAt_id w)
    have h2 := HasMFDerivAt.comp w (g := flowMap D Θ)
      ((h.contMDiff_flowMap (0, w)).mdifferentiableAt (by simp)).hasMFDerivAt h1
    rw [show (flowMap D Θ ∘ fun y : D.Surface => ((0 : ℝ), y)) = D.inclusion from funext h0] at h2
    exact (DFunLike.congr_fun h2.mfderiv z).symm
  have hf : (v (flowMap D Θ (0, w)) : E3) = (D.field (D.inclusion w) : E3) := by
    rw [h0]
    exact h.eq_field _ (by rw [(IsDiagramFlow.inclusion_mem w).2, abs_zero]; exact h.pos.le)
  rw [← hf, ← h.mfderiv_flowMap_fst (0, w), ← hz, readout,
    show ((c, z * ξ w) : ℝ × ℂ) = c • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), z * ξ w) by
      refine Prod.ext ?_ ?_ <;> simp]
  exact (map_add _ _ _).trans (congrArg (· + _) (map_smul _ c _))

/-- **An explicit field of a generator** on given discs about its points, in the coordinates of
their charts. -/
theorem exists_generator_field (h : IsDiagramFlow D v Θ s) {x : D.Generator}
    {p : Fin D.size → D.Surface} (hp : SymmetricProductSpace.mk p = (x : D.SymProduct))
    (hlow : ∀ k, p k ∈ range (D.lower k)) {Z : Set M} (hZ : IsClosed Z)
    (hpZ : ∀ k, Disjoint (closure (range fun t => flowMap D Θ (t, p k))) Z) :
    ∃ V : D.Surface → Set D.Surface, (∀ z ∈ range p, IsOpen (V z) ∧ z ∈ V z) ∧
      ∀ (U : D.Surface → Set D.Surface) (b : D.Surface → D.Surface → ℝ) (ξ : D.Surface → ℂ),
        (∀ z ∈ range p, IsDisc z (U z) (b z) ∧ U z ⊆ V z) →
        (∀ z ∈ range p, ∀ z' ∈ range p, ∀ w ∈ U z, w ∈ U z' → z = z') →
        ContinuousOn (fun w => (⟨w, ξ w⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) (⋃ k, U (p k)) →
        (∀ w ∈ ⋃ k, U (p k), ξ w ≠ 0) →
        ∃ (u : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hu : γ.IsBoundaryCompatible u),
          D.IsGeneratorSpinc x (SuturedManifold.Spinc.mk γ u hu) ∧ (∀ q ∈ Z, u q = D.field q) ∧
          (∀ z ∈ range p, ∀ w ∈ U z, u (flowMap D Θ (0, w)) =
            readout D Θ ξ (0, w) (bubble (chartAt ℂ z w - chartAt ℂ z z) (b z w))) ∧
          ∀ w, (∀ z ∈ range p, w ∉ U z) → u (flowMap D Θ (0, w)) = v (flowMap D Θ (0, w)) := by
  classical
  have h0 : ∀ w, flowMap D Θ (0, w) = D.inclusion w := fun w => by simp [flowMap, h.flow.map_zero]
  obtain ⟨-, σ, -, hσ, hpi⟩ := D.exists_perm_mem_circles hp
  obtain ⟨V, hV, -, hfield⟩ := Matched.exists_fields D hp hlow hZ fun k c hc hc0 => by
    rw [D.trajectory_unique hc (h.isMIntegralCurve_flowMap (hlow k) (hσ k)) (t₀ := 0)
      (hc0.trans (h0 _).symm)]
    exact hpZ k
  refine ⟨Function.extend p V fun _ => ∅, ?_, fun U b ξ hU hdis hξ hξ0 => ?_⟩
  · rintro _ ⟨k, rfl⟩
    rw [hpi.extend_apply]
    exact hV k
  have hUV : ∀ k, U (p k) ⊆ V k := fun k => by
    have := (hU _ (mem_range_self k)).2
    rwa [hpi.extend_apply] at this
  let a : ℝ × D.Surface → ℂ := fun y =>
    if hy : ∃ k, y.2 ∈ U (p k) then
      chartAt ℂ (p hy.choose) y.2 - chartAt ℂ (p hy.choose) (p hy.choose) else 0
  have ha : ∀ k t, ∀ w ∈ U (p k), a (t, w) = chartAt ℂ (p k) w - chartAt ℂ (p k) (p k) :=
    fun k t w hw => by
      have hy : ∃ l, w ∈ U (p l) := ⟨k, hw⟩
      simp only [a, dif_pos hy, hdis _ (mem_range_self _) _ (mem_range_self k) w hy.choose_spec hw]
  have hd : ∀ k, IsDisc (p k) (U (p k)) (b (p k)) := fun k => (hU _ (mem_range_self k)).1
  obtain ⟨u, hu, hgen, huZ, hin, hout⟩ := hfield (fun k => U (p k)) (fun k => b (p k)) ξ a hd hUV hξ
    hξ0 (fun k => (((chartAt ℂ (p k)).continuousOn.comp continuousOn_snd fun y hy =>
      (hd k).subset_source hy.2).sub continuousOn_const).congr fun y hy => ha k y.1 y.2 hy.2)
    (fun k t w hw hw0 => (chartAt ℂ (p k)).injOn ((hd k).subset_source hw) (mem_chart_source ℂ _)
      (sub_eq_zero.1 ((ha k t w hw).symm.trans hw0)))
    fun k t _ => ⟨(ha k t _ (hd k).mem).trans (sub_self _), ContinuousLinearMap.id ℝ ℂ, by
      simp [ContinuousLinearMap.det], by
        set φ := chartAt ℂ (p k)
        refine (hasFDerivAt_snd.sub_const (φ (p k))).congr_of_eventuallyEq ?_
        have hev : ∀ᶠ z in 𝓝 (φ (p k)), z ∈ φ.target ∧ φ.symm z ∈ U (p k) :=
          (φ.open_target.eventually_mem (mem_chart_target ℂ _)).and ((φ.tendsto_symm
            (mem_chart_source ℂ _)).eventually ((hd k).isOpen.eventually_mem (hd k).mem))
        filter_upwards [(continuous_snd.tendsto ((t, φ (p k)) : ℝ × ℂ)).eventually hev] with y hy
        rw [ha k _ _ hy.2, φ.right_inv hy.1]⟩
  refine ⟨u, hu, hgen, huZ, ?_, fun w hw => ?_⟩
  · rintro _ ⟨k, rfl⟩ w hw
    have e := hin k w hw
    rw [ha k 0 w hw] at e
    have hu0 : (u (flowMap D Θ (0, w)) : E3) = (u (D.inclusion w) : E3) := by rw [h0]
    exact hu0.trans (e.trans (readout_zero h w _ _).symm)
  · have hu0 : (u (flowMap D Θ (0, w)) : E3) = (u (D.inclusion w) : E3) := by rw [h0]
    have hv0 : (v (flowMap D Θ (0, w)) : E3) = (D.field (D.inclusion w) : E3) := by
      rw [h0]
      exact h.eq_field _ (by rw [(IsDiagramFlow.inclusion_mem w).2, abs_zero]; exact h.pos.le)
    exact hu0.trans ((hout w fun hw' => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw'
      exact hw _ (mem_range_self k) hk).trans hv0.symm)

/-- A bubble is opposite to the pole only at its centre. -/
theorem eq_zero_of_bubble_eq {a : ℂ} {b k : ℝ} (hk : 0 < k)
    (h : bubble a b = -(k • ((1 : ℝ), (0 : ℂ)))) : a = 0 := by
  have h1 : bubbleField (1 + k)⁻¹ a b = 0 := by
    have hk1 : 1 + k ≠ 0 := by positivity
    rw [bubbleField, h]
    refine Prod.ext ?_ (by simp)
    simp
    field_simp
    ring
  exact (bubbleField_eq_zero_iff.1 h1).2.1

/-- **Fields of two generators** on common discs, in one frame: they are opposite at most at the
points of one generator that are not points of the other. -/
theorem exists_generator_fields (h : IsDiagramFlow D v Θ s) {x y : D.Generator}
    {p q : Fin D.size → D.Surface} (hp : SymmetricProductSpace.mk p = (x : D.SymProduct))
    (hq : SymmetricProductSpace.mk q = (y : D.SymProduct)) (hpl : ∀ k, p k ∈ range (D.lower k))
    (hql : ∀ k, q k ∈ range (D.lower k)) {Z : Set M} (hZ : IsClosed Z)
    (hpZ : ∀ k, Disjoint (closure (range fun t => flowMap D Θ (t, p k))) Z)
    (hqZ : ∀ k, Disjoint (closure (range fun t => flowMap D Θ (t, q k))) Z) :
    ∃ (u₀ u₁ : ∀ q : M, TangentSpace (𝓡∂ 3) q) (hu₀ : γ.IsBoundaryCompatible u₀)
      (hu₁ : γ.IsBoundaryCompatible u₁) (W : Set D.Surface) (ξ : D.Surface → ℂ) (r : D.Surface → ℝ),
      D.IsGeneratorSpinc x (SuturedManifold.Spinc.mk γ u₀ hu₀) ∧
      D.IsGeneratorSpinc y (SuturedManifold.Spinc.mk γ u₁ hu₁) ∧
      (∀ q ∈ Z, u₀ q = D.field q ∧ u₁ q = D.field q) ∧
      ContinuousOn (fun w => (⟨w, ξ w⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W ∧
      (∀ w ∈ W, ξ w ≠ 0) ∧
      (∀ w, ∀ c : ℝ, 0 < c → u₁ (flowMap D Θ (0, w)) = -(c • u₀ (flowMap D Θ (0, w))) →
        ¬(w ∈ range p ↔ w ∈ range q)) ∧
      ∀ z ∈ range p ∪ range q, 0 < r z ∧
        closedBall (chartAt ℂ z z) (r z) ⊆ (chartAt ℂ z).target ∧
        ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) (r z), w ∈ W ∧
          u₀ (flowMap D Θ (0, w)) = readout D Θ ξ (0, w) (open Classical in if z ∈ range p then
            bubble (chartAt ℂ z w - chartAt ℂ z z) 1 else (1, 0)) ∧
          u₁ (flowMap D Θ (0, w)) = readout D Θ ξ (0, w) (open Classical in if z ∈ range q then
            bubble (chartAt ℂ z w - chartAt ℂ z z) 1 else (1, 0)) := by
  classical
  have := D.t2Space_surface
  obtain ⟨V, hV, hfield⟩ := exists_generator_field h hp hpl hZ hpZ
  obtain ⟨V', hV', hfield'⟩ := exists_generator_field h hq hql hZ hqZ
  have hfin : (range p ∪ range q).Finite := (finite_range p).union (finite_range q)
  obtain ⟨W, ξ, hW, hKW, hξ0, hξ⟩ :=
    exists_continuousOn_field D.not_isCompact_connectedComponent hfin.isCompact
  replace hξ : ContinuousOn (fun p => (⟨p, ξ p⟩ : TangentBundle 𝓘(ℝ, ℂ) D.Surface)) W := by
    simpa only [one_mul] using hξ 1
  obtain ⟨sep, hsep, hsepd⟩ := hfin.t2_separation
  have hdisc : ∀ z, ∃ (O : Set D.Surface) (b : D.Surface → ℝ), z ∈ range p ∪ range q →
      IsDisc z O b ∧ O ⊆ sep z ∩ W ∧ (z ∈ range p → O ⊆ V z) ∧
        (z ∈ range q → O ⊆ V' z) := fun z => by
    by_cases hz : z ∈ range p ∪ range q
    · set O := ((sep z ∩ (chartAt ℂ z).source) ∩ W) ∩ ((if z ∈ range p then V z else univ) ∩
        if z ∈ range q then V' z else univ)
      have hO : IsOpen O := (((hsep z).2.inter (chartAt ℂ z).open_source).inter hW).inter
        (IsOpen.inter (by split_ifs with h1; exacts [(hV z h1).1, isOpen_univ])
          (by split_ifs with h1; exacts [(hV' z h1).1, isOpen_univ]))
      have hzO : z ∈ O := ⟨⟨⟨(hsep z).1, mem_chart_source ℂ z⟩, hKW hz⟩,
        by split_ifs with h1; exacts [(hV z h1).2, mem_univ z],
        by split_ifs with h1; exacts [(hV' z h1).2, mem_univ z]⟩
      obtain ⟨b, hb⟩ := exists_isDisc hO hzO fun w hw => hw.1.1.2
      exact ⟨O, b, fun _ => ⟨hb, fun w hw => ⟨hw.1.1.1, hw.1.2⟩,
        fun h1 w hw => by simpa only [if_pos h1] using hw.2.1,
        fun h1 w hw => by simpa only [if_pos h1] using hw.2.2⟩⟩
    · exact ⟨∅, 0, fun h1 => absurd h1 hz⟩
  choose U b hU using hdisc
  have hUd : ∀ z ∈ range p ∪ range q, ∀ z' ∈ range p ∪ range q, ∀ w ∈ U z, w ∈ U z' → z = z' :=
    fun z hz z' hz' w h1 h2 => by_contra fun hne =>
      disjoint_left.1 (hsepd hz hz' hne) ((hU z hz).2.1 h1).1 ((hU z' hz').2.1 h2).1
  obtain ⟨u₀, hu₀, hg₀, hZ₀, hin₀, hout₀⟩ := hfield U b ξ
    (fun z hz => ⟨(hU z (Or.inl hz)).1, (hU z (Or.inl hz)).2.2.1 hz⟩)
    (fun z hz z' hz' => hUd z (Or.inl hz) z' (Or.inl hz'))
    (hξ.mono (iUnion_subset fun k w hw => ((hU _ (Or.inl ⟨k, rfl⟩)).2.1 hw).2))
    fun w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact hξ0 w ((hU _ (Or.inl ⟨k, rfl⟩)).2.1 hk).2
  obtain ⟨u₁, hu₁, hg₁, hZ₁, hin₁, hout₁⟩ := hfield' U b ξ
    (fun z hz => ⟨(hU z (Or.inr hz)).1, (hU z (Or.inr hz)).2.2.2 hz⟩)
    (fun z hz z' hz' => hUd z (Or.inr hz) z' (Or.inr hz'))
    (hξ.mono (iUnion_subset fun k w hw => ((hU _ (Or.inr ⟨k, rfl⟩)).2.1 hw).2))
    fun w hw => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hw
      exact hξ0 w ((hU _ (Or.inr ⟨k, rfl⟩)).2.1 hk).2
  have hf₀ : ∀ z ∈ range p ∪ range q, ∀ w ∈ U z, u₀ (flowMap D Θ (0, w)) = readout D Θ ξ (0, w)
      (if z ∈ range p then bubble (chartAt ℂ z w - chartAt ℂ z z) (b z w) else (1, 0)) :=
    fun z hz w hw => by
      split_ifs with h1
      · exact hin₀ z h1 w hw
      · exact (hout₀ w fun z' hz' hw' =>
          h1 (hUd z hz z' (Or.inl hz') w hw hw' ▸ hz')).trans (readout_north h _).symm
  have hf₁ : ∀ z ∈ range p ∪ range q, ∀ w ∈ U z, u₁ (flowMap D Θ (0, w)) = readout D Θ ξ (0, w)
      (if z ∈ range q then bubble (chartAt ℂ z w - chartAt ℂ z z) (b z w) else (1, 0)) :=
    fun z hz w hw => by
      split_ifs with h1
      · exact hin₁ z h1 w hw
      · exact (hout₁ w fun z' hz' hw' =>
          h1 (hUd z hz z' (Or.inr hz') w hw hw' ▸ hz')).trans (readout_north h _).symm
  have hball : ∀ z, ∃ r : ℝ, z ∈ range p ∪ range q → 0 < r ∧
      closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target ∧
      ∀ w ∈ (chartAt ℂ z).symm '' closedBall (chartAt ℂ z z) r, w ∈ U z ∧ b z w = 1 := fun z => by
    by_cases hz : z ∈ range p ∪ range q
    · have hd := (hU z hz).1
      have hev : ∀ᶠ u in 𝓝 (chartAt ℂ z z), u ∈ (chartAt ℂ z).target ∧
          (chartAt ℂ z).symm u ∈ U z ∧ b z ((chartAt ℂ z).symm u) = 1 :=
        ((chartAt ℂ z).open_target.eventually_mem (mem_chart_target ℂ z)).and
          (((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z)).eventually
            ((hd.isOpen.eventually_mem hd.mem).and hd.eventually_one))
      obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 hev
      refine ⟨r, fun _ => ⟨hr, fun u hu => (hsub hu).1, ?_⟩⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (hsub hu).2
    · exact ⟨0, fun h1 => absurd h1 hz⟩
  choose r hr using hball
  refine ⟨u₀, u₁, hu₀, hu₁, W, ξ, r, hg₀, hg₁, fun q hq => ⟨hZ₀ q hq, hZ₁ q hq⟩, hξ, hξ0,
    fun w c hc hopp hiff => ?_, fun z hz => ⟨(hr z hz).1, (hr z hz).2.1, fun w hw => ?_⟩⟩
  · by_cases hw : ∃ z ∈ range p ∪ range q, w ∈ U z
    · obtain ⟨z, hz, hwz⟩ := hw
      have hξw : ξ w ≠ 0 := hξ0 w ((hU z hz).2.1 hwz).2
      have e₀ := hf₀ z hz w hwz
      have e₁ := hf₁ z hz w hwz
      have hwz' : chartAt ℂ z w - chartAt ℂ z z = 0 → w = z := fun e =>
        (chartAt ℂ z).injOn ((hU z hz).1.subset_source hwz) (mem_chart_source ℂ z) (sub_eq_zero.1 e)
      by_cases h1 : z ∈ range p <;> by_cases h2 : z ∈ range q
      · rw [if_pos h1] at e₀
        rw [if_pos h2] at e₁
        exact ne_neg_smul_self (hu₀.2.1 _) hc ((e₀.trans e₁.symm).trans hopp)
      · rw [if_pos h1] at e₀
        rw [if_neg h2] at e₁
        have e := injective_readout (x := ((0 : ℝ), w)) h hξw (e₁.symm.trans (hopp.trans
          ((congrArg (fun t => -(c • t)) e₀).trans (readout_neg_smul _ _ _).symm)))
        obtain rfl := hwz' (eq_zero_of_bubble_eq (inv_pos.2 hc) (by
          rw [e, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]))
        exact h2 (hiff.1 h1)
      · rw [if_neg h1] at e₀
        rw [if_pos h2] at e₁
        have e := injective_readout (x := ((0 : ℝ), w)) h hξw (e₁.symm.trans (hopp.trans
          ((congrArg (fun t => -(c • t)) e₀).trans (readout_neg_smul _ _ _).symm)))
        obtain rfl := hwz' (eq_zero_of_bubble_eq hc e)
        exact h1 (hiff.2 h2)
      · exact hz.elim h1 h2
    · push Not at hw
      exact ne_neg_smul_self (hu₀.2.1 _) hc ((hout₀ w fun z hz => hw z (Or.inl hz)).trans
        ((hout₁ w fun z hz => hw z (Or.inr hz)).symm.trans hopp))
  · obtain ⟨h1, h2⟩ := (hr z hz).2.2 w hw
    refine ⟨((hU z hz).2.1 h1).2, ?_, ?_⟩
    · rw [hf₀ z hz w h1, h2]
    · rw [hf₁ z hz w h1, h2]

end FurtherNotions.SuturedTransfer

end
