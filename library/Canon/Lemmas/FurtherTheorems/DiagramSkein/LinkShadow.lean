/-
The projection of a link with ends to a surface is its shadow diagram.
-/
import Canon.Lemmas.Skein.RelFibred.ShadowMark
import Canon.Lemmas.MixedLemmas.Skein.CrossingAxes
import Canon.Lemmas.MixedLemmas.Skein.LevelSkein
import Canon.Lemmas.MixedLemmas.Skein.ProjectedBands
import Canon.Lemmas.MixedLemmas.Skein.Squeeze
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# The shadow of a link drawn by a diagram

A link diagram is the projection of a system of bands in the thickened surface `F × ℝ` if the bands
are immersed in the surface and at each crossing their centre lines run along two axes.  Squeezed to
`F × [0, 1]`, the centre lines, closed curves and arcs, then have a regular shadow, and the diagram
is their shadow diagram.

## Main results

* `MixedLemmas.Skein.IsDiagramOf.isRegularOverOn`: the shadow is regular.
* `MixedLemmas.Skein.IsDiagramOf.isShadowDiagramOn`: the diagram is the shadow diagram.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.Fibred _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

section Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n m : ℕ}
  {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M} {x y : Fin (n + m)} {s s' : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The points of the centre lines. -/
theorem relGerm_mem_relCoreSet (hs : s ∈ window (relPer n m) x) :
    relGerm c a x (s, 0) ∈ relCoreSet c a := by
  induction x using Fin.addCases with
  | left i => exact Or.inl ⟨i, s, by rw [relGerm_castAdd]⟩
  | right j =>
    rw [window_eq_Icc (relPer_natAdd j)] at hs
    exact Or.inr ⟨j, s, hs.1, hs.2, by rw [relGerm_natAdd]⟩

omit [TopologicalSpace M] [ChartedSpace H M] in
/-- The centre lines are the curves of the system of annuli and rectangles. -/
theorem mem_relCoreSet_iff {z : M} :
    z ∈ relCoreSet c a ↔ ∃ x, ∃ s ∈ window (relPer n m) x, relGerm c a x (s, 0) = z := by
  refine ⟨?_, fun ⟨x, s, hs, h⟩ => h ▸ relGerm_mem_relCoreSet hs⟩
  rintro (⟨i, s, rfl⟩ | ⟨j, s, h0, h1, rfl⟩)
  · exact ⟨Fin.castAdd m i, s, by rw [window_eq_univ (relPer_castAdd i)]; trivial,
      by rw [relGerm_castAdd]⟩
  · exact ⟨Fin.natAdd n j, s, by rw [window_eq_Icc (relPer_natAdd j)]; exact ⟨h0, h1⟩,
      by rw [relGerm_natAdd]⟩

/-- The centre lines of a system of bands are embedded and pairwise disjoint. -/
theorem sameParam_of_relGerm_eq (h : IsBandSystem J c a) (hs : s ∈ window (relPer n m) x)
    (hs' : s' ∈ window (relPer n m) y) (he : relGerm c a x (s, 0) = relGerm c a y (s', 0)) :
    SameParam (relPer n m) x y s s' := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hz : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((s, 0) : ℝ × ℝ) ∈ bandRect := fun hs =>
    ⟨hs, by norm_num⟩
  induction x using Fin.addCases with
  | left i =>
    induction y using Fin.addCases with
    | left i' =>
      rw [relGerm_castAdd, relGerm_castAdd] at he
      obtain ⟨rfl, -, k, hk⟩ := h.1.2.2.2.1 i i' s 0 s' 0 h0 h0 he
      exact ⟨rfl, Or.inr ⟨relPer_castAdd i, k, hk⟩⟩
    | right j =>
      rw [window_eq_Icc (relPer_natAdd j)] at hs'
      rw [relGerm_castAdd, relGerm_natAdd] at he
      exact (disjoint_left.1 h.2.2.2.2.2 ⟨i, s, 0, h0, rfl⟩
        (mem_iUnion.2 ⟨j, _, hz hs', he.symm⟩)).elim
  | right j =>
    rw [window_eq_Icc (relPer_natAdd j)] at hs
    induction y using Fin.addCases with
    | left i =>
      rw [relGerm_castAdd, relGerm_natAdd] at he
      exact (disjoint_left.1 h.2.2.2.2.2 ⟨i, s', 0, h0, rfl⟩
        (mem_iUnion.2 ⟨j, _, hz hs, he⟩)).elim
    | right j' =>
      rw [window_eq_Icc (relPer_natAdd j')] at hs'
      rw [relGerm_natAdd, relGerm_natAdd] at he
      obtain ⟨rfl, h1⟩ := h.2.2.2.1 j j' _ (hz hs) _ (hz hs') he
      exact ⟨rfl, Or.inl (congrArg Prod.fst h1).symm⟩

/-- Parameters which name the same point of a centre line have the same point. -/
theorem relGerm_eq_of_sameParam (h : IsBandSystem J c a) (hs : SameParam (relPer n m) x y s s') :
    relGerm c a x (s, 0) = relGerm c a y (s', 0) := by
  obtain ⟨rfl, rfl | ⟨hx, k, rfl⟩⟩ := hs
  · rfl
  induction x using Fin.addCases with
  | left i =>
    have hp : Function.Periodic (fun s => c i (s, 0)) 1 := fun s => h.1.2.1 i s 0
    have h1 := (hp.int_mul k) s
    rw [mul_one] at h1
    rw [relGerm_castAdd]
    exact h1.symm
  | right j => exact Bool.noConfusion ((relPer_natAdd j).symm.trans hx)

/-- The parameter of an interior point of a centre line lies in the interior of its window. -/
theorem window_mem_nhds_of_isInteriorPoint (h : IsBandSystem J c a)
    (hs : s ∈ window (relPer n m) x) (hi : J.IsInteriorPoint (relGerm c a x (s, 0))) :
    window (relPer n m) x ∈ 𝓝 s := by
  by_contra hcon
  obtain ⟨hx, h01⟩ := eq_zero_or_eq_one_of_window_notMem_nhds hs hcon
  induction x using Fin.addCases with
  | left i => exact Bool.noConfusion ((relPer_castAdd i).symm.trans hx)
  | right j =>
    rw [window_eq_Icc hx] at hs
    rw [relGerm_natAdd] at hi
    exact (J.isInteriorPoint_iff_not_isBoundaryPoint _).1 hi
      ((h.2.2.2.2.1 j (s, 0) ⟨hs, by norm_num⟩).2 h01)

/-- The centre lines are smooth. -/
theorem eventually_contMDiffAt_relGerm (h : IsBandSystem J c a)
    (hs : window (relPer n m) x ∈ 𝓝 s) :
    ∀ᶠ t in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ) J ∞ (fun t => relGerm c a x (t, 0)) t := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ => (t, (0 : ℝ)) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  induction x using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd]
    exact .of_forall fun t => ((h.1.1 i).comp h1).contMDiffAt
  | right j =>
    rw [relGerm_natAdd]
    rw [window_eq_Icc (relPer_natAdd j)] at hs
    filter_upwards [eventually_mem_nhds_iff.2 hs] with t ht
    exact ((h.2.1 j).contMDiffAt (prod_mem_nhds ht
      (Icc_mem_nhds (neg_lt_zero.2 one_pos) one_pos))).comp t h1.contMDiffAt

end Bands

/-! ### Coordinates at a crossing -/

/-- A function with a simple zero has the sign of its tangent. -/
theorem eventually_mul_pos_of_hasDerivAt {f : ℝ → ℝ} {v s : ℝ} (hf : HasDerivAt f v s)
    (h0 : f s = 0) (hv : v ≠ 0) : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → 0 < v * u * f (s + u) := by
  have h1 := (hf.tendsto_slope_zero.const_mul v).eventually_const_lt (mul_self_pos.2 hv)
  filter_upwards [eventually_nhdsWithin_iff.1 h1] with u hu hu0
  have h2 := mul_pos (mul_self_pos.2 hu0) (hu hu0)
  rw [h0, sub_zero, smul_eq_mul] at h2
  calc (0 : ℝ) < u * u * (v * (u⁻¹ * f (s + u))) := h2
    _ = v * u * f (s + u) := by field_simp

variable {F : Type*} [TopologicalSpace F]

/-- If two curves run along the first and the second axis of the chart `e`, the corners swept from
the first to the second are the first and the third quadrant. -/
theorem eventually_mul_pos_iff_of_axes {e κ : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ} {y : F} {v w : EuclideanSpace ℝ (Fin 2)}
    (hκ : IsCrossingChart e γ₁ γ₂ s₁ s₂ y κ) (hv : HasDerivAt γ₁ v s₁) (hw : HasDerivAt γ₂ w s₂)
    (hv0 : v ≠ 0) (hw0 : w ≠ 0) (h1 : ∀ᶠ t in 𝓝 s₁, γ₁ t 1 = 0) (h2 : ∀ᶠ t in 𝓝 s₂, γ₂ t 0 = 0)
    (h01 : γ₁ s₁ = 0) (h02 : γ₂ s₂ = 0) :
    ∀ᶠ q in 𝓝 y, 0 < κ q 0 * (Diagram.planeDet v w * κ q 1) ↔ 0 < e q 0 * e q 1 := by
  have hk : ∀ {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v s}, HasDerivAt γ v s → ∀ k,
      HasDerivAt (fun t => γ t k) (v k) s := fun h k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt _ h
  have hv1 : v 1 = 0 := (hk hv 1).unique ((hasDerivAt_const s₁ (0 : ℝ)).congr_of_eventuallyEq h1)
  have hw1 : w 0 = 0 := (hk hw 0).unique ((hasDerivAt_const s₂ (0 : ℝ)).congr_of_eventuallyEq h2)
  have hv' : v 0 ≠ 0 := fun h => hv0 (by ext k; fin_cases k; exacts [h, hv1])
  have hw' : w 1 ≠ 0 := fun h => hw0 (by ext k; fin_cases k; exacts [hw1, h])
  have hκ0 : ∀ k, Filter.Tendsto (fun q => κ q k) (𝓝 y) (𝓝 0) := fun k => by
    have h := ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.tendsto _).comp
      (κ.continuousAt hκ.mem_source).tendsto
    rw [hκ.apply_self, map_zero] at h
    exact h
  have hadd : ∀ {s : ℝ} {P : ℝ → Prop}, (∀ᶠ t in 𝓝 s, P t) → ∀ k, ∀ᶠ q in 𝓝 y, P (s + κ q k) :=
    fun {s P} h k => by
      have h3 := (hκ0 k).const_add s
      rw [add_zero] at h3
      exact h3.eventually h
  filter_upwards [κ.open_source.mem_nhds hκ.mem_source, hadd h1 0, hadd h2 1,
    (hκ0 0).eventually (eventually_mul_pos_of_hasDerivAt (hk hv 0) (by rw [h01]; rfl) hv'),
    (hκ0 1).eventually (eventually_mul_pos_of_hasDerivAt (hk hw 1) (by rw [h02]; rfl) hw')]
    with q hq h3 h4 h5 h6
  have e0 : e q 0 = γ₁ (s₁ + κ q 0) 0 := by
    rw [hκ.apply_eq q hq, cornerMap, h01]
    simp [h4]
  have e1 : e q 1 = γ₂ (s₂ + κ q 1) 1 := by
    rw [hκ.apply_eq q hq, cornerMap, h01]
    simp [h3]
  rw [e0, e1, Diagram.planeDet, hv1, hw1]
  by_cases ha : κ q 0 = 0
  · rw [ha, add_zero, h01]
    simp
  by_cases hb : κ q 1 = 0
  · rw [hb, add_zero, h02]
    simp
  have h7 := mul_pos (h5 ha) (h6 hb)
  have h8 : κ q 0 * ((v 0 * w 1 - 0 * 0) * κ q 1) * (γ₁ (s₁ + κ q 0) 0 * γ₂ (s₂ + κ q 1) 1) =
      v 0 * κ q 0 * γ₁ (s₁ + κ q 0) 0 * (w 1 * κ q 1 * γ₂ (s₂ + κ q 1) 1) := by ring
  rw [← h8] at h7
  exact pos_iff_pos_of_mul_pos h7

/-- Vectors along different axes of the plane are linearly independent. -/
theorem linearIndependent_of_axes {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)
    (hv1 : v 1 = 0) (hw0 : w 0 = 0) : LinearIndependent ℝ ![v, w] := by
  have hv0 : v 0 ≠ 0 := fun h => hv (by ext k; fin_cases k; exacts [h, hv1])
  have hw1 : w 1 ≠ 0 := fun h => hw (by ext k; fin_cases k; exacts [hw0, h])
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, hv1, hw0, mul_zero,
    add_zero, zero_add] at h0 h1
  exact ⟨(mul_eq_zero.1 h0).resolve_right hv0, (mul_eq_zero.1 h1).resolve_right hw1⟩

/-- Vectors along one axis of the plane are linearly dependent. -/
theorem not_linearIndependent_of_apply_eq_zero {v w : EuclideanSpace ℝ (Fin 2)} {k l : Fin 2}
    (hkl : k ≠ l) (hw : w ≠ 0) (hvl : v l = 0) (hwl : w l = 0) :
    ¬ LinearIndependent ℝ ![v, w] := fun h => by
  have hall : ∀ j, j = k ∨ j = l := by
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | decide
  have h1 := (LinearIndependent.pair_iff.1 h (w k) (-v k) (by
    ext j
    rcases hall j with rfl | rfl
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      ring
    · simp [hvl, hwl])).1
  exact hw (by ext j; rcases hall j with rfl | rfl; exacts [h1, hwl])

variable [ChartedSpace (EuclideanHalfSpace 2) F] {n m : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ}
  {a : Fin m → ℝ × ℝ → F × ℝ} {x y z : Fin (n + m)} {s s' s'' : ℝ}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}

/-- The projections of flat bands are immersed along the centre lines. -/
theorem injective_mfderiv_fst_relGerm (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hc : ∀ i, IsFlatBand (𝓡∂ 2) (c i)) (ha : ∀ j, IsFlatBand (𝓡∂ 2) (a j))
    (hs : window (relPer n m) x ∈ 𝓝 s) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (relGerm c a x q).1) (s, 0) ∧
      Function.Injective
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun q => (relGerm c a x q).1) (s, 0)) := by
  induction x using Fin.addCases with
  | left i =>
    rw [relGerm_castAdd]
    exact ⟨mdifferentiableAt_fst.comp _ ((h.1.1 i).mdifferentiable (by simp) _),
      injective_mfderiv_fst_of_isFlatBand (h.1.1 i) (h.1.2.1 i) (hc i) s (by simp)⟩
  | right j =>
    rw [relGerm_natAdd]
    rw [window_eq_Icc (relPer_natAdd j)] at hs
    have hb : bandRect ∈ 𝓝 (s, (0 : ℝ)) :=
      prod_mem_nhds hs (Icc_mem_nhds (by norm_num) (by norm_num))
    have h1 := ha j _ (mem_of_mem_nhds hb)
    rw [mfderivWithin_of_mem_nhds hb] at h1
    exact ⟨mdifferentiableAt_fst.comp _
      (((h.2.1 j).contMDiffAt hb).mdifferentiableAt (by simp)), h1⟩

/-- Read in smooth coordinates of the surface, the projection of the centre line of a flat band has
nonzero velocity. -/
theorem hasDerivAt_chart_relGerm (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hc : ∀ i, IsFlatBand (𝓡∂ 2) (c i)) (ha : ∀ j, IsFlatBand (𝓡∂ 2) (a j))
    (he : SurfaceDiagram.IsSmoothChart (𝓡 2) e) (hs : window (relPer n m) x ∈ 𝓝 s)
    (hx : (relGerm c a x (s, 0)).1 ∈ e.source) :
    HasDerivAt (fun t => e (relGerm c a x (t, 0)).1)
        (deriv (fun t => e (relGerm c a x (t, 0)).1) s) s ∧
      deriv (fun t => e (relGerm c a x (t, 0)).1) s ≠ 0 := by
  obtain ⟨L, hL, hd⟩ : ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2), Function.Injective L ∧
      HasFDerivAt (fun q => e (relGerm c a x q).1) L (s, 0) := by
    obtain ⟨hg, hi⟩ := injective_mfderiv_fst_relGerm h hc ha hs
    have hl := he.isLocalDiffeomorphAt hx
    have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (e ∘ fun q => (relGerm c a x q).1) (s, 0) _ :=
      HasMFDerivAt.comp (f := fun q => (relGerm c a x q).1) (s, 0)
        (hl.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt hg.hasMFDerivAt
    refine ⟨_, ?_, hasMFDerivAt_iff_hasFDerivAt.1 h2⟩
    exact (hl.mfderivToContinuousLinearEquiv (n := ∞) (by simp)).injective.comp hi
  have h1 : HasDerivAt (fun t => e (relGerm c a x (t, 0)).1) (L (1, 0)) s :=
    hd.comp_hasDerivAt (f := fun t => (t, (0 : ℝ))) s
      ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
  rw [h1.deriv]
  exact ⟨h1, fun h2 => one_ne_zero (congrArg Prod.fst (hL (h2.trans (map_zero L).symm)))⟩

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {D : SurfaceDiagram B}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The interior points of `F × [0, 1]` are the squeezed points over interior points of `F`. -/
theorem isInteriorPoint_prod_unitInterval_iff {w : F × unitInterval} :
    ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint w ↔
      (𝓡∂ 2).IsInteriorPoint w.1 ∧ w.2 ∈ range unitInterval.sigmoid := by
  have h1 : (𝓡∂ 1).interior unitInterval = Ioo 0 1 := by
    rw [← ModelWithCorners.compl_boundary, boundary_Icc]
    ext t
    rw [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or]
    exact ⟨fun h => ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩,
      fun h => ⟨h.1.ne', h.2.ne⟩⟩
  have h2 : ((𝓡∂ 2).prod (𝓡∂ 1)).interior (F × unitInterval) =
      (𝓡∂ 2).interior F ×ˢ range unitInterval.sigmoid := by
    rw [ModelWithCorners.interior_prod, h1, unitInterval.range_sigmoid]
  exact Set.ext_iff.1 h2 w

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The squeeze takes the points over interior points of the surface to interior points. -/
theorem isInteriorPoint_squeeze {w : F × ℝ} (hw : (𝓡∂ 2).IsInteriorPoint w.1) :
    ((𝓡∂ 2).prod (𝓡∂ 1)).IsInteriorPoint (Prod.map (id : F → F) unitInterval.sigmoid w) := by
  obtain ⟨q, t⟩ := w
  exact isInteriorPoint_prod_unitInterval_iff.2 ⟨hw, mem_range_self t⟩

/-- **The squeeze and fibre charts.**  The squeeze takes the fibre charts of `F × ℝ` to those of
`F × [0, 1]`. -/
theorem isFibreChart_squeeze {ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ}
    (h : IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e ψ) :
    IsFibreChart (o.prod (Manifold.Orientation.icc 0 1)) (Prod.fst : F × unitInterval → F) e
      fun q => Prod.map id unitInterval.sigmoid (ψ q) where
  target_eq := h.target_eq
  contMDiff := contMDiff_squeeze.comp h.contMDiff
  preserves q := (preserves_squeeze o (ψ q)).comp (h.preserves q)
    (contMDiff_squeeze.mdifferentiable (by simp) _) (h.contMDiff.mdifferentiable (by simp) _)
  injective := (Function.injective_id.prodMap unitInterval.sigmoid_injective).comp h.injective
  isInteriorPoint q := isInteriorPoint_squeeze
    (isInteriorPoint_prod_real_iff.1 (h.isInteriorPoint q))
  proj q := h.proj q
  mem_range w hw hwe := by
    obtain ⟨hi, t, ht⟩ := isInteriorPoint_prod_unitInterval_iff.1 hw
    obtain ⟨q, hq⟩ := h.mem_range (w.1, t) (isInteriorPoint_prod_real_iff.2 hi) hwe
    exact ⟨q, (congrArg (Prod.map id unitInterval.sigmoid) hq).trans (Prod.ext rfl ht)⟩

/-- **Axes at a crossing.**  At a crossing of the projection of a system of bands there is a fibre
chart of `F × [0, 1]` in which the diagram runs along the two axes, the upper strand along the first
one, and the first and the third quadrant are marked. -/
theorem IsDiagramOf.exists_isFibreChart_axes (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hD : IsDiagramOf o D c a) (hs : s ∈ window (relPer n m) x) (hs' : s' ∈ window (relPer n m) y)
    (hxy : (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1)
    (hlt : (relGerm c a y (s', 0)).2 < (relGerm c a x (s, 0)).2) :
    ∃ (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → F × unitInterval),
      IsFibreChart (o.prod (Manifold.Orientation.icc 0 1)) Prod.fst e ψ ∧
      (∀ w : F × ℝ, w.1 ∈ e.source →
        chartHeight ψ (Prod.map id unitInterval.sigmoid w) = w.2) ∧
      (relGerm c a x (s, 0)).1 ∈ e.source ∧ e (relGerm c a x (s, 0)).1 = 0 ∧
      (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
      D.mark (relGerm c a x (s, 0)).1 = ((fun q => 0 < e q 0 * e q 1 : F → Prop) :
        Filter.Germ (𝓝 (relGerm c a x (s, 0)).1) Prop) ∧
      (∀ᶠ t in 𝓝 s, e (relGerm c a x (t, 0)).1 1 = 0) ∧
      ∀ᶠ t in 𝓝 s', e (relGerm c a y (t, 0)).1 0 = 0 := by
  obtain ⟨e, he, hx, h0, ho, hax, hm, h1, h2⟩ := hD.2.2.2.2 _ (relGerm_mem_relCoreSet hs) _
    (relGerm_mem_relCoreSet hs') hxy hlt
  rw [SurfaceDiagram.image_inter_source_eq_iff] at hax
  obtain ⟨e', h', hx', hss, hval⟩ := exists_isFibreChart he hx h0 ho
    (ContinuousLinearEquiv.refl ℝ _) (zero_lt_one.trans_eq LinearMap.det_id.symm)
  have hval' : ∀ q ∈ e'.source, ∀ k, e' q k = 0 ↔ e q k = 0 := fun q hq k => by
    obtain ⟨r, hr, hq⟩ := hval q hq
    rw [hq]
    exact mul_eq_zero_iff_left hr.ne'
  have hi := SurfaceDiagram.isInteriorPoint_of_isSmoothChart he hx
  have hcurve : ∀ {y s' k}, s' ∈ window (relPer n m) y →
      (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1 →
      (∀ᶠ z in 𝓝[relCoreSet c a] relGerm c a y (s', 0), e z.1 k = 0) →
      ∀ᶠ t in 𝓝 s', e' (relGerm c a y (t, 0)).1 k = 0 := fun {y s' k} hs' hxy h1 => by
    have hw := window_mem_nhds_of_isInteriorPoint h hs' (isInteriorPoint_prod_real_iff.2 (hxy ▸ hi))
    have hct := (eventually_contMDiffAt_relGerm h hw).self_of_nhds.continuousAt
    have h3 := (tendsto_nhdsWithin_iff.2 ⟨hct.tendsto, by
      filter_upwards [hw] with t ht using relGerm_mem_relCoreSet ht⟩).eventually h1
    filter_upwards [h3, (continuousAt_fst.comp hct).eventually_mem (e'.open_source.mem_nhds
      (by rw [Function.comp_apply, ← hxy]; exact hx'))] with t h3 ht
    exact (hval' _ ht k).2 h3
  refine ⟨e', _, isFibreChart_squeeze h', fun w hw => ?_, hx', ?_, fun q hq => ?_, ?_,
    hcurve hs rfl h1, hcurve hs' hxy h2⟩
  · have hw' : Prod.map id unitInterval.sigmoid w = (fun q : EuclideanSpace ℝ (Fin 3) =>
        Prod.map (id : F → F) unitInterval.sigmoid (e'.symm !₂[q 0, q 1], q 2))
          !₂[e' w.1 0, e' w.1 1, w.2] := by
      have h3 : (!₂[e' w.1 0, e' w.1 1] : EuclideanSpace ℝ (Fin 2)) = e' w.1 := by
        ext k
        fin_cases k <;> rfl
      refine Prod.ext ?_ rfl
      show w.1 = e'.symm !₂[e' w.1 0, e' w.1 1]
      rw [h3, e'.left_inv hw]
    conv_lhs => rw [hw']
    rw [chartHeight, Function.leftInverse_invFun (isFibreChart_squeeze h').injective]
    rfl
  · ext k
    exact (hval' _ hx' k).2 (by rw [h0]; rfl)
  · rw [hval' q hq, hval' q hq]
    exact hax q (hss hq)
  · rw [hm]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [e'.open_source.mem_nhds hx'] with q hq
    obtain ⟨r, hr, hq⟩ := hval q hq
    rw [hq]
    refine propext ?_
    show _ ↔ 0 < r * e q 0 * (r * e q 1)
    rw [show r * e q 0 * (r * e q 1) = r ^ 2 * (e q 0 * e q 1) by ring]
    exact (mul_pos_iff_of_pos_left (by positivity)).symm

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The centre lines of a system of bands over one point of the surface have different heights. -/
theorem snd_lt_or_lt_of_not_sameParam (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hs : s ∈ window (relPer n m) x) (hs' : s' ∈ window (relPer n m) y)
    (hxy : (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1)
    (hne : ¬ SameParam (relPer n m) x y s s') :
    (relGerm c a y (s', 0)).2 < (relGerm c a x (s, 0)).2 ∨
      (relGerm c a x (s, 0)).2 < (relGerm c a y (s', 0)).2 :=
  lt_or_gt_of_ne fun h2 => hne (sameParam_of_relGerm_eq h hs hs' (Prod.ext hxy h2.symm))

/-- The thickened surface `F × [0, 1]` is smoothly fibred over the surface. -/
theorem isSmoothlyFibred_fst_unitInterval (o : Manifold.Orientation (𝓡∂ 2) F) :
    IsSmoothlyFibred (o.prod (Manifold.Orientation.icc 0 1)) (Prod.fst : F × unitInterval → F) :=
  isSmoothlyFibred_of_isIBundleWithZeroSection (by simp) isIBundleWithZeroSection_fst _

/-- **The shadow of a drawn link is regular.**  If a diagram is the projection of a system of bands,
the shadows of their centre lines are regular. -/
theorem IsDiagramOf.isRegularOverOn (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hD : IsDiagramOf o D c a) :
    IsRegularOverOn (o.prod (Manifold.Orientation.icc 0 1)) (Prod.fst : F × unitInterval → F)
      (fun x t => Prod.map id unitInterval.sigmoid (relGerm c a x (t, 0))) (relPer n m) univ := by
  have hfib := isSmoothlyFibred_fst_unitInterval o
  -- velocities
  have hv : ∀ {e ψ x s}, IsFibreChart (o.prod (Manifold.Orientation.icc 0 1))
      (Prod.fst : F × unitInterval → F) e ψ → s ∈ window (relPer n m) x →
      (relGerm c a x (s, 0)).1 ∈ e.source → window (relPer n m) x ∈ 𝓝 s ∧
        HasDerivAt (fun t => e (relGerm c a x (t, 0)).1)
          (deriv (fun t => e (relGerm c a x (t, 0)).1) s) s ∧
        deriv (fun t => e (relGerm c a x (t, 0)).1) s ≠ 0 := fun {e ψ x s} he hs hx => by
    have hw := window_mem_nhds_of_isInteriorPoint h hs (isInteriorPoint_prod_real_iff.2
      (SurfaceDiagram.isInteriorPoint_of_isSmoothChart (hfib.2 e ψ he) hx))
    exact ⟨hw, hasDerivAt_chart_relGerm h hD.1 hD.2.1 (hfib.2 e ψ he) hw hx⟩
  -- a fibre chart in which two curves run along different axes
  have hax : ∀ {x y s s'}, s ∈ window (relPer n m) x → s' ∈ window (relPer n m) y →
      (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1 →
      ¬ SameParam (relPer n m) x y s s' → ∃ e ψ, IsFibreChart
        (o.prod (Manifold.Orientation.icc 0 1)) (Prod.fst : F × unitInterval → F) e ψ ∧
        (relGerm c a x (s, 0)).1 ∈ e.source ∧ e (relGerm c a x (s, 0)).1 = 0 ∧
        (∀ q ∈ e.source, (q ∈ D.carrier ↔ e q 0 = 0 ∨ e q 1 = 0)) ∧
        LinearIndependent ℝ ![deriv (fun t => e (relGerm c a x (t, 0)).1) s,
          deriv (fun t => e (relGerm c a y (t, 0)).1) s'] ∧
        ∃ k l : Fin 2, k ≠ l ∧ deriv (fun t => e (relGerm c a x (t, 0)).1) s l = 0 ∧
          deriv (fun t => e (relGerm c a y (t, 0)).1) s' k = 0 := by
    intro x y s s' hs hs' hxy hne
    have hz : ∀ {e ψ x s} {k : Fin 2}, IsFibreChart (o.prod (Manifold.Orientation.icc 0 1))
        (Prod.fst : F × unitInterval → F) e ψ → s ∈ window (relPer n m) x →
        (relGerm c a x (s, 0)).1 ∈ e.source → (∀ᶠ t in 𝓝 s, e (relGerm c a x (t, 0)).1 k = 0) →
        deriv (fun t => e (relGerm c a x (t, 0)).1) s k = 0 := fun {e ψ x s k} he hs hx h1 =>
      ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt s (hv he hs hx).2.1).unique
        ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h1)
    rcases snd_lt_or_lt_of_not_sameParam h hs hs' hxy hne with hlt | hlt
    · obtain ⟨e, ψ, he, -, hx, h0, hax, -, h1, h2⟩ := hD.exists_isFibreChart_axes h hs hs' hxy hlt
      have h3 := hz he hs hx h1
      have h4 := hz he hs' (hxy ▸ hx) h2
      exact ⟨e, ψ, he, hx, h0, hax, linearIndependent_of_axes (hv he hs hx).2.2
        (hv he hs' (hxy ▸ hx)).2.2 h3 h4, 0, 1, by simp, h3, h4⟩
    · obtain ⟨e, ψ, he, -, hx, h0, hax, -, h1, h2⟩ :=
        hD.exists_isFibreChart_axes h hs' hs hxy.symm hlt
      rw [← hxy] at hx h0
      have h3 := hz he hs' (hxy ▸ hx) h1
      have h4 := hz he hs hx h2
      refine ⟨e, ψ, he, hx, h0, hax, ?_, 1, 0, by simp, h4, h3⟩
      exact LinearIndependent.pair_symm_iff.1 (linearIndependent_of_axes
        (hv he hs' (hxy ▸ hx)).2.2 (hv he hs hx).2.2 h3 h4)
  -- transversality
  have htr : ∀ {e ψ x y s s'}, IsFibreChart (o.prod (Manifold.Orientation.icc 0 1))
      (Prod.fst : F × unitInterval → F) e ψ → s ∈ window (relPer n m) x →
      s' ∈ window (relPer n m) y → (relGerm c a x (s, 0)).1 ∈ e.source →
      (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1 → ¬ SameParam (relPer n m) x y s s' →
      LinearIndependent ℝ ![deriv (fun t => e (relGerm c a x (t, 0)).1) s,
        deriv (fun t => e (relGerm c a y (t, 0)).1) s'] := by
    intro e ψ x y s s' he hs hs' hx hxy hne
    obtain ⟨e', ψ', he', hx', -, -, hli, -⟩ := hax hs hs' hxy hne
    obtain ⟨L, hL⟩ := he'.exists_linearEquiv_deriv he hx' hx
    have key : ∀ {y s'}, s' ∈ window (relPer n m) y →
        (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1 →
        deriv (fun t => e (relGerm c a y (t, 0)).1) s' =
          L (deriv (fun t => e' (relGerm c a y (t, 0)).1) s') := fun {y s'} hs' hxy => by
      have hw := (hv he hs' (hxy ▸ hx)).1
      refine hL (fun t => Prod.map id unitInterval.sigmoid (relGerm c a y (t, 0))) s'
        (contMDiff_squeeze.contMDiffAt.comp _ (eventually_contMDiffAt_relGerm h hw).self_of_nhds)
        ?_ hxy.symm
      exact isInteriorPoint_squeeze
        (SurfaceDiagram.isInteriorPoint_of_isSmoothChart (hfib.2 e ψ he) (hxy ▸ hx))
    rw [key hs rfl, key hs' hxy]
    refine LinearIndependent.pair_iff.2 fun r r' h1 => LinearIndependent.pair_iff.1 hli r r' ?_
    rwa [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff L L.injective] at h1
  refine ⟨fun e ψ he x s hs _ hx => (hv he hs hx).2.2, fun e ψ he x y s hs s' hs' _ hx hxy hne =>
    htr he hs hs' hx hxy hne, fun x y z s hs s' hs' s'' hs'' _ hxy hyz => ?_⟩
  -- no triple points
  by_contra hcon
  obtain ⟨h12, hcon⟩ := not_or.1 hcon
  obtain ⟨h23, h13⟩ := not_or.1 hcon
  have hxy' : (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1 := hxy
  have hyz' : (relGerm c a y (s', 0)).1 = (relGerm c a z (s'', 0)).1 := hyz
  obtain ⟨e, ψ, he, hx, h0, hcar, -, k, l, hkl, hl, hk⟩ := hax hs hs' hxy' h12
  have hz : (relGerm c a z (s'', 0)).1 ∈ e.source := by rwa [← hyz', ← hxy']
  obtain ⟨hw, hd, hvz⟩ := hv he hs'' hz
  have hct := (eventually_contMDiffAt_relGerm h hw).self_of_nhds.continuousAt
  have h1 := eventually_eq_zero_of_axes hd (by rw [← hyz', ← hxy', h0]) (by
    filter_upwards [hw, (continuousAt_fst.comp hct).eventually_mem (e.open_source.mem_nhds hz)]
      with t ht hte
    refine (hcar _ hte).1 ?_
    rw [hD.2.2.2.1]
    exact mem_image_of_mem _ (relGerm_mem_relCoreSet ht))
  have hz0 : ∀ j : Fin 2, (∀ᶠ t in 𝓝 s'', e (relGerm c a z (t, 0)).1 j = 0) →
      deriv (fun t => e (relGerm c a z (t, 0)).1) s'' j = 0 := fun j h' =>
    ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt s'' hd).unique
      ((hasDerivAt_const s'' (0 : ℝ)).congr_of_eventuallyEq h')
  have hu : deriv (fun t => e (relGerm c a z (t, 0)).1) s'' l = 0 ∨
      deriv (fun t => e (relGerm c a z (t, 0)).1) s'' k = 0 := by
    have h01 : deriv (fun t => e (relGerm c a z (t, 0)).1) s'' 0 = 0 ∨
        deriv (fun t => e (relGerm c a z (t, 0)).1) s'' 1 = 0 :=
      or_iff_not_imp_left.2 fun h => hz0 1 (h1.1 h)
    fin_cases k <;> fin_cases l <;> first | exact absurd rfl hkl | exact h01 | exact h01.symm
  rcases hu with hu | hu
  · exact not_linearIndependent_of_apply_eq_zero hkl hvz hl hu
      (htr he hs hs'' hx (hxy'.trans hyz') h13)
  · exact not_linearIndependent_of_apply_eq_zero hkl.symm hvz hk hu
      (htr he hs' hs'' (hxy' ▸ hx) hyz' h23)

/-- Where one point of the centre lines lies above another one, the marked corners are those swept
from the upper to the lower strand, in every fibre chart. -/
theorem IsDiagramOf.exists_mark_eq_cornerSet (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hD : IsDiagramOf o D c a) (hs : s ∈ window (relPer n m) x) (hs' : s' ∈ window (relPer n m) y)
    (hxy : (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1)
    (hlt : (relGerm c a y (s', 0)).2 < (relGerm c a x (s, 0)).2)
    {ψ : EuclideanSpace ℝ (Fin 3) → F × unitInterval}
    (he : IsFibreChart (o.prod (Manifold.Orientation.icc 0 1)) Prod.fst e ψ)
    (hx : (relGerm c a x (s, 0)).1 ∈ e.source) :
    (chartHeight ψ (Prod.map id unitInterval.sigmoid (relGerm c a y (s', 0))) <
        chartHeight ψ (Prod.map id unitInterval.sigmoid (relGerm c a x (s, 0))) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, D.mark (relGerm c a x (s, 0)).1 =
        ((fun q => q ∈ cornerSet e (fun t => e (relGerm c a x (t, 0)).1)
          (fun t => e (relGerm c a y (t, 0)).1) s s' η : F → Prop) :
            Filter.Germ (𝓝 (relGerm c a x (s, 0)).1) Prop)) ∧
    (chartHeight ψ (Prod.map id unitInterval.sigmoid (relGerm c a x (s, 0))) <
        chartHeight ψ (Prod.map id unitInterval.sigmoid (relGerm c a y (s', 0))) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, D.mark (relGerm c a x (s, 0)).1 =
        ((fun q => q ∈ cornerSet e (fun t => e (relGerm c a y (t, 0)).1)
          (fun t => e (relGerm c a x (t, 0)).1) s' s η : F → Prop) :
            Filter.Germ (𝓝 (relGerm c a x (s, 0)).1) Prop)) := by
  have hfib := isSmoothlyFibred_fst_unitInterval o
  obtain ⟨e₀, ψ₀, he₀, hh, hx₀, h0, -, hm, h1, h2⟩ := hD.exists_isFibreChart_axes h hs hs' hxy hlt
  have hi := SurfaceDiagram.isInteriorPoint_of_isSmoothChart (hfib.2 e₀ ψ₀ he₀) hx₀
  have hws := window_mem_nhds_of_isInteriorPoint h hs (isInteriorPoint_prod_real_iff.2 hi)
  have hws' := window_mem_nhds_of_isInteriorPoint h hs' (isInteriorPoint_prod_real_iff.2 (hxy ▸ hi))
  have hsm : ∀ {x s}, window (relPer n m) x ∈ 𝓝 s → ∀ᶠ t in 𝓝 s,
      ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod (𝓡∂ 1)) ∞
        (fun t => Prod.map (id : F → F) unitInterval.sigmoid (relGerm c a x (t, 0))) t :=
    fun hw => (eventually_contMDiffAt_relGerm h hw).mono fun t ht =>
      contMDiff_squeeze.contMDiffAt.comp t ht
  have hix := isInteriorPoint_squeeze hi
  have hiy := isInteriorPoint_squeeze (w := relGerm c a y (s', 0)) (hxy ▸ hi)
  have hv := hasDerivAt_chart_relGerm h hD.1 hD.2.1 (hfib.2 e₀ ψ₀ he₀) hws hx₀
  have hw := hasDerivAt_chart_relGerm h hD.1 hD.2.1 (hfib.2 e₀ ψ₀ he₀) hws' (hxy ▸ hx₀)
  have hne' : relGerm c a x (s, 0) ≠ relGerm c a y (s', 0) := fun h3 =>
    hlt.ne' (congrArg Prod.snd h3)
  have hne : ¬ SameParam (relPer n m) x y s s' := fun h3 => hne' (relGerm_eq_of_sameParam h h3)
  obtain ⟨κ₀, hκ₀, -⟩ := exists_isCrossingChart (hfib.2 e₀ ψ₀ he₀)
    (he₀.eventually_contDiffAt_comp (hsm hws) (he₀.mem_range _ hix hx₀))
    (he₀.eventually_contDiffAt_comp (hsm hws') (he₀.mem_range _ hiy (hxy ▸ hx₀))) hx₀
    (congrArg e₀ hxy) (Diagram.planeDet_ne_zero_of_linearIndependent
      ((hD.isRegularOverOn h).2.1 e₀ ψ₀ he₀ x y s hs s' hs' (mem_univ _) hx₀ hxy hne))
  have hsign := eventually_mul_pos_iff_of_axes hκ₀ hv.1 hw.1 hv.2 hw.2 h1 h2 h0
    ((congrArg e₀ hxy).symm.trans h0)
  have both := eventuallyEq_cornerSet hfib he₀ he (hsm hws) (hsm hws') hix hiy hxy
    (fun h3 => hne' ((Function.injective_id.prodMap unitInterval.sigmoid_injective) h3)) hx₀ hx
    (Diagram.planeDet_ne_zero_of_linearIndependent
      ((hD.isRegularOverOn h).2.1 e ψ he x y s hs s' hs' (mem_univ _) hx hxy hne))
    (by rwa [hh _ hx₀, hh _ (hxy ▸ hx₀)]) hκ₀
  have hfin : ∀ {P : ℝ → F → Prop}, (∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀,
      P η =ᶠ[𝓝 (relGerm c a x (s, 0)).1] fun q => 0 < κ₀ q 0 *
        (Diagram.planeDet (deriv (fun t => e₀ (relGerm c a x (t, 0)).1) s)
          (deriv (fun t => e₀ (relGerm c a y (t, 0)).1) s') * κ₀ q 1)) →
      ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, D.mark (relGerm c a x (s, 0)).1 =
        (P η : Filter.Germ (𝓝 (relGerm c a x (s, 0)).1) Prop) := fun ⟨η₀, hη₀, hη⟩ => by
    refine ⟨η₀, hη₀, fun η h3 => ?_⟩
    rw [hm]
    refine Filter.Germ.coe_eq.2 ?_
    filter_upwards [hη η h3, hsign] with q h4 h5
    rw [h4]
    exact (propext h5).symm
  exact ⟨fun h3 => hfin (both.1 h3), fun h3 => hfin (both.2 h3)⟩

/-- **The projection is the shadow diagram.**  If a diagram is the projection of a system of bands,
it is the shadow diagram of their centre lines. -/
theorem IsDiagramOf.isShadowDiagramOn (h : IsBandSystem ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c a)
    (hD : IsDiagramOf o D c a) :
    IsShadowDiagramOn (o.prod (Manifold.Orientation.icc 0 1)) (Prod.fst : F × unitInterval → F)
      (fun x t => Prod.map id unitInterval.sigmoid (relGerm c a x (t, 0))) (relPer n m) D := by
  have hfib := isSmoothlyFibred_fst_unitInterval o
  have hreg := hD.isRegularOverOn h
  refine ⟨?_, fun e ψ he x y s hs s' hs' hxy hx hne hlt => ?_⟩
  · rw [hD.2.2.2.1]
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, s, hs, rfl⟩ := mem_relCoreSet_iff.1 hz
      exact ⟨x, s, hs, rfl⟩
    · rintro ⟨x, s, hs, rfl⟩
      exact ⟨_, relGerm_mem_relCoreSet hs, rfl⟩
  · have hxy' : (relGerm c a x (s, 0)).1 = (relGerm c a y (s', 0)).1 := hxy
    rcases snd_lt_or_lt_of_not_sameParam h hs hs' hxy' hne with h1 | h1
    · exact (hD.exists_mark_eq_cornerSet h hs hs' hxy' h1 he hx).1 hlt
    · have h2 := (hD.exists_mark_eq_cornerSet h hs' hs hxy'.symm h1 he (hxy' ▸ hx)).2 hlt
      rw [← hxy'] at h2
      exact h2

end MixedLemmas.Skein
