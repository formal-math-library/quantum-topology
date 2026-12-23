/-
The capped Seifert surface of a closure is a surface without edge.
-/
import Canon.Lemmas.Knot.SeifertDiscParam
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ClosureFold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorBoundary
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.FibreChart
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Capped Seifert surfaces have no edge

A Seifert surface of a knot is capped off inside a closure of the exterior by a strip over an arc of
the auxiliary surface. The result is a regular fibre of a map to the circle, so it has no edge:
each point on the edge of one of its two pieces is glued to another point of the pieces.

## Main definitions

* `InstantonKnot.IsCappedFibre C T j F a θ`: the map `θ` is dual to the capped surface.

## Main results

* `InstantonKnot.exists_ne_apply_eq`: a surface whose image is a regular fibre has no free edge.
* `InstantonKnot.IsCappedFibre.exists_ne_of_mem_boundary`,
  `InstantonKnot.IsCappedFibre.exists_ne_of_mem_edge`: the points on the edges of the two pieces.
-/

open Set Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured
open PropertyP (IsCircleMap)

section Edge

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {θ : Y → ℂ} {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A surface whose image is a regular fibre has no free edge.**  A point on the edge of a sheet
of the surface has the image of another point. -/
theorem exists_ne_apply_eq (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hn : ∀ y, ‖θ y‖ = 1)
    (hr : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0) {q : X → Y} (hq : Continuous q)
    {F : Set X} (hF : IsClosed F) (hqF : ∀ y, θ y = 1 ↔ y ∈ q '' F)
    (hE : Module.finrank ℝ E = 2) {K : Set E} (hK : IsCompact K) {k : E → X}
    (hk : ContinuousOn k K) (hi : InjOn (q ∘ k) K) {p : E} (hp : p ∈ K) (hpi : p ∉ interior K)
    (hpF : k p ∈ F) (hloc : ∀ᶠ x in 𝓝 (k p), x ∈ F → x ∈ k '' K) :
    ∃ x ∈ F, x ≠ k p ∧ q x = q (k p) := by
  by_contra! h
  have h1 := hq.isClosedMap.eventually_nhds_fiber (p := fun x => x ∈ F → x ∈ k '' K) (q (k p))
    fun x hx => by
      by_cases hxF : x ∈ F
      · rwa [show x = k p from by_contra fun hne => h x hxF hne hx]
      · filter_upwards [hF.isOpen_compl.mem_nhds hxF] with x' hx' hx'F using absurd hx'F hx'
  obtain ⟨y, ⟨hy, hyK⟩, hy1⟩ := ((frequently_notMem_image hθ hn hr hE hK
    (hq.comp_continuousOn hk) hi hp hpi ((hqF _).2 ⟨_, hpF, rfl⟩)).and_eventually h1).exists
  obtain ⟨x, hxF, rfl⟩ := (hqF y).1 hy
  obtain ⟨v, hv, rfl⟩ := hy1 x rfl hxF
  exact hyK ⟨v, hv, rfl⟩

end Edge

section Trace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY}
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  {K : Knot.Link (𝓡 3) Z 1} {T : Knot.Tube K} {j : M → Z} {F : Set Z} {a : C(unitInterval, C.T)}
  {θ : Y → ℂ}

/-- The capped surface, before the gluing. -/
def cappedPieces (C : γ.Closure oY) (j : M → Z) (F : Set Z) (a : C(unitInterval, C.T)) :
    Set (M ⊕ Icc (-1 : ℝ) 1 × C.T) :=
  {x | Sum.elim (fun m => j m ∈ F) (fun p => p.2 ∈ range a) x}

/-- In the closure `C` of the exterior `j` of a tube `T` the Seifert surface `F` is capped off along
the arc `a`, and `θ` is a map to the circle dual to it. -/
structure IsCappedFibre (C : γ.Closure oY) (T : Knot.Tube K) (j : M → Z) (F : Set Z)
    (a : C(unitInterval, C.T)) (θ : Y → ℂ) : Prop where
  isCircleMap : IsCircleMap θ
  regular : ∀ y, θ y = 1 → Manifold.angularForm (𝓡 3) θ y ≠ 0
  eq_one_iff : ∀ y, θ y = 1 ↔ y ∈ pieces C (.refl C.T) '' cappedPieces C j F a
  isEmbedding_incl : IsEmbedding j
  contMDiff_incl : ContMDiff (𝓡∂ 3) (𝓡 3) ∞ j
  bijective_mfderiv : ∀ x, Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) j x)
  range_incl : range j = T.exterior
  isSeifertSurface : Knot.IsSeifertSurface K F
  exists_radius : ∃ σ : ℝ → Circle, Continuous σ ∧ Function.Periodic σ (2 * Real.pi) ∧
    ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → (T 0 (t, w) ∈ F ↔ w = (‖w‖ : ℂ) * (σ t : ℂ))
  isEmbedding_arc : IsEmbedding a
  arc_mem_boundary_iff : ∀ s, a s ∈ TopManifold.boundary 2 C.T ↔ s = 0 ∨ s = 1

theorem continuous_pieces (C : γ.Closure oY) : Continuous (pieces C (.refl C.T)) :=
  C.inclM.continuous.sumElim C.inclT.continuous

namespace IsCappedFibre

/-- The boundary of the exterior is the torus of the tube. -/
theorem mem_boundary_iff [IsManifold (𝓡 3) ∞ Z] (h : IsCappedFibre C T j F a θ) (x : M) :
    x ∈ (𝓡∂ 3).boundary M ↔ ∃ (t : ℝ) (w : Circle), j x = T 0 (t, w) :=
  mem_boundary_iff_exists_tube h.isEmbedding_incl h.contMDiff_incl h.bijective_mfderiv
    h.range_incl x

/-- The two parts of a capped Seifert surface are closed. -/
theorem isClosed_cappedPieces (h : IsCappedFibre C T j F a θ) :
    IsClosed (cappedPieces C j F a) := by
  have := C.isOfType.t2Space
  exact isClosed_sum_iff.2 ⟨h.isSeifertSurface.isClosed.preimage h.isEmbedding_incl.continuous,
    (isCompact_range a.continuous).isClosed.preimage continuous_snd⟩

variable [T2Space Y]

/-- A point of the capped surface on the torus of the tube is glued to another one. -/
theorem exists_ne_of_norm_eq_one (h : IsCappedFibre C T j F a θ) {x : M} (hxF : j x ∈ F) {t : ℝ}
    {w : ℂ} (hw : ‖w‖ = 1) (hx : j x = T 0 (t, w)) :
    ∃ x' ∈ cappedPieces C j F a, x' ≠ .inl x ∧ pieces C (.refl C.T) x' = C.inclM x := by
  have hj := h.isEmbedding_incl
  have hjT := h.range_incl
  have hF := h.isSeifertSurface
  have hT := h.exists_radius
  have := C.isOfType.compactSpace
  have : Nonempty M := ⟨x⟩
  -- a neighbourhood where nothing is glued
  obtain ⟨N, hN, hxN, hNi⟩ : ∃ N : Set M, IsOpen N ∧ x ∈ N ∧ InjOn C.inclM N := by
    by_cases h : x ∈ γ.rMinus
    · exact ⟨_, γ.isClosed_rPlus.isOpen_compl,
        disjoint_right.1 γ.disjoint_rPlus_rMinus h, C.injOn_inclM_minus⟩
    · exact ⟨_, γ.isClosed_rMinus.isOpen_compl, h, C.injOn_inclM_plus⟩
  obtain ⟨W, hW, rfl⟩ := hj.isInducing.isOpen_iff.1 hN
  -- a chart of the surface
  have hxK : j x ∉ K.carrier := fun h => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 h
    rw [hx, ← T.core i s] at hs
    rw [← (T.injective hs).2.1, norm_zero] at hw
    exact zero_ne_one hw
  obtain ⟨χ, hχ⟩ := (hF.2.1 (j x) ⟨hxF, hxK⟩).isPlanarAt (p := ⟨j x, hxF⟩)
  let G : EuclideanSpace ℝ (Fin 2) → Z := fun v => χ.symm v
  have hG : ContinuousOn G χ.target := continuous_subtype_val.comp_continuousOn χ.continuousOn_symm
  have hGi : InjOn G χ.target := Subtype.val_injective.comp_injOn χ.symm.injOn
  set v₀ := χ ⟨j x, hxF⟩ with hv₀
  have hGv : G v₀ = j x := congrArg Subtype.val (χ.left_inv hχ)
  have hO : IsOpen (χ.target ∩ G ⁻¹' W) := hG.isOpen_inter_preimage χ.open_target hW
  obtain ⟨r, hr0, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hO.mem_nhds ⟨χ.map_source hχ, show G v₀ ∈ W by rwa [hGv]⟩)
  let B := Metric.closedBall v₀ r
  have hB : B ⊆ χ.target := fun v hv => (hrO hv).1
  have hK : IsCompact (B ∩ G ⁻¹' range j) := by
    refine (isCompact_closedBall v₀ r).of_isClosed_subset ?_ inter_subset_left
    exact (hG.mono hB).preimage_isClosed_of_isClosed Metric.isClosed_closedBall
      (hjT ▸ T.isClosed_exterior)
  have hji : ∀ v ∈ B ∩ G ⁻¹' range j, j (Function.invFun j (G v)) = G v := fun v hv =>
    Function.invFun_eq hv.2
  have hjx : Function.invFun j (G v₀) = x := by
    rw [hGv]
    exact Function.leftInverse_invFun hj.injective x
  have hv₀B : v₀ ∈ B ∩ G ⁻¹' range j := ⟨Metric.mem_closedBall_self hr0.le, x, hGv.symm⟩
  refine hjx ▸ exists_ne_apply_eq (q := pieces C (.refl C.T))
    (k := fun v => .inl (Function.invFun j (G v))) h.isCircleMap.contMDiff
    h.isCircleMap.norm_eq_one h.regular ?_ h.isClosed_cappedPieces h.eq_one_iff (by simp) hK ?_ ?_
    hv₀B ?_ ?_ ?_
  · exact continuous_pieces C
  · refine continuous_inl.comp_continuousOn (hj.isInducing.continuousOn_iff.2 ?_)
    exact (hG.mono (inter_subset_left.trans hB)).congr hji
  · intro v hv v' hv' h
    refine hGi (hB hv.1) (hB hv'.1) ?_
    rw [← hji v hv, ← hji v' hv']
    refine congrArg j (hNi ?_ ?_ h)
    · show j _ ∈ W
      rw [hji v hv]
      exact (hrO hv.1).2
    · show j _ ∈ W
      rw [hji v' hv']
      exact (hrO hv'.1).2
  · intro hi
    -- the radius of the tube
    obtain ⟨σ, -, -, hσ⟩ := hT
    have hwσ : w = σ t := by simpa [hw] using (hσ t w hw.le).1 (hx ▸ hxF)
    have hR : ∀ s : unitInterval, T 0 (t, (s : ℝ) * w) ∈ F := fun s => by
      have h1 : ‖((s : ℝ) : ℂ) * w‖ = s := by
        rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg s.2.1]
      rw [hσ _ _ (h1.trans_le s.2.2), h1, hwσ]
    let R : unitInterval → F := fun s => ⟨T 0 (t, (s : ℝ) * w), hR s⟩
    have hRc : Continuous R := Continuous.subtype_mk ((T.contMDiff 0).continuous.comp (by
      fun_prop)) _
    have hR1 : R 1 = ⟨j x, hxF⟩ := Subtype.ext (by simp [R, hx])
    have h1 : ∀ᶠ s in 𝓝 (1 : unitInterval), R s ∈ χ.source ∧ χ (R s) ∈ B ∩ G ⁻¹' range j := by
      refine (hRc.continuousAt.eventually (p := fun y => y ∈ χ.source ∧ χ y ∈ B ∩ G ⁻¹' range j) ?_)
      rw [hR1]
      exact inter_mem (χ.open_source.mem_nhds hχ)
        ((χ.continuousAt hχ).preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hi))
    obtain ⟨s, ⟨h2, h3⟩, h4⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ({1}ᶜ : Set unitInterval) ∈ 𝓝[≠] 1)).exists
    have h5 : G (χ (R s)) = T 0 (t, (s : ℝ) * w) := congrArg Subtype.val (χ.left_inv h2)
    have h6 := h3.2
    rw [mem_preimage, h5, hjT, T.apply_mem_exterior_iff, norm_mul, hw, mul_one, Complex.norm_real,
      Real.norm_of_nonneg s.2.1] at h6
    exact h4 (Subtype.ext (le_antisymm s.2.2 h6))
  · show j _ ∈ F
    rw [hjx]
    exact hxF
  · rw [hjx, nhds_inl, eventually_map]
    have h1 : ∀ᶠ y in 𝓝 (⟨j x, hxF⟩ : F), y ∈ χ.source ∧ χ y ∈ B :=
      inter_mem (χ.open_source.mem_nhds hχ)
        ((χ.continuousAt hχ).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr0))
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    filter_upwards [hj.continuous.continuousAt.eventually h1] with m hm hmF
    obtain ⟨h2, h3⟩ := hm ⟨j m, hmF⟩ rfl
    have h4 : G (χ ⟨j m, hmF⟩) = j m := congrArg Subtype.val (χ.left_inv h2)
    refine ⟨χ ⟨j m, hmF⟩, ⟨h3, m, h4.symm⟩, congrArg Sum.inl ?_⟩
    rw [h4]
    exact Function.leftInverse_invFun hj.injective m


/-- A point of the capped surface on the edge of the product piece is glued to another one. -/
theorem exists_ne_of_mem_edge (h : IsCappedFibre C T j F a θ) {t : Icc (-1 : ℝ) 1}
    {s : unitInterval} (hts : (t : ℝ) = 1 ∨ (t : ℝ) = -1 ∨ s = 0 ∨ s = 1) :
    ∃ x' ∈ cappedPieces C j F a, x' ≠ .inr (t, a s) ∧
      pieces C (.refl C.T) x' = C.inclT (t, a s) := by
  have ha := h.isEmbedding_arc
  have := C.isOfType.compactSpace
  let K : Set (ℝ × ℝ) := (Icc (-1) 1 ∩ Icc ((t : ℝ) - 1 / 2) ((t : ℝ) + 1 / 2)) ×ˢ Icc 0 1
  let f : ℝ → Icc (-1 : ℝ) 1 := projIcc (-1) 1 (by norm_num)
  let g : ℝ → unitInterval := projIcc 0 1 zero_le_one
  have hf : Continuous f := continuous_projIcc
  have hg : Continuous g := continuous_projIcc
  have hft : f t = t := projIcc_val _ _
  have hgs : g s = s := projIcc_val _ _
  have hfv : ∀ v ∈ K, (f v.1 : ℝ) = v.1 := fun v hv =>
    congrArg Subtype.val (projIcc_of_mem _ hv.1.1)
  have hgv : ∀ v ∈ K, (g v.2 : ℝ) = v.2 := fun v hv => congrArg Subtype.val (projIcc_of_mem _ hv.2)
  have hK : IsCompact K := (isCompact_Icc.inter isCompact_Icc).prod isCompact_Icc
  have hi : InjOn (pieces C (.refl C.T) ∘ fun v : ℝ × ℝ => .inr (f v.1, a (g v.2))) K := by
    have h1 : ∀ v ∈ K, ∀ v' ∈ K, (f v.1, a (g v.2)) = (f v'.1, a (g v'.2)) → v = v' :=
      fun v hv v' hv' h => by
        obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h
        refine Prod.ext ?_ ?_
        · rw [← hfv v hv, ← hfv v' hv']
          exact congrArg Subtype.val h2
        · rw [← hgv v hv, ← hgv v' hv']
          exact congrArg Subtype.val (ha.injective h3)
    intro v hv v' hv' h
    refine h1 v hv v' hv' ?_
    obtain ht | ht := le_or_gt (0 : ℝ) t
    · have h2 : ∀ v ∈ K, (f v.1 : ℝ) ≠ -1 := fun v hv => by
        rw [hfv v hv]
        linarith [hv.1.2.1]
      exact C.injOn_inclT_plus (h2 v hv) (h2 v' hv') h
    · have h2 : ∀ v ∈ K, (f v.1 : ℝ) ≠ 1 := fun v hv => by
        rw [hfv v hv]
        linarith [hv.1.2.2]
      exact C.injOn_inclT_minus (h2 v hv) (h2 v' hv') h
  have h0 : ((t : ℝ), (s : ℝ)) ∈ K := ⟨⟨t.2, by norm_num, by norm_num⟩, s.2⟩
  have key := exists_ne_apply_eq (q := pieces C (.refl C.T))
    (k := fun v : ℝ × ℝ => .inr (f v.1, a (g v.2))) (p := (t, s)) h.isCircleMap.contMDiff
    h.isCircleMap.norm_eq_one h.regular (continuous_pieces C) h.isClosed_cappedPieces h.eq_one_iff
    (by simp) hK (by fun_prop) hi h0 (fun h => ?_) ⟨g s, rfl⟩ ?_
  · simp only [hft, hgs] at key
    exact key
  · have h2 := interior_mono (t := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
      (prod_mono inter_subset_left subset_rfl) h
    rw [interior_prod_eq, interior_Icc, interior_Icc] at h2
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := h2
    rcases hts with h | h | h | h
    · exact h4.ne h
    · exact h3.ne' h
    · exact h5.ne' (congrArg Subtype.val h)
    · exact h6.ne (congrArg Subtype.val h)
  · rw [hft, hgs, nhds_inr, eventually_map]
    have h2 : ∀ᶠ p : Icc (-1 : ℝ) 1 × C.T in 𝓝 (t, a s), |(p.1 : ℝ) - t| < 1 / 2 :=
      (Continuous.continuousAt (by fun_prop)).eventually_lt_const (by simp)
    filter_upwards [h2] with p hp
    rintro ⟨s', hs'⟩
    have h3 : ((p.1 : ℝ), (s' : ℝ)) ∈ K := by
      obtain ⟨h4, h5⟩ := abs_lt.1 hp
      exact ⟨⟨p.1.2, by linarith, by linarith⟩, s'.2⟩
    refine ⟨_, h3, congrArg Sum.inr (Prod.ext (projIcc_val (by norm_num) p.1) ?_)⟩
    exact (congrArg a (projIcc_val _ s')).trans hs'

/-- A point of the capped surface on the boundary of the exterior is glued to another one. -/
theorem exists_ne_of_mem_boundary [IsManifold (𝓡 3) ∞ Z] (h : IsCappedFibre C T j F a θ) {x : M}
    (hx : x ∈ (𝓡∂ 3).boundary M) (hxF : j x ∈ F) :
    ∃ x' ∈ cappedPieces C j F a, x' ≠ .inl x ∧ pieces C (.refl C.T) x' = C.inclM x := by
  obtain ⟨t, w, h1⟩ := (h.mem_boundary_iff x).1 hx
  exact h.exists_ne_of_norm_eq_one hxF w.norm_coe h1

end IsCappedFibre

end Trace

end FurtherProofs.InstantonKnot
