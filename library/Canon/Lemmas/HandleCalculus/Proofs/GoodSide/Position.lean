/-
The position of a good side in a chart off the domain.
-/
import Canon.Bridge.Proofs.Heegaard.Stable.FlatSide
import Canon.Bridge.Proofs.Skein.Retraction
import Canon.Other.Proofs.Lemmas.Analysis.SecondDerivativeTest
import Canon.Other.Proofs.Lemmas.Manifold.LocalExtremum
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.Uniqueness

/-!
# Moving a good side into a chart off the domain

In a connected manifold the frontier of a good side meets every component of the complement of its
domain: otherwise the function would have its maximum on such a component below the level, or its
minimum above. A point is moved by flows off the domain to a given point of a chart, and in a
chart such moves turn directions and scale about a point.

## Main definitions and results

* `HandleCalculus.IsMoveOff N h`: `h` moves every set to its image by flows off `N`;
* `HandleCalculus.exists_isMoveOff_of_field`: a field in a chart;
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {N U : Set M}

/-- The diffeomorphism carries every set to one to which it is moved by flows off `N`. -/
def IsMoveOff (N : Set M) (h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : Prop :=
  ∀ A : Set M, IsFlowMovableOff 3 N A (h '' A)

/-- A composition of moves off a set is one. -/
theorem IsMoveOff.trans {h k : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsMoveOff N h) (hk : IsMoveOff N k) :
    IsMoveOff N (h.trans k) := fun A => by
  rw [show (h.trans k) '' A = k '' (h '' A) from (image_image k h A).symm]
  exact (hh A).trans (hk _)

/-- The inverse of a move off a set is one. -/
theorem IsMoveOff.symm {h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} (hh : IsMoveOff N h) : IsMoveOff N h.symm :=
  fun A => .symm (by simpa [image_image] using hh (h.symm '' A))

/-- A set moved to the negative side of a function is moved to that of its composition with a
move. -/
theorem isFlowMovableOff_comp {k : M → ℝ} {h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hU : IsFlowMovableOff 3 N U {x | k x < 0}) (hh : IsMoveOff N h) :
    IsFlowMovableOff 3 N U {x | k (h x) < 0} := by
  refine hU.trans ?_
  have e : h.symm '' {x | k x < 0} = {x | k (h x) < 0} := by
    ext x
    refine ⟨?_, fun hx => ⟨h x, hx, h.symm_apply_apply x⟩⟩
    rintro ⟨z, hz, rfl⟩
    show k (h (h.symm z)) < 0
    rwa [h.apply_symm_apply]
  exact e ▸ hh.symm _

/-- At a non-critical point the reading of a function in a chart has non-zero derivative. -/
private theorem fderiv_symm_eq_zero_iff {k : M → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    {ψ : OpenPartialHomeomorph M E3} (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {x : M}
    (hx : x ∈ ψ.source) :
    fderiv ℝ (fun y => k (ψ.symm y)) (ψ x) = 0 ↔ IsCriticalPoint (𝓡 3) k x := by
  rw [isCriticalPoint_iff_fderiv_extend_eq_zero hψ hx BoundarylessManifold.isInteriorPoint
    (hk.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
  simp only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, CompTriple.comp_eq]
  rfl

variable [T2Space M] [CompactSpace M]

omit [T2Space M] [CompactSpace M] in
/-- The second derivative is nowhere positive at a local maximum and nowhere negative at a local
minimum. -/
private theorem chartHessian_of_isLocalExtr {f : M → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (v : E3) : (IsLocalMax f x → chartHessian (𝓡 3) f x v v ≤ 0) ∧
      (IsLocalMin f x → 0 ≤ chartHessian (𝓡 3) f x v v) := by
  set e := chartAt E3 x
  have hext : f ∘ (extChartAt (𝓡 3) x).symm = f ∘ e.symm := by simp [e, extChartAt]
  have hex : extChartAt (𝓡 3) x x = e x := by simp [e, extChartAt]
  rw [chartHessian, hext, hex]
  have hFs : ContDiffAt ℝ 2 (f ∘ e.symm) (e x) := contMDiffAt_iff_contDiffAt.1
    ((hf.contMDiffAt.comp (e x) (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x) (mem_chart_target E3 x))).of_le
        (WithTop.coe_le_coe.2 le_top))
  have hc := e.continuousAt_symm (mem_chart_target E3 x)
  constructor <;> intro h <;> by_contra! hv
  · have hl : IsLocalMax (f ∘ e.symm) (e x) :=
      IsLocalMax.comp_continuous (by rwa [e.left_inv (mem_chart_source E3 x)]) hc
    exact Canon.Manifold.not_isLocalMax_of_hessian_pos hFs hl.fderiv_eq_zero hv hl
  · have hl : IsLocalMin (f ∘ e.symm) (e x) :=
      IsLocalMin.comp_continuous (by rwa [e.left_inv (mem_chart_source E3 x)]) hc
    exact Canon.Manifold.not_isLocalMin_of_hessian_neg hFs hl.fderiv_eq_zero hv hl

/-- A field on an open set of the coordinates, cut off, gives a move off a set which the chart
misses; on a compact set it carries the beginning of a solution to its time one. -/
theorem exists_isMoveOff_of_field {e : OpenPartialHomeomorph M E3}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (heN : Disjoint e.source N) {O K : Set E3}
    {v : E3 → E3} (hv : ContDiffOn ℝ ∞ v O) (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hKe : K ⊆ e.target) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧ ∀ c : ℝ → E3, (∀ s ∈ Icc (0 : ℝ) 1, c s ∈ K) →
      (∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt c (v (c s)) s) → h (e.symm (c 0)) = e.symm (c 1) := by
  obtain ⟨χ, hχ, hχ1, hχc, hχs⟩ :=
    exists_contDiff_bump hK (hO.inter e.open_target) (subset_inter hKO hKe)
  set w : E3 → E3 := fun y => χ y • v y
  have hws : tsupport w ⊆ tsupport χ := closure_mono fun p hp h => hp (by simp [w, h])
  have hw : ContDiff ℝ ∞ w := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ tsupport χ
    · exact hχ.contDiffAt.smul (hv.contDiffAt (hO.mem_nhds (hχs hy).1))
    · exact (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq
        (eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hy) fun z hz => by
          simp [w, image_eq_zero_of_notMem_tsupport hz])
  have hwc : HasCompactSupport w := hχc.of_isClosed_subset (isClosed_tsupport w) hws
  have hwe : tsupport w ⊆ e.target := fun y hy => (hχs (hws hy)).2
  obtain ⟨g, -, hg0, -, hgd, hgfix, hguniq⟩ :=
    FurtherProofs.SmallFacts.exists_fieldFlow hw hwc
  set X := MorseDynamics.chartPush e w
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M) :=
    MorseDynamics.contMDiff_chartPush he hw hwe hwc fun y hy => image_eq_zero_of_notMem_tsupport hy
  obtain ⟨φ, hφ⟩ := exists_isFlowOf hX
  have hKc : IsClosed (e.symm '' tsupport w) :=
    (hwc.image_of_continuousOn (e.continuousOn_symm.mono hwe)).isClosed
  have hXN : ∀ x ∈ N, X =ᶠ[𝓝 x] fun _ => 0 := fun x hx => by
    filter_upwards [hKc.isOpen_compl.mem_nhds fun ⟨y, hy, hyx⟩ =>
      disjoint_left.1 heN (hyx ▸ e.map_target (hwe hy)) hx] with z hz
    exact MorseDynamics.chartPush_eq_zero (fun y hy => image_eq_zero_of_notMem_tsupport hy) hz
  refine ⟨hφ.timeDiffeo 1, fun A => .single ⟨φ, X, hX, hφ, hXN, rfl⟩, fun c hcK hcd => ?_⟩
  have hy : c 0 ∈ e.target := hKe (hcK 0 (left_mem_Icc.2 zero_le_one))
  have hmem : ∀ t, g t (c 0) ∈ e.target := fun t => by
    by_cases hys : c 0 ∈ tsupport w
    · refine hwe ?_
      by_contra h
      exact h (((g t).injective (hgfix t _ h)).symm ▸ hys)
    · rwa [hgfix t _ hys]
  have hc := MorseDynamics.isMIntegralCurveOn_symm_comp he (X := X) (W := w)
    (c := fun r => g r (c 0)) (s := univ) (fun r _ => hmem r)
    (fun r _ => by
      rw [MorseDynamics.differential_chartPush he w (e.map_target (hmem r)),
        e.right_inv (hmem r)])
    fun r _ => (hgd (c 0) r).hasDerivWithinAt
  have hflow : φ 1 (e.symm (c 0)) = e.symm (g 1 (c 0)) := by
    refine congrFun
      (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) (hX.of_le (by simp))
      (hφ.isIntegralCurve (e.symm (c 0))) (isMIntegralCurve_iff_isMIntegralCurveOn.2 hc) ?_) 1
    simp [hφ.map_zero, hg0]
  show φ 1 (e.symm (c 0)) = e.symm (c 1)
  rw [hflow, hguniq c 1 zero_le_one fun s hs => by
    simpa [w, hχ1.self_of_nhdsSet _ (hcK s hs)] using hcd s hs]

/-- A point off a closed set is moved off it to every nearby point. -/
private theorem eventually_exists_isMoveOff (hN : IsClosed N) {a : M} (ha : a ∉ N) :
    ∀ᶠ b in 𝓝 a, ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧ h a = b := by
  set e := (chartAt E3 a).restr Nᶜ
  have he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas a) hN.isOpen_compl
  have hsrc : e.source = (chartAt E3 a).source ∩ Nᶜ :=
    (chartAt E3 a).restr_source' _ hN.isOpen_compl
  have hae : a ∈ e.source := hsrc ▸ ⟨mem_chart_source _ a, ha⟩
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (e.open_target.mem_nhds (e.map_source hae))
  filter_upwards [e.open_source.mem_nhds hae,
    (e.continuousAt hae).preimage_mem_nhds (closedBall_mem_nhds (e a) hr)] with b hbs hbr
  set q := e b - e a
  obtain ⟨h, hh, hc⟩ := exists_isMoveOff_of_field he
    (disjoint_left.2 fun x hx => (hsrc ▸ hx).2) (v := fun _ => q) contDiffOn_const isOpen_univ
    (isCompact_closedBall (e a) r) (subset_univ _) hrt
  refine ⟨h, hh, ?_⟩
  have := hc (fun s => e a + s • q) (fun s hs => ?_)
    fun s _ => by simpa using ((hasDerivAt_id s).smul_const q).const_add (e a)
  · simpa [q, e.left_inv hae, e.left_inv hbs] using this
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (mem_closedBall_iff_norm.1 hbr)

/-- A point off a closed set is moved off it to every point of its component of the complement. -/
theorem exists_isMoveOff_apply_eq (hN : IsClosed N) {x y : M} (hx : x ∉ N)
    (hy : y ∈ connectedComponentIn Nᶜ x) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧ h x = y := by
  refine isPreconnected_connectedComponentIn.induction₂'
    (fun a b => ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧ h a = b) (fun a ha => ?_) ?_
    (mem_connectedComponentIn hx) hy
  · filter_upwards [mem_nhdsWithin_of_mem_nhds
      (eventually_exists_isMoveOff hN (connectedComponentIn_subset _ _ ha))] with b hb
    obtain ⟨h, hh, rfl⟩ := hb
    exact ⟨⟨h, hh, rfl⟩, h.symm, hh.symm, h.symm_apply_apply a⟩
  · rintro a b c - - - ⟨h, hh, rfl⟩ ⟨h', hh', rfl⟩
    exact ⟨h.trans h', hh.trans hh', rfl⟩

omit [T2Space M] in
/-- The cut of a good side has a zero in every component of the complement of the domain. -/
theorem exists_eq_zero_of_isSplitting [PreconnectedSpace M] {g f k : M → ℝ}
    {X : M → E3} (hg : IsGoodDomain g N) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ N, f =ᶠ[𝓝 x] g) (hs : IsSplitting f X k) (hNk : ∀ x ∈ N, k x < 0) {x : M}
    (hx : x ∉ N) : ∃ z ∈ connectedComponentIn Nᶜ x, k z = 0 := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E3 M
  set C := connectedComponentIn Nᶜ x
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCo : IsOpen C := hg.isClosed.isOpen_compl.connectedComponentIn
  have hclos : ∀ z ∈ closure C, z ∉ C → z ∈ N := fun z hz hzC => by_contra fun hzN => hzC <|
    (hCc.subset_closure (subset_insert z C)
      (insert_subset hz subset_closure)).subset_connectedComponentIn (mem_insert_of_mem _ hxC)
      (insert_subset hzN (connectedComponentIn_subset _ _)) (mem_insert z C)
  by_contra! hne
  have hkc := hs.cut.contMDiff.continuous
  have hfc := hfm.1.continuous
  rcases (hne x hxC).lt_or_gt with hneg | hpos
  · -- the maximum over the component
    have hall : ∀ z ∈ C, k z < 0 := fun z hz => by
      by_contra! h'
      obtain ⟨u, hu, hu0⟩ := hCc.intermediate_value hxC hz hkc.continuousOn ⟨hneg.le, h'⟩
      exact hne u hu hu0
    obtain ⟨m, hm, hmax⟩ := isClosed_closure.isCompact.exists_isMaxOn ⟨x, subset_closure hxC⟩
      hfc.continuousOn
    have hmC : m ∈ C := by
      by_contra hmC
      have hmN := hclos m hm hmC
      obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.1 hm _ (hf m hmN)
      have h1 : f y ≤ f m := hmax (subset_closure hyC)
      have h2 : ¬g y ≤ 0 := fun h => connectedComponentIn_subset Nᶜ x hyC (hg.eq_sublevel ▸ h)
      have h3 : g m ≤ 0 := by rw [hg.eq_sublevel] at hmN; exact hmN
      rw [show f y = g y from hy, (hf m hmN).eq_of_nhds] at h1
      linarith [not_le.1 h2]
    have hloc : IsLocalMax f m :=
      (hmax.on_subset subset_closure).isLocalMax (hCo.mem_nhds hmC)
    have hcm : IsCriticalPoint (𝓡 3) f m := by
      refine ⟨hfm.1.mdifferentiableAt (by simp), ?_⟩
      have h0 := IsLocalMin.mfderiv_eq_zero (E := E3) (f := fun z => -f z) hloc.neg
      rw [show (fun z => -f z) = -f from rfl, mfderiv_neg] at h0
      exact neg_eq_zero.1 h0
    obtain ⟨-, L, hL⟩ := (hs.neg_iff m hcm).1 (hall m hmC)
    exact ((chartHessian_of_isLocalExtr hfm.1 _).1 hloc).not_gt
      (hL (EuclideanSpace.single 0 1) (by simp))
  · -- the minimum
    have hall : ∀ z ∈ C, 0 < k z := fun z hz => by
      by_contra! h'
      obtain ⟨u, hu, hu0⟩ := hCc.intermediate_value hz hxC hkc.continuousOn ⟨h', hpos.le⟩
      exact hne u hu hu0
    have hCl : IsClosed C := closure_subset_iff_isClosed.1 fun z hz => by_contra fun hzC =>
      (hNk z (hclos z hz hzC)).not_ge
        (closure_minimal (fun w hw => (hall w hw).le) (isClosed_le continuous_const hkc) hz)
    have hCu : C = univ := IsClopen.eq_univ ⟨hCl, hCo⟩ ⟨x, hxC⟩
    obtain ⟨m, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨x, trivial⟩ hfc.continuousOn
    have hloc : IsLocalMin f m := hmin.isLocalMin univ_mem
    have hcm : IsCriticalPoint (𝓡 3) f m :=
      ⟨hfm.1.mdifferentiableAt (by simp), hloc.mfderiv_eq_zero⟩
    obtain ⟨i, -, hi, -, A, hA⟩ := hfm.exists_isNormalChart hcm
    refine (hall m (hCu ▸ trivial)).not_gt ((hs.neg_iff m hcm).2
      ((isLowCritical_iff_le_one hcm hi hA).2 ?_))
    by_contra hlt
    set v := A.symm (EuclideanSpace.single 0 1)
    have hv : chartHessian (𝓡 3) f m v v < 0 := by
      rw [hA, show A v = EuclideanSpace.single 0 1 from A.apply_symm_apply _]
      have h0 : morseSign i (0 : Fin 3) = -1 := if_pos (by simp; omega)
      simp [morseForm, h0]
    exact ((chartHessian_of_isLocalExtr hfm.1 v).2 hloc).not_gt hv

/-- The turn by the angle `θ` of the coordinate `i` and the height about the point `p`. -/
private def turn (i : Fin 3) (θ : ℝ) (p y : E3) : E3 :=
  p + ((y - p) + ((Real.cos θ - 1) * (y - p) i - Real.sin θ * (y - p) 2) •
    EuclideanSpace.single i 1 + (Real.sin θ * (y - p) i + (Real.cos θ - 1) * (y - p) 2) •
    EuclideanSpace.single 2 1)

/-- A turn of a small ball about a point is the time one of a move off a set missed by the
chart. -/
private theorem exists_isMoveOff_turn {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψN : Disjoint ψ.source N) {p : E3}
    (hp : p ∈ ψ.target) {i : Fin 3} (hi : i ≠ 2) (θ : ℝ) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧
      ∀ᶠ y in 𝓝 p, h (ψ.symm y) = ψ.symm (turn i θ p y) := by
  obtain ⟨r, hr, hrt⟩ := nhds_basis_closedBall.mem_iff.1 (ψ.open_target.mem_nhds hp)
  set v : E3 → E3 := fun y => (-(θ * (y - p) 2)) • EuclideanSpace.single i 1 +
    (θ * (y - p) i) • EuclideanSpace.single 2 1
  obtain ⟨h, hh, hc⟩ := exists_isMoveOff_of_field hψ hψN (v := v)
    (by fun_prop) isOpen_univ (isCompact_closedBall p r) (subset_univ _) hrt
  refine ⟨h, hh, ?_⟩
  filter_upwards [closedBall_mem_nhds p hr] with y hy
  have h2 : (2 : Fin 3) ≠ i := fun e => hi e.symm
  have := hc (fun s => turn i (s * θ) p y) (fun s _ => ?_) fun s _ => ?_
  · simpa [turn] using this
  · have hn : ‖turn i (s * θ) p y - p‖ = ‖y - p‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp only [turn, add_sub_cancel_left]
      generalize y - p = d
      have hcs := Real.sin_sq_add_cos_sq (s * θ)
      fin_cases i
      · simp [Fin.sum_univ_three]
        linear_combination (d 0 ^ 2 + d 2 ^ 2) * hcs
      · simp [Fin.sum_univ_three]
        linear_combination (d 1 ^ 2 + d 2 ^ 2) * hcs
      · exact absurd rfl hi
    rw [mem_closedBall_iff_norm, hn]
    exact mem_closedBall_iff_norm.1 hy
  · have hs : HasDerivAt (fun s : ℝ => Real.sin (s * θ)) (Real.cos (s * θ) * θ) s := by
      simpa using ((hasDerivAt_id s).mul_const θ).sin
    have hc' : HasDerivAt (fun s : ℝ => Real.cos (s * θ)) (-Real.sin (s * θ) * θ) s := by
      simpa using ((hasDerivAt_id s).mul_const θ).cos
    refine (((((hc'.sub_const 1).mul_const ((y - p) i)).sub (hs.mul_const ((y - p) 2))).smul_const
      (EuclideanSpace.single i (1 : ℝ))).const_add (y - p) |>.add
      ((((hs.mul_const ((y - p) i)).add ((hc'.sub_const 1).mul_const ((y - p) 2)))).smul_const
        (EuclideanSpace.single 2 (1 : ℝ))) |>.const_add p).congr_deriv ?_
    simp only [v, turn, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, if_true, if_neg hi, if_neg h2, mul_one, mul_zero, add_zero]
    module

/-- A move turns a function with a regular zero in a chart to one which increases upwards
there. -/
theorem exists_isMoveOff_upwards {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψN : Disjoint ψ.source N) {k₁ : M → ℝ}
    (hk₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₁) {p : E3} (hpt : p ∈ ψ.target)
    (hreg₁ : ¬IsCriticalPoint (𝓡 3) k₁ (ψ.symm p)) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧ h (ψ.symm p) = ψ.symm p ∧
      0 < fderiv ℝ (fun y => k₁ (h (ψ.symm y))) p (EuclideanSpace.single 2 1) := by
  set e₂ : E3 := EuclideanSpace.single 2 1
  set F : E3 → ℝ := fun y => k₁ (ψ.symm y)
  set D := fderiv ℝ F p
  have hD : D ≠ 0 := fun h => hreg₁ <| (fderiv_symm_eq_zero_iff hk₁ hψ
    (ψ.map_target hpt)).1 (by rw [ψ.right_inv hpt]; exact h)
  obtain ⟨i, hi, θ, hθ⟩ : ∃ i : Fin 3, i ≠ 2 ∧ ∃ θ : ℝ,
      0 < -Real.sin θ * D (EuclideanSpace.single i 1) + Real.cos θ * D e₂ := by
    rcases lt_trichotomy (D e₂) 0 with h | h | h
    · exact ⟨0, by decide, Real.pi, by simpa using neg_pos.2 h⟩
    · obtain ⟨i, hi, hne⟩ : ∃ i : Fin 3, i ≠ 2 ∧ D (EuclideanSpace.single i 1) ≠ 0 := by
        by_contra! hall
        refine hD (ContinuousLinearMap.ext fun u => ?_)
        have hu : u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 +
            u 2 • e₂ := by ext l; fin_cases l <;> simp [e₂]
        rw [hu]
        simp [hall 0 (by decide), hall 1 (by decide), h]
      rcases hne.lt_or_gt with h' | h'
      · exact ⟨i, hi, Real.pi / 2, by simpa [h] using h'⟩
      · exact ⟨i, hi, -(Real.pi / 2), by simpa [h] using h'⟩
    · exact ⟨0, by decide, 0, by simpa using h⟩
  obtain ⟨h₂, hh₂, hturn⟩ := exists_isMoveOff_turn hψ hψN hpt hi θ
  have hturnp : turn i θ p p = p := by simp [turn]
  refine ⟨h₂, hh₂, by simp [hturn.self_of_nhds, hturnp], ?_⟩
  set k₂ : M → ℝ := k₁ ∘ h₂
  have hk₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k₂ := hk₁.comp h₂.contMDiff
  show 0 < fderiv ℝ (fun y => k₂ (ψ.symm y)) p e₂
  have hev : (fun y => k₂ (ψ.symm y)) =ᶠ[𝓝 p] fun y => F (turn i θ p y) :=
    hturn.mono fun y hy => by simp [k₂, F, hy]
  have hFd : DifferentiableAt ℝ F p :=
    ((contMDiffOn_iff_contDiffOn.1 (hk₁.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hψ))).differentiableOn (by simp)).differentiableAt
        (ψ.open_target.mem_nhds hpt)
  have hl : HasDerivAt (fun t : ℝ => turn i θ p (p + t • e₂))
      ((-Real.sin θ) • EuclideanSpace.single i (1 : ℝ) + Real.cos θ • e₂) 0 := by
    have he : (fun t : ℝ => turn i θ p (p + t • e₂)) = fun t : ℝ =>
        p + t • ((-Real.sin θ) • EuclideanSpace.single i (1 : ℝ) + Real.cos θ • e₂) := by
      funext t
      simp [turn, e₂, hi]
      module
    rw [he]
    exact (((hasDerivAt_id (0 : ℝ)).smul_const
      ((-Real.sin θ) • EuclideanSpace.single i (1 : ℝ) + Real.cos θ • e₂)).const_add
        p).congr_deriv (one_smul ℝ _)
  have h1 := hFd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp [hturnp])
  have hdiff : DifferentiableAt ℝ (fun y => k₂ (ψ.symm y)) p :=
    ((contMDiffOn_iff_contDiffOn.1 (hk₂.comp_contMDiffOn
      (contMDiffOn_symm_of_mem_maximalAtlas hψ))).differentiableOn (by simp)).differentiableAt
        (ψ.open_target.mem_nhds hpt)
  have hl' : HasDerivAt (fun t : ℝ => p + t • e₂) e₂ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₂).const_add p
  have h2 := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl' (by simp)
  have h3 : (fun t : ℝ => k₂ (ψ.symm (p + t • e₂))) =ᶠ[𝓝 0]
      fun t => F (turn i θ p (p + t • e₂)) :=
    (hl'.continuousAt.tendsto.eventually (show ∀ᶠ y in 𝓝 ((fun t : ℝ => p + t • e₂) 0),
      k₂ (ψ.symm y) = F (turn i θ p y) by simp only [zero_smul, add_zero]; exact hev))
  rw [(h2.congr_of_eventuallyEq h3.symm).unique h1]
  simpa [map_add, map_smul] using hθ

/-- A homothety about a point of a ball of a chart is done on the ball by a move. -/
theorem exists_isMoveOff_homothety {ψ : OpenPartialHomeomorph M E3}
    (hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hψN : Disjoint ψ.source N) {p : E3} {R' : ℝ}
    (hpR' : p ∈ closedBall (0 : E3) R') (hδt : closedBall 0 R' ⊆ ψ.target) {a : ℝ} (ha : 0 < a)
    (ha1 : a ≤ 1) :
    ∃ h : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, IsMoveOff N h ∧
      ∀ y ∈ closedBall (0 : E3) R', h (ψ.symm y) = ψ.symm (p + a • (y - p)) := by
  set T : ℝ := -Real.log a
  have hT : 0 ≤ T := neg_nonneg.2 (Real.log_nonpos ha.le ha1)
  obtain ⟨h₄, hh₄, hblow⟩ := exists_isMoveOff_of_field hψ hψN (v := fun y => (-T) • (y - p))
    (by fun_prop) isOpen_univ (isCompact_closedBall (0 : E3) R') (subset_univ _) hδt
  refine ⟨h₄, hh₄, fun y hy => ?_⟩
  set c : ℝ → E3 := fun s => p + Real.exp (s * -T) • (y - p)
  have hc1 : c 1 = p + a • (y - p) := by simp [c, T, Real.exp_log ha]
  have hcK : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ closedBall (0 : E3) R' := fun s hs =>
    (convex_closedBall (0 : E3) R').add_smul_sub_mem hpR' hy ⟨(Real.exp_pos _).le,
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hs.1 (neg_nonpos.2 hT))⟩
  have hcd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt c ((-T) • (c s - p)) s := fun s _ => by
    refine (((hasDerivAt_id s).mul_const (-T)).exp.smul_const (y - p)
      |>.const_add p).congr_deriv ?_
    simp only [c, add_sub_cancel_left, smul_smul, one_mul, id]
    rw [mul_comm]
  have hmv := hblow c hcK hcd
  rwa [show c 0 = y by simp [c], hc1] at hmv

end HandleCalculus

end
