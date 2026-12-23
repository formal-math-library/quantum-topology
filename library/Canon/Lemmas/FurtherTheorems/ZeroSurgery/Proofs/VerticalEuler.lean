/-
The Euler characteristic of a vertical sheet.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.SutureWinding
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveEuler
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.VerticalSheet

/-!
# The Euler characteristic of a vertical sheet

A vertical sheet is homotopy equivalent to the curve in the upper part of the edge over which it
stands.  The ends of this curve are the points of the sheet on the sutures, so their number is twice
the Euler characteristic of the sheet.

## Main results

* `FurtherTheorems.ZeroSurgery.isCurveWithEnds_zeros`
* `FurtherTheorems.ZeroSurgery.nonempty_homotopyEquiv_vertical`
* `FurtherTheorems.ZeroSurgery.two_mul_eulerCharacteristic_vertical`
-/

noncomputable section

open Set Filter Function Topology Sutured Sutured.SuturedManifold Canon.Sutured AlgebraicTopology
open ComparisonTheorems.WehrliEmbedded
open scoped Manifold ContDiff NNReal

namespace FurtherTheorems.ZeroSurgery

/-- The end of a half-open arc: in a chart with values in a product the set is a half-line. -/
theorem exists_half_of_chart {Y F : Type*} [TopologicalSpace Y] [NormedAddCommGroup F] {T : Set Y}
    {x : T} {e : OpenPartialHomeomorph Y (F × ℝ)} (hx : x.1 ∈ e.source) (hex : e x = 0)
    (heT : ∀ y ∈ e.source, (y ∈ T ↔ (e y).1 = 0 ∧ 0 ≤ (e y).2)) :
    ∃ h : ℝ≥0 → T, IsOpenEmbedding h ∧ h 0 = x ∧
      ∀ t, (h t).1 ∈ e.source ∧ ((e (h t)).2 = 0 → t = 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  rw [hex] at hball
  -- a coordinate on the half-open interval
  set k : ℝ≥0 → ℝ := fun t => ε * (t / (1 + t))
  set m : ℝ → ℝ≥0 := fun y => (y / (ε - y)).toNNReal
  have hk : Continuous k := by
    refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun t => ?_)
    positivity
  have hk0 : ∀ t, 0 ≤ k t := fun t => by positivity
  have hkε : ∀ t, k t < ε := fun t => by
    refine mul_lt_of_lt_one_right hε ((div_lt_one (by positivity)).2 ?_)
    linarith
  have hmk : ∀ t, m (k t) = t := fun t => by
    have h1 : (1 : ℝ) + t ≠ 0 := by positivity
    have h2 : k t / (ε - k t) = t := by
      simp only [k]
      field_simp
      ring
    simp only [m, h2, Real.toNNReal_coe]
  have hkm : ∀ y, 0 ≤ y → y < ε → k (m y) = y := fun y h0 h1 => by
    have h2 : 0 < ε - y := sub_pos.2 h1
    simp only [k, m]
    rw [Real.coe_toNNReal _ (by positivity)]
    field_simp
    ring
  have hm : ContinuousOn m (Iio ε) := continuous_real_toNNReal.comp_continuousOn
    (continuousOn_id.div (by fun_prop) fun y hy => (sub_pos.2 hy).ne')
  have hkt : ∀ t, ((0 : F), k t) ∈ e.target := fun t => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simpa [abs_of_nonneg (hk0 t), hε] using hkε t)
  have hek : ∀ t, e (e.symm (0, k t)) = (0, k t) := fun t => e.right_inv (hkt t)
  have hmem : ∀ t, e.symm (0, k t) ∈ T := fun t =>
    (heT _ (e.map_target (hkt t))).2 (by rw [hek]; exact ⟨rfl, hk0 t⟩)
  refine ⟨fun t => ⟨e.symm (0, k t), hmem t⟩, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_,
    fun t => ⟨e.map_target (hkt t), fun ht => ?_⟩⟩
  · exact (e.continuousOn_symm.comp_continuous (continuous_const.prodMk hk) hkt).subtype_mk _
  · intro s t hst
    have h1 := congrArg e (congrArg Subtype.val hst)
    simp only [hek] at h1
    have h2 : k s = k t := congrArg Prod.snd h1
    rw [← hmk s, ← hmk t, h2]
  · intro S hS
    have h1 : IsOpen (Iio ε ∩ m ⁻¹' S) := hm.isOpen_inter_preimage isOpen_Iio hS
    have h2 : IsOpen (e.source ∩ e ⁻¹' (univ ×ˢ (Iio ε ∩ m ⁻¹' S))) :=
      e.continuousOn.isOpen_inter_preimage e.open_source (isOpen_univ.prod h1)
    refine isOpen_induced_iff.2 ⟨_, h2, ?_⟩
    ext ⟨z, hz⟩
    constructor
    · rintro ⟨hze, -, hzε, hzS⟩
      obtain ⟨h3, h4⟩ := (heT z hze).1 hz
      refine ⟨_, hzS, Subtype.ext ?_⟩
      show e.symm (0, k (m (e z).2)) = z
      rw [hkm _ h4 hzε, ← h3, Prod.mk.eta, e.left_inv hze]
    · rintro ⟨t, ht, htz⟩
      have h3 : e.symm (0, k t) = z := congrArg Subtype.val htz
      subst h3
      refine ⟨e.map_target (hkt t), trivial, ?_⟩
      show (e (e.symm (0, k t))).2 ∈ Iio ε ∩ m ⁻¹' S
      rw [hek]
      exact ⟨hkε t, by rwa [mem_preimage, hmk]⟩
  · refine Subtype.ext ?_
    have h1 : k 0 = 0 := by simp [k]
    show e.symm (0, k 0) = x
    rw [h1, ← e.left_inv hx, hex]
    rfl
  · rw [hek] at ht
    have h4 := hmk t
    rw [show k t = 0 from ht] at h4
    rw [← h4]
    simp [m]

/-- The common zeros of two functions on the part of a three-manifold where a third is not negative
are a curve with ends, when the functions are regular. -/
theorem isCurveWithEnds_zeros {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X] {h s v : X → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ v) {V : Set X} (hV : IsOpen V)
    (hreg : ∀ x ∈ V, h x = 0 → v x = 0 → 0 ≤ s x →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, v y)) x))
    (hend : ∀ x ∈ V, h x = 0 → v x = 0 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, s y, v y)) x)) :
    IsCurveWithEnds {x : {x | x ∈ V ∧ h x = 0 ∧ 0 ≤ s x ∧ v x = 0} | s x = 0} := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hx0 : 0 < s x := x.2.2.2.1.lt_of_ne' hx
    obtain ⟨g, hg, t, ht⟩ := Canon.hasArcs_pairZeros_inter hh hv
      (hV.inter (isOpen_lt continuous_const hs.continuous))
      (fun y hy h1 h2 => hreg y hy.1 h1 h2 hy.2.le) ⟨x, ⟨x.2.1, hx0⟩, x.2.2.1, x.2.2.2.2⟩
    have hsub : {y | y ∈ V ∩ {y | 0 < s y} ∧ h y = 0 ∧ v y = 0} ⊆
        {x | x ∈ V ∧ h x = 0 ∧ 0 ≤ s x ∧ v x = 0} :=
      fun y hy => ⟨hy.1.1, hy.2.1, hy.1.2.le, hy.2.2⟩
    have hi : IsOpenEmbedding (Set.inclusion hsub) := by
      refine ⟨IsEmbedding.inclusion _, isOpen_induced_iff.2
        ⟨{y | 0 < s y}, isOpen_lt continuous_const hs.continuous, ?_⟩⟩
      ext z
      rw [range_inclusion]
      exact ⟨fun h => ⟨⟨z.2.1, h⟩, z.2.2.1, z.2.2.2.2⟩, fun h => h.1.2⟩
    refine ⟨_, hi.comp hg, ⟨t, Subtype.ext ?_⟩, ?_⟩
    · exact congrArg (fun y => (Set.inclusion hsub y : X)) ht
    · refine disjoint_left.2 ?_
      rintro _ ⟨r, rfl⟩ hr
      exact (g r).2.1.2.ne' hr
  · have hx : s x = 0 := hx
    have hb := hend x x.2.1 x.2.2.1 x.2.2.2.2 hx
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, s y, v y)) x.1
    obtain ⟨Φ, hxΦ, hΦ⟩ := Canon.isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
      (hh.prodMk_space (hs.prodMk_space hv)).contMDiffOn (mem_univ x.1)
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        (by simp)).2 hb, hb⟩
    let m : ℝ × ℝ × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      { toFun p := ((p.1, p.2.2), p.2.1)
        invFun p := (p.1.1, p.2, p.1.2)
        left_inv _ := rfl
        right_inv _ := rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    let e := (Φ.toOpenPartialHomeomorph.restrOpen V hV).transHomeomorph m
    have he : ∀ y ∈ e.source, e y = ((h y, v y), s y) := fun y hy => congrArg m (hΦ hy.1).symm
    obtain ⟨g, hg, hg0, hge⟩ := exists_half_of_chart (x := x) (e := e) ⟨hxΦ, x.2.1⟩
      ((he _ ⟨hxΦ, x.2.1⟩).trans (by rw [x.2.2.1, x.2.2.2.2, hx]; rfl)) fun y hy => by
        rw [he y hy, Prod.mk_eq_zero]
        exact ⟨fun h => ⟨⟨h.2.1, h.2.2.2⟩, h.2.2.1⟩, fun h => ⟨hy.2, h.1.1, h.2, h.1.2⟩⟩
    refine ⟨g, hg, hg0, fun t ht => (hge t).2 ?_⟩
    rw [he _ (hge t).1]
    exact ht

/-- The flattening of the half-line is strictly monotone where it is not zero. -/
theorem strictMonoOn_flattenPos : StrictMonoOn flattenPos (Ici 3) := fun s hs t _ hst => by
  have hs : (3 : ℝ) ≤ s := hs
  have h1 : 0 < Real.smoothTransition ((t - 3) / 3) :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have h2 : Real.smoothTransition ((s - 3) / 3) ≤ Real.smoothTransition ((t - 3) / 3) :=
    Real.smoothTransition.monotone (by linarith)
  simp only [flattenPos, Real.smoothTransition.zero_of_nonpos (show (-s - 3) / 3 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show (-t - 3) / 3 ≤ 0 by linarith), add_zero]
  exact (mul_le_mul_of_nonneg_left h2 (by linarith)).trans_lt (mul_lt_mul_of_pos_right hst h1)

/-- The flattening of the half-line has a continuous inverse, which is the identity far out. -/
theorem exists_unflatten : ∃ u : ℝ → ℝ, Continuous u ∧ (∀ t, 6 ≤ |t| → u t = t) ∧
    (∀ t, 0 ≤ t → 3 ≤ u t ∧ flattenPos (u t) = t) ∧ ∀ s, 3 ≤ s → u (flattenPos s) = s := by
  have h3 : flattenPos 3 = 0 := flattenPos_of_le (by norm_num)
  let w : ℝ → ℝ := fun s => if s ≤ 3 then min s (2 / 3 * (s - 3)) else flattenPos s
  have hw : ∀ s, s ≤ 3 → w s = min s (2 / 3 * (s - 3)) := fun s hs => if_pos hs
  have hw' : ∀ s, 3 ≤ s → w s = flattenPos s := fun s hs => by
    rcases hs.eq_or_lt with rfl | hs
    · rw [hw _ le_rfl, h3]
      norm_num
    · exact if_neg hs.not_ge
  have hc : Continuous w := Continuous.if_le (by fun_prop) contDiff_flattenPos.continuous
    continuous_id continuous_const fun s hs => by
      rw [show s = 3 from hs, h3]
      norm_num
  have hm : StrictMono w := by
    refine StrictMonoOn.Iic_union_Ici (a := 3) (fun s hs t ht hst => ?_) fun s hs t ht hst => ?_
    · rw [hw s hs, hw t ht]
      exact lt_min ((min_le_left _ _).trans_lt hst)
        ((min_le_right _ _).trans_lt (by linarith))
    · rw [hw' s hs, hw' t ht]
      exact strictMonoOn_flattenPos hs ht hst
  have hfar : ∀ t, 6 ≤ |t| → w t = t := fun t ht => by
    rcases le_abs.1 ht with h | h
    · rw [hw' t (by linarith), flattenPos_of_ge ht]
    · rw [hw t (by linarith), min_eq_left (by linarith)]
  have hs : Surjective w := hc.surjective
    (tendsto_id.congr' ((eventually_ge_atTop 6).mono fun t ht =>
      (hfar t (ht.trans (le_abs_self t))).symm))
    (tendsto_id.congr' ((eventually_le_atBot (-6)).mono fun t ht =>
      (hfar t (le_abs.2 (.inr (by linarith)))).symm))
  let φ := (hm.orderIsoOfSurjective w hs).toHomeomorph
  have hφ : ∀ s t, w s = t → φ.symm t = s := fun s t h => φ.symm_apply_eq.2 h.symm
  refine ⟨φ.symm, φ.symm.continuous, fun t ht => hφ _ _ (hfar t ht), fun t ht => ?_,
    fun s hs => hφ _ _ (hw' s hs)⟩
  have h1 : w (φ.symm t) = t := φ.apply_symm_apply t
  have h2 : 3 ≤ φ.symm t := by
    by_contra! h
    rw [hw _ h.le] at h1
    have := min_le_right (φ.symm t) (2 / 3 * (φ.symm t - 3))
    linarith
  exact ⟨h2, (hw' _ h2).symm.trans h1⟩

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {E : M ≃ₜ γ.rPlus × HeightInterval}
  {ψ : (𝓡∂ 3).boundary M ≃ₜ (𝓡∂ 3).boundary M}
  {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} {O : Set M}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] {o₀ : Manifold.Orientation (𝓡 3) X} {P : Piece X} {e : M → X}

/-- A point of the upper part of the edge lies in the upper half of a collar, or off the collars in
`R₊`. -/
theorem collar_or_rPlus (hc : γ.IsSideCopy o₀ P.height P.sign e) {y : (𝓡∂ 3).boundary M}
    (hy : 0 ≤ P.sign (e y)) : (∃ i z t, 0 ≤ t ∧ γ.collarToBoundary i (z, t) = y) ∨
      (y : M) ∈ γ.rPlus ∧ ∀ i, y ∉ range (γ.collarToBoundary i) := by
  by_cases h : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := h
    exact .inl ⟨i, z, t, (sign_collar_nonneg_iff hc i z t).1 hy, rfl⟩
  · push Not at h
    obtain ⟨δ, ⟨hδ, -⟩, -, -, hm⟩ := hc.exists_width
    refine .inr ⟨?_, h⟩
    rcases γ.boundary_eq.subset y.2 with ((h1 | h1) | h1) | h1
    · exact h1
    · linarith [hm _ h1]
    · exact absurd h1 (hc.tori_eq ▸ notMem_empty _)
    · obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h1
      exact absurd ⟨p, Subtype.ext hp⟩ (h i)

/-- The projection of the product to the edge is continuous. -/
theorem continuous_vertical : Continuous (vertical γ E) :=
  (γ.continuous_collarLift (Y := Unit) (G := fun _ => flattenPos)
    (contDiff_flattenPos.continuous.comp continuous_snd) fun _ _ => flattenPos_of_ge).comp
    (continuous_const.prodMk (γ.continuous_rPlusToBoundary.comp
      (continuous_fst.comp E.continuous)) : Continuous fun q => ((), γ.rPlusToBoundary (E q).1))

/-- The projection of the product to the edge has its values in the upper part. -/
theorem sign_vertical_nonneg (hc : γ.IsSideCopy o₀ P.height P.sign e) (q : M) :
    0 ≤ P.sign (e (vertical γ E q)) := by
  obtain ⟨δ, ⟨hδ, -⟩, -, hP, -⟩ := hc.exists_width
  have h0 : 0 ≤ P.sign (e (γ.rPlusToBoundary (E q).1)) := hδ.le.trans (hP _ (E q).1.2)
  rcases collar_or_rPlus hc h0 with ⟨i, z, t, ht, h⟩ | ⟨-, h⟩
  · rw [vertical, ← h, flatten, γ.collarLift_apply]
    refine (sign_collar_nonneg_iff hc i z _).2 ?_
    rw [← flattenPos_of_le (t := 0) (by norm_num)]
    exact monotone_flattenPos ht
  · rwa [vertical, flatten, γ.collarLift_of_notMem _ h]

/-- A vertical set is homotopy equivalent to its trace on the upper part of the edge. -/
theorem nonempty_homotopyEquiv_vertical (hc : γ.IsSideCopy o₀ P.height P.sign e)
    {W : Set ((𝓡∂ 3).boundary M)} (hW : ∀ y ∈ W, 0 ≤ P.sign (e y)) :
    Nonempty (ContinuousMap.HomotopyEquiv (vertical γ E ⁻¹' W) W) := by
  obtain ⟨u, huc, hu6, hu0, hu3⟩ := exists_unflatten
  have hf3 : flattenPos 3 = 0 := flattenPos_of_le (by norm_num)
  have hu00 : u 0 = 3 := hf3 ▸ hu3 3 le_rfl
  -- the way up
  have hu (y : (𝓡∂ 3).boundary M) (hy : 0 ≤ P.sign (e y)) : (γ.collarLift u y : M) ∈ γ.rPlus ∧
      flatten γ (γ.collarLift u y) = y := by
    rcases collar_or_rPlus hc hy with ⟨i, z, t, ht, rfl⟩ | ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := hu0 t ht
      rw [flatten, γ.collarLift_apply, γ.collarLift_apply, γ.collarToBoundary_mem_rPlus_iff, h2]
      exact ⟨by linarith, rfl⟩
    · rw [flatten, γ.collarLift_of_notMem u h2, γ.collarLift_of_notMem _ h2]
      exact ⟨h1, rfl⟩
  -- the motion in the upper part
  let ρ : unitInterval → ℝ → ℝ := fun s t => (1 - s) * t + s * u (flattenPos t)
  have hρc : Continuous (uncurry ρ) :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).mul
        (huc.comp (contDiff_flattenPos.continuous.comp continuous_snd)))
  have hρ6 : ∀ s t, 6 ≤ |t| → ρ s t = t := fun s t ht => by
    show (1 - (s : ℝ)) * t + s * u (flattenPos t) = t
    rw [flattenPos_of_ge ht, hu6 t ht]
    ring
  have hρ1 : ∀ s t, 1 ≤ t → 1 ≤ ρ s t ∧ flattenPos (ρ s t) = flattenPos t := fun s t ht => by
    have hs0 := s.2.1
    have hs1 := s.2.2
    rcases le_total t 3 with h | h
    · have h1 : ρ s t = (1 - s) * t + s * 3 := by
        show (1 - (s : ℝ)) * t + s * u (flattenPos t) = _
        rw [flattenPos_of_le (abs_le.2 ⟨by linarith, h⟩), hu00]
      have h2 : 1 ≤ ρ s t := by rw [h1]; nlinarith
      refine ⟨h2, ?_⟩
      rw [flattenPos_of_le (abs_le.2 ⟨by linarith, h⟩),
        flattenPos_of_le (abs_le.2 ⟨by linarith, ?_⟩)]
      rw [h1]
      nlinarith
    · have h1 : ρ s t = t := by
        show (1 - (s : ℝ)) * t + s * u (flattenPos t) = _
        rw [hu3 t h]
        ring
      rw [h1]
      exact ⟨ht, rfl⟩
  have hρ (s : unitInterval) (p : γ.rPlus) :
      (γ.collarLift (ρ s) (γ.rPlusToBoundary p) : M) ∈ γ.rPlus ∧
        flatten γ (γ.collarLift (ρ s) (γ.rPlusToBoundary p)) = flatten γ (γ.rPlusToBoundary p) := by
    by_cases h : ∃ i, γ.rPlusToBoundary p ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, h⟩ := h
      have ht : 1 ≤ t := (γ.collarToBoundary_mem_rPlus_iff i z t).1 (h ▸ p.2)
      rw [← h, flatten, γ.collarLift_apply, γ.collarLift_apply, γ.collarLift_apply,
        γ.collarToBoundary_mem_rPlus_iff, (hρ1 s t ht).2]
      exact ⟨(hρ1 s t ht).1, rfl⟩
    · push Not at h
      rw [γ.collarLift_of_notMem _ h]
      exact ⟨p.2, rfl⟩
  have : ContractibleSpace HeightInterval :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  obtain ⟨h₀, ⟨H⟩⟩ := id_nullhomotopic HeightInterval
  have hvE (p : γ.rPlus × HeightInterval) :
      vertical γ E (E.symm p) = flatten γ (γ.rPlusToBoundary p.1) := by
    rw [vertical, E.apply_symm_apply]
  have huC : Continuous (γ.collarLift u) := (γ.continuous_collarLift (Y := Unit)
    (G := fun _ => u) (huc.comp continuous_snd) fun _ => hu6).comp (Continuous.prodMk_right ())
  have hG (y : W) : E.symm (⟨_, (hu y (hW y y.2)).1⟩, h₀) ∈ vertical γ E ⁻¹' W := by
    rw [mem_preimage, hvE]
    exact (congrArg (· ∈ W) (hu y (hW y y.2)).2).mpr y.2
  have hH (p : unitInterval × vertical γ E ⁻¹' W) :
      E.symm (⟨_, (hρ p.1 (E p.2).1).1⟩, H (p.1, (E p.2).2)) ∈ vertical γ E ⁻¹' W := by
    rw [mem_preimage, hvE]
    exact (congrArg (· ∈ W) (hρ p.1 (E p.2).1).2).mpr p.2.2
  have hE2 : Continuous fun p : unitInterval × vertical γ E ⁻¹' W => E p.2 :=
    E.continuous.comp (continuous_subtype_val.comp continuous_snd)
  let F : C(vertical γ E ⁻¹' W, W) := ⟨fun q => ⟨vertical γ E q, q.2⟩,
    (continuous_vertical.comp continuous_subtype_val).subtype_mk _⟩
  let G : C(W, vertical γ E ⁻¹' W) := ⟨fun y => ⟨_, hG y⟩,
    (E.symm.continuous.comp (((continuous_subtype_val.comp
      (huC.comp continuous_subtype_val)).subtype_mk _).prodMk continuous_const)).subtype_mk hG⟩
  refine ⟨F, G, .symm ⟨⟨⟨fun p => ⟨_, hH p⟩, (E.symm.continuous.comp (Continuous.prodMk
    ((continuous_subtype_val.comp ((γ.continuous_collarLift hρc hρ6).comp
      (continuous_fst.prodMk (γ.continuous_rPlusToBoundary.comp (continuous_fst.comp
        hE2))))).subtype_mk _) (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp
          hE2))))).subtype_mk hH⟩, ?_, ?_⟩⟩, ?_⟩
  · refine fun q => Subtype.ext (E.symm_apply_eq.2 (Prod.ext (Subtype.ext ?_) (H.apply_zero _)))
    show (γ.collarLift (ρ 0) (γ.rPlusToBoundary (E q).1) : M) = γ.rPlusToBoundary (E q).1
    rw [γ.collarLift_eq_self fun i z t _ => by simp [ρ]]
  · refine fun q => Subtype.ext (congrArg E.symm (Prod.ext (Subtype.ext ?_) (H.apply_one _)))
    show (γ.collarLift (ρ 1) (γ.rPlusToBoundary (E q).1) : M) =
      γ.collarLift u (γ.collarLift flattenPos (γ.rPlusToBoundary (E q).1))
    rw [γ.collarLift_collarLift, show ρ 1 = fun t => u (flattenPos t) from
      funext fun t => by simp [ρ]]
  · rw [show F.comp G = ContinuousMap.id _ from ContinuousMap.ext fun y =>
      Subtype.ext ((hvE _).trans (hu y (hW y y.2)).2)]

/-- **Twice the Euler characteristic of a vertical sheet is the number of its points on the
sutures.** -/
theorem two_mul_eulerCharacteristic_vertical [T2Space X] {g α : X → ℂ}
    (hc : γ.IsSideCopy o₀ P.height P.sign e) (hE : γ.IsSmoothProduct E ψ c O)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x ∈ P.rPlus, ‖g x‖ = 1)
    (hgt : ∀ x ∈ P.rPlus, g x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (g y).im)) x))
    (hgs : ∀ x ∈ P.sutures, g x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, (g y).im)) x))
    (hαe : ∀ q, α (e q) = g (e (vertical γ E q))) :
    2 * eulerCharacteristic ↥(P.sheet α) = (P.rim α ∩ P.sutures).ncard := by
  have hb (y : (𝓡∂ 3).boundary M) : P.height (e y) = 0 :=
    hc.image_boundary.subset (mem_image_of_mem e y.2)
  have hb' {x : X} (hx : P.height x = 0) : ∃ y : (𝓡∂ 3).boundary M, e y = x := by
    obtain ⟨q, hq, h⟩ := hc.image_boundary.superset hx
    exact ⟨⟨q, hq⟩, h⟩
  have hgim : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (g x).im := Complex.imCLM.contMDiff.comp hg
  have hg0 {x : X} (hx : x ∈ P.rPlus) : 0 < (g x).re ∧ (g x).im = 0 ↔ g x = 1 := by
    refine ⟨fun h => Complex.ext ?_ h.2, fun h => by simp [h]⟩
    have h1 := hg1 x hx
    rw [← Complex.re_add_im (g x), h.2, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_of_nonneg h.1.le] at h1
    exact h1
  -- the curve
  let W : Set ((𝓡∂ 3).boundary M) := {y | 0 ≤ P.sign (e y) ∧ g (e y) = 1}
  let K : Set X := {x | x ∈ {x | 0 < (g x).re} ∧ P.height x = 0 ∧ 0 ≤ P.sign x ∧ (g x).im = 0}
  have hK : (e ∘ Subtype.val) '' W = K := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have h := (hg0 (x := e y) ⟨hb y, hy.1⟩).2 hy.2
      exact ⟨h.1, hb y, hy.1, h.2⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨y, rfl⟩ := hb' h2
      exact ⟨y, ⟨h3, (hg0 ⟨h2, h3⟩).1 ⟨h1, h4⟩⟩, rfl⟩
  have hcurve : IsCurveWithEnds {x : K | P.sign x = 0} := isCurveWithEnds_zeros
    P.isCompactSide.contMDiff P.contMDiff_sign hgim (V := {x | 0 < (g x).re})
    (isOpen_lt continuous_const (Complex.continuous_re.comp hg.continuous))
    (fun x h1 h2 h3 h4 => hgt x ⟨h2, h4⟩ ((hg0 ⟨h2, h4⟩).1 ⟨h1, h3⟩))
    fun x h1 h2 h3 h4 => hgs x ⟨h2, h4⟩ ((hg0 ⟨h2, h4.ge⟩).1 ⟨h1, h3⟩)
  let κ : W ≃ₜ K := ((hc.isEmbedding.comp IsEmbedding.subtypeVal).homeomorphImage W).trans
    (Homeomorph.setCongr hK)
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : SecondCountableTopology K := κ.symm.secondCountableTopology
  have : CompactSpace K := by
    refine isCompact_iff_compactSpace.1 ?_
    rw [show K = {x | P.height x = 0} ∩ {x | 0 ≤ P.sign x ∧ g x = 1} from Set.ext fun x =>
      ⟨fun h => ⟨h.2.1, h.2.2.1, (hg0 ⟨h.2.1, h.2.2.1⟩).1 ⟨h.1, h.2.2.2⟩⟩, fun h =>
        have h' := (hg0 ⟨h.1, h.2.1⟩).2 h.2.2
        ⟨h'.1, h.1, h.2.1, h'.2⟩⟩]
    exact P.isCompactSide.isCompact_zeros.inter_right
      ((isClosed_le continuous_const P.contMDiff_sign.continuous).inter
        (isClosed_eq hg.continuous continuous_const))
  have hχ := hcurve.two_mul_eulerCharacteristic
  -- the sheet
  have hS : e '' (vertical γ E ⁻¹' W) = P.sheet α := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hc.range_eq.subset (mem_range_self q), (hαe q).trans hq.2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨q, rfl⟩ := hc.range_eq.superset h1
      exact ⟨q, ⟨sign_vertical_nonneg hc q, (hαe q).symm.trans h2⟩, rfl⟩
  obtain ⟨f⟩ := nonempty_homotopyEquiv_vertical (E := E) hc (W := W) fun _ h => h.1
  rw [← eulerCharacteristic_eq_of_homotopyEquiv (((hc.isEmbedding.homeomorphImage
    (vertical γ E ⁻¹' W)).trans (Homeomorph.setCongr hS)).toHomotopyEquiv),
    eulerCharacteristic_eq_of_homotopyEquiv (f.trans κ.toHomotopyEquiv), hχ,
    ← ncard_image_of_injective _ (Subtype.val_injective (p := (· ∈ K)))]
  congr 2
  have hα : ∀ x ∈ P.sutures, α x = g x := fun x hx => by
    obtain ⟨y, rfl⟩ := hb' hx.1
    rcases collar_or_rPlus hc hx.2.ge with ⟨i, z, t, ht, rfl⟩ | ⟨h, -⟩
    · obtain rfl : t = 0 := le_antisymm ((hc.sign_collar_iff i z t).2.1 hx.2.le) ht
      rw [hαe, vertical, hE.proj_boundary, γ.cornerProj_band 0 i z (by norm_num), cornerPos_zero,
        flatten, γ.collarLift_apply, flattenPos_of_le (by norm_num)]
    · obtain ⟨δ, ⟨hδ, -⟩, -, hP, -⟩ := hc.exists_width
      exact absurd hx.2 (hδ.trans_le (hP _ h)).ne'
  ext x
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : x.1 ∈ P.sutures := ⟨x.2.2.1, hx⟩
    exact ⟨⟨h.1, (hα x h).trans ((hg0 ⟨h.1, x.2.2.2.1⟩).1 ⟨x.2.1, x.2.2.2.2⟩)⟩, h⟩
  · rintro ⟨h1, h2⟩
    have h := (hg0 ⟨h2.1, h2.2.ge⟩).2 ((hα x h2).symm.trans h1.2)
    exact ⟨⟨x, h.1, h2.1, h2.2.ge, h.2⟩, h2.2, rfl⟩

end FurtherTheorems.ZeroSurgery

end
