import Canon.Lemmas.FurtherProofs.PLTopology.PolytopeParts
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.BoxBicollar
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.FieldLevels

/-!
# Boxes around the points of a manifold

Near each point a compact piecewise-linear manifold is a box in a cube, and the distance from the
point in the cube extends to a piecewise-linear function on the manifold.

## Main definitions

* `PLTopology.BoxChart V z`: boxes around the point `z` of the manifold `V`.

## Main results

* `PLTopology.nonempty_boxChart`: every point has boxes around it.
* `PLTopology.BoxChart.isPart_ofBox`: smaller boxes are parts of the manifold.
-/

open Set Filter Topology PLBlob
open scoped Manifold

noncomputable section

namespace PLTopology

variable {k : ℕ}

/-- A piecewise-linear function on an embedded manifold extends by a constant, if it takes this
value on a closed set that contains the complement of the embedded manifold. -/
theorem exists_isPLMap_extend {C V : Manifold k} {γ : C → V} (hγ : IsPL γ)
    (hinj : Function.Injective γ) {f : C → ℝ} (hf : PL.IsPLMap 𝓘(ℝ, ℝ) f) {r : ℝ} {K : Set V}
    (hK : IsClosed K) (hγK : (range γ)ᶜ ⊆ K) (hfK : ∀ u, γ u ∈ K → f u = r) :
    ∃ F : V → ℝ, PL.IsPLMap 𝓘(ℝ, ℝ) F ∧ (∀ u, F (γ u) = f u) ∧ ∀ v ∉ range γ, F v = r := by
  classical
  let F (v : V) : ℝ := if h : ∃ u, γ u = v then f h.choose else r
  have h1 (u) : F (γ u) = f u := by
    have h : ∃ u', γ u' = γ u := ⟨u, rfl⟩
    simp only [F, dif_pos h, hinj h.choose_spec]
  have h2 {v} (hv : v ∉ range γ) : F v = r := dif_neg hv
  obtain ⟨e, he⟩ := exists_plHomeo_range hγ hinj
  refine ⟨F, isPL_of_isClosed_union (Q := univ) (f := fun v ↦ ⟨F v, trivial⟩)
    ((isCompact_range hγ.continuous).image continuous_subtype_val).isClosed
    (hK.isCompact.image continuous_subtype_val).isClosed
    (Subtype.coe_image_subset _ _) (Subtype.coe_image_subset _ _) (fun v hv ↦ ?_) ?_ ?_, h1,
    fun _ ↦ h2⟩
  · exact (em ((⟨v, hv⟩ : V) ∈ range γ)).imp (fun h ↦ ⟨_, h, rfl⟩) fun h ↦ ⟨_, hγK h, rfl⟩
  · have hn : IsPL fun u : C ↦ (⟨f u, trivial⟩ : (univ : Set ℝ)) := hf
    refine (isPL_iff_val fun x ↦ ?_).1 (hn.comp e.symm.isPL)
    obtain ⟨u, rfl⟩ := EquivLike.surjective e x
    rw [Function.comp_apply, e.symm_apply_apply, ← h1]
    exact congrArg F (Subtype.ext (he u).symm)
  · refine (isPL_iff_val fun x ↦ ?_).1 (isPL_of_affine
      (f := fun _ ↦ (⟨r, trivial⟩ : (univ : Set ℝ))) continuous_const (AffineMap.const ℝ _ r)
        fun _ ↦ rfl)
    obtain ⟨_, v, hv, rfl⟩ := x
    by_cases h : v ∈ range γ
    · obtain ⟨u, rfl⟩ := h
      exact (hfK u hv).symm.trans (h1 u).symm
    · exact (h2 h).symm

/-- The box of size `t` around a point of the cube. -/
def cubeBox (c : cube (k + 1)) {t : ℝ} (ht : 0 < t) : Polytope (k + 1) (k + 1) where
  carrier := {x ∈ cube (k + 1) | ‖x - c‖ ≤ t}
  isPolytope := by
    let p (i : Fin (k + 1)) : (Fin (k + 1) → ℝ) →ᵃ[ℝ] ℝ := AffineMap.proj i
    have h := isPolyhedron_biInter Finset.univ fun i _ =>
      (isPolyhedron_halfSpace (p i - .const ℝ _ (c.1 i - t))).inter
        (isPolyhedron_halfSpace (.const ℝ _ (c.1 i + t) - p i))
    convert (isPolytope_cube (k + 1)).inter h using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, pi_norm_le_iff_of_nonneg ht.le, Real.norm_eq_abs,
      abs_le, mem_iInter, Pi.sub_apply, p, AffineMap.coe_sub, AffineMap.proj_apply,
      AffineMap.const_apply, Finset.mem_univ, true_imp_iff]
    refine and_congr_right fun _ => forall_congr' fun i => and_congr ?_ ?_ <;>
      constructor <;> intro h <;> linarith
  nonempty := ⟨c, c.2, by simpa using ht.le⟩
  finrank_eq := by
    have h : (interior {x ∈ cube (k + 1) | ‖x - c‖ ≤ t}).Nonempty := by
      have hc := c.2
      have hε : 0 < min 1 t := lt_min one_pos ht
      have hε1 := min_le_left 1 t
      have hεt := min_le_right 1 t
      refine ⟨fun i => c.1 i + min 1 t * (1 / 2 - c.1 i), mem_interior.2
        ⟨interior (cube (k + 1)) ∩ Metric.ball c t, fun x hx => ⟨interior_subset hx.1,
          (mem_ball_iff_norm.1 hx.2).le⟩, isOpen_interior.inter Metric.isOpen_ball, ?_, ?_⟩⟩
      · rw [interior_Icc_pi]
        refine fun i => ⟨?_, ?_⟩
        · have := hc.1 i
          simp only [Pi.zero_apply] at this ⊢
          nlinarith
        · have := hc.2 i
          simp only [Pi.one_apply] at this ⊢
          nlinarith
      · refine mem_ball_iff_norm.2 ((pi_norm_lt_iff ht).2 fun i => ?_)
        have h0 := hc.1 i
        have h1 := hc.2 i
        simp only [Pi.zero_apply, Pi.one_apply] at h0 h1
        rw [Pi.sub_apply, add_sub_cancel_left, Real.norm_eq_abs, abs_lt]
        constructor <;> nlinarith
    have hball : Metric.closedBall c.1 t = {x | ‖x - c.1‖ ≤ t} :=
      Set.ext fun x => mem_closedBall_iff_norm
    have hconv : Convex ℝ {x ∈ cube (k + 1) | ‖x - c‖ ≤ t} :=
      (convex_Icc _ _).inter (t := {x | ‖x - c.1‖ ≤ t}) (hball ▸ convex_closedBall c.1 t)
    rw [← direction_affineSpan, hconv.interior_nonempty_iff_affineSpan_eq_top.1 h,
      AffineSubspace.direction_top, finrank_top, Module.finrank_fin_fun]

/-- **Boxes** around the point `z` of a manifold: an embedded box of a cube, and the distance from
the centre, which is constant outside of the box. -/
structure BoxChart (V : Manifold (k + 1)) (z : V) where
  /-- The centre in the cube. -/
  centre : cube (k + 1)
  /-- The size of the largest box. -/
  size : ℝ
  size_pos : 0 < size
  size_lt : size < 1 / 2
  /-- The embedding of the largest box. -/
  toFun : (cubeBox centre size_pos).carrier → V
  isPL_toFun : IsPL toFun
  injective : Function.Injective toFun
  apply_centre : ∀ u, u.1 = centre.1 → toFun u = z
  /-- The distance from the centre. -/
  radius : V → ℝ
  isPL_radius : PL.IsPLMap 𝓘(ℝ, ℝ) radius
  radius_apply : ∀ u, radius (toFun u) = ‖u.1 - centre.1‖
  radius_of_notMem : ∀ v ∉ range toFun, radius v = size

/-- **Every point of a manifold has boxes around it.** -/
theorem nonempty_boxChart (V : Manifold (k + 1)) (z : V) : Nonempty (BoxChart V z) := by
  obtain ⟨B, hBV, hB, ⟨e⟩⟩ := V.isLocallyCube z z.2
  let j : B → V := inclusion hBV
  have hj : IsEmbedding j := .inclusion hBV
  have hzB : z.1 ∈ B := mem_of_mem_nhdsWithin z.2 hB
  have hO : range j ∈ 𝓝 z := by
    rw [range_inclusion]
    exact preimage_coe_mem_nhds_subtype.2 hB
  set c := e ⟨z, hzB⟩
  -- the points of the cube near the centre lie in the interior of the chart
  have hc : e.symm ⁻¹' (j ⁻¹' interior (range j)) ∈ 𝓝 c :=
    (hj.continuous.comp e.symm.isPL.continuous).continuousAt.preimage_mem_nhds
      (isOpen_interior.mem_nhds (by
        rw [Function.comp_apply, e.symm_apply_apply]
        exact mem_interior_iff_mem_nhds.2 hO))
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hc
  let r := min (ε / 2) (1 / 4)
  have hr : 0 < r := lt_min (half_pos hε) (by norm_num)
  let γ : (cubeBox c hr).carrier → V := j ∘ e.symm ∘ inclusion fun _ h ↦ h.1
  have hγ : IsPL γ := (isPL_inclusion hBV).comp (e.symm.isPL.comp (isPL_inclusion _))
  have hinj : Function.Injective γ := (inclusion_injective hBV).comp
    ((EquivLike.injective e.symm).comp (inclusion_injective _))
  have hf : PL.IsPLMap 𝓘(ℝ, ℝ) fun u : (cubeBox c hr).carrier ↦
      ‖(u : Fin (k + 1) → ℝ) - c.1‖ :=
    isPL_of_isPiecewiseAffine (isPiecewiseAffine_norm.comp (.sub .id (.const _)))
      (mapsTo_univ _ _)
  have hc : IsClosed {v | ∀ u, γ u = v → ‖(u : Fin (k + 1) → ℝ) - c.1‖ = r} := by
    have hs : IsOpen {w : B | ‖(e w : Fin (k + 1) → ℝ) - c.1‖ < r} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨U, hU, hUs⟩ := hj.isOpen_iff.1 hs
    refine ⟨(congrArg IsOpen (ext fun v ↦ ?_)).mp (hU.inter (isOpen_interior (s := range j)))⟩
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall]
    constructor
    · rintro ⟨hvU, hv⟩
      obtain ⟨w, rfl⟩ := interior_subset hv
      have hw : ‖(e w : Fin (k + 1) → ℝ) - c.1‖ < r := hUs.subset hvU
      exact ⟨⟨e w, (e w).2, hw.le⟩, congrArg j (e.symm_apply_apply w), hw.ne⟩
    · rintro ⟨u, rfl, hu⟩
      have hu := lt_of_le_of_ne u.2.2 hu
      refine ⟨hUs.superset (?_ : ‖(e (e.symm _) : Fin (k + 1) → ℝ) - c.1‖ < r), hεO ?_⟩
      · rwa [e.apply_symm_apply]
      · exact (dist_eq_norm _ _).trans_lt
          (hu.trans_le ((min_le_left _ _).trans (half_le_self hε.le)))
  obtain ⟨F, hF, hFγ, hFr⟩ := exists_isPLMap_extend (C := (cubeBox c hr).toManifold) hγ hinj hf hc
    (fun v hv u hu ↦ absurd ⟨u, hu⟩ hv) fun u hu ↦ hu u rfl
  refine ⟨⟨c, r, hr, (min_le_right _ _).trans_lt (by norm_num), γ, hγ, hinj, fun u hu ↦ ?_, F, hF,
    hFγ, hFr⟩⟩
  have : inclusion (fun _ h ↦ h.1) u = c := Subtype.ext hu
  exact (congrArg (j ∘ e.symm) this).trans (congrArg j (e.symm_apply_apply _))

namespace BoxChart

variable {V : Manifold (k + 1)} {z : V} (C : BoxChart V z) {t : ℝ}

theorem continuous_radius : Continuous C.radius :=
  C.isPL_radius.1

/-- The embedding of a smaller box. -/
def ofBox (h0 : 0 < t) (h1 : t ≤ C.size) : (cubeBox C.centre h0).toManifold → V :=
  C.toFun ∘ inclusion fun _ h ↦ ⟨h.1, h.2.trans h1⟩

/-- The smaller boxes consist of the points at small distance from the centre. -/
theorem isPiece_ofBox (h0 : 0 < t) (h1 : t < C.size) :
    IsPiece (C.ofBox h0 h1.le) {v | C.radius v ≤ t} where
  isPL := C.isPL_toFun.comp (isPL_inclusion _)
  injective := C.injective.comp (inclusion_injective _)
  range_eq := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      exact (C.radius_apply _).trans_le u.2.2
    · intro hv
      by_cases h : v ∈ range C.toFun
      · obtain ⟨u, rfl⟩ := h
        exact ⟨⟨u.1, u.2.1, (C.radius_apply u).symm.trans_le hv⟩, rfl⟩
      · exact absurd ((C.radius_of_notMem v h).symm.trans_le hv) h1.not_ge

/-- **Smaller boxes are parts of the manifold.** -/
theorem isPart_ofBox (h0 : 0 < t) (h1 : t < C.size) : IsPart (C.ofBox h0 h1.le) := by
  obtain ⟨T, hT, h⟩ := exists_finite_isCover_level V C.isPL_radius
  obtain ⟨s, ⟨hts, hs1⟩, hsT⟩ := ((Ioo_infinite h1).sdiff hT).nonempty
  obtain ⟨M, M', N, a, b, c, c', hab, ha, -⟩ := h s hsT
  have hs0 := h0.trans hts
  obtain ⟨e, he⟩ := IsPiece.exists_homeo (a := a) ⟨hab.isPL_left, hab.injective_left, ha⟩
    (C.isPiece_ofBox hs0 hs1)
  have : IsPart (C.ofBox hs0 hs1.le) := he ▸ (isPart_of_isCover hab).comp (isPart_homeo e)
  have hsub : (cubeBox C.centre h0).carrier ⊆ (cubeBox C.centre hs0).carrier :=
    fun x hx ↦ ⟨hx.1, hx.2.trans hts.le⟩
  exact this.comp (Polytope.isPart_incl hsub)

/-- There are points at each small distance. -/
theorem exists_radius_eq (h0 : 0 < t) (h1 : t ≤ C.size) : ∃ v, C.radius v = t := by
  obtain ⟨s, hs, hs0, hs1⟩ : ∃ s : ℝ, |s| = t ∧ 0 ≤ C.centre.1 0 + s ∧ C.centre.1 0 + s ≤ 1 := by
    have h2 := h1.trans_lt C.size_lt
    have hc0 : 0 ≤ C.centre.1 0 := C.centre.2.1 0
    rcases le_total (C.centre.1 0 + t) 1 with h | h
    · exact ⟨t, abs_of_pos h0, by linarith, h⟩
    · exact ⟨-t, by rw [abs_neg, abs_of_pos h0], by linarith, by
        linarith [show C.centre.1 0 ≤ 1 from C.centre.2.2 0]⟩
  have hz : C.centre.1 + Pi.single 0 s ∈ cube (k + 1) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> rcases eq_or_ne i 0 with rfl | hi
    · simpa using hs0
    · simpa [hi] using C.centre.2.1 i
    · simpa using hs1
    · simpa [hi] using C.centre.2.2 i
  have hnorm : ‖C.centre.1 + Pi.single 0 s - C.centre.1‖ = t := by
    rw [add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs, hs]
  exact ⟨C.toFun ⟨_, hz, hnorm.trans_le h1⟩, (C.radius_apply _).trans hnorm⟩

theorem eq_of_radius_eq_zero {v : V} (h : C.radius v = 0) : v = z := by
  by_cases hv : v ∈ range C.toFun
  · obtain ⟨u, rfl⟩ := hv
    exact C.apply_centre u (sub_eq_zero.1 (norm_eq_zero.1 ((C.radius_apply u).symm.trans h)))
  · exact absurd ((C.radius_of_notMem v hv).symm.trans h) C.size_pos.ne'

theorem radius_nonneg (v : V) : 0 ≤ C.radius v := by
  by_cases hv : v ∈ range C.toFun
  · obtain ⟨u, rfl⟩ := hv
    exact (C.radius_apply u).symm ▸ norm_nonneg _
  · exact (C.radius_of_notMem v hv).symm ▸ C.size_pos.le

theorem radius_self : C.radius z = 0 := by
  have h : C.centre.1 ∈ (cubeBox C.centre C.size_pos).carrier :=
    ⟨C.centre.2, by simpa using C.size_pos.le⟩
  refine (congrArg C.radius (C.apply_centre ⟨_, h⟩ rfl)).symm.trans ((C.radius_apply _).trans ?_)
  rw [sub_self, norm_zero]

/-- Small boxes lie in any neighbourhood. -/
theorem exists_forall_radius_le {N : Set V} (hN : N ∈ 𝓝 z) :
    ∃ ε > 0, ∀ v, C.radius v ≤ ε → v ∈ N := by
  by_cases h : ((interior N)ᶜ).Nonempty
  · obtain ⟨v, hv, hmin⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMinOn h
      C.continuous_radius.continuousOn
    have hv0 : 0 < C.radius v := (C.radius_nonneg v).lt_of_ne fun h' ↦
      hv ((C.eq_of_radius_eq_zero h'.symm) ▸ mem_interior_iff_mem_nhds.2 hN)
    exact ⟨C.radius v / 2, half_pos hv0, fun w hw ↦ interior_subset (by_contra fun hw' ↦
      ((hmin hw').trans hw).not_gt (half_lt_self hv0))⟩
  · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact ⟨1, one_pos, fun v _ ↦ interior_subset (h ▸ mem_univ v)⟩

/-- Interior points of the manifold in the interior of a box are interior points of the box. -/
theorem notMem_rim {M : Manifold (k + 1)} {i : M → V} (hi : IsPiece i {v | C.radius v ≤ t}) {u : M}
    (hu : C.radius (i u) < t) (h : i u ∉ V.rim) : u ∉ M.rim :=
  mt (mem_rim_of_mem_nhds hi.isPL hi.injective (Filter.mem_of_superset
    ((isOpen_lt C.continuous_radius continuous_const).mem_nhds hu)
      fun w (hw : C.radius w < t) ↦ hi.range_eq.superset hw.le)) h

end BoxChart

end PLTopology
