/-
A closed set that lies on finitely many curves is moved off the region of a graph clasper.
-/
import Canon.Lemmas.Links3.Clasper.ContractionIsotopy
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.CompactRegion
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.SplitPieces
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.Star

/-!
# Moving curves off a clasper

The region of a graph clasper is a neighbourhood of a graph.  A closed set on finitely many smooth
curves of the three-manifold is moved off it by an isotopy: first off the pieces around the
constituents, each of which shrinks in its chart to a generic point or to a generic circle, and then
off the pieces around the edges, which shrink to generic segments.

## Main results

* `Published3.Links.ClasperSurgery.exists_isotopy_disjoint_region`: the isotopy.
-/

open Set Function Canon.Clasper
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.ClasperSurgery

open Canon.UnknotTube (V)

/-! ### The pieces in their charts -/

/-- The region of a node or a disk-leaf is star-shaped about each point near the origin. -/
theorem starConvex_region {k : Constituent} (hk : k ≠ .leaf) {w : V} (hw : ∀ i, |w i| < 2) :
    StarConvex ℝ w k.region := by
  have hs : ∀ j : Fin 3, WithLp.toLp 2 (fun i => w (i + j)) ∈ slab := fun j =>
    ⟨⟨by linarith [(abs_lt.1 (hw (0 + j))).1], by linarith [(abs_lt.1 (hw (0 + j))).2]⟩,
      ⟨(abs_lt.1 (hw (1 + j))).1.le, (abs_lt.1 (hw (1 + j))).2.le⟩,
      ⟨(abs_lt.1 (hw (2 + j))).1.le, (abs_lt.1 (hw (2 + j))).2.le⟩⟩
  cases k with
  | leaf => exact absurd rfl hk
  | diskLeaf => exact convex_slab.starConvex (by simpa using hs 0)
  | node =>
    refine starConvex_iUnion fun j => ?_
    obtain ⟨L, hL, -⟩ := exists_nodeTurn_linear j
    rw [← hL]
    refine (convex_slab.linear_image L.toLinearMap).starConvex ⟨_, hs j, ?_⟩
    show L _ = w
    rw [hL]
    ext i
    simp [nodeTurn]

/-- The coordinates of a cylinder: the distance from the axis and the height. -/
def radiusHeight (p : V) : ℝ × ℝ := (√(p 0 ^ 2 + p 1 ^ 2), p 2)

/-- The contraction of the region of a leaf to the circle with the radius and the height `w`. -/
def leafFlow (w : ℝ × ℝ) (t : ℝ) (p : V) : V :=
  ((w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1)) / (radiusHeight p).1) • !₂[p 0, p 1, 0] +
    (w.2 + Real.exp (-t) * (p 2 - w.2)) • !₂[0, 0, 1]

/-- The velocity of this contraction. -/
def leafField (w : ℝ × ℝ) (p : V) : V :=
  (w.1 / (radiusHeight p).1 - 1) • !₂[p 0, p 1, 0] + (w.2 - p 2) • !₂[0, 0, 1]

/-- The contraction of an edge to the segment with the last two coordinates `w`, where `α` is the
rate. -/
def edgeFlow (α : ℝ → ℝ) (w : ℝ × ℝ) (t : ℝ) (p : V) : V :=
  p + (1 - Real.exp (-(α (p 0) * t))) • !₂[0, w.1 - p 1, w.2 - p 2]

/-- The velocity of this contraction. -/
def edgeField (α : ℝ → ℝ) (w : ℝ × ℝ) (p : V) : V := α (p 0) • !₂[0, w.1 - p 1, w.2 - p 2]

/-- The region of a leaf keeps a distance from the axis. -/
theorem le_radius {p : V} (hp : p ∈ Constituent.leaf.region) : 1 / 2 ≤ (radiusHeight p).1 := by
  have h : (1 / 4 : ℝ) ≤ p 0 ^ 2 + p 1 ^ 2 := hp.2
  refine Real.le_sqrt_of_sq_le ?_
  linarith

/-- The radius of a contracted point. -/
theorem radius_pos {w : ℝ × ℝ} (hw : 0 < w.1) {t : ℝ} (ht : 0 ≤ t) {p : V}
    (hp : p ∈ Constituent.leaf.region) :
    0 < w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1) := by
  have h1 := le_radius hp
  have h2 : Real.exp (-t) ≤ 1 := by simpa using ht
  nlinarith [Real.exp_pos (-t)]

/-- The contraction in cylindrical coordinates. -/
theorem radiusHeight_leafFlow {w : ℝ × ℝ} (hw : 0 < w.1) {t : ℝ} (ht : 0 ≤ t) {p : V}
    (hp : p ∈ Constituent.leaf.region) : radiusHeight (leafFlow w t p) =
      (w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1), w.2 + Real.exp (-t) * (p 2 - w.2)) := by
  have h1 := le_radius hp
  have h2 := radius_pos hw ht hp
  have h3 : (radiusHeight p).1 ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
  refine Prod.ext ?_ (by simp [radiusHeight, leafFlow])
  show √((leafFlow w t p) 0 ^ 2 + (leafFlow w t p) 1 ^ 2) = _
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) h2.le]
  simp only [leafFlow]
  generalize w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1) = a at *
  simp
  field_simp
  rw [h3]

/-- A contraction of an interval. -/
theorem add_mul_sub_mem {a b w x e : ℝ} (hw : w ∈ Icc a b) (hx : x ∈ Icc a b) (he : 0 ≤ e)
    (he' : e ≤ 1) : w + e * (x - w) ∈ Icc a b :=
  ⟨by nlinarith [hw.1, hx.1], by nlinarith [hw.2, hx.2]⟩

/-- The contraction does not leave the region of a leaf. -/
theorem leafFlow_mem {w : ℝ × ℝ} (hw : w ∈ Ioo (1 / 2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2) {t : ℝ}
    (ht : 0 ≤ t) {p : V} (hp : p ∈ Constituent.leaf.region) :
    leafFlow w t p ∈ Constituent.leaf.region := by
  obtain ⟨⟨hw1, hw1'⟩, hw2⟩ := hw
  have hw0 : 0 < w.1 := by linarith
  have h1 := le_radius hp
  have he := (Real.exp_pos (-t)).le
  have he' : Real.exp (-t) ≤ 1 := by simpa using ht
  have h2 := radius_pos hw0 ht hp
  have h3 : (radiusHeight (leafFlow w t p)).1 =
      w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1) := by rw [radiusHeight_leafFlow hw0 ht hp]
  have h4 : (radiusHeight (leafFlow w t p)).1 ^ 2 =
      (leafFlow w t p) 0 ^ 2 + (leafFlow w t p) 1 ^ 2 := Real.sq_sqrt (by positivity)
  have h5 := add_mul_sub_mem (b := max w.1 (radiusHeight p).1) ⟨hw1.le, le_max_left _ _⟩
    ⟨h1, le_max_right _ _⟩ he he'
  have h6 : (leafFlow w t p) 0 ∈ Icc (-3 : ℝ) 6 ∧ (leafFlow w t p) 1 ∈ Icc (-2 : ℝ) 2 := by
    rcases le_total (radiusHeight p).1 w.1 with h | h
    · rw [max_eq_left h, ← h3] at h5
      have h7 : (leafFlow w t p) 0 ^ 2 + (leafFlow w t p) 1 ^ 2 ≤ 2 ^ 2 := by
        rw [← h4]
        gcongr
        · linarith [h5.1]
        · linarith [h5.2]
      have h8 := abs_le_of_sq_le_sq' (le_of_add_le_of_nonneg_left h7 (sq_nonneg _)) two_pos.le
      have h9 := abs_le_of_sq_le_sq' (le_of_add_le_of_nonneg_right h7 (sq_nonneg _)) two_pos.le
      exact ⟨⟨by linarith [h8.1], by linarith [h8.2]⟩, h9⟩
    · rw [max_eq_right h] at h5
      have h7 : (w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1)) / (radiusHeight p).1 ≤ 1 :=
        (div_le_one (by linarith)).2 h5.2
      have h8 := add_mul_sub_mem (w := 0) (by simp) hp.1.1 (div_nonneg h2.le (by linarith)) h7
      have h9 := add_mul_sub_mem (w := 0) (by simp) hp.1.2.1 (div_nonneg h2.le (by linarith)) h7
      simp only [sub_zero, zero_add] at h8 h9
      exact ⟨by simpa [leafFlow] using h8, by simpa [leafFlow] using h9⟩
  refine ⟨⟨h6.1, h6.2, ?_⟩, ?_⟩
  · simpa [leafFlow] using add_mul_sub_mem ⟨hw2.1.le, hw2.2.le⟩ hp.1.2.2 he he'
  · show (1 / 4 : ℝ) ≤ _
    rw [← h4, h3]
    nlinarith [h5.1]

/-- The contraction runs along the field. -/
theorem hasDerivAt_leafFlow {w : ℝ × ℝ} (hw : 0 < w.1) {t : ℝ} (ht : 0 ≤ t) {p : V}
    (hp : p ∈ Constituent.leaf.region) :
    HasDerivAt (fun t => leafFlow w t p) (leafField w (leafFlow w t p)) t := by
  have h1 := le_radius hp
  have h2 := radius_pos hw ht hp
  have h3 : HasDerivAt (fun t => Real.exp (-t)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_neg t).exp
  have h4 := ((((h3.mul_const ((radiusHeight p).1 - w.1)).const_add w.1).div_const
    (radiusHeight p).1).smul_const (!₂[p 0, p 1, 0] : V)).add
      (((h3.mul_const (p 2 - w.2)).const_add w.2).smul_const (!₂[0, 0, 1] : V))
  refine h4.congr_deriv ?_
  rw [leafField, radiusHeight_leafFlow hw ht hp]
  simp only [leafFlow]
  have h5 : (w.1 / (w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1)) - 1) *
      ((w.1 + Real.exp (-t) * ((radiusHeight p).1 - w.1)) / (radiusHeight p).1) =
      -Real.exp (-t) * ((radiusHeight p).1 - w.1) / (radiusHeight p).1 := by
    field_simp
    ring
  ext i
  fin_cases i <;> simp [← mul_assoc, h5]

theorem contDiffOn_radiusHeight : ContDiffOn ℝ ∞ radiusHeight Constituent.leaf.domain := by
  refine ContDiffOn.prodMk (ContDiffOn.sqrt (by fun_prop) fun p hp => ?_) (by fun_prop)
  rcases hp with hp | hp <;> positivity

theorem contDiffOn_leafField (w : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (leafField w) Constituent.leaf.domain := by
  have h1 : ContDiffOn ℝ ∞ (fun p => (radiusHeight p).1) Constituent.leaf.domain :=
    contDiff_fst.comp_contDiffOn contDiffOn_radiusHeight
  refine ((((contDiffOn_const.div h1 fun p hp => ?_).sub contDiffOn_const).smul ?_).add ?_)
  · have h : 0 < p 0 ^ 2 + p 1 ^ 2 := by rcases hp with hp | hp <;> positivity
    exact (Real.sqrt_pos.2 h).ne'
  · refine (contDiff_euclidean.2 fun i => ?_).contDiffOn
    fin_cases i <;> simp <;> fun_prop
  · fun_prop

/-- The field along an edge is smooth. -/
theorem contDiff_edgeField {α : ℝ → ℝ} (hα : ContDiff ℝ ∞ α) (w : ℝ × ℝ) :
    ContDiff ℝ ∞ (edgeField α w) := by
  refine (hα.comp (by fun_prop)).smul (contDiff_euclidean.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

/-- The contraction of an edge runs along the field. -/
theorem hasDerivAt_edgeFlow (α : ℝ → ℝ) (w : ℝ × ℝ) (t : ℝ) (p : V) :
    HasDerivAt (fun t => edgeFlow α w t p) (edgeField α w (edgeFlow α w t p)) t := by
  have h1 : HasDerivAt (fun t => 1 - Real.exp (-(α (p 0) * t)))
      (α (p 0) * Real.exp (-(α (p 0) * t))) t := by
    refine ((((hasDerivAt_id t).const_mul (α (p 0))).neg.exp).const_sub 1).congr_deriv ?_
    simp [mul_comm]
  refine ((h1.smul_const (!₂[0, w.1 - p 1, w.2 - p 2] : V)).const_add p).congr_deriv ?_
  ext i
  fin_cases i <;> simp [edgeField, edgeFlow] <;> ring

/-! ### One constituent -/

section Charts

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : Canon.ManifoldOrientation (𝓡 3) M} {P : Canon.GraphClasper o} {Γ : Set M}
  {n : ℕ} {c : Fin n → ℝ → M} {D : Fin n → Set ℝ}

omit [T2Space M] in
/-- A chart of a clasper has bijective differentials. -/
theorem bijective_mfderiv {U : Set V} {e : V → M} (he : IsPositiveEmbeddingOn o U e) {p : V}
    (hp : p ∈ U) : Bijective (mfderiv (𝓡 3) (𝓡 3) e p) :=
  Canon.PreservesOrientation.bijective (E := V) (F := V) (he.preservesOrientationAt hp)

/-- A closed set on finitely many curves is moved off the piece around one constituent, by an
isotopy that rests on the pieces around the others. -/
theorem exists_isotopy_constituent (hΓ : IsClosed Γ) (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hcov : Γ ⊆ ⋃ i, c i '' D i)
    (v : Fin P.numConstituents) :
    ∃ A : Clasper.SupportedIsotopy (𝓡 3) M,
      (∀ w, w ≠ v → Disjoint A.support (P.constituentChart w '' (P.kind w).region)) ∧
      Disjoint (A.toFun 1 '' Γ) (P.constituentChart v '' (P.kind v).region) := by
  have he := P.constituentChart_isPositiveEmbeddingOn v
  have hU := (P.kind v).isOpen_chartDomain
  have hZ : IsClosed (⋃ w ∈ {w | w ≠ v}, P.constituentChart w '' (P.kind w).region) :=
    (toFinite _).isClosed_biUnion fun w _ => (P.isCompact_image_constituent_region w).isClosed
  have hRZ : ∀ p ∈ (P.kind v).region, P.constituentChart v p ∉
      ⋃ w ∈ {w | w ≠ v}, P.constituentChart w '' (P.kind w).region := fun p hp h => by
    obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
    exact disjoint_left.1 (P.constituents_disjoint hw) h (mem_image_of_mem _ hp)
  suffices h : ∃ A : Clasper.SupportedIsotopy (𝓡 3) M,
      Disjoint A.support (⋃ w ∈ {w | w ≠ v}, P.constituentChart w '' (P.kind w).region) ∧
      Disjoint (A.toFun 1 '' Γ) (P.constituentChart v '' ((P.kind v).region ∪ ∅)) by
    obtain ⟨A, h1, h2⟩ := h
    rw [union_empty] at h2
    exact ⟨A, fun w hw => h1.mono_right (subset_iUnion₂_of_subset w hw subset_rfl), h2⟩
  have hcont : ContinuousOn (P.constituentChart v) (P.kind v).region :=
    he.2.1.continuousOn.mono (P.kind v).region_subset_domain
  have hb := fun p hp => bijective_mfderiv (p := p) he hp
  by_cases hk : P.kind v = .leaf
  · have hR : IsCompact Constituent.leaf.region :=
      isCompact_slab.inter_right (isClosed_le continuous_const (by fun_prop))
    rw [hk] at he hU hRZ hcont hb ⊢
    obtain ⟨w, hw, hne⟩ := Clasper.exists_mem_forall_ne (Y := ℝ × ℝ) (by simp) hU he.2.1 he.injOn hb
      hD hc hcov contDiffOn_radiusHeight (isOpen_Ioo.prod isOpen_Ioo)
      (⟨(1, 0), by norm_num⟩ : (Ioo (1 / 2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2).Nonempty)
    have hw0 : 0 < w.1 := by linarith [hw.1.1]
    refine Clasper.exists_isotopy_clear hU he.2.1 he.injOn hb hR
      (Constituent.region_subset_domain _) (contDiffOn_leafField w) (F := leafFlow w)
      (fun p hp => ?_) (fun p hp t ht => leafFlow_mem hw ht hp)
      (fun p hp t ht => hasDerivAt_leafFlow hw0 ht hp) hZ hRZ
      (Clasper.exists_time hR (fun p hp t ht => leafFlow_mem hw ht hp)
        (contDiffOn_radiusHeight.continuousOn.mono (Constituent.region_subset_domain _))
        (C := 9) (fun p hp t ht => ?_) hcont hΓ
        fun p hp h => hne p (Constituent.region_subset_domain _ hp) h)
      (empty_subset _) (by simp) (by simp)
    · have h := (le_radius hp).trans_lt' one_half_pos
      have h1 : (radiusHeight p).1 / (radiusHeight p).1 = 1 := div_self h.ne'
      ext i
      fin_cases i <;> simp [leafFlow, h1]
    · rw [radiusHeight_leafFlow hw0 ht hp, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        ← mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      have h1 : (radiusHeight p).1 ≤ 7 := by
        refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
        nlinarith [hp.1.1.1, hp.1.1.2, hp.1.2.1.1, hp.1.2.1.2]
      have h2 := le_radius hp
      gcongr
      refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2, hp.1.2.2.1, hp.1.2.2.2]
  · obtain ⟨hR, -, -⟩ := Constituent.region_props hk
    obtain ⟨w, hw, hne⟩ := Clasper.exists_mem_forall_ne (Y := V) (by simp) hU he.2.1 he.injOn hb
      hD hc hcov contDiffOn_id (O := {x : V | ∀ i, |x i| < 2})
      (by simp only [ofPred_forall]; exact isOpen_iInter_of_finite fun i =>
        isOpen_lt (by fun_prop) continuous_const) ⟨0, by simp⟩
    have hmem : ∀ p ∈ (P.kind v).region, ∀ t : ℝ, 0 ≤ t →
        w + Real.exp (-t) • (p - w) ∈ (P.kind v).region := fun p hp t ht =>
      (starConvex_region hk hw).add_smul_sub_mem hp (Real.exp_pos (-t)).le (by simpa using ht)
    obtain ⟨C, hC⟩ := hR.isBounded.subset_closedBall w
    refine Clasper.exists_isotopy_clear hU he.2.1 he.injOn hb hR
      (Constituent.region_subset_domain _) (V := fun p => w - p)
      (contDiff_const.sub contDiff_id).contDiffOn (F := fun t p => w + Real.exp (-t) • (p - w))
      (fun p _ => by simp) hmem (fun p _ t _ => ?_) hZ hRZ
      (Clasper.exists_time hR hmem continuousOn_id (C := C) (fun p hp t ht => ?_) hcont hΓ
        fun p hp h => hne p (Constituent.region_subset_domain _ hp) h)
      (empty_subset _) (by simp) (by simp)
    · refine ((((hasDerivAt_neg t).exp).smul_const (p - w)).const_add w).congr_deriv ?_
      simp
    · rw [id, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      gcongr
      simpa [dist_eq_norm] using hC hp

/-! ### One edge -/

omit [T2Space M] in
/-- The ends of the piece around an edge lie in the pieces around its constituents. -/
theorem exists_mem_constituent (P : Canon.GraphClasper o) {e : Fin P.numEdges} {q : V}
    (hq : q ∈ edgeRegion) (h : 4 ≤ |q 0|) :
    ∃ v, P.edgeChart e q ∈ P.constituentChart v '' (P.kind v).region := by
  obtain ⟨b, r, hr, rfl⟩ : ∃ b, ∃ r ∈ joint, edgeTurn b r = q := by
    obtain ⟨h0, h1, h2⟩ := Canon.ClasperModels.mem_edgeRegion.1 hq
    rcases le_abs.1 h with h | h
    · refine ⟨true, !₂[q 0, q 2, -q 1], ⟨⟨h, h0.2⟩, h2, ⟨?_, ?_⟩⟩, ?_⟩
      · simpa using h1.2
      · simpa [neg_le] using h1.1
      · ext i
        fin_cases i <;> simp [edgeTurn]
    · refine ⟨false, !₂[-q 0, q 1, -q 2], ⟨⟨h, ?_⟩, h1, ⟨?_, ?_⟩⟩, ?_⟩
      · simpa [neg_le] using h0.1
      · simpa using h2.2
      · simpa [neg_le] using h2.1
      · ext i
        fin_cases i <;> simp [edgeTurn]
  obtain ⟨s, hs⟩ := P.joined (P.endEquiv.symm (e, b))
  have hm := joinMap_mem_joint s hr
  have h1 := hs _ hm
  have h2 : joinMap s (joinMap s r) = r := by
    ext i
    fin_cases i <;> cases s <;> simp [joinMap]
  rw [Equiv.apply_symm_apply, h2] at h1
  refine ⟨_, _, ((P.kind _).turn_mem _ ⟨⟨?_, ?_⟩, hm.2⟩ ?_).1, h1⟩
  · linarith [hm.1.1]
  · exact hm.1.2
  · nlinarith [hm.1.1, sq_nonneg (joinMap s r 1)]

/-- A closed set on finitely many curves which misses the pieces around the constituents is moved
off the piece around one edge, by an isotopy that rests on all other pieces. -/
theorem exists_isotopy_edge (hΓ : IsClosed Γ) (hD : ∀ i, IsOpen (D i))
    (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i)) (hcov : Γ ⊆ ⋃ i, c i '' D i)
    (hΓP : ∀ v, Disjoint Γ (P.constituentChart v '' (P.kind v).region)) (e : Fin P.numEdges) :
    ∃ A : Clasper.SupportedIsotopy (𝓡 3) M,
      (∀ v, Disjoint A.support (P.constituentChart v '' (P.kind v).region)) ∧
      (∀ f, f ≠ e → Disjoint A.support (P.edgeChart f '' edgeRegion)) ∧
      Disjoint (A.toFun 1 '' Γ) (P.edgeChart e '' edgeRegion) := by
  have he := P.edgeChart_isPositiveEmbeddingOn e
  have hb := fun p hp => bijective_mfderiv (p := p) he hp
  have hcont : Continuous (P.edgeChart e) := continuousOn_univ.1 he.2.1.continuousOn
  have hE : IsCompact edgeRegion := edgeRegion_props.1
  -- near the ends of the edge the closed set misses its piece
  obtain ⟨a, ha0, ha4, ha⟩ : ∃ a : ℝ, 0 < a ∧ a < 4 ∧
      ∀ q ∈ edgeRegion, P.edgeChart e q ∈ Γ → |q 0| < a := by
    rcases (edgeRegion ∩ P.edgeChart e ⁻¹' Γ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by norm_num, fun q hq hqΓ => absurd (h.subset ⟨hq, hqΓ⟩) (notMem_empty q)⟩
    · obtain ⟨m, ⟨hm, hmΓ⟩, hmax⟩ := (hE.inter_right (hΓ.preimage hcont)).exists_isMaxOn h
        (f := fun q : V => |q 0|) (by fun_prop)
      have h4 : |m 0| < 4 := by
        by_contra h4
        obtain ⟨v, hv⟩ := exists_mem_constituent P hm (not_lt.1 h4)
        exact disjoint_left.1 (hΓP v) hmΓ hv
      exact ⟨(|m 0| + 4) / 2, by positivity, by linarith, fun q hq hqΓ =>
        (hmax ⟨hq, hqΓ⟩).trans_lt (by linarith)⟩
  obtain ⟨α, hα, hα0, hα1, hα2⟩ : ∃ α : ℝ → ℝ, ContDiff ℝ ∞ α ∧ (∀ s, 0 ≤ α s) ∧
      (∀ s, |s| ≤ a → α s = 1) ∧ ∀ s, (a + 4) / 2 ≤ |s| → α s = 0 := by
    let β : ContDiffBump (0 : ℝ) := ⟨a, (a + 4) / 2, ha0, by linarith⟩
    exact ⟨β, β.contDiff, fun s => β.nonneg, fun s hs =>
      β.one_of_mem_closedBall (by simpa using hs), fun s hs =>
      β.zero_of_le_dist (by simpa using hs)⟩
  obtain ⟨w, hw, hne⟩ := Clasper.exists_mem_forall_ne (Y := ℝ × ℝ) (by simp) isOpen_univ he.2.1
    he.injOn hb hD hc hcov (π := fun q : V => (q 1, q 2)) (by fun_prop)
    (isOpen_Ioo.prod isOpen_Ioo) (⟨0, by simp⟩ : (Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2).Nonempty)
  have hflow : ∀ (t : ℝ) (p : V), edgeFlow α w t p 0 = p 0 ∧
      edgeFlow α w t p 1 = w.1 + Real.exp (-(α (p 0) * t)) * (p 1 - w.1) ∧
      edgeFlow α w t p 2 = w.2 + Real.exp (-(α (p 0) * t)) * (p 2 - w.2) := fun t p => by
    refine ⟨by simp [edgeFlow], ?_, ?_⟩ <;> simp [edgeFlow] <;> ring
  have hmem : ∀ p ∈ edgeRegion, ∀ t : ℝ, 0 ≤ t → edgeFlow α w t p ∈ edgeRegion := by
    intro p hp t ht
    obtain ⟨h0, h1, h2⟩ := hflow t p
    obtain ⟨hp0, hp1, hp2⟩ := Canon.ClasperModels.mem_edgeRegion.1 hp
    have h3 : Real.exp (-(α (p 0) * t)) ≤ 1 := by
      simpa using mul_nonneg (hα0 (p 0)) ht
    rw [Canon.ClasperModels.mem_edgeRegion, h0, h1, h2]
    exact ⟨hp0, add_mul_sub_mem ⟨hw.1.1.le, hw.1.2.le⟩ hp1 (Real.exp_pos _).le h3,
      add_mul_sub_mem ⟨hw.2.1.le, hw.2.2.le⟩ hp2 (Real.exp_pos _).le h3⟩
  have hZ : IsClosed ((⋃ v, P.constituentChart v '' (P.kind v).region) ∪
      ⋃ f ∈ {f | f ≠ e}, P.edgeChart f '' edgeRegion) :=
    (isClosed_iUnion_of_finite fun v => (P.isCompact_image_constituent_region v).isClosed).union
      ((toFinite _).isClosed_biUnion fun f _ => (P.isCompact_image_edgeRegion f).isClosed)
  obtain ⟨T, hT0, hT⟩ := Clasper.exists_time (R := edgeRegion ∩ {q | |q 0| ≤ a})
    (hE.inter_right (isClosed_le (by fun_prop) continuous_const)) (F := edgeFlow α w)
    (fun p hp t ht => ⟨hmem p hp.1 t ht, by simpa [(hflow t p).1] using hp.2⟩)
    (π := fun q : V => (q 1, q 2)) (by fun_prop) (w := w) (C := 4) (fun p hp t _ => by
      obtain ⟨-, h1, h2⟩ := hflow t p
      obtain ⟨-, hp1, hp2⟩ := Canon.ClasperModels.mem_edgeRegion.1 hp.1
      rw [h1, h2, hα1 _ hp.2, one_mul, Prod.dist_eq, Real.dist_eq, Real.dist_eq,
        add_sub_cancel_left, add_sub_cancel_left, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        ← mul_max_of_nonneg _ _ (Real.exp_pos _).le]
      gcongr
      refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        linarith [hw.1.1, hw.1.2, hw.2.1, hw.2.2, hp1.1, hp1.2, hp2.1, hp2.2])
    hcont.continuousOn hΓ
    fun p _ h => hne p (mem_univ p) h
  obtain ⟨A, h1, h2⟩ := Clasper.exists_isotopy_clear (R := edgeRegion ∩ {q | |q 0| ≤ (a + 4) / 2})
    isOpen_univ he.2.1 he.injOn hb (hE.inter_right (isClosed_le (by fun_prop) continuous_const))
    (subset_univ _) (contDiff_edgeField hα w).contDiffOn
    (F := edgeFlow α w) (fun p _ => by simp [edgeFlow])
    (fun p hp t ht => ⟨hmem p hp.1 t ht, by simpa [(hflow t p).1] using hp.2⟩)
    (fun p _ t _ => hasDerivAt_edgeFlow α w t p) hZ (fun p hp h => by
      have h4 : |p 0| ≤ (a + 4) / 2 := hp.2
      rcases h with h | h
      · obtain ⟨v, hv⟩ := mem_iUnion.1 h
        obtain ⟨-, b, -, ⟨r, hr, rfl⟩, -⟩ := Canon.GraphClasper.exists_joint_of_mem hv hp.1
        have h5 : |edgeTurn b r 0| = r 0 := by
          have h6 : (0 : ℝ) ≤ r 0 := by linarith [hr.1.1]
          cases b <;> simp [edgeTurn, abs_of_nonneg h6]
        linarith [hr.1.1]
      · obtain ⟨f, hf, h⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (P.edges_disjoint hf) h (mem_image_of_mem _ hp.1))
    ⟨T, hT0, fun p hp h => by
      by_cases hpa : |p 0| ≤ a
      · exact hT p ⟨hp.1, hpa⟩ h
      · refine hpa ?_
        have h3 := ha _ (hmem p hp.1 T hT0) h
        rw [(hflow T p).1] at h3
        exact h3.le⟩
    (R' := edgeRegion ∩ {q | (a + 4) / 2 ≤ |q 0|}) (subset_univ _)
    (fun p hp => by simp [edgeField, hα2 _ hp.2]) fun p hp h => by
      linarith [ha p hp.1 h, show (a + 4) / 2 ≤ |p 0| from hp.2]
  refine ⟨A, fun v => h1.mono_right ((subset_iUnion (fun v => P.constituentChart v ''
      (P.kind v).region) v).trans subset_union_left),
    fun f hf => h1.mono_right ((subset_biUnion_of_mem (u := fun f => P.edgeChart f '' edgeRegion)
      (show f ∈ {f | f ≠ e} from hf)).trans subset_union_right),
    h2.mono_right (image_mono fun q hq => ?_)⟩
  exact (le_total |q 0| ((a + 4) / 2)).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩

/-! ### The whole region -/

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- An isotopy which rests on a set does not move anything into it. -/
theorem disjoint_image_of_disjoint {A : Clasper.SupportedIsotopy (𝓡 3) M} {Z : Set M}
    (hA : Disjoint A.support Z) (hΓ : Disjoint Γ Z) : Disjoint (A.toFun 1 '' Γ) Z := by
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ h
  have h1 := A.fixed 1 _ (disjoint_right.1 hA h)
  have h2 := congrArg (A.invFun 1) h1
  rw [A.left_inv, A.left_inv] at h2
  exact disjoint_left.1 hΓ hx (h2 ▸ h)

/-- **A closed set on finitely many curves is moved off the region of a graph clasper** by an
isotopy. -/
theorem exists_isotopy_disjoint_region (P : Canon.GraphClasper o) (hΓ : IsClosed Γ)
    (hD : ∀ i, IsOpen (D i)) (hc : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i) (D i))
    (hcov : Γ ⊆ ⋃ i, c i '' D i) :
    ∃ A : Clasper.SupportedIsotopy (𝓡 3) M, Disjoint (A.toFun 1 '' Γ) P.region := by
  classical
  -- what is known of the closed set is known of its images
  have hΓ' : ∀ A : Clasper.SupportedIsotopy (𝓡 3) M, IsClosed (A.toFun 1 '' Γ) := fun A =>
    (A.diffeo 1).toHomeomorph.isClosedMap _ hΓ
  have hc' : ∀ (A : Clasper.SupportedIsotopy (𝓡 3) M) i,
      ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ (A.toFun 1 ∘ c i) (D i) := fun A i =>
    (A.contMDiff 1).comp_contMDiffOn (hc i)
  have hcov' : ∀ A : Clasper.SupportedIsotopy (𝓡 3) M,
      A.toFun 1 '' Γ ⊆ ⋃ i, (A.toFun 1 ∘ c i) '' D i := fun A => by
    simp only [image_comp, ← image_iUnion]
    exact image_mono hcov
  have h1 : ∀ s : Finset (Fin P.numConstituents), ∃ A : Clasper.SupportedIsotopy (𝓡 3) M,
      ∀ v ∈ s, Disjoint (A.toFun 1 '' Γ) (P.constituentChart v '' (P.kind v).region) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨.refl, by simp⟩
    | insert v s _ ih =>
      obtain ⟨A, hA⟩ := ih
      obtain ⟨B, hB, hBv⟩ := exists_isotopy_constituent (P := P) (hΓ' A) hD (hc' A) (hcov' A) v
      refine ⟨A.trans B, fun w hw => ?_⟩
      have h : (A.trans B).toFun 1 '' Γ = B.toFun 1 '' (A.toFun 1 '' Γ) :=
        image_comp (B.toFun 1) (A.toFun 1) Γ
      rw [h]
      by_cases hwv : w = v
      · exact hwv ▸ hBv
      · exact disjoint_image_of_disjoint (hB w hwv)
          (hA w ((Finset.mem_insert.1 hw).resolve_left hwv))
  obtain ⟨A₀, hA₀⟩ := h1 Finset.univ
  have h2 : ∀ s : Finset (Fin P.numEdges), ∃ A : Clasper.SupportedIsotopy (𝓡 3) M,
      (∀ v, Disjoint (A.toFun 1 '' Γ) (P.constituentChart v '' (P.kind v).region)) ∧
      ∀ e ∈ s, Disjoint (A.toFun 1 '' Γ) (P.edgeChart e '' edgeRegion) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A₀, fun v => hA₀ v (Finset.mem_univ v), by simp⟩
    | insert e s _ ih =>
      obtain ⟨A, hAc, hAe⟩ := ih
      obtain ⟨B, hBc, hBf, hBe⟩ := exists_isotopy_edge (P := P) (hΓ' A) hD (hc' A) (hcov' A) hAc e
      have h : (A.trans B).toFun 1 '' Γ = B.toFun 1 '' (A.toFun 1 '' Γ) :=
        image_comp (B.toFun 1) (A.toFun 1) Γ
      refine ⟨A.trans B, fun v => ?_, fun f hf => ?_⟩
      · rw [h]
        exact disjoint_image_of_disjoint (hBc v) (hAc v)
      · rw [h]
        by_cases hfe : f = e
        · exact hfe ▸ hBe
        · exact disjoint_image_of_disjoint (hBf f hfe)
            (hAe f ((Finset.mem_insert.1 hf).resolve_left hfe))
  obtain ⟨A, hAc, hAe⟩ := h2 Finset.univ
  refine ⟨A, disjoint_union_right.2 ⟨disjoint_iUnion_right.2 hAc, disjoint_iUnion_right.2 fun e =>
    hAe e (Finset.mem_univ e)⟩⟩

end Charts

end Published3.Links.ClasperSurgery

end
