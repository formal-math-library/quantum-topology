import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.Jordan.CellFilling
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Links3.Proofs.Knot.StandardPattern
import Canon.Lemmas.Surface.ClosedTypes.Uniqueness

/-!
# Patterns of holes are discs with round holes

A pattern of holes in the unit disc, `Canon.CompositeExterior.PlanarPattern`, has holes of any shape
with a collared circle in each of them.  The Jordan curve theorem shows that the holes are the
closed cells of these circles, and the classification of surfaces that all patterns with `n` holes
are homeomorphic.

## Main results

* `Published3.Links.CompositeExterior.domain_eq`: the disc without the holes.
* `Published3.Links.CompositeExterior.exists_homeomorph_domain`: the homeomorphism.
-/

open Metric Set Function Topology Jordan
open Canon.CompositeExterior (PlanarPattern)
open Surface (IsOfType IsPlanarAt)

noncomputable section

namespace Published3.Links.CompositeExterior

section Holes

variable {ι : Type*} (P : PlanarPattern ι)

/-- The circles in the holes are Jordan curves. -/
theorem isJordanCurve_circle (i : ι) : IsJordanCurve (range (P.circle i)) :=
  ⟨P.circle i, (P.circle i).continuous, fun _ _ h => congrArg Prod.fst (P.collar_injective i h),
    rfl⟩

/-- The circles of different holes are disjoint. -/
theorem disjoint_circle {i j : ι} (h : i ≠ j) :
    Disjoint (range (P.circle i)) (range (P.circle j)) :=
  (P.disjoint_hole h).mono (range_subset_iff.2 (P.circle_mem_hole i))
    (range_subset_iff.2 (P.circle_mem_hole j))

variable [Finite ι]

/-- Points far out lie outside the circles. -/
theorem exists_compl_subset_outside :
    ∃ r ∈ Ioo (0 : ℝ) 1, (∀ i, P.hole i ⊆ ball 0 r) ∧
      ∀ i, (closedBall (0 : ℂ) r)ᶜ ⊆ outside (range (P.circle i)) := by
  obtain ⟨r, hr, h⟩ := P.exists_radius
  exact ⟨r, hr, h, fun i => compl_closedBall_subset_outside
    ((range_subset_iff.2 (P.circle_mem_hole i)).trans ((h i).trans ball_subset_closedBall))⟩

/-- The open disc without the holes lies outside the circles. -/
theorem body_subset_outside (i : ι) : P.body ⊆ outside (range (P.circle i)) := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr, ho⟩ := exists_compl_subset_outside P
  have hn : ‖(((r + 1) / 2 : ℝ) : ℂ)‖ = (r + 1) / 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine subset_outside_of_isPreconnected P.isPathConnected.isConnected.isPreconnected
    (disjoint_right.2 ?_) (a := (((r + 1) / 2 : ℝ) : ℂ)) ⟨?_, fun h => ?_⟩ (ho i ?_)
  · rintro _ ⟨z, rfl⟩
    exact P.circle_notMem_body i z
  · rw [mem_ball_zero_iff, hn]
    linarith
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have := mem_ball_zero_iff.1 (hr j hj)
    rw [hn] at this
    linarith
  · rw [mem_compl_iff, mem_closedBall_zero_iff, hn]
    linarith

/-- Each circle lies outside the others. -/
theorem circle_mem_outside {i j : ι} (h : i ≠ j) (z : Circle) :
    P.circle j z ∈ outside (range (P.circle i)) := by
  refine (mem_inside_or_mem_outside (disjoint_right.1 (disjoint_circle P h)
    (mem_range_self z))).resolve_left fun hz => ?_
  have hc : Continuous fun t : unitInterval => P.collar j (z, t) := by fun_prop
  have hev := hc.continuousAt.preimage_mem_nhds
    ((isJordanCurve_circle P i).isOpen_inside.mem_nhds (show P.collar j (z, 0) ∈ _ from hz))
  obtain ⟨t, ht, ht0⟩ := (mem_closure_iff_nhds.1 (dense_compl_singleton (0 : unitInterval) 0) _ hev)
  exact disjoint_left.1 (disjoint_inside_outside _) ht
    (body_subset_outside P i (P.collar_mem j z t ht0))

/-- **The holes.**  The disc with holes is the closed unit disc without the insides of the
circles. -/
theorem domain_eq : P.domain = closedBall 0 1 \ ⋃ i, inside (range (P.circle i)) := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr, ho⟩ := exists_compl_subset_outside P
  have hout (i) : Disjoint P.domain (inside (range (P.circle i))) := by
    refine disjoint_left.2 fun z hz hi => ?_
    rcases hz with h | h | h
    · refine disjoint_left.1 (disjoint_inside_outside _) hi (ho i ?_)
      rw [mem_compl_iff, mem_closedBall_zero_iff, mem_sphere_zero_iff_norm.1 h]
      linarith
    · exact disjoint_left.1 (disjoint_inside_outside _) hi (body_subset_outside P i h)
    · obtain ⟨j, w, rfl⟩ := mem_iUnion.1 h
      rcases eq_or_ne i j with rfl | hij
      · exact inside_subset_compl hi (mem_range_self w)
      · exact disjoint_left.1 (disjoint_inside_outside _) hi (circle_mem_outside P hij w)
  refine Subset.antisymm (subset_sdiff.2 ⟨P.domain_subset, disjoint_iUnion_right.2 hout⟩) ?_
  rintro z ⟨hz, hi⟩
  by_contra hd
  have hzb : z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h =>
      hd (Or.inl (mem_sphere_zero_iff_norm.2 h)))
  obtain ⟨i, hzi⟩ : ∃ i, z ∈ P.hole i := by
    by_contra! h
    exact hd (Or.inr (Or.inl ⟨hzb, by simpa using h⟩))
  have hJ := isJordanCurve_circle P i
  -- the part of the hole outside the circle is open and closed in the outside
  have hU : P.hole i ∩ outside (range (P.circle i)) =
      (P.domainᶜ ∩ ball 0 1 ∩ (⋃ j ∈ {j | j ≠ i}, P.hole j)ᶜ) ∩ outside (range (P.circle i)) := by
    ext w
    refine and_congr_left fun hw => ⟨fun h => ⟨⟨?_, P.hole_subset i h⟩, ?_⟩, fun h => ?_⟩
    · rintro (h' | h' | h')
      · have := mem_ball_zero_iff.1 (P.hole_subset i h)
        exact this.ne (mem_sphere_zero_iff_norm.1 h')
      · exact h'.2 (mem_iUnion.2 ⟨i, h⟩)
      · obtain ⟨j, v, rfl⟩ := mem_iUnion.1 h'
        rcases eq_or_ne i j with rfl | hij
        · exact outside_subset_compl hw (mem_range_self v)
        · exact disjoint_left.1 (P.disjoint_hole hij) h (P.circle_mem_hole j v)
    · intro h'
      obtain ⟨j, hj, hjw⟩ := mem_iUnion₂.1 h'
      exact disjoint_left.1 (P.disjoint_hole hj) hjw h
    · by_contra hwi
      refine h.1.1 (Or.inr (Or.inl ⟨h.1.2, fun h' => ?_⟩))
      obtain ⟨j, hj⟩ := mem_iUnion.1 h'
      exact h.2 (mem_iUnion₂.2 ⟨j, fun e => hwi (e ▸ hj), hj⟩)
  have hU' : IsOpen (P.hole i ∩ outside (range (P.circle i))) := by
    rw [hU]
    exact ((P.isClosed.isOpen_compl.inter isOpen_ball).inter
      (Set.Finite.isClosed_biUnion (toFinite _) fun j _ =>
        (P.isCompact_hole j).isClosed).isOpen_compl).inter hJ.isOpen_outside
  obtain ⟨p, hp⟩ := P.isPathConnected.nonempty
  have key := hJ.isConnected_outside.isPreconnected _ _ hU'
    (hJ.isOpen_outside.inter (P.isCompact_hole i).isClosed.isOpen_compl)
    (fun w hw => (em (w ∈ P.hole i)).imp (fun h => ⟨h, hw⟩) fun h => ⟨hw, h⟩)
    ⟨z, (mem_inside_or_mem_outside fun h => hd (Or.inr (Or.inr (mem_iUnion.2 ⟨i, h⟩)))).resolve_left
      fun h => hi (mem_iUnion.2 ⟨i, h⟩), hzi, (mem_inside_or_mem_outside fun h =>
        hd (Or.inr (Or.inr (mem_iUnion.2 ⟨i, h⟩)))).resolve_left fun h => hi (mem_iUnion.2 ⟨i, h⟩)⟩
    ⟨p, body_subset_outside P i hp, body_subset_outside P i hp, fun h => hp.2 (mem_iUnion.2 ⟨i, h⟩)⟩
  obtain ⟨w, -, hw, hw'⟩ := key
  exact hw'.2 hw.1

/-- The closed cells of the circles are disjoint. -/
theorem disjoint_cell_circle {i j : ι} (h : i ≠ j) :
    Disjoint (cell (range (P.circle i))) (cell (range (P.circle j))) := by
  have key {i j : ι} (h : i ≠ j) : Disjoint (range (P.circle j)) (cell (range (P.circle i))) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ hz
    exact disjoint_left.1 (disjoint_cell_outside _) hz (circle_mem_outside P h z)
  exact (isJordanCurve_circle P i).disjoint_cell (isJordanCurve_circle P j) (key h.symm) (key h)

/-- The points of the circles are no inner points of the disc with holes. -/
theorem circle_notMem_interior (i : ι) (z : Circle) : P.circle i z ∉ interior P.domain := by
  intro h
  have hz : P.circle i z ∈ closure (inside (range (P.circle i))) := by
    rw [(isJordanCurve_circle P i).closure_inside]
    exact Or.inr (mem_range_self z)
  obtain ⟨w, hw, hwi⟩ := mem_closure_iff.1 hz _ isOpen_interior h
  rw [domain_eq] at hw
  exact (interior_subset hw).2 (mem_iUnion.2 ⟨i, hwi⟩)

end Holes

/-- The points of the unit circle are no inner points of the disc with holes. -/
theorem coe_notMem_interior {A : Set ℂ} (hA : A ⊆ closedBall 0 1) (z : Circle) :
    (z : ℂ) ∉ interior A := fun h => by
  have := interior_mono hA h
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff, Circle.norm_coe] at this
  exact lt_irrefl _ this

variable {n : ℕ}

/-- The disc with `n` holes is a surface of genus zero with `n + 1` boundary circles. -/
theorem isOfType_domain (P : PlanarPattern (Fin n)) : IsOfType P.domain 0 (n + 1) 0 := by
  let L := Complex.orthonormalBasisOneI.repr
  choose Ψ hΨ using fun i => (isJordanCurve_circle P i).exists_homeomorph_image_eq_sphere
  let f (i : Fin n) : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    (L.symm.toHomeomorph.trans (Ψ i).symm).trans L.toHomeomorph
  have hcircle (i) : (Ψ i).symm '' sphere 0 1 = range (P.circle i) := by
    rw [← hΨ i, image_image]
    simp
  have hball (i) : f i '' ball 0 1 = L '' inside (range (P.circle i)) := by
    rw [← hcircle, inside_image_sphere (Ψ i).symm.continuous.continuousOn
      (Ψ i).symm.injective.injOn]
    show (fun v => L ((Ψ i).symm (L.symm v))) '' _ = _
    rw [← image_image (fun v => L ((Ψ i).symm v)) L.symm, LinearIsometryEquiv.image_ball, map_zero,
      ← image_image L]
  have hcball (i) : f i '' closedBall 0 1 = L '' cell (range (P.circle i)) := by
    rw [cell, ← hcircle, inside_image_sphere (Ψ i).symm.continuous.continuousOn
      (Ψ i).symm.injective.injOn, ← image_union, ball_union_sphere]
    show (fun v => L ((Ψ i).symm (L.symm v))) '' _ = _
    rw [← image_image (fun v => L ((Ψ i).symm v)) L.symm, LinearIsometryEquiv.image_closedBall,
      map_zero, ← image_image L]
  have hsub (i) : cell (range (P.circle i)) ⊆ ball 0 1 := by
    obtain ⟨r, hr, -, ho⟩ := exists_compl_subset_outside P
    intro z hz
    by_contra h
    refine disjoint_left.1 (disjoint_cell_outside _) hz (ho i fun h' => h ?_)
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 h').trans_lt hr.2)
  have h := Surface.isOfType_closedBall_diff_discs (fun i => f i) (fun i => (f i).isOpenEmbedding)
    (fun i => by
      rw [hcball, ← map_zero L, ← LinearIsometryEquiv.image_ball]
      exact image_mono (hsub i))
    fun i j hij => by
      show Disjoint (f i '' closedBall 0 1) (f j '' closedBall 0 1)
      rw [hcball, hcball]
      exact (disjoint_image_iff L.injective).2 (disjoint_cell_circle P hij)
  refine h.of_homeomorph ((L.toHomeomorph.image _).trans (Homeomorph.setCongr ?_)).symm
  show L '' P.domain = _
  rw [domain_eq, image_sdiff L.injective, LinearIsometryEquiv.image_closedBall, map_zero,
    image_iUnion]
  simp only [hball]

/-- The boundary circles of a pattern: the unit circle and the circles in the holes. -/
def rim (P : PlanarPattern (Fin n)) : Fin (n + 1) → Circle → P.domain :=
  Fin.cons (fun z => ⟨z, P.coe_mem_domain z⟩) fun i z => ⟨P.circle i z, P.circle_mem_domain i z⟩

theorem coe_rim_zero (P : PlanarPattern (Fin n)) (z : Circle) : (rim P 0 z : ℂ) = z := rfl

theorem coe_rim_succ (P : PlanarPattern (Fin n)) (i : Fin n) (z : Circle) :
    (rim P i.succ z : ℂ) = P.circle i z := rfl

/-- The circles of the boundary are marked boundary circles of the disc with holes. -/
theorem isMarked_rim (P : PlanarPattern (Fin n)) : (∀ i, Continuous (rim P i)) ∧
    (∀ i, Injective (rim P i)) ∧ (∀ i z, ¬ IsPlanarAt (rim P i z)) ∧
    Pairwise fun i j => Disjoint (range (rim P i)) (range (rim P j)) := by
  have h0 (i z w) : rim P 0 z ≠ rim P (Fin.succ i) w := fun h => by
    have h1 := congrArg Subtype.val h
    rw [coe_rim_zero, coe_rim_succ] at h1
    exact P.circle_notMem_sphere i w (h1 ▸ z.2)
  refine ⟨Fin.cases (continuous_subtype_val.subtype_mk _)
      fun i => (P.circle i).continuous.subtype_mk _,
    Fin.cases (fun z w h => Circle.ext (congrArg (fun p : P.domain => (p : ℂ)) h))
      fun i z w h => congrArg Prod.fst (P.collar_injective i
        (congrArg (fun p : P.domain => (p : ℂ)) h)),
    Fin.cases (fun z h => coe_notMem_interior P.domain_subset z
        ((BordismPresentation.Markings.isPlanarAt_iff_mem_interior _).1 h))
      fun i z h => circle_notMem_interior P i z
        ((BordismPresentation.Markings.isPlanarAt_iff_mem_interior _).1 h), ?_⟩
  refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => disjoint_left.2 ?_)
    fun i => Fin.cases (fun _ => disjoint_right.2 ?_) fun j h => disjoint_left.2 ?_
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact h0 j z w hw.symm
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact h0 i z w hw.symm
  · rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (disjoint_circle P fun e => h (congrArg Fin.succ e)) (mem_range_self z)
      ⟨w, congrArg Subtype.val hw⟩

/-- The reflection of the official disc with holes in the real axis. -/
def reflect (n : ℕ) : discWithHoles n ≃ₜ discWithHoles n :=
  Complex.conjCLE.toHomeomorph.subtype fun p => by
    have h (i : Fin n) : ‖n * (starRingEnd ℂ) p - (i : ℕ)‖ = ‖n * p - (i : ℕ)‖ := by
      rw [← Complex.norm_conj]
      simp
    change _ ↔ ‖(starRingEnd ℂ) p‖ ≤ 1 ∧ ∀ i : Fin n, 1 / 4 ≤ ‖n * (starRingEnd ℂ) p - (i : ℕ)‖
    simp only [h, Complex.norm_conj]
    rfl

theorem coe_reflect (p : discWithHoles n) : (reflect n p : ℂ) = (starRingEnd ℂ) p := rfl

/-- **Normal form.**  A surface of genus zero with `n + 1` boundary circles is the official disc
with `n` holes; the first circle goes to the unit circle and the others to the circles of the
holes, in one of their two directions. -/
theorem exists_homeomorph_discWithHoles {S : Type*} [TopologicalSpace S]
    (hS : IsOfType S 0 (n + 1) 0) {γ : Fin (n + 1) → Circle → S}
    (h : (∀ i, Continuous (γ i)) ∧ (∀ i, Injective (γ i)) ∧ (∀ i z, ¬ IsPlanarAt (γ i z)) ∧
      Pairwise fun i j => Disjoint (range (γ i)) (range (γ j))) :
    ∃ (H : S ≃ₜ discWithHoles n) (s : Fin n → ℤˣ), (∀ z, (H (γ 0 z) : ℂ) = z) ∧
      ∀ (i : Fin n) z, n * (H (γ i.succ z) : ℂ) = (i : ℕ) + (z ^ (s i : ℤ) : Circle) / 4 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨k1, k2, k3, k4⟩ := isMarked_rim (standardPattern n)
  obtain ⟨H, ε, hH⟩ := hS.exists_homeomorph_of_circles (isOfType_domain (standardPattern n))
    h1 h2 h3 h4 k1 k2 k3 k4
  let c : (standardPattern n).domain ≃ₜ discWithHoles n := .setCongr (domain_standardPattern n)
  have hc0 (z) : (c (rim (standardPattern n) 0 z) : ℂ) = z := rfl
  have hc (i : Fin n) (z) : n * (c (rim (standardPattern n) i.succ z) : ℂ) = (i : ℕ) + z / 4 :=
    mul_circle i z
  rcases Int.units_eq_one_or (ε 0) with e | e
  · refine ⟨H.trans c, fun i => ε i.succ, fun z => ?_, fun i z => ?_⟩
    · rw [Homeomorph.trans_apply, hH, hc0, e]
      simp
    · rw [Homeomorph.trans_apply, hH, hc]
  · refine ⟨(H.trans c).trans (reflect n), fun i => -ε i.succ, fun z => ?_, fun i z => ?_⟩
    · rw [Homeomorph.trans_apply, coe_reflect, Homeomorph.trans_apply, hH, hc0, e]
      simp [← Circle.coe_inv_eq_conj]
    · have := congrArg (starRingEnd ℂ) (hc i (z ^ (ε i.succ : ℤ)))
      rw [Homeomorph.trans_apply, coe_reflect, Homeomorph.trans_apply, hH]
      simpa [← Circle.coe_inv_eq_conj, Complex.conj_ofNat] using this

/-- **Patterns.**  The disc with the holes of a pattern is the official disc with holes; the unit
circle stays, and the circles in the holes go to the circles of the official holes, in one of their
two directions. -/
theorem exists_homeomorph_domain (P : PlanarPattern (Fin n)) :
    ∃ (H : P.domain ≃ₜ discWithHoles n) (s : Fin n → ℤˣ),
      (∀ z : Circle, (H ⟨z, P.coe_mem_domain z⟩ : ℂ) = z) ∧ ∀ (i : Fin n) (z : Circle),
        n * (H ⟨P.circle i z, P.circle_mem_domain i z⟩ : ℂ) =
          (i : ℕ) + (z ^ (s i : ℤ) : Circle) / 4 :=
  exists_homeomorph_discWithHoles (isOfType_domain P) (isMarked_rim P)

/-- The closed unit disc without the open discs of radius `r i` about `c i`. -/
def roundHoles (c : Fin n → ℂ) (r : Fin n → ℝ) : Set ℂ := closedBall 0 1 \ ⋃ i, ball (c i) (r i)

/-- **Round holes.**  The disc with separated round holes is the official disc with holes; the unit
circle stays, and the circles of the holes go to those of the official holes, in one of their two
directions. -/
theorem exists_homeomorph_roundHoles (c : Fin n → ℂ) (r : Fin n → ℝ) (hr : ∀ i, 0 < r i)
    (hin : ∀ i, dist (c i) 0 + r i < 1) (hd : ∀ i j, i ≠ j → r i + r j < dist (c i) (c j)) :
    ∃ (H : roundHoles c r ≃ₜ discWithHoles n) (s : Fin n → ℤˣ),
      (∀ (p : roundHoles c r) (z : Circle), (p : ℂ) = z → (H p : ℂ) = z) ∧
        ∀ (i : Fin n) (p : roundHoles c r) (z : Circle), (p : ℂ) = c i + r i * z →
          n * (H p : ℂ) = (i : ℕ) + (z ^ (s i : ℤ) : Circle) / 4 := by
  have hn (i) (z : Circle) : dist (c i + r i * z) (c i) = r i := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr i).le]
  have h0 (z : Circle) : (z : ℂ) ∈ roundHoles c r := by
    refine ⟨mem_closedBall_zero_iff.2 z.norm_coe.le, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    have h1 := dist_triangle (z : ℂ) (c i) 0
    rw [dist_zero_right, Circle.norm_coe] at h1
    linarith [hin i, mem_ball.1 hi]
  have h1 (i) (z : Circle) : c i + r i * z ∈ roundHoles c r := by
    refine ⟨mem_closedBall.2 ?_, fun h => ?_⟩
    · linarith [dist_triangle (c i + r i * z) (c i) 0, hn i z, hin i]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      rcases eq_or_ne i j with rfl | hij
      · exact (hn i z ▸ mem_ball.1 hj).false
      · have := dist_triangle_left (c i) (c j) (c i + r i * z)
        linarith [hd i j hij, hn i z, mem_ball.1 hj]
  have h2 (i) (z : Circle) : c i + r i * z ∉
      interior (roundHoles c r) := fun h => by
    have h3 : c i + r i * z ∈ closure (ball (c i) (r i)) := by
      rw [closure_ball _ (hr i).ne']
      exact (hn i z).le
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff.1 h3 _ isOpen_interior h
    exact (interior_subset hw).2 (mem_iUnion.2 ⟨i, hw'⟩)
  let γ : Fin (n + 1) → Circle → roundHoles c r :=
    Fin.cons (fun z => ⟨z, h0 z⟩) fun i z => ⟨_, h1 i z⟩
  have h3 (i z w) : γ 0 z ≠ γ (Fin.succ i) w := fun h => by
    have h3 : (z : ℂ) = c i + r i * w := congrArg Subtype.val h
    have h4 := dist_triangle (c i + r i * w) (c i) 0
    rw [hn, ← h3, dist_zero_right, Circle.norm_coe] at h4
    linarith [hin i]
  obtain ⟨H, s, hH, hH'⟩ := exists_homeomorph_discWithHoles
    (BordismPresentation.Markings.isOfType_holedPlane one_pos c r hr hin hd) (γ := γ)
    ⟨Fin.cases (continuous_subtype_val.subtype_mk _)
        fun i => Continuous.subtype_mk (by fun_prop) _,
      Fin.cases (fun z w h => Circle.ext (congrArg (fun p : roundHoles c r => (p : ℂ)) h))
        fun i z w h => Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hr i).ne')
          (add_left_cancel (congrArg (fun p : roundHoles c r => (p : ℂ)) h))),
      Fin.cases (fun z h => coe_notMem_interior sdiff_subset z
          ((BordismPresentation.Markings.isPlanarAt_iff_mem_interior _).1 h))
        fun i z h => h2 i z ((BordismPresentation.Markings.isPlanarAt_iff_mem_interior _).1 h),
      Fin.cases (Fin.cases (fun h => absurd rfl h)
          fun j _ => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => h3 j z w (hz.trans hw.symm))
        fun i => Fin.cases (fun _ => disjoint_right.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ =>
          h3 i z w (hz.trans hw.symm)) fun j h => disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => by
            have h4 : c i + r i * z = c j + r j * w := congrArg Subtype.val (hz.trans hw.symm)
            have h5 := dist_triangle_left (c i) (c j) (c i + r i * z)
            rw [hn, h4, hn] at h5
            linarith [hd i j fun e => h (congrArg Fin.succ e)]⟩
  exact ⟨H, s, fun p z hp => (congrArg (fun p => (H p : ℂ)) (Subtype.ext hp)).trans (hH z),
    fun i p z hp => (congrArg (fun p => n * (H p : ℂ)) (Subtype.ext hp)).trans (hH' i z)⟩

end Published3.Links.CompositeExterior
