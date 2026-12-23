/-
The crosscap in a box at the edge of a spanning surface is a Möbius band.
-/
import Canon.Lemmas.GordonLitherland.CrosscapLift
import Canon.Lemmas.Knot.LinkSurfaceBoundary
import Canon.Lemmas.Knot.SeifertMatrixAnnulus
import Canon.Lemmas.Surface.Circle
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Topology.CompactMoebiusBand

/-!
# The crosscap in a box is a Möbius band

The crosscap of the model is the image of a rectangle whose vertical sides are glued with a half
turn, so it is a Möbius band.  Put into a box at the edge of a spanning surface, it replaces a
half-disc of the surface.

## Main results

* `Published3.nonempty_homeomorph_nearPart`.
* `Published3.not_contractibleSpace_compactMoebiusBand`.
* `Published3.exists_chart_edgeBox`.
* `Published3.exists_notMem_carrier_arcLink`.
-/

open Set Metric Topology Knot Knot.GordonLitherland Knot.GordonLitherland.Crosscap
open scoped Manifold ContDiff Real

namespace Published3

noncomputable section

/-- Two quotients of a space with the same fibres are homeomorphic. -/
theorem nonempty_homeomorph_of_isQuotientMap {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : C(X, Y)} {g : C(X, Z)} (hf : IsQuotientMap f)
    (hg : IsQuotientMap g) (h : ∀ a b, f a = f b ↔ g a = g b) : Nonempty (Y ≃ₜ Z) := by
  have hk : Setoid.ker f = Setoid.ker g := Setoid.ext h
  have e := hg.homeomorph
  rw [← hk] at e
  exact ⟨hf.homeomorph.symm.trans e⟩

/-- The rectangle, mapped to the Möbius band. -/
def boxToBand (q : sheetBox) : CompactMoebiusBand :=
  CompactMoebiusBand.mk (Circle.exp (q.1.1 / 2)) (2 * q.1.2 - 1)
    ⟨by linarith [q.2.2.1], by linarith [q.2.2.2]⟩

/-- The rectangle is mapped continuously. -/
theorem continuous_boxToBand : Continuous boxToBand := by
  rw [CompactMoebiusBand.isInducing_val.continuous_iff]
  refine Continuous.prodMk ?_ ?_
  · exact (Circle.exp.continuous.comp (by fun_prop)).pow 2
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop)))

/-- The rectangle covers the Möbius band. -/
theorem surjective_boxToBand : Function.Surjective boxToBand := by
  intro b
  set θ : ℝ := Complex.arg (CompactMoebiusBand.proj b : ℂ) with hθ
  have hsq : Circle.exp (θ / 2) ^ 2 = CompactMoebiusBand.proj b := by
    rw [sq, ← Circle.exp_add, add_halves, hθ, Circle.exp_arg]
  obtain ⟨hc, -⟩ := CompactMoebiusBand.coord_mem_and_eq b _ hsq
  refine ⟨⟨(θ, (CompactMoebiusBand.coord b (Circle.exp (θ / 2)) + 1) / 2),
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · show (0 : ℝ) ≤ _
    linarith [hc.1]
  · show _ ≤ (1 : ℝ)
    linarith [hc.2]
  · exact (CompactMoebiusBand.mk_congr _ (by ring) _ _).trans
      (CompactMoebiusBand.eq_mk b _ hsq).symm

/-- The rectangle meets itself in the Möbius band as it does in the model. -/
theorem boxToBand_eq_iff (q q' : sheetBox) :
    boxToBand q = boxToBand q' ↔ sheetPt q.1.1 q.1.2 = sheetPt q'.1.1 q'.1.2 := by
  obtain ⟨⟨θ, a⟩, hθ, ha⟩ := q
  obtain ⟨⟨θ', a'⟩, hθ', ha'⟩ := q'
  have hπ : Circle.exp π = -1 := Circle.ext (by simp)
  have e : (Circle.exp (-π / 2) : ℂ) = -(Circle.exp (π / 2) : ℂ) := by
    rw [show π / 2 = π + -π / 2 by ring, Circle.exp_add, hπ, neg_one_mul, Circle.coe_neg, neg_neg]
  have hcancel : ∀ {x y ϑ : ℝ}, (x : ℂ) * (Circle.exp ϑ : ℂ) = (y : ℂ) * (Circle.exp ϑ : ℂ) →
      x = y := fun h => by exact_mod_cast mul_right_cancel₀ (Circle.coe_ne_zero _) h
  refine ((Subtype.ext_iff.trans Prod.ext_iff).trans ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨hsq, h2⟩ : Circle.exp (θ / 2) ^ 2 = Circle.exp (θ' / 2) ^ 2 ∧
      ((2 * a - 1 : ℝ) : ℂ) * Circle.exp (θ / 2) = ((2 * a' - 1 : ℝ) : ℂ) * Circle.exp (θ' / 2) := h
    rw [sq, sq, ← Circle.exp_add, ← Circle.exp_add, add_halves, add_halves] at hsq
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hsq
    have hm1 : -1 ≤ m ∧ m ≤ 1 := by
      constructor
      · exact_mod_cast (show ((-1 : ℤ) : ℝ) ≤ m by
          push_cast; nlinarith [Real.pi_pos, hθ.1, hθ'.2])
      · exact_mod_cast (show (m : ℝ) ≤ ((1 : ℤ) : ℝ) by
          push_cast; nlinarith [Real.pi_pos, hθ.2, hθ'.1])
    show sheetPt θ a = sheetPt θ' a'
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at hm
      obtain ⟨rfl, rfl⟩ : θ = -π ∧ θ' = π :=
        ⟨by linarith [hθ.1, hθ'.2], by linarith [hθ.1, hθ'.2]⟩
      have h3 : -(2 * a - 1) = 2 * a' - 1 := hcancel (by rw [← h2, e]; push_cast; ring)
      rw [← sheetPt_pi, show 1 - a = a' by linarith]
    · obtain rfl : θ = θ' := by push_cast at hm; linarith
      rw [show a = a' by linarith [hcancel h2]]
    · push_cast at hm
      obtain ⟨rfl, rfl⟩ : θ = π ∧ θ' = -π :=
        ⟨by linarith [hθ.2, hθ'.1], by linarith [hθ.2, hθ'.1]⟩
      have h3 : 2 * a - 1 = -(2 * a' - 1) := hcancel (by rw [h2, e]; push_cast; ring)
      rw [← sheetPt_pi, show 1 - a' = a by linarith]
  · show Circle.exp (θ / 2) ^ 2 = Circle.exp (θ' / 2) ^ 2 ∧
      ((2 * a - 1 : ℝ) : ℂ) * Circle.exp (θ / 2) = ((2 * a' - 1 : ℝ) : ℂ) * Circle.exp (θ' / 2)
    rcases eq_or_of_sheetPt_eq hθ hθ' ha ha' h with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp only at h1 h2
    · subst h1 h2
      exact ⟨rfl, rfl⟩
    · subst h1 h2
      refine ⟨Circle.ext ?_, ?_⟩
      · rw [Circle.coe_pow, Circle.coe_pow, e, neg_sq]
      · rw [e, show a = 1 - a' from h3]
        push_cast
        ring
    · subst h1 h2
      refine ⟨Circle.ext ?_, ?_⟩
      · rw [Circle.coe_pow, Circle.coe_pow, e, neg_sq]
      · rw [e, show a = 1 - a' from h3]
        push_cast
        ring

/-- **The part of the model surface in the box is a Möbius band.** -/
theorem nonempty_homeomorph_nearPart : Nonempty (nearPart ≃ₜ CompactMoebiusBand) := by
  have hbox : IsCompact sheetBox := isCompact_Icc.prod isCompact_Icc
  have : CompactSpace sheetBox := isCompact_iff_compactSpace.1 hbox
  let f : C(sheetBox, nearPart) :=
    ⟨fun q => ⟨sheetPt q.1.1 q.1.2, sheetPt_mem q.2.1 q.2.2⟩,
      (continuous_sheetPt.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(sheetBox, CompactMoebiusBand) := ⟨boxToBand, continuous_boxToBand⟩
  have hf : Function.Surjective f := by
    rintro ⟨p, hp⟩
    obtain ⟨q, hq, rfl⟩ := image_sheetPt ▸ hp
    exact ⟨⟨q, hq⟩, rfl⟩
  have : T2Space CompactMoebiusBand := by unfold CompactMoebiusBand; infer_instance
  exact nonempty_homeomorph_of_isQuotientMap
    (IsQuotientMap.of_surjective_continuous hf f.continuous)
    (IsQuotientMap.of_surjective_continuous surjective_boxToBand g.continuous)
    fun a b => (Subtype.ext_iff.trans (boxToBand_eq_iff a b).symm)

/-- The Möbius band is not contractible: its core is a retract. -/
theorem not_contractibleSpace_compactMoebiusBand : ¬ ContractibleSpace CompactMoebiusBand := by
  intro h
  let core : C(Circle, CompactMoebiusBand) :=
    ⟨fun z => ⟨(z, 0), 0, le_rfl, zero_le_one, by simp⟩,
      (continuous_id.prodMk continuous_const).subtype_mk _⟩
  let proj : C(CompactMoebiusBand, Circle) :=
    ⟨CompactMoebiusBand.proj, CompactMoebiusBand.continuous_proj⟩
  have hnull : (proj.comp core).Nullhomotopic :=
    (Circle.nullhomotopic_of_contractibleSpace core).comp_right proj
  exact Circle.not_nullhomotopic_id hnull

/-- **In some chart of space a box is a convex body at the edge of a half-plane, and the surface
with the crosscap has a Möbius band there.** -/
theorem exists_chart_edgeBox {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}
    (B : EdgeBox L F j) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ E3,
      φ '' (φ.source ∩ F) = φ.target ∩ {y | y 0 = 0 ∧ 0 ≤ y 1} ∧
      φ '' (φ.source ∩ range (L j)) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} ∧
      φ '' (φ.source ∩ L.carrier) = φ.target ∩ {y | y 0 = 0 ∧ y 1 = 0} ∧
      ∃ K ⊆ φ.target, IsCompact K ∧ Convex ℝ K ∧ (∃ y ∈ interior K, y 0 = 0 ∧ y 1 = 0) ∧
        B.surface \ φ.symm '' K = F \ φ.symm '' K ∧
        Nonempty (↥(B.surface ∩ φ.symm '' K) ≃ₜ CompactMoebiusBand) := by
  let v : E3 := vec 0 2 0
  let T : E3 ≃ₜ E3 := Homeomorph.addRight v
  let φ : OpenPartialHomeomorph E3 E3 := B.chart.symm.trans T.toOpenPartialHomeomorph
  let C : Set E3 := closedBall 0 8 ∩ {p | p 1 + |p 2| ≤ 4}
  have hT : ∀ y, T.symm y = y - v := fun y => (sub_eq_add_neg y v).symm
  have hsource : φ.source = B.chart.target := by simp [φ]
  have hmem : ∀ y, y ∈ φ.target ↔ y - v ∈ ball (0 : E3) 20 := fun y => by
    rw [← B.source_eq, ← hT]
    simp [φ]
  have hsymm : ∀ y ∈ φ.target, φ.symm y = B.map (y - v) := fun y hy => by
    rw [← B.eqOn _ ((hmem y).1 hy), ← hT]
    rfl
  have hCsub : C ⊆ ball 0 20 := fun p hp => closedBall_subset_ball (by norm_num) hp.1
  have hnear : nearPart ⊆ C := fun p hp =>
    ⟨mem_closedBall_zero_iff.2 (norm_lt_of_mem_nearPart hp).le, hp.2⟩
  have hTC : T '' C ⊆ φ.target := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hmem, ← hT, T.symm_apply_apply]
    exact hCsub hp
  have himage : φ.symm '' (T '' C) = B.map '' C := by
    rw [image_image]
    refine image_congr fun p hp => ?_
    rw [hsymm _ (hTC (mem_image_of_mem T hp)), ← hT, T.symm_apply_apply]
  refine ⟨φ, ?_, ?_, ?_, ?_, T '' C, hTC, ?_, ?_, ?_, ?_, ?_⟩
  · refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _
      ((contDiffGroupoid ∞ (𝓡 3)).trans ((contDiffGroupoid ∞ (𝓡 3)).symm B.mem_groupoid) ?_)
    exact Knot.toOpenPartialHomeomorph_mem_contDiffGroupoid T (contDiff_id.add contDiff_const)
      (contDiff_id.add contDiff_const)
  · rw [φ.image_source_inter_eq']
    ext y
    refine and_congr_right fun hy => ?_
    rw [mem_preimage, hsymm y hy, B.mem_iff _ ((hmem y).1 hy)]
    simp [halfPlane, v]
  · rw [φ.image_source_inter_eq']
    ext y
    refine and_congr_right fun hy => ?_
    rw [mem_preimage, hsymm y hy]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := (B.mem_carrier_iff _ ((hmem y).1 hy)).1 (mem_iUnion.2 ⟨j, h⟩)
      simpa [edgeLine, v] using this
    · have he : y - v = vec 0 (-2) (y 2) :=
        eq_vec_iff.2 ⟨by simp [v, h.1], by simp [v, h.2], by simp [v]⟩
      rw [he, ← B.apply_line _ (he ▸ (hmem y).1 hy)]
      exact ⟨_, rfl⟩
  · rw [φ.image_source_inter_eq']
    ext y
    refine and_congr_right fun hy => ?_
    rw [mem_preimage, hsymm y hy, B.mem_carrier_iff _ ((hmem y).1 hy)]
    simp [edgeLine, v]
  · have hc : IsClosed {p : E3 | p 1 + |p 2| ≤ 4} := isClosed_le (by fun_prop) continuous_const
    exact ((isCompact_closedBall 0 8).inter_right hc).image T.continuous
  · have hconv : Convex ℝ {p : E3 | p 1 + |p 2| ≤ 4} := by
      intro p hp q hq a b ha hb hab
      have h1 := abs_add_le (a * p 2) (b * q 2)
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
      rw [mem_ofPred_eq] at hp hq
      show a * p 1 + b * q 1 + |a * p 2 + b * q 2| ≤ 4
      nlinarith
    have := ((convex_closedBall (0 : E3) 8).inter hconv).translate v
    rwa [image_congr fun p _ => add_comm v p] at this
  · have hlt : ∀ {p : E3}, p ∈ {p : E3 | p 1 + |p 2| < 4} → p ∈ {p : E3 | p 1 + |p 2| ≤ 4} :=
      fun {p} hp => le_of_lt (show p 1 + |p 2| < 4 from hp)
    refine ⟨0, mem_interior.2 ⟨T '' (ball 0 8 ∩ {p | p 1 + |p 2| < 4}), ?_, ?_, ?_⟩, by simp⟩
    · exact image_mono (inter_subset_inter ball_subset_closedBall fun p hp => hlt hp)
    · exact T.isOpenMap _ (isOpen_ball.inter (isOpen_lt (by fun_prop) continuous_const))
    · refine ⟨-v, ⟨?_, by simp [v]; norm_num⟩, neg_add_cancel v⟩
      rw [mem_ball_zero_iff, norm_neg, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [v, vec_zero, vec_one, vec_two]
      norm_num
  · rw [himage, B.surface_eq_union]
    ext x
    refine and_congr_left fun hx => ⟨fun h => ?_, fun h => Or.inr ⟨h, ?_⟩⟩
    · exact (h.resolve_left fun h' => hx (image_mono hnear h')).1
    · rintro ⟨p, ⟨hp, hlt⟩, rfl⟩
      have hle : p 1 + |p 2| ≤ 4 := le_of_lt hlt
      refine hx (mem_image_of_mem _ ⟨mem_closedBall_zero_iff.2 ?_, hle⟩)
      by_contra h8
      exact absurd (le_add_abs_of_norm ((B.mem_iff p hp).1 h) (by linarith)) (not_le.2 hlt)
  · have hset : B.surface ∩ φ.symm '' (T '' C) = B.chart '' nearPart := by
      rw [himage, image_congr fun p hp => B.eqOn p (hCsub (hnear hp))]
      ext x
      constructor
      · rintro ⟨h, p, hp, rfl⟩
        exact ⟨p, ⟨(B.map_mem_surface_iff (hCsub hp)).1 h, hp.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(B.map_mem_surface_iff (hCsub (hnear hp))).2 hp.1, p, hnear hp, rfl⟩
    have hsub : nearPart ⊆ B.chart.source := B.source_eq ▸ hnear.trans hCsub
    exact nonempty_homeomorph_nearPart.map fun e =>
      (B.chart.homeomorphOfImageSubsetSource hsub hset.symm).symm.trans e

/-- The middle of the arc in the box is not on the link with the kink. -/
theorem exists_notMem_carrier_arcLink {n : ℕ} {L : Link (𝓡 3) E3 n} {F : Set E3} {j : Fin n}
    (B : EdgeBox L F j) : ∃ x ∈ range (L j), x ∉ (B.arcLink kink isModelArc_kink).carrier := by
  have hball : vec 0 (-2) 0 ∈ ball (0 : E3) 20 := line_mem_ball (by norm_num)
  refine ⟨B.map (vec 0 (-2) 0), ⟨_, B.apply_line 0 hball⟩, fun h => ?_⟩
  rw [B.carrier_arcLink] at h
  rcases h with ⟨p, ⟨hp, hedge⟩, he⟩ | h
  · obtain rfl := B.injOn_map hp hball he
    rcases hedge with ⟨h, -⟩ | ⟨h, -⟩
    · have := h.2.2.2
      norm_num at this
    · have := h.2.1
      rw [neckLevel, vec_zero, vec_one, vec_two, zero_div, neckTwist, Real.arctan_zero, sub_zero,
        twist_pi, Real.sin_pi_div_two] at this
      norm_num at this
  · exact h.2 (B.image_ball ▸ mem_image_of_mem _ hball)

/-- Some link of two components has a connected spanning surface. -/
theorem exists_isSpanningSurface_isConnected :
    ∃ (L : Link (𝓡 3) E3 2) (F : Set E3), L.IsSpanningSurface F ∧ IsConnected F := by
  have hA := Surface.isOfType_cylinder.of_homeomorph annulusHomeomorph.symm
  have hC : IsConnected planeAnnulus := isConnected_iff_connectedSpace.2 hA.connectedSpace
  exact ⟨annulusLink, planeAnnulus, ⟨isCompact_iff_compactSpace.2 hA.compactSpace,
    Link.component_inter_nonempty hC.isPreconnected
      (Link.subset_of_isSurfaceWithEdgeAt fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp)
      ⟨_, annulusLink.apply_mem_carrier 0 0⟩,
    fun p hp => isSurfaceAt_planeAnnulus hp, fun p hp => isSurfaceWithEdgeAt_planeAnnulus hp⟩, hC⟩

end

end Published3
