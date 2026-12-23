/-
Systems of arcs across the unit disc: pieces, skeleton maps and the simple case of matching.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Configurations
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingCells
import Canon.Lemmas.Topology.UnitIntervalKnots

/-!
# Matching systems of arcs

A system of arcs in a round disc is read in the complex unit disc.  Two systems with corresponding
crossings differ on the arcs by a map that is increasing on each, and when this map extends to the
disc a homeomorphism of the plane carries one system onto the other.

## Main definitions and results

* `FloerLinks.MovePlacement.IsUnitArcs`: systems of arcs in the complex unit disc.
* `FloerLinks.MovePlacement.exists_skeletonMap`: the map on the circle and the arcs.
* `FloerLinks.MovePlacement.exists_carries`: the homeomorphism from the map of the disc.
* `FloerLinks.MovePlacement.exists_homeomorph_simple`: arcs without crossings.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {a : ℕ} {c : ℝ × ℝ} {r r' : ℝ} {γ γ' : Fin a → ℝ → ℝ × ℝ} {α β : Fin a → ℝ → ℂ}
  {P : Set ((Fin a × ℝ) × Fin a × ℝ)} {π : Fin a → ℝ → ℝ}

/-! ### The unit disc -/

/-- The disc of radius `r` about `c` seen as the unit disc. -/
def unitChart (c : ℝ × ℝ) {r : ℝ} (hr : 0 < r) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun x := ((r⁻¹ : ℝ) : ℂ) * planeVector c x
  invFun z := (c.1 + r * z.re, c.2 + r * z.im)
  left_inv x := by
    ext <;> simp [planeVector, ← mul_assoc, mul_inv_cancel₀ hr.ne']
  right_inv z := by
    apply Complex.ext <;> simp [planeVector, ← mul_assoc, inv_mul_cancel₀ hr.ne']
  continuous_toFun := continuous_const.mul (continuous_planeVector c)
  continuous_invFun := by fun_prop

/-- The norm in the chart of the unit disc. -/
theorem norm_unitChart (c : ℝ × ℝ) (hr : 0 < r) (x : ℝ × ℝ) :
    ‖unitChart c hr x‖ = ‖planeVector c x‖ / r := by
  show ‖((r⁻¹ : ℝ) : ℂ) * planeVector c x‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  ring

/-- The chart takes the disc onto the closed unit disc. -/
theorem image_unitChart (c : ℝ × ℝ) (hr : 0 < r) :
    unitChart c hr '' roundDisc c r = closedBall 0 1 := by
  ext z
  rw [(unitChart c hr).image_eq_preimage_symm, mem_preimage, mem_roundDisc_iff hr.le,
    mem_closedBall_zero_iff]
  conv_rhs => rw [← (unitChart c hr).apply_symm_apply z, norm_unitChart, div_le_one hr]

/-- The velocity `v` in the chart. -/
def unitVelocity (r : ℝ) (v : ℝ × ℝ) : ℂ := ((r⁻¹ : ℝ) : ℂ) * ⟨v.1, v.2⟩

/-- The chart on a straight piece. -/
theorem unitChart_add_smul (c : ℝ × ℝ) (hr : 0 < r) (x v : ℝ × ℝ) (u : ℝ) :
    unitChart c hr (x + u • v) = unitChart c hr x + u • unitVelocity r v := by
  show ((r⁻¹ : ℝ) : ℂ) * planeVector c (x + u • v) =
    ((r⁻¹ : ℝ) : ℂ) * planeVector c x + u • unitVelocity r v
  apply Complex.ext <;> simp [planeVector, unitVelocity] <;> ring

/-- The determinant in the chart. -/
theorem im_unitVelocity (r : ℝ) (v w : ℝ × ℝ) :
    (unitVelocity r w * conj (unitVelocity r v)).im = r⁻¹ ^ 2 * GlFoam.det2 v w := by
  simp [unitVelocity, GlFoam.det2, Complex.mul_im, Complex.mul_re]
  ring

/-! ### Systems of arcs in the unit disc -/

/-- The branches at the pair `p` are straight with velocities `v` and `w`. -/
def IsUnitStraight (α : Fin a → ℝ → ℂ) (p : (Fin a × ℝ) × Fin a × ℝ) (v w : ℂ) : Prop :=
  ∀ᶠ u in 𝓝 (0 : ℝ), α p.1.1 (p.1.2 + u) = α p.1.1 p.1.2 + u • v ∧
    α p.2.1 (p.2.2 + u) = α p.2.1 p.2.2 + u • w

/-- The arcs run across the unit disc and their multiple points are the pairs of `P`, where they
cross straight. -/
structure IsUnitArcs (α : Fin a → ℝ → ℂ) (P : Set ((Fin a × ℝ) × Fin a × ℝ)) : Prop where
  /-- The arcs are continuous. -/
  continuousOn : ∀ i, ContinuousOn (α i) (Icc 0 1)
  /-- They end on the circle. -/
  norm_ends : ∀ i, ‖α i 0‖ = 1 ∧ ‖α i 1‖ = 1
  /-- They run inside. -/
  norm_lt : ∀ i, ∀ u ∈ Ioo (0 : ℝ) 1, ‖α i u‖ < 1
  /-- They meet at the pairs alone. -/
  meet : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s = α j t → (i, s) ≠ (j, t) →
    ((i, s), j, t) ∈ P ∨ ((j, t), i, s) ∈ P
  /-- The pairs are multiple points. -/
  mem : ∀ p ∈ P, p.1.2 ∈ Ioo (0 : ℝ) 1 ∧ p.2.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 ≠ p.2 ∧
    α p.1.1 p.1.2 = α p.2.1 p.2.2
  /-- They cross straight there. -/
  cross : ∀ p ∈ P, ∃ v w, IsUnitStraight α p v w ∧ (w * conj v).im ≠ 0

/-- A system of arcs in a round disc, in the chart of the unit disc. -/
theorem IsArcs.unitArcs (h : IsArcs c r γ P) :
    IsUnitArcs (fun i u => unitChart c h.pos (γ i u)) P where
  continuousOn i := (unitChart c h.pos).continuous.comp_continuousOn (h.continuousOn i)
  norm_ends i := by
    simp only [norm_unitChart, (h.norm_ends i).1, (h.norm_ends i).2, div_self h.pos.ne', and_self]
  norm_lt i u hu := by
    rw [norm_unitChart, div_lt_one h.pos]
    exact h.norm_lt i u hu
  meet i j s hs t ht he := h.meet i j s hs t ht ((unitChart c h.pos).injective he)
  mem p hp :=
    ⟨(h.mem p hp).1, (h.mem p hp).2.1, (h.mem p hp).2.2.1, congrArg _ (h.mem p hp).2.2.2⟩
  cross p hp := by
    obtain ⟨v, w, ⟨δ, hδ, hvw⟩, hd⟩ := h.cross p hp
    refine ⟨unitVelocity r v, unitVelocity r w, ?_, ?_⟩
    · filter_upwards [closedBall_mem_nhds (0 : ℝ) hδ] with u hu
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hu
      obtain ⟨h₁, h₂⟩ := hvw u hu
      exact ⟨by rw [h₁, unitChart_add_smul], by rw [h₂, unitChart_add_smul]⟩
    · rw [im_unitVelocity]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h.pos.ne')) hd

namespace IsUnitArcs

variable {i j : Fin a} {s t u v : ℝ}

/-- An arc is in the closed disc. -/
theorem norm_le (h : IsUnitArcs α P) (i : Fin a) (hu : u ∈ Icc (0 : ℝ) 1) : ‖α i u‖ ≤ 1 := by
  rcases hu.1.eq_or_lt with rfl | h0
  · exact (h.norm_ends i).1.le
  rcases hu.2.eq_or_lt with rfl | h1
  · exact (h.norm_ends i).2.le
  exact (h.norm_lt i u ⟨h0, h1⟩).le

/-- The points of an arc on the circle are its ends. -/
theorem eq_zero_or_one (h : IsUnitArcs α P) (hu : u ∈ Icc (0 : ℝ) 1) (hn : ‖α i u‖ = 1) :
    u = 0 ∨ u = 1 := by
  rcases hu.1.eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  rcases hu.2.eq_or_lt with h1 | h1
  · exact Or.inr h1
  exact absurd hn (h.norm_lt i u ⟨h0, h1⟩).ne

/-- An end is no multiple point. -/
theorem eq_of_end (h : IsUnitArcs α P) (hs : s = 0 ∨ s = 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : α i s = α j t) : i = j ∧ s = t := by
  by_contra hne
  have hs' : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  rcases h.meet i j s hs' t ht he (fun e => hne ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩) with
    hp | hp
  · obtain ⟨⟨h0, h1⟩, -⟩ := h.mem _ hp
    rcases hs with rfl | rfl <;> simp at h0 h1
  · obtain ⟨-, ⟨h0, h1⟩, -⟩ := h.mem _ hp
    rcases hs with rfl | rfl <;> simp at h0 h1

/-- An arc without a pair of its own is simple. -/
theorem injOn (h : IsUnitArcs α P) (hi : ∀ p ∈ P, p.1.1 = i → p.2.1 ≠ i) :
    InjOn (α i) (Icc 0 1) := by
  intro s hs t ht he
  by_contra hne
  rcases h.meet i i s hs t ht he (fun e => hne (congrArg Prod.snd e)) with hp | hp
  · exact hi _ hp rfl rfl
  · exact hi _ hp rfl rfl

/-- An open piece of an arc lies inside the circle. -/
theorem image_Ioo_subset (h : IsUnitArcs α P) (i : Fin a) (hu : 0 ≤ u) (hv : v ≤ 1) :
    α i '' Ioo u v ⊆ inside (sphere (0 : ℂ) 1) := by
  rw [inside_sphere one_pos]
  rintro _ ⟨x, hx, rfl⟩
  exact mem_ball_zero_iff.2 (h.norm_lt i x ⟨hu.trans_lt hx.1, hx.2.trans_le hv⟩)

/-- A simple arc is a crosscut whose rim arcs are the sides of its chord. -/
theorem isCut (h : IsUnitArcs α P) (hinj : InjOn (α i) (Icc 0 1)) :
    IsCut (sphere 0 1) (leftRim (α i 0) (α i 1)) (leftRim (α i 1) (α i 0)) (α i '' Icc 0 1)
      (α i 0) (α i 1) := by
  refine isCut_leftRim ⟨α i, h.continuousOn i, hinj, rfl, rfl, rfl⟩ (h.norm_ends i).1
    (h.norm_ends i).2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rcases (h.norm_le i hx).lt_or_eq with hl | hl
  · exact Or.inl (mem_ball_zero_iff.2 hl)
  · rcases h.eq_zero_or_one hx hl with rfl | rfl
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]

/-- Near an inner point a simple arc that is straight there lies on a line. -/
theorem eventually_on_line (h : IsUnitArcs α P) (hinj : InjOn (α i) (Icc 0 1))
    (hs : s ∈ Icc (0 : ℝ) 1) {z v : ℂ} (hz : α i s = z)
    (hv : ∀ᶠ x in 𝓝 (0 : ℝ), α i (s + x) = α i s + x • v) :
    ∀ᶠ y in 𝓝 z, y ∈ α i '' Icc 0 1 → chordSide z (z + v) y = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hv
  have hK : IsCompact (Icc (0 : ℝ) 1 \ ball s δ) := isCompact_Icc.diff isOpen_ball
  have hnot : z ∉ α i '' (Icc (0 : ℝ) 1 \ ball s δ) := by
    rintro ⟨x, ⟨hx, hxs⟩, hxz⟩
    exact hxs (hinj hx hs (hxz.trans hz.symm) ▸ mem_ball_self hδ)
  filter_upwards [((hK.image_of_continuousOn
    ((h.continuousOn i).mono sdiff_subset)).isClosed.isOpen_compl).mem_nhds hnot] with y hy
  rintro ⟨x, hx, rfl⟩
  by_cases hxs : x ∈ ball s δ
  · have := hball (y := x - s) (by simpa [Real.dist_eq] using mem_ball.1 hxs)
    rw [add_sub_cancel, hz] at this
    rw [this]
    simp only [chordSide, add_sub_cancel_left, Complex.real_smul, mul_assoc,
      Complex.im_ofReal_mul, Complex.mul_conj, Complex.ofReal_im, mul_zero]
  · exact absurd (mem_image_of_mem (α i) 
      (show x ∈ Icc (0 : ℝ) 1 \ ball s δ from ⟨hx, hxs⟩)) hy

/-- **The side of an end piece.**  A piece of an arc off a simple arc `i` that ends on the circle,
on the first rim arc, lies in the first cell. -/
theorem end_piece (h : IsUnitArcs α P) {J₁ J₂ : Set ℂ}
    (hc : IsCut (sphere 0 1) J₁ J₂ (α i '' Icc 0 1) (α i 0) (α i 1)) (hji : j ≠ i) {e x : ℝ}
    (he : e = 0 ∨ e = 1) (hx : x ∈ Icc (0 : ℝ) 1) (hex : e ≠ x)
    (hjinj : InjOn (α j) (Icc 0 1)) (hfree : ∀ y ∈ uIoo e x, α j y ∉ α i '' Icc 0 1)
    (hJ : α j e ∈ J₁) : α j '' uIoo e x ⊆ inside (J₁ ∪ α i '' Icc 0 1) := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have hsub : uIcc e x ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc he' hx
  have hmm : min e x < max e x := min_lt_max.2 hex
  have harc : IsArc (α j '' uIcc e x) (α j (min e x)) (α j (max e x)) :=
    IsArc.of_Icc hmm ((h.continuousOn j).mono hsub) (hjinj.mono hsub)
  refine (subset_inside_or hc (isPreconnected_Ioo.image _ ((h.continuousOn j).mono
    (Ioo_subset_Icc_self.trans hsub)))
    (h.image_Ioo_subset j (le_min he'.1 hx.1) (max_le he'.2 hx.2))
    (disjoint_left.2 (by rintro _ ⟨y, hy, rfl⟩ hA; exact hfree y hy hA))).resolve_right fun h₂ => ?_
  have hdiff : α j '' uIcc e x \ {α j (min e x), α j (max e x)} = α j '' uIoo e x := by
    rw [← image_pair, ← (hjinj.mono hsub).image_sdiff_subset
      (show ({min e x, max e x} : Set ℝ) ⊆ uIcc e x from
        insert_subset (left_mem_Icc.2 hmm.le) (singleton_subset_iff.2 (right_mem_Icc.2 hmm.le)))]
    exact congrArg _ Icc_sdiff_both
  have hcell : α j e ∈ cell (J₂ ∪ α i '' Icc 0 1) := by
    rw [hc.isJordanCurve_right.cell_eq_closure]
    refine closure_mono (hdiff.subset.trans h₂) ?_
    rcases le_total e x with hle | hle
    · rw [min_eq_left hle, max_eq_right hle] at harc ⊢
      exact harc.left_mem_closure_diff
    · rw [min_eq_right hle, max_eq_left hle] at harc ⊢
      exact harc.right_mem_closure_diff
  have hsph : α j e ∈ sphere (0 : ℂ) 1 := hc.left_subset hJ
  rcases hcell with hi | hi | hi
  · exact disjoint_left.1 (Jordan.disjoint_inside _) (hc.inside_right_subset hi) hsph
  · rcases (hc.inter_eq ▸ (⟨hJ, hi⟩ : α j e ∈ J₁ ∩ J₂) : α j e ∈ ({α i 0, α i 1} : Set ℂ)) with
      h' | h'
    · exact hji (h.eq_of_end he (left_mem_Icc.2 zero_le_one) h').1
    · exact hji (h.eq_of_end he (right_mem_Icc.2 zero_le_one) h').1
  · obtain ⟨y, hy, hy'⟩ := hi
    exact hji (h.eq_of_end he hy hy'.symm).1

/-- An end of an arc other than `i` on the circle is on the first rim arc when the piece at it
runs in the first cell. -/
theorem end_mem (h : IsUnitArcs α P) {J₁ J₂ : Set ℂ}
    (hc : IsCut (sphere 0 1) J₁ J₂ (α i '' Icc 0 1) (α i 0) (α i 1)) (hji : j ≠ i) {e x : ℝ}
    (he : e = 0 ∨ e = 1) (hx : x ∈ Icc (0 : ℝ) 1) (hex : e ≠ x)
    (hjinj : InjOn (α j) (Icc 0 1)) (hfree : ∀ y ∈ uIoo e x, α j y ∉ α i '' Icc 0 1)
    (hin : α j '' uIoo e x ⊆ inside (J₁ ∪ α i '' Icc 0 1)) : α j e ∈ J₁ := by
  have hsph : α j e ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
    (by rcases he with rfl | rfl; exacts [(h.norm_ends j).1, (h.norm_ends j).2])
  rcases (hc.union_eq.symm ▸ hsph : α j e ∈ J₁ ∪ J₂) with h' | h'
  · exact h'
  · have h₂ := h.end_piece hc.symm hji he hx hex hjinj hfree h'
    obtain ⟨y, hy⟩ : (uIoo e x).Nonempty := nonempty_Ioo.2 (min_lt_max.2 hex)
    exact absurd (hin (mem_image_of_mem _ hy))
      (disjoint_right.1 hc.disjoint_inside (h₂ (mem_image_of_mem _ hy)))

end IsUnitArcs

/-! ### The skeleton map and the homeomorphism -/

/-- A homeomorphism of the plane that keeps the closed unit disc keeps the circle. -/
theorem image_sphere_of_image_closedBall {T : ℂ ≃ₜ ℂ}
    (hT : T '' closedBall 0 1 = closedBall 0 1) : T '' sphere (0 : ℂ) 1 = sphere 0 1 := by
  rw [← frontier_closedBall (0 : ℂ) one_ne_zero, T.image_frontier, hT]

/-- **The skeleton map.**  Increasing changes of parameters that carry the pairs of one system
onto those of another with the same ends, up to a homeomorphism of the disc, give a map of the
circle and the arcs. -/
theorem exists_skeletonMap {P' : Set ((Fin a × ℝ) × Fin a × ℝ)} (h : IsUnitArcs α P)
    (h' : IsUnitArcs β P') {T : ℂ ≃ₜ ℂ} (hT : T '' closedBall 0 1 = closedBall 0 1)
    (hends : ∀ i, T (α i 0) = β i 0 ∧ T (α i 1) = β i 1)
    (hπ : ∀ i, ContinuousOn (π i) (Icc 0 1) ∧ StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧
      π i 1 = 1)
    (hP : P' = (fun p => ((p.1.1, π p.1.1 p.1.2), p.2.1, π p.2.1 p.2.2)) '' P) :
    ∃ F : ℂ → ℂ, ContinuousOn F (sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1) ∧
      InjOn F (sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1) ∧ EqOn F T (sphere 0 1) ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F (α i s) = β i (π i s) := by
  have hmaps : ∀ i, MapsTo (π i) (Icc 0 1) (Icc 0 1) := fun i x hx => by
    constructor
    · exact (hπ i).2.2.1.symm.le.trans
        ((hπ i).2.1.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1)
    · exact ((hπ i).2.1.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2).trans (hπ i).2.2.2.le
  have hTs := image_sphere_of_image_closedBall hT
  have himg : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, ‖T (α i x)‖ = 1 → x = 0 ∨ x = 1 := fun i x hx hn => by
    refine h.eq_zero_or_one (i := i) hx (mem_sphere_zero_iff_norm.1 ?_)
    rw [← T.injective.mem_set_image, hTs]
    exact mem_sphere_zero_iff_norm.2 hn
  obtain ⟨F, hFc, hFi, hFid, hF⟩ := exists_map_of_coincidence (S := sphere 0 1)
    (α := fun i x => T (α i x)) (β := fun i x => β i (π i x))
    (fun i => T.continuous.comp_continuousOn (h.continuousOn i))
    (fun i => (h'.continuousOn i).comp (hπ i).1 (hmaps i)) isClosed_sphere
    (fun i j s hs t ht => by
      simp only [T.injective.eq_iff]
      constructor <;> intro he
      · by_cases hne : (i, s) = (j, t)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hne; rfl
        rcases h.meet i j s hs t ht he hne with hp | hp
        · exact (h'.mem ((i, π i s), j, π j t) (hP ▸ ⟨_, hp, rfl⟩)).2.2.2
        · exact (h'.mem ((j, π j t), i, π i s) (hP ▸ ⟨_, hp, rfl⟩)).2.2.2.symm
      · by_cases hne : (i, π i s) = (j, π j t)
        · obtain ⟨rfl, hst⟩ := Prod.mk.injEq .. ▸ hne
          rw [(hπ i).2.1.injOn hs ht hst]
        have back : ∀ i j s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
            ((i, π i s), j, π j t) ∈ P' → α i s = α j t := by
          intro i j s t hs ht hp
          rw [hP] at hp
          obtain ⟨⟨⟨i', s'⟩, j', t'⟩, hp, hpe⟩ := hp
          simp only [Prod.mk.injEq] at hpe
          obtain ⟨⟨rfl, hse⟩, rfl, hte⟩ := hpe
          obtain ⟨hs', ht', -, he'⟩ := h.mem _ hp
          rw [← (hπ i').2.1.injOn (Ioo_subset_Icc_self hs') hs hse,
            ← (hπ j').2.1.injOn (Ioo_subset_Icc_self ht') ht hte]
          exact he'
        rcases h'.meet i j _ (hmaps i hs) _ (hmaps j ht) he hne with hp | hp
        exacts [back i j s t hs ht hp, (back j i t s ht hs hp).symm])
    (fun i s hs hor => by
      have hcase : s = 0 ∨ s = 1 := by
        rcases hor with h1 | h1
        · exact himg i s hs (mem_sphere_zero_iff_norm.1 h1)
        · rcases h'.eq_zero_or_one (hmaps i hs) (mem_sphere_zero_iff_norm.1 h1) with h0 | h0
          · exact Or.inl ((hπ i).2.1.injOn hs (left_mem_Icc.2 zero_le_one)
              (h0.trans (hπ i).2.2.1.symm))
          · exact Or.inr ((hπ i).2.1.injOn hs (right_mem_Icc.2 zero_le_one)
              (h0.trans (hπ i).2.2.2.symm))
      rcases hcase with rfl | rfl
      · simp only [(hπ i).2.2.1, (hends i).1]
      · simp only [(hπ i).2.2.2, (hends i).2])
  have hW : ∀ x ∈ sphere (0 : ℂ) 1 ∪ ⋃ i, α i '' Icc 0 1,
      T x ∈ sphere (0 : ℂ) 1 ∪ ⋃ i, (fun y => T (α i y)) '' Icc 0 1 := by
    rintro x (hx | hx)
    · exact Or.inl (hTs ▸ mem_image_of_mem T hx)
    · obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr (mem_iUnion.2 ⟨i, y, hy, rfl⟩)
  exact ⟨F ∘ T, hFc.comp T.continuous.continuousOn hW,
    fun x hx y hy he => T.injective (hFi (hW x hx) (hW y hy) he),
    fun x hx => hFid (hTs ▸ mem_image_of_mem T hx), fun i s hs => hF i s hs⟩

/-- The changes of parameters take a closed piece onto a closed piece. -/
theorem image_piece {f g : ℝ → ℂ} {F : ℂ → ℂ} {p : ℝ → ℝ} (hp : ContinuousOn p (Icc 0 1))
    (hm : StrictMonoOn p (Icc 0 1)) (hF : ∀ s ∈ Icc (0 : ℝ) 1, F (f s) = g (p s)) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    F '' (f '' Icc u v) = g '' Icc (p u) (p v) := by
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hv
  rw [image_image, image_congr fun x hx => hF x (hsub hx), ← image_image g,
    (hp.mono hsub).image_Icc_of_monotoneOn huv (hm.mono hsub).monotoneOn]

/-- The changes of parameters take an open piece onto an open piece. -/
theorem image_piece_open {f g : ℝ → ℂ} {F : ℂ → ℂ} {p : ℝ → ℝ}
    (hm : StrictMonoOn p (Icc 0 1)) (hF : ∀ s ∈ Icc (0 : ℝ) 1, F (f s) = g (p s)) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    F '' (f '' Ioo u v) ⊆ g '' Ioo (p u) (p v) := by
  have hsub : Icc u v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hu hv
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hx' : x ∈ Icc u v := Ioo_subset_Icc_self hx
  exact ⟨p x, ⟨hm (hsub (left_mem_Icc.2 huv)) (hsub hx') hx.1,
    hm (hsub hx') (hsub (right_mem_Icc.2 huv)) hx.2⟩, (hF x (hsub hx')).symm⟩

/-- An increasing change of parameters with given values at given inner points in the same
order. -/
theorem exists_reparam {ι : Type*} [Finite ι] {p q : ι → ℝ} (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hpq : ∀ i j, p i < p j → q i < q j)
    (heq : ∀ i j, p i = p j → q i = q j) :
    ∃ φ : ℝ → ℝ, (ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1) ∧
      ∀ i, φ (p i) = q i := by
  obtain ⟨φ, hc, hm, h0, h1, hv⟩ := Knots.exists_strictMonoOn_unitInterval hp hq hpq heq
  exact ⟨φ, ⟨hc.continuousOn, hm, h0, h1⟩, hv⟩

/-- A map of the closed disc onto itself that continues a homeomorphism `T` of the circle is
`T` followed by a homeomorphism of the plane that fixes the outside. -/
theorem exists_homeomorph_after {T : ℂ ≃ₜ ℂ} (hT : T '' closedBall 0 1 = closedBall 0 1)
    {H : ℂ → ℂ} (hc : ContinuousOn H (cell (sphere (0 : ℂ) 1)))
    (hi : InjOn H (cell (sphere (0 : ℂ) 1)))
    (him : H '' cell (sphere (0 : ℂ) 1) = cell (sphere (0 : ℂ) 1))
    (hs : EqOn H T (sphere 0 1)) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → G z = z) ∧
      EqOn (G ∘ T) H (closedBall 0 1) := by
  have hcell : cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [cell, inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hc hi him
  have hsymm : MapsTo T.symm (closedBall 0 1) (closedBall 0 1) := fun x hx => by
    rw [← hT] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rwa [T.symm_apply_apply]
  obtain ⟨G, hG, hGH⟩ := exists_homeomorph_of_cell (H := H ∘ T.symm)
    (by rw [hcell]; exact hc.comp T.symm.continuous.continuousOn hsymm)
    (by rw [hcell]; exact hi.comp T.symm.injective.injOn hsymm)
    (by
      rw [hcell, image_comp]
      conv_lhs => rw [← hT, ← image_comp _ T, Homeomorph.symm_comp_self, image_id, him])
    (fun x hx => by
      have hx' : T.symm x ∈ sphere (0 : ℂ) 1 := by
        rw [← image_sphere_of_image_closedBall hT] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rwa [T.symm_apply_apply]
      simp only [Function.comp_apply, id]
      rw [hs hx', T.apply_symm_apply])
  refine ⟨G, hG, fun x hx => ?_⟩
  have hTx : T x ∈ cell (sphere (0 : ℂ) 1) := hcell.symm ▸ hT ▸ mem_image_of_mem T hx
  simp only [Function.comp_apply]
  rw [hGH hTx, Function.comp_apply, T.symm_apply_apply]

/-- **Carrying out.**  When the skeleton map extends over the disc, a homeomorphism of the plane
that fixes the outside carries one system onto the other. -/
theorem exists_carries (hγ : IsArcs c r γ P) {hr : 0 < r'} {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hdisc : T '' roundDisc c r = roundDisc c r') {F H : ℂ → ℂ}
    (hπ : ∀ i, ContinuousOn (π i) (Icc 0 1) ∧ StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧
      π i 1 = 1)
    (hFs : EqOn F ((unitChart c hγ.pos).symm.trans (T.trans (unitChart c hr))) (sphere 0 1))
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      F (unitChart c hγ.pos (γ i s)) = unitChart c hr (γ' i (π i s)))
    (hHc : ContinuousOn H (cell (sphere (0 : ℂ) 1))) (hHi : InjOn H (cell (sphere (0 : ℂ) 1)))
    (hHimg : H '' cell (sphere (0 : ℂ) 1) = cell (sphere (0 : ℂ) 1))
    (hHF : EqOn H F (sphere 0 1 ∪ ⋃ i, (fun u => unitChart c hγ.pos (γ i u)) '' Icc 0 1)) :
    ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, r' ≤ ‖planeVector c x‖ → k x = x) ∧
      CarriesArcs (k ∘ T) γ γ' := by
  set T' := (unitChart c hγ.pos).symm.trans (T.trans (unitChart c hr))
  have hT' : T' '' closedBall 0 1 = closedBall 0 1 := by
    have e : ⇑T' = unitChart c hr ∘ T ∘ (unitChart c hγ.pos).symm := rfl
    rw [e, image_comp, image_comp]
    conv_lhs => rw [← image_unitChart c hγ.pos, ← image_comp _ (unitChart c hγ.pos),
      Homeomorph.symm_comp_self, image_id, hdisc, image_unitChart]
  obtain ⟨G, hG, hGH⟩ := exists_homeomorph_after hT' hHc hHi hHimg
    fun x hx => (hHF (Or.inl hx)).trans (hFs hx)
  refine ⟨((unitChart c hr).trans G).trans (unitChart c hr).symm, fun x hx => ?_, fun i => ?_⟩
  · have : unitChart c hr x ∉ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_unitChart, not_lt, one_le_div hr]
      exact hx
    simp [Homeomorph.trans_apply, hG _ this]
  · refine ⟨π i, (hπ i).1, (hπ i).2.1, (hπ i).2.2.1, (hπ i).2.2.2, fun u hu => ?_⟩
    have hmem : unitChart c hγ.pos (γ i u) ∈ closedBall (0 : ℂ) 1 :=
      mem_closedBall_zero_iff.2 (hγ.unitArcs.norm_le i hu)
    have hTu : T' (unitChart c hγ.pos (γ i u)) = unitChart c hr (T (γ i u)) := by
      simp [T', Homeomorph.trans_apply]
    have hG' : G (unitChart c hr (T (γ i u))) = unitChart c hr (γ' i (π i u)) := by
      rw [← hTu, ← Function.comp_apply (f := G), hGH hmem,
        hHF (Or.inr (mem_iUnion.2 ⟨i, u, hu, rfl⟩)), hF i u hu]
    simp [Homeomorph.trans_apply, hG']

/-- **Arcs without crossings** are carried onto any others with corresponding ends. -/
theorem exists_homeomorph_simple {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hγ : IsArcs c r γ ∅) (hγ' : IsArcs c r' γ' ∅)
    (hdisc : T '' roundDisc c r = roundDisc c r')
    (hends : ∀ i, T (γ i 0) = γ' i 0 ∧ T (γ i 1) = γ' i 1) :
    ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, r' ≤ ‖planeVector c x‖ → k x = x) ∧
      CarriesArcs (k ∘ T) γ γ' := by
  set u₁ := unitChart c hγ.pos
  set u₂ := unitChart c hγ'.pos
  set T' := u₁.symm.trans (T.trans u₂)
  have hπ : ∀ _ : Fin a, ContinuousOn (id : ℝ → ℝ) (Icc 0 1) ∧ StrictMonoOn (id : ℝ → ℝ) (Icc 0 1) ∧
      id (0 : ℝ) = 0 ∧ id (1 : ℝ) = 1 := fun _ => ⟨continuousOn_id, strictMonoOn_id, rfl, rfl⟩
  have hT' : T' '' closedBall 0 1 = closedBall 0 1 := by
    have e : ⇑T' = u₂ ∘ T ∘ u₁.symm := rfl
    rw [e, image_comp, image_comp]
    conv_lhs => rw [← image_unitChart c hγ.pos, ← image_comp _ u₁, Homeomorph.symm_comp_self,
      image_id, hdisc, image_unitChart]
  obtain ⟨F, hFc, hFi, hFs, hF⟩ := exists_skeletonMap (π := fun _ => id) hγ.unitArcs hγ'.unitArcs
    hT' (fun i => by simp [T', u₁, Homeomorph.trans_apply, (hends i).1, (hends i).2, u₂]) hπ
    (by simp)
  have hdiff : ∀ i, (fun x => u₁ (γ i x)) '' Icc 0 1 \ {u₁ (γ i 0), u₁ (γ i 1)} =
      (fun x => u₁ (γ i x)) '' Ioo 0 1 :=
    fun i => image_Icc_diff_pair (hγ.unitArcs.injOn (by simp))
  have hfam : IsPieceFamily F (sphere 0 1 ∪ ⋃ i, (fun x => u₁ (γ i x)) '' Icc 0 1)
      (sphere 0 1) (sphere 0 1) Finset.univ (fun i => (fun x => u₁ (γ i x)) '' Icc 0 1)
      (fun i => u₁ (γ i 0)) fun i => u₁ (γ i 1) := by
    refine ⟨fun i _ => ⟨_, hγ.unitArcs.continuousOn i, hγ.unitArcs.injOn (by simp), rfl, rfl, rfl⟩,
      fun i _ => subset_union_of_subset_right
        (subset_iUnion (fun j => (fun x => u₁ (γ j x)) '' Icc 0 1) i) _,
      fun i _ => ⟨mem_sphere_zero_iff_norm.2 (hγ.unitArcs.norm_ends i).1,
        mem_sphere_zero_iff_norm.2 (hγ.unitArcs.norm_ends i).2⟩,
      fun i _ => (hdiff i).subset.trans (hγ.unitArcs.image_Ioo_subset i le_rfl le_rfl),
      fun i _ => ?_, fun i _ j _ hij => disjoint_left.2 ?_⟩
    · rw [hdiff i]
      exact (image_piece_open (p := id) strictMonoOn_id (hF i) le_rfl zero_le_one
        le_rfl).trans (hγ'.unitArcs.image_Ioo_subset i le_rfl le_rfl)
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
      rcases hγ.unitArcs.meet j i y hy x hx he (fun e => hij (congrArg Prod.fst e).symm) with
        hp | hp <;> simp at hp
  have himg : F '' sphere 0 1 = sphere 0 1 := by
    rw [hFs.image_eq, image_sphere_of_image_closedBall hT']
  obtain ⟨H, hHc, hHi, hHimg, hHs, hHK⟩ := hfam.exists_homeomorph_cell
    (isJordanCurve_sphere one_pos) (isJordanCurve_sphere one_pos) hFc hFi subset_union_left himg
  refine exists_carries hγ (π := fun _ => id) hdisc hπ hFs hF hHc hHi hHimg ?_
  rintro z (hz | hz)
  · exact hHs hz
  · obtain ⟨i, hz⟩ := mem_iUnion.1 hz
    exact hHK i (Finset.mem_univ i) hz

end FloerLinks.MovePlacement

end
