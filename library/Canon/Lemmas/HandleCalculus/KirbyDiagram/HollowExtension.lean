/-
A map to the circle of the boundary of a hollow ball extends over it.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.CircleLift
import Mathlib.Topology.TietzeExtension

/-!
# Maps to the circle extend over hollow balls

* `HandleCalculus.exists_extension_hollowBall`: a map to the circle of the boundary of a hollow ball
  extends over the hollow ball.  Divided by its values on the section over the disc with holes it
  lifts to the line on each fibre, an arc or a disc, so on the boundary; the lift extends.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Kirby

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The circles round the holes. -/
private abbrev rims (S : Set ℂ) (ε : ℝ) : Set ℂ :=
  {w | w ∈ hollowDisc S ε ∧ ∃ a ∈ S, ‖w - a‖ = ε}

variable {S : Set ℂ} {ε : ℝ}

/-- The disc with holes is compact. -/
private theorem isCompact_hollowDisc (S : Set ℂ) (ε : ℝ) : IsCompact (hollowDisc S ε) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_
    fun w hw => mem_closedBall_zero_iff.2 hw.1
  have : hollowDisc S ε = closedBall 0 1 ∩ ⋂ a ∈ S, {w | ε ≤ ‖w - a‖} := by
    ext w; simp [hollowDisc]
  rw [this]
  exact isClosed_closedBall.inter (isClosed_biInter fun a _ =>
    isClosed_le continuous_const (continuous_id.sub continuous_const).norm)

/-- The rims are compact. -/
private theorem isCompact_rims (hS : IsDotConfiguration S ε) : IsCompact (rims S ε) := by
  refine (isCompact_hollowDisc S ε).of_isClosed_subset ?_ fun w hw => hw.1
  have : rims S ε = hollowDisc S ε ∩ ⋃ a ∈ S, {w | ‖w - a‖ = ε} := by
    ext w; simp [rims]
  rw [this]
  exact (isCompact_hollowDisc S ε).isClosed.inter (hS.1.isClosed_biUnion fun a _ =>
    isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)

/-- The rims lie inside the open disc. -/
private theorem norm_lt_one_of_mem_rims (hS : IsDotConfiguration S ε) {w : ℂ}
    (hw : w ∈ rims S ε) : ‖w‖ < 1 := by
  obtain ⟨-, a, ha, h⟩ := hw
  have := norm_add_le (w - a) a
  rw [sub_add_cancel, h] at this
  linarith [hS.2.2.1 a ha]

/-- A point over the disc with holes is in the hollow ball. -/
private theorem overDisc_mem_hollowBall {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : w ∈ hollowDisc S ε) :
    overDisc (z, w) ∈ hollowBall S ε :=
  (hollowBall_eq_image S ε).symm.subset ⟨_, ⟨mem_closedBall_zero_iff.2 hz, hw⟩, rfl⟩

/-- The point at time `θ` of the circle over `w`. -/
private def arc (S : Set ℂ) (ε : ℝ) :
    C(unitInterval × hollowDisc S ε, hollowSphere S ε) :=
  ⟨fun q => ⟨overDisc ((Circle.exp (2 * Real.pi * q.1) : ℂ), q.2),
      overDisc_mem_hollowBall (Circle.norm_coe _).le q.2.2, Or.inl (by
        have h := sq_norm_overDisc (Circle.exp (2 * Real.pi * q.1) : ℂ) q.2.2.1
        rw [Circle.norm_coe] at h
        nlinarith [norm_nonneg (overDisc ((Circle.exp (2 * Real.pi * q.1) : ℂ), (q.2 : ℂ)))])⟩,
    (continuous_overDisc.comp ((continuous_subtype_val.comp
      (Circle.exp.continuous.comp (by fun_prop))).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- The point of the disc over the point `w` of a rim. -/
private def rimDisc (S : Set ℂ) (ε : ℝ) :
    C(closedBall (0 : ℂ) 1 × rims S ε, hollowSphere S ε) :=
  ⟨fun q => ⟨overDisc ((q.1 : ℂ), q.2),
      overDisc_mem_hollowBall (mem_closedBall_zero_iff.1 q.1.2) q.2.2.1, Or.inr q.2.2.2⟩,
    (continuous_overDisc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩

/-- Lifts on the circles: zero at time `0` and `1`, and on the degenerate circles. -/
private theorem exists_lift_arc (hS : IsDotConfiguration S ε) (u : C(hollowSphere S ε, Circle))
    (hu : ∀ w, w ∈ hollowDisc S ε → ∀ y : hollowSphere S ε, y.1 = overDisc (1, w) → u y = 1) :
    ∃ Γ : C(unitInterval × hollowDisc S ε, ℝ), (∀ q, Circle.exp (Γ q) = u (arc S ε q)) ∧
      (∀ w, Γ (0, w) = 0) ∧ (∀ w, Γ (1, w) = 0) ∧
        ∀ w : hollowDisc S ε, ‖(w : ℂ)‖ = 1 → ∀ θ, Γ (θ, w) = 0 := by
  have hu0 : ∀ w, u (arc S ε (0, w)) = 1 := fun w => hu w w.2 _ (by simp [arc])
  obtain ⟨Γ, hΓ, hfix⟩ := exists_lift_of_contraction
    (⟨fun q => (q.1 * q.2.1, q.2.2), by fun_prop⟩ :
      C(unitInterval × (unitInterval × hollowDisc S ε), _))
    (u.comp (arc S ε)) (fun q => by simp) (ContinuousMap.const _ 0)
    (fun q => by simp [hu0 q.2])
  have h0 : ∀ w, Γ (0, w) = 0 := fun w => hfix _ fun s => by simp
  have hrim : ∀ w : hollowDisc S ε, ‖(w : ℂ)‖ = 1 → ∀ θ, Γ (θ, w) = 0 := fun w hw θ => by
    refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun θ => Γ (θ, w))
      (g₂ := fun _ => 0) (by fun_prop) continuous_const (funext fun θ => ?_) 0 (h0 w)) θ
    show Circle.exp (Γ (θ, w)) = Circle.exp 0
    rw [hΓ, Circle.exp_zero]
    refine hu w w.2 _ ?_
    ext i
    fin_cases i <;> simp [arc, overDisc, hw]
  have hone : (1 : ℂ) ∈ hollowDisc S ε := ⟨by simp, fun a ha => by
    have := norm_sub_norm_le (1 : ℂ) a
    rw [norm_one] at this
    linarith [hS.2.2.1 a ha]⟩
  have : PreconnectedSpace (hollowDisc S ε) :=
    isPreconnected_iff_preconnectedSpace.1 hS.isPreconnected_hollowDisc
  refine ⟨Γ, hΓ, h0, fun w => ?_, hrim⟩
  refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun w => Γ (1, w))
    (g₂ := fun _ => 0) (by fun_prop) continuous_const (funext fun w => ?_) ⟨1, hone⟩
    (hrim _ (by simp) 1)) w
  show Circle.exp (Γ (1, w)) = Circle.exp 0
  rw [hΓ, Circle.exp_zero]
  exact hu w w.2 _ (by simp [arc])

/-- The contraction of the discs over the rims onto the section. -/
private def rimContraction (S : Set ℂ) (ε : ℝ) :
    C(unitInterval × (closedBall (0 : ℂ) 1 × rims S ε), closedBall (0 : ℂ) 1 × rims S ε) :=
  ⟨fun q => (⟨(1 - q.1 : ℝ) • (1 : ℂ) + (q.1 : ℝ) • (q.2.1 : ℂ), mem_closedBall_zero_iff.2 (by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, norm_one, Real.norm_of_nonneg q.1.2.1,
        Real.norm_of_nonneg (sub_nonneg.2 q.1.2.2)]
      nlinarith [q.1.2.1, mem_closedBall_zero_iff.1 q.2.1.2])⟩, q.2.2), by fun_prop⟩

/-- Lifts on the discs over the rims, zero on the section. -/
private theorem exists_lift_rimDisc (u : C(hollowSphere S ε, Circle))
    (hu : ∀ w, w ∈ hollowDisc S ε → ∀ y : hollowSphere S ε, y.1 = overDisc (1, w) → u y = 1) :
    ∃ Γ : C(closedBall (0 : ℂ) 1 × rims S ε, ℝ), (∀ q, Circle.exp (Γ q) = u (rimDisc S ε q)) ∧
      ∀ w, Γ (⟨1, by simp⟩, w) = 0 := by
  obtain ⟨Γ, hΓ, hfix⟩ := exists_lift_of_contraction (rimContraction S ε) (u.comp (rimDisc S ε))
    (fun q => by ext <;> simp [rimContraction]) (ContinuousMap.const _ 0) fun q => by
      rw [ContinuousMap.const_apply, Circle.exp_zero]
      exact (hu q.2 q.2.2.1 _ (by simp [rimDisc, rimContraction])).symm
  refine ⟨Γ, hΓ, fun w => hfix _ fun s => ?_⟩
  refine Prod.ext (Subtype.ext ?_) rfl
  simp [rimContraction]

/-- Points of the hollow ball with the same second coordinate off the rim have one first
coordinate. -/
private theorem eq_of_overDisc_eq {q q' : ℂ × ℂ} (h : overDisc q = overDisc q')
    (hq : ‖q.2‖ < 1) : q = q' := by
  have h2 : q.2 = q'.2 :=
    (show secondCoord (overDisc q) = q.2 from rfl).symm.trans (congrArg secondCoord h)
  have hne : √(1 - ‖q.2‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [norm_nonneg q.2])).ne'
  refine Prod.ext (Complex.ext ?_ ?_) h2
  · have := congrArg (fun p : E4 => p 0) h
    simp [overDisc, ← h2] at this
    exact this.resolve_right hne
  · have := congrArg (fun p : E4 => p 1) h
    simp [overDisc, ← h2] at this
    exact this.resolve_right hne

/-- The lift at two times of one point agree. -/
private theorem lift_arc_eq {Γ : C(unitInterval × hollowDisc S ε, ℝ)}
    (h0 : ∀ w, Γ (0, w) = 0) (h1 : ∀ w, Γ (1, w) = 0) {θ θ' : unitInterval}
    (w : hollowDisc S ε)
    (h : Circle.exp (2 * Real.pi * θ) = Circle.exp (2 * Real.pi * θ')) :
    Γ (θ, w) = Γ (θ', w) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hk' : (θ : ℝ) = θ' + k := by
    have h' : 2 * Real.pi * ((θ : ℝ) - θ' - k) = 0 := by linarith
    linarith [(mul_eq_zero.1 h').resolve_left (by positivity)]
  have hk1 : k = 0 ∨ k = 1 ∨ k = -1 := by
    have h2 : (k : ℝ) ≤ 1 := by linarith [θ.2.2, θ'.2.1]
    have h3 : (-1 : ℝ) ≤ k := by linarith [θ.2.1, θ'.2.2]
    have h2' : k ≤ 1 := by exact_mod_cast h2
    have h3' : -1 ≤ k := by exact_mod_cast h3
    omega
  rcases hk1 with rfl | rfl | rfl
  · rw [show θ = θ' from Subtype.ext (by simpa using hk')]
  · push_cast at hk'
    rw [show θ = 1 from Subtype.ext (le_antisymm θ.2.2 (by
        show (1 : ℝ) ≤ θ; linarith [θ'.2.1])),
      show θ' = 0 from Subtype.ext (le_antisymm (by
        show (θ' : ℝ) ≤ 0; linarith [θ.2.2]) θ'.2.1), h1, h0]
  · push_cast at hk'
    rw [show θ = 0 from Subtype.ext (le_antisymm (by
        show (θ : ℝ) ≤ 0; linarith [θ'.2.2]) θ.2.1),
      show θ' = 1 from Subtype.ext (le_antisymm θ'.2.2 (by
        show (1 : ℝ) ≤ θ'; linarith [θ.2.1])), h1, h0]

/-- The circles and the discs over the rims cover the boundary. -/
private theorem surjective_arc_rimDisc :
    Function.Surjective (Sum.elim (arc S ε) (rimDisc S ε)) := fun x => by
  obtain ⟨⟨ζ, w⟩, ⟨hζ, hw⟩, hx⟩ := (hollowBall_eq_image S ε).subset x.2.1
  by_cases hr : w ∈ rims S ε
  · exact ⟨Sum.inr (⟨ζ, hζ⟩, ⟨w, hr⟩), Subtype.ext hx⟩
  have hnorm : ‖overDisc (ζ, w)‖ = 1 := by
    rw [hx]
    refine x.2.2.resolve_right fun ⟨a, ha, h⟩ => hr ⟨hw, a, ha, ?_⟩
    rwa [← show secondCoord (overDisc (ζ, w)) = w from rfl, hx]
  by_cases hw1 : ‖w‖ = 1
  · refine ⟨Sum.inl (0, ⟨w, hw⟩), Subtype.ext (Eq.trans ?_ hx)⟩
    ext i
    fin_cases i <;> simp [arc, overDisc, hw1]
  · have hζ1 : ‖ζ‖ = 1 := by
      have h2 := sq_norm_overDisc ζ hw.1
      rw [hnorm] at h2
      have h3 : 1 - ‖w‖ ^ 2 ≠ 0 := by
        nlinarith [norm_nonneg w, lt_of_le_of_ne hw.1 hw1]
      have h4 : ‖ζ‖ ^ 2 = 1 := mul_left_cancel₀ h3 (by linarith)
      exact (sq_eq_one_iff.1 h4).resolve_right fun h => by linarith [norm_nonneg ζ]
    obtain ⟨r, hr'⟩ := Circle.exp_surjective ⟨ζ, mem_sphere_zero_iff_norm.2 hζ1⟩
    refine ⟨Sum.inl (⟨Int.fract (r / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨w, hw⟩), Subtype.ext (Eq.trans ?_ hx)⟩
    have he : Circle.exp (2 * Real.pi * Int.fract (r / (2 * Real.pi))) = Circle.exp r := by
      refine Circle.exp_eq_exp.2 ⟨-⌊r / (2 * Real.pi)⌋, ?_⟩
      rw [Int.fract]
      push_cast
      field_simp
      ring
    show overDisc ((Circle.exp (2 * Real.pi * Int.fract (r / (2 * Real.pi))) : ℂ), w) = _
    rw [he, hr']

/-- The point at time `θ` of a circle over a rim, in the disc over it. -/
private def rimCircle : C(unitInterval, closedBall (0 : ℂ) 1) :=
  ⟨fun θ => ⟨Circle.exp (2 * Real.pi * θ), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩,
    (continuous_subtype_val.comp (Circle.exp.continuous.comp (by fun_prop))).subtype_mk _⟩

/-- The two lifts agree on the circles over the rims. -/
private theorem lift_arc_eq_rimDisc {u : C(hollowSphere S ε, Circle)}
    {Γ₁ : C(unitInterval × hollowDisc S ε, ℝ)} {Γ₂ : C(closedBall (0 : ℂ) 1 × rims S ε, ℝ)}
    (hΓ₁ : ∀ q, Circle.exp (Γ₁ q) = u (arc S ε q))
    (hΓ₂ : ∀ q, Circle.exp (Γ₂ q) = u (rimDisc S ε q))
    (h0 : ∀ w, Γ₁ (0, w) = 0) (h2 : ∀ w, Γ₂ (⟨1, by simp⟩, w) = 0) (θ : unitInterval)
    (w : rims S ε) : Γ₁ (θ, ⟨w, w.2.1⟩) = Γ₂ (rimCircle θ, w) := by
  have hval : ∀ t, arc S ε (t, ⟨w, w.2.1⟩) = rimDisc S ε (rimCircle t, w) := fun t =>
    Subtype.ext rfl
  have hone : rimCircle 0 = ⟨1, by simp⟩ := Subtype.ext (by simp [rimCircle])
  refine congr_fun (Circle.isCoveringMap_exp.eq_of_comp_eq
    (g₁ := fun t => Γ₁ (t, ⟨w, w.2.1⟩)) (g₂ := fun t => Γ₂ (rimCircle t, w))
    (Γ₁.continuous.comp (continuous_id.prodMk continuous_const))
    (Γ₂.continuous.comp (rimCircle.continuous.prodMk continuous_const))
    (funext fun t => ?_) 0 ?_) θ
  · show Circle.exp (Γ₁ _) = Circle.exp (Γ₂ _)
    rw [hΓ₁, hΓ₂, hval]
  · show Γ₁ _ = Γ₂ _
    rw [h0, hone, h2]

/-- A map to the circle of the boundary that is `1` on the section lifts. -/
private theorem exists_lift_hollowSphere (hS : IsDotConfiguration S ε)
    (u : C(hollowSphere S ε, Circle))
    (hu : ∀ w, w ∈ hollowDisc S ε → ∀ y : hollowSphere S ε, y.1 = overDisc (1, w) → u y = 1) :
    ∃ G : C(hollowSphere S ε, ℝ), ∀ y, Circle.exp (G y) = u y := by
  obtain ⟨Γ₁, hΓ₁, h10, h11, hrim⟩ := exists_lift_arc hS u hu
  obtain ⟨Γ₂, hΓ₂, h20⟩ := exists_lift_rimDisc u hu
  have h12 := lift_arc_eq_rimDisc hΓ₁ hΓ₂ h10 h20
  have : CompactSpace (hollowDisc S ε) :=
    isCompact_iff_compactSpace.1 (isCompact_hollowDisc S ε)
  have : CompactSpace (rims S ε) := isCompact_iff_compactSpace.1 (isCompact_rims hS)
  have hΦc : Continuous (Sum.elim (arc S ε) (rimDisc S ε)) :=
    (arc S ε).continuous.sumElim (rimDisc S ε).continuous
  have m12 : ∀ q q', arc S ε q = rimDisc S ε q' → Γ₁ q = Γ₂ q' := by
    rintro ⟨θ, w⟩ ⟨z, w'⟩ h
    have h' := eq_of_overDisc_eq (Subtype.ext_iff.1 h).symm (norm_lt_one_of_mem_rims hS w'.2)
    rw [Prod.ext_iff] at h'
    rw [show w = ⟨w', w'.2.1⟩ from Subtype.ext h'.2.symm, h12]
    exact congrArg (fun z => Γ₂ (z, w')) (Subtype.ext h'.1.symm : _)
  have hwell : ∀ z z', Sum.elim (arc S ε) (rimDisc S ε) z = Sum.elim (arc S ε) (rimDisc S ε) z' →
      Sum.elim Γ₁ Γ₂ z = Sum.elim Γ₁ Γ₂ z' := by
    rintro (⟨θ, w⟩ | q) (⟨θ', w'⟩ | q') h
    · obtain rfl : w = w' := Subtype.ext (congrArg secondCoord (Subtype.ext_iff.1 h) :)
      show Γ₁ (θ, w) = Γ₁ (θ', w)
      by_cases hw1 : ‖(w : ℂ)‖ = 1
      · rw [hrim w hw1, hrim w hw1]
      · exact lift_arc_eq h10 h11 w (Subtype.ext (Prod.ext_iff.1
          (eq_of_overDisc_eq (Subtype.ext_iff.1 h) (lt_of_le_of_ne w.2.1 hw1))).1)
    · exact m12 _ _ h
    · exact (m12 _ _ h.symm).symm
    · have h' := Prod.ext_iff.1
        (eq_of_overDisc_eq (Subtype.ext_iff.1 h) (norm_lt_one_of_mem_rims hS q.2.2))
      exact congrArg Γ₂ (Prod.ext (Subtype.ext h'.1) (Subtype.ext h'.2))
  have hs := surjective_arc_rimDisc (S := S) (ε := ε)
  let G : hollowSphere S ε → ℝ := fun y => Sum.elim Γ₁ Γ₂ (Function.surjInv hs y)
  have hGΦ : G ∘ Sum.elim (arc S ε) (rimDisc S ε) = Sum.elim Γ₁ Γ₂ :=
    funext fun z => hwell _ _ (Function.surjInv_eq hs _)
  refine ⟨⟨G, (hΦc.isClosedMap.isQuotientMap hΦc hs).continuous_iff.2 ?_⟩, fun y => ?_⟩
  · rw [hGΦ]
    exact Γ₁.continuous.sumElim Γ₂.continuous
  · show Circle.exp (G y) = u y
    obtain ⟨z, rfl⟩ := hs y
    rw [show G (Sum.elim (arc S ε) (rimDisc S ε) z) = _ from congr_fun hGΦ z]
    rcases z with q | q
    exacts [hΓ₁ q, hΓ₂ q]

/-- **A map to the circle of the boundary of a hollow ball extends over the hollow ball.** -/
theorem exists_extension_hollowBall (hS : IsDotConfiguration S ε)
    (f : C(hollowSphere S ε, Circle)) :
    ∃ F : C(hollowBall S ε, Circle), ∀ y : hollowSphere S ε, F ⟨y.1, y.2.1⟩ = f y := by
  let σ : C(hollowBall S ε, hollowSphere S ε) :=
    ⟨fun y => ⟨overDisc (1, secondCoord y.1),
      overDisc_one_mem_hollowSphere ⟨(norm_secondCoord_le _).trans y.2.1, y.2.2⟩⟩,
      (continuous_overDisc.comp (continuous_const.prodMk
        (continuous_secondCoord.comp continuous_subtype_val))).subtype_mk _⟩
  let incl : C(hollowSphere S ε, hollowBall S ε) :=
    ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
  have hu : ∀ w, w ∈ hollowDisc S ε → ∀ y : hollowSphere S ε, y.1 = overDisc (1, w) →
      (f / f.comp (σ.comp incl)) y = 1 := by
    intro w _ y hy
    have : σ (incl y) = y := Subtype.ext (by
      show overDisc (1, secondCoord y.1) = y.1
      rw [hy]
      rfl)
    show f y / f (σ (incl y)) = 1
    rw [this, div_self']
  obtain ⟨G, hG⟩ := exists_lift_hollowSphere hS _ hu
  have : CompactSpace (hollowSphere S ε) := by
    have : CompactSpace (hollowDisc S ε) :=
      isCompact_iff_compactSpace.1 (isCompact_hollowDisc S ε)
    have : CompactSpace (rims S ε) := isCompact_iff_compactSpace.1 (isCompact_rims hS)
    refine ⟨?_⟩
    rw [← range_eq_univ.2 (surjective_arc_rimDisc (S := S) (ε := ε))]
    exact isCompact_range ((arc S ε).continuous.sumElim (rimDisc S ε).continuous)
  have hincl : IsClosedEmbedding incl := incl.continuous.isClosedEmbedding fun y y' h =>
    Subtype.ext (congrArg (fun p : hollowBall S ε => p.1) h :)
  obtain ⟨Ext, hExt⟩ := ContinuousMap.exists_extension hincl G
  refine ⟨⟨fun y => f (σ y) * Circle.exp (Ext y), by fun_prop⟩, fun y => ?_⟩
  show f (σ (incl y)) * Circle.exp (Ext (incl y)) = f y
  rw [show Ext (incl y) = G y from DFunLike.congr_fun hExt y, hG]
  show f (σ (incl y)) * (f y / f (σ (incl y))) = f y
  exact mul_div_cancel _ _

end HandleCalculus
