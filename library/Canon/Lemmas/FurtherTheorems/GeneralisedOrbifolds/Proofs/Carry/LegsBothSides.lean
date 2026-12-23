/-
The diagram of one coupon with graph-like legs on both bases.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.GraphFrame
import Canon.Lemmas.FurtherNotions.RibbonGraph.CouponCube.Picture

/-!
# A coupon with graph-like legs on both bases

The standard square with legs that are graphs over the height above and below it, ordered in the
second coordinate and vertical near the faces, is a diagram that deforms to the drawing of the
coupon.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_couponLegs`.
-/

open CategoryTheory MonoidalCategory FurtherNotions.CouponCube RibbonGraphB Set
  SkeinStructure.GraphBasis Sum
open RibbonDiagramB (Leg ends leg legCurve rowEnd rowIso rowY rowY_mem square square_eq_flatPlaque
  strictMono_rowY)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} {X Y : FreeMonoidalCategory (C × Bool)}

/-! ### Legs over the height -/

/-- The places of the legs on the faces. -/
private def legY : Leg X Y → ℝ :=
  Sum.elim (rowY X) (rowY Y)

/-- Smooth legs: at the height of the point `s` of the drawn leg the leg `p` has the coordinates
`α p s` and `β p s`, and its framing the slope `σ p s`. -/
private structure IsLegs (α β σ : Leg X Y → ℝ → ℝ) : Prop where
  smooth : ∀ p, ContDiff ℝ ∞ (α p) ∧ ContDiff ℝ ∞ (β p) ∧ ContDiff ℝ ∞ (σ p)
  attach : ∀ p, α p (level p.isLeft) = 1 / 2 ∧ deriv (α p) (level p.isLeft) = 0 ∧
    β p (level p.isLeft) ∈ Ioo (1 / 4 : ℝ) (3 / 4)
  mem : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, α p s ∈ Ioo (0 : ℝ) 1 ∧ β p s ∈ Ioo (0 : ℝ) 1
  order : ∀ s ∈ Icc (0 : ℝ) 1,
    StrictMono (fun j => β (inl j) s) ∧ StrictMono fun j => β (inr j) s
  vertical : ∀ p, ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] (level !p.isLeft),
    α p s = 1 / 2 ∧ β p s = legY p ∧ σ p s = 0

variable {α β σ : Leg X Y → ℝ → ℝ}

/-- The height of the drawn leg at a parameter. -/
private def legHeight (p : Leg X Y) (s : ℝ) : ℝ :=
  (if p.isLeft then 0 else 2 / 3) + s / 3

/-- The curve of a leg. -/
private def legLine (α β : Leg X Y → ℝ → ℝ) (p : Leg X Y) (s : ℝ) : ℝ × ℝ × ℝ :=
  (α p s, β p s, legHeight p s)

/-- The framing of a leg. -/
private def legFrame (σ : Leg X Y → ℝ → ℝ) (p : Leg X Y) (s : ℝ) : ℝ × ℝ × ℝ :=
  (1, σ p s, 0)

/-- The velocity of a leg. -/
private theorem deriv_legLine {p : Leg X Y} (hα : ContDiff ℝ ∞ (α p)) (hβ : ContDiff ℝ ∞ (β p))
    (s : ℝ) : deriv (legLine α β p) s = (deriv (α p) s, deriv (β p) s, 1 / 3) := by
  have h : HasDerivAt (legHeight p) (1 / 3) s := ((hasDerivAt_id s).div_const 3).const_add _
  exact ((hα.differentiable (by simp) s).hasDerivAt.prodMk
    ((hβ.differentiable (by simp) s).hasDerivAt.prodMk h)).deriv

/-- The base of a leg on the square. -/
private theorem isLegAt_legLine (h : IsLegs α β σ) (p : Leg X Y) :
    IsLegAt (legLine α β p) (legFrame σ p) square p.isLeft (!p.isLeft)
      (2 * (β p (level p.isLeft) - 1 / 4)) := by
  obtain ⟨h1, h2, -⟩ := h.attach p
  rw [square_eq_flatPlaque]
  refine ⟨?_, ⟨-outward p.isLeft * (2 * deriv (β p) (level p.isLeft)), 1, one_pos, ?_⟩, ?_⟩
  · rw [legLine, h1]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · simp only [flatPlaque]
      ring
    · cases p <;> norm_num [legHeight, flatPlaque, level]
  · rw [fderiv_flatPlaque, fderiv_flatPlaque, deriv_legLine (h.smooth p).1 (h.smooth p).2.1, h2]
    refine Prod.ext (by simp) (Prod.ext ?_ ?_)
    · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
      ring
    · cases p <;> simp [outward]
  · rw [fderiv_flatPlaque, fderiv_flatPlaque]
    simp [det3, legFrame]

/-- The free end of a leg. -/
private theorem isVerticalEnd_legLine (h : IsLegs α β σ) (p : Leg X Y) :
    IsVerticalEnd (legLine α β p) (legFrame σ p) (!p.isLeft) (!p.isLeft) (1 / 2, legY p)
      (1, 0) := by
  have hmem : level (!p.isLeft) ∈ Icc (0 : ℝ) 1 := by cases p <;> simp [level]
  obtain ⟨h1, h2, h3⟩ := (h.vertical p).self_of_nhdsWithin hmem
  refine ⟨?_, ?_, ?_⟩
  · rw [legLine, h1, h2]
    cases p <;> norm_num [legHeight, level]
  · rw [legFrame, h3]
  · filter_upwards [h.vertical p] with s hs
    exact ⟨hs.1, hs.2.1, by rw [legFrame, legFrame, hs.2.2, h3]⟩

/-- Legs over the height and the standard square are a picture. -/
private theorem IsLegs.isPicture (h : IsLegs α β σ) :
    IsPicture (legLine α β) (legFrame σ) square where
  contDiff_curve p := (h.smooth p).1.prodMk ((h.smooth p).2.1.prodMk
    (contDiff_const.add (contDiff_id.div_const _)))
  contDiff_frame p := contDiff_const.prodMk ((h.smooth p).2.2.prodMk contDiff_const)
  contDiff_square := by
    rw [square_eq_flatPlaque]
    exact contDiff_flatPlaque _ _ _
  upward q _ := by
    rw [square_eq_flatPlaque, fderiv_flatPlaque]
    norm_num
  immersion q _ := by
    rw [square_eq_flatPlaque]
    exact fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  injOn := by
    rw [square_eq_flatPlaque]
    exact (flatPlaque_injective _ (by norm_num) (by norm_num)).injOn
  square_mem q hq := by
    rw [square_eq_flatPlaque]
    refine flatPlaque_mem_openCube ?_ ?_ hq <;>
      norm_num [openCube, openSquare]
  independent p s _ := by
    rw [deriv_legLine (h.smooth p).1 (h.smooth p).2.1, LinearIndependent.pair_iff]
    intro x y hxy
    simp only [legFrame, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
      Prod.mk_eq_zero] at hxy
    obtain rfl : x = 0 := by linarith [hxy.2.2]
    exact ⟨rfl, by simpa using hxy.1⟩
  injective p p' s hs s' hs' e := by
    have h2 : β p s = β p' s' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) e
    have h3 : legHeight p s = legHeight p' s' := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
    rcases p with j | j <;> rcases p' with k | k <;>
      simp only [legHeight, isLeft_inl, isLeft_inr, if_true, Bool.false_eq_true, if_false] at h3
    · obtain rfl : s = s' := by linarith
      exact ⟨congrArg inl ((h.order s hs).1.injective h2), rfl⟩
    · linarith [hs.2, hs'.1]
    · linarith [hs.1, hs'.2]
    · obtain rfl : s = s' := by linarith
      exact ⟨congrArg inr ((h.order s hs).2.injective h2), rfl⟩
  curve_square p s hs q hq e := by
    have h3 : legHeight p s = 1 / 3 + q.2 / 3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) e
    obtain ⟨h0, h1⟩ := hq.2
    cases p <;> simp only [legHeight, level, isLeft_inl, isLeft_inr, if_true, Bool.false_eq_true,
      if_false, Bool.not_true, Bool.not_false] at h3 ⊢ <;>
      constructor <;> linarith [hs.1, hs.2]
  curve_mem p s hs hne := by
    obtain ⟨h1, h2⟩ := h.mem p s hs
    refine ⟨⟨h1, h2⟩, ?_⟩
    cases p <;> simp only [legLine, legHeight, level, isLeft_inl, isLeft_inr, if_true,
      Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false] at hne ⊢
    · have := lt_of_le_of_ne hs.1 (Ne.symm hne)
      constructor <;> linarith [hs.2]
    · have := lt_of_le_of_ne hs.2 hne
      constructor <;> linarith [hs.1]
  free_low j := isVerticalEnd_legLine h (inl j)
  free_high j := isVerticalEnd_legLine h (inr j)
  attached_low := by
    refine ⟨_, fun i j hij => ?_, fun j => ⟨?_, isLegAt_legLine h (inl j)⟩⟩
    · have := (h.order 1 ⟨zero_le_one, le_rfl⟩).1 hij
      simp only [level, isLeft_inl, if_true]
      linarith
    · obtain ⟨h1, h2⟩ := (h.attach (inl j)).2.2
      constructor <;> linarith
  attached_high := by
    refine ⟨_, fun i j hij => ?_, fun j => ⟨?_, isLegAt_legLine h (inr j)⟩⟩
    · have := (h.order 0 ⟨le_rfl, zero_le_one⟩).2 hij
      simp only [level, isLeft_inr, Bool.false_eq_true, if_false]
      linarith
    · obtain ⟨h1, h2⟩ := (h.attach (inr j)).2.2
      constructor <;> linarith

/-- The drawn legs of a coupon. -/
private theorem isLegs_straight : IsLegs (X := X) (Y := Y) (fun _ _ => 1 / 2)
    (fun p s => (legCurve p s).2.1) fun _ _ => 0 where
  smooth p := by
    refine ⟨contDiff_const, ?_, contDiff_const⟩
    rcases p with j | j <;> exact (RibbonDiagramB.contDiff_leg _ _).snd.fst
  attach p := by
    refine ⟨rfl, deriv_const _ _, ?_⟩
    rcases p with j | j
    · have h := rowY_mem X j
      rw [legCurve, RibbonDiagramB.leg_apply, RibbonDiagramB.legStep_of_attached false
        (by norm_num [level])]
      constructor <;> linarith [h.1, h.2]
    · have h := rowY_mem Y j
      rw [legCurve, RibbonDiagramB.leg_apply, RibbonDiagramB.legStep_of_attached true
        (by norm_num [level])]
      constructor <;> linarith [h.1, h.2]
  mem p s _ := by
    refine ⟨by norm_num, ?_⟩
    rcases p with j | j
    · exact RibbonDiagramB.leg_snd_mem (rowY_mem X j) _ _
    · exact RibbonDiagramB.leg_snd_mem (rowY_mem Y j) _ _
  order s _ := by
    have h : ∀ top {x y : ℝ}, x < y → (leg top x s).2.1 < (leg top y s).2.1 := by
      intro top x y hxy
      have := RibbonDiagramB.legStep_le_one top s
      simp only [RibbonDiagramB.leg_apply]
      nlinarith
    exact ⟨fun i j hij => h _ (strictMono_rowY X hij), fun i j hij => h _ (strictMono_rowY Y hij)⟩
  vertical p := by
    rcases p with j | j
    · filter_upwards [(RibbonDiagramB.isVerticalEnd_leg false (rowY X j)).2.2] with s hs
      exact ⟨rfl, hs.2.1, rfl⟩
    · filter_upwards [(RibbonDiagramB.isVerticalEnd_leg true (rowY Y j)).2.2] with s hs
      exact ⟨rfl, hs.2.1, rfl⟩

/-- Convex combinations of legs. -/
private theorem IsLegs.combine {α' β' σ' : Leg X Y → ℝ → ℝ} (h : IsLegs α β σ)
    (h' : IsLegs α' β' σ') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsLegs (fun p s => (1 - t) * α p s + t * α' p s) (fun p s => (1 - t) * β p s + t * β' p s)
      fun p s => (1 - t) * σ p s + t * σ' p s := by
  have hcomb : ∀ {l r x y : ℝ}, x ∈ Ioo l r → y ∈ Ioo l r → (1 - t) * x + t * y ∈ Ioo l r :=
    fun {l r x y} hx hy => convex_Ioo l r hx hy (by linarith [ht.2]) ht.1 (by ring)
  have hlt : ∀ {x y x' y' : ℝ}, x < x' → y < y' → (1 - t) * x + t * y < (1 - t) * x' + t * y' := by
    intro x y x' y' hx hy
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · simpa using hx
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (by linarith [ht.2]))
        (mul_lt_mul_of_pos_left hy h0)
  refine ⟨fun p => ?_, fun p => ?_, fun p s hs => ?_, fun s hs => ?_, fun p => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := h.smooth p
    obtain ⟨h1', h2', h3'⟩ := h'.smooth p
    exact ⟨(contDiff_const.mul h1).add (contDiff_const.mul h1'),
      (contDiff_const.mul h2).add (contDiff_const.mul h2'),
      (contDiff_const.mul h3).add (contDiff_const.mul h3')⟩
  · obtain ⟨h1, h2, h3⟩ := h.attach p
    obtain ⟨h1', h2', h3'⟩ := h'.attach p
    have hd := (h.smooth p).1.differentiable (by simp) (level p.isLeft)
    have hd' := (h'.smooth p).1.differentiable (by simp) (level p.isLeft)
    refine ⟨by rw [h1, h1']; ring, ?_, hcomb h3 h3'⟩
    rw [deriv_fun_add (hd.const_mul _) (hd'.const_mul _), deriv_const_mul _ hd,
      deriv_const_mul _ hd', h2, h2', mul_zero, mul_zero, add_zero]
  · exact ⟨hcomb (h.mem p s hs).1 (h'.mem p s hs).1, hcomb (h.mem p s hs).2 (h'.mem p s hs).2⟩
  · exact ⟨fun i j hij => hlt ((h.order s hs).1 hij) ((h'.order s hs).1 hij),
      fun i j hij => hlt ((h.order s hs).2 hij) ((h'.order s hs).2 hij)⟩
  · filter_upwards [h.vertical p, h'.vertical p] with s hs hs'
    rw [hs.1, hs.2.1, hs.2.2, hs'.1, hs'.2.1, hs'.2.2]
    exact ⟨by ring, by ring, by ring⟩

/-! ### The deformation -/

/-- The points of a leg by the parameter and by the height. -/
private theorem exists_height_iff {K : Type*} (a b σ : ℝ → ℝ) (c ε : ℝ) (V : K)
    {w : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × K} :
    (∃ s ∈ Icc (0 : ℝ) 1, ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      w = ((a (c + s / 3), b (c + s / 3), c + s / 3),
        (x * ε) • (1 / 3 : ℝ) • (deriv a (c + s / 3), deriv b (c + s / 3), (1 : ℝ)),
        y • ((1 : ℝ), σ (c + s / 3), (0 : ℝ)) +
          k • (1 / 3 : ℝ) • (deriv a (c + s / 3), deriv b (c + s / 3), (1 : ℝ)), V)) ↔
    ∃ z ∈ Icc c (c + 1 / 3), ∃ x > (0 : ℝ), ∃ y > (0 : ℝ), ∃ k : ℝ,
      w = ((a z, b z, z), (x * ε) • (deriv a z, deriv b z, (1 : ℝ)),
        y • ((1 : ℝ), σ z, (0 : ℝ)) + k • (deriv a z, deriv b z, (1 : ℝ)), V) := by
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, k, rfl⟩
    refine ⟨c + s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, x / 3, by positivity, y, hy, k / 3,
      ?_⟩
    rw [smul_smul, smul_smul, mul_right_comm, ← div_eq_mul_one_div, ← div_eq_mul_one_div]
  · rintro ⟨z, hz, x, hx, y, hy, k, rfl⟩
    refine ⟨3 * (z - c), ⟨by linarith [hz.1], by linarith [hz.2]⟩, 3 * x, by positivity, y, hy,
      3 * k, ?_⟩
    rw [smul_smul, smul_smul, show c + 3 * (z - c) / 3 = z by ring,
      show 3 * x * ε * (1 / 3) = x * ε by ring, show 3 * k * (1 / 3) = k by ring]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Two systems of legs are deformed into each other. -/
private theorem IsLegs.isDeformableTo {α' β' σ' : Leg X Y → ℝ → ℝ} (h : IsLegs α β σ)
    (h' : IsLegs α' β' σ')
    (φ : tensorList (RibbonDiagramB.endObjs X) ⟶ tensorList (RibbonDiagramB.endObjs Y)) :
    (h.isPicture.diagram φ).IsDeformableTo (h'.isPicture.diagram φ) := by
  have hc : ∀ {f g : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      ContDiff ℝ ∞ fun q : ℝ × ℝ => (1 - q.1) * f q.2 + q.1 * g q.2 := fun hf hg =>
    ((contDiff_const.sub contDiff_fst).mul (hf.comp contDiff_snd)).add
      (contDiff_fst.mul (hg.comp contDiff_snd))
  have H := IsPicture.isDeformableTo
    (γ := fun p q => legLine (fun p s => (1 - q.1) * α p s + q.1 * α' p s)
      (fun p s => (1 - q.1) * β p s + q.1 * β' p s) p q.2)
    (ν := fun p q => legFrame (fun p s => (1 - q.1) * σ p s + q.1 * σ' p s) p q.2)
    (κ := fun q => square q.2)
    (fun p => ((hc (h.smooth p).1 (h'.smooth p).1).prodMk ((hc (h.smooth p).2.1
      (h'.smooth p).2.1).prodMk (contDiff_const.add (contDiff_snd.div_const _)))).contDiffOn)
    (fun p => (contDiff_const.prodMk ((hc (h.smooth p).2.2 (h'.smooth p).2.2).prodMk
      contDiff_const)).contDiffOn)
    (h.isPicture.contDiff_square.comp contDiff_snd).contDiffOn
    (fun t ht => (h.combine h' ht).isPicture) φ
  simpa only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using H

/-- **A coupon with graph-like legs on both bases deforms to its drawing.** -/
theorem exists_couponLegs (X Y : FreeMonoidalCategory (C × Bool))
    (e : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj Y)
    {a b σ : ∀ top, Fin (ends (faceRow X Y top)).length → ℝ → ℝ}
    (hsm : ∀ top j, ContDiff ℝ ∞ (a top j) ∧ ContDiff ℝ ∞ (b top j) ∧ ContDiff ℝ ∞ (σ top j))
    (hatt : ∀ top j, a top j (1 / 3 + level top / 3) = 1 / 2 ∧
      deriv (a top j) (1 / 3 + level top / 3) = 0 ∧
      b top j (1 / 3 + level top / 3) ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (hmem : ∀ top j, ∀ z ∈ legHeights top ∩ Icc 0 1,
      a top j z ∈ Ioo (0 : ℝ) 1 ∧ b top j z ∈ Ioo (0 : ℝ) 1)
    (hord : ∀ top, ∀ z ∈ legHeights top ∩ Icc 0 1, StrictMono fun j => b top j z)
    {δ : ℝ} (hδ : 0 < δ) (hend : ∀ top j, ∀ z ∈ endHeights δ top ∩ Icc 0 1,
      a top j z = 1 / 2 ∧ b top j z = rowY (faceRow X Y top) j ∧ σ top j z = 0) :
    ∃ F G : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y),
      F.IsDeformableTo G ∧ G.figure = (RibbonDiagramB.coupon X Y e).figure ∧
      F.figure = ({w | ∃ top j, ∃ z ∈ legHeights top ∩ Icc 0 1, ∃ x > (0 : ℝ), ∃ c > (0 : ℝ),
        ∃ k : ℝ, w = ((a top j z, b top j z, z),
          (x * outward (rowEnd (faceRow X Y top) j).2) •
            (deriv (a top j) z, deriv (b top j) z, (1 : ℝ)),
          c • ((1 : ℝ), σ top j z, (0 : ℝ)) + k • (deriv (a top j) z, deriv (b top j) z, (1 : ℝ)),
          (rowEnd (faceRow X Y top) j).1)},
      {(unitSquare.domRestrict square, Arrow.mk ((rowIso X).hom ≫ e ≫ (rowIso Y).inv))}) := by
  let S (f : ∀ top, Fin (ends (faceRow X Y top)).length → ℝ → ℝ) (p : Leg X Y) (s : ℝ) : ℝ :=
    Sum.elim (f false) (f true) p (legHeight p s)
  have hd : ∀ {f : ∀ top, Fin (ends (faceRow X Y top)).length → ℝ → ℝ},
      (∀ top j, ContDiff ℝ ∞ (f top j)) → ∀ (p : Leg X Y) s,
        deriv (S f p) s = 1 / 3 * deriv (Sum.elim (f false) (f true) p) (legHeight p s) := by
    intro f hf p s
    have h1 : HasDerivAt (legHeight p) (1 / 3) s := ((hasDerivAt_id s).div_const 3).const_add _
    have h2 : ContDiff ℝ ∞ (Sum.elim (f false) (f true) p) := by
      rcases p with j | j
      · exact hf false j
      · exact hf true j
    exact ((h2.differentiable (by simp) _).hasDerivAt.comp s h1).deriv.trans (mul_comm _ _)
  have hheight : ∀ (p : Leg X Y), ∀ s ∈ Icc (0 : ℝ) 1,
      legHeight p s ∈ legHeights (!p.isLeft) ∩ Icc 0 1 := fun p s hs => by
    obtain ⟨h0, h1⟩ := hs
    cases p <;> simp only [legHeight, legHeights, isLeft_inl, isLeft_inr, if_true,
      Bool.false_eq_true, if_false, Bool.not_true, Bool.not_false] <;>
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hbase : ∀ p : Leg X Y, legHeight p (level p.isLeft) = 1 / 3 + level (!p.isLeft) / 3 :=
    fun p => by cases p <;> norm_num [legHeight, level]
  have h : IsLegs (S a) (S b) (S σ) := by
    refine ⟨fun p => ?_, fun p => ?_, fun p s hs => ?_, fun s hs => ⟨?_, ?_⟩, fun p => ?_⟩
    · have h1 : ContDiff ℝ ∞ (legHeight p) := contDiff_const.add (contDiff_id.div_const _)
      rcases p with j | j
      · exact ⟨(hsm false j).1.comp h1, (hsm false j).2.1.comp h1, (hsm false j).2.2.comp h1⟩
      · exact ⟨(hsm true j).1.comp h1, (hsm true j).2.1.comp h1, (hsm true j).2.2.comp h1⟩
    · rw [hd fun top j => (hsm top j).1]
      simp only [S, hbase]
      rcases p with j | j
      · obtain ⟨h1, h2, h3⟩ := hatt false j
        exact ⟨h1, (congrArg (1 / 3 * ·) h2).trans (mul_zero _), h3⟩
      · obtain ⟨h1, h2, h3⟩ := hatt true j
        exact ⟨h1, (congrArg (1 / 3 * ·) h2).trans (mul_zero _), h3⟩
    · have h1 := hheight p s hs
      rcases p with j | j
      · exact hmem false j _ h1
      · exact hmem true j _ h1
    · exact fun i j hij => hord false _ (hheight (inl i) s hs) hij
    · exact fun i j hij => hord true _ (hheight (inr i) s hs) hij
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Metric.ball_mem_nhds (level !p.isLeft) (by positivity : 0 < 3 * δ))] with s hs hs'
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs'
      have h1 := hheight p s hs
      rcases p with j | j
      · refine hend false j _ ⟨⟨?_, ?_⟩, h1.2⟩
        · linarith [h1.2.1]
        · simp only [legHeight, level, isLeft_inl, Bool.not_true, if_true, Bool.false_eq_true,
            if_false] at hs' ⊢
          linarith
      · refine hend true j _ ⟨⟨?_, ?_⟩, h1.2⟩
        · simp only [legHeight, level, isLeft_inr, Bool.not_false, if_true, Bool.false_eq_true,
            if_false] at hs' ⊢
          linarith
        · linarith [h1.2.2]
  refine ⟨_, _, h.isDeformableTo isLegs_straight ((rowIso X).hom ≫ e ≫ (rowIso Y).inv), ?_, ?_⟩
  · have hleg : ∀ p : Leg X Y,
        legLine (fun _ _ => 1 / 2) (fun p s => (legCurve p s).2.1) p = legCurve p := fun p => by
      rcases p with j | j <;> rfl
    refine Prod.ext (Set.ext fun w => ?_) ?_
    · rw [isLegs_straight.isPicture.mem_figure_fst_iff]
      show _ ↔ w ∈ ((⨆ z ∈ (RibbonDiagramB.places X).zip (ends X),
          RibbonDiagramB.legFigure false z.1 z.2).1 ∪
        (⨆ z ∈ (RibbonDiagramB.places Y).zip (ends Y),
          RibbonDiagramB.legFigure true z.1 z.2).1) ∪ ∅
      rw [union_empty, mem_union, RibbonDiagramB.mem_iSup_legFigure_iff,
        RibbonDiagramB.mem_iSup_legFigure_iff, Sum.exists]
      simp only [hleg]
      rfl
    · rw [isLegs_straight.isPicture.figure_snd]
      show _ = ((⨆ z ∈ (RibbonDiagramB.places X).zip (ends X),
          RibbonDiagramB.legFigure false z.1 z.2).2 ∪
        (⨆ z ∈ (RibbonDiagramB.places Y).zip (ends Y),
          RibbonDiagramB.legFigure true z.1 z.2).2) ∪ _
      rw [RibbonDiagramB.iSup_legFigure_snd, RibbonDiagramB.iSup_legFigure_snd, union_empty,
        empty_union]
  · have hset : ∀ top, legHeights top ∩ Icc (0 : ℝ) 1 =
        Icc (if top then 2 / 3 else 0) ((if top then 2 / 3 else 0) + 1 / 3) := by
      rintro (_ | _) <;> norm_num [legHeights, Icc_inter_Icc]
    have hv : ∀ (p : Leg X Y) s, deriv (legLine (S a) (S b) p) s =
        (1 / 3 : ℝ) • (deriv (Sum.elim (a false) (a true) p) (legHeight p s),
          deriv (Sum.elim (b false) (b true) p) (legHeight p s), (1 : ℝ)) := fun p s => by
      rw [deriv_legLine (h.smooth p).1 (h.smooth p).2.1, hd fun top j => (hsm top j).1,
        hd fun top j => (hsm top j).2.1]
      exact Prod.ext rfl (Prod.ext rfl (mul_one _).symm)
    refine Prod.ext (Set.ext fun w => ?_) (h.isPicture.figure_snd _)
    rw [h.isPicture.mem_figure_fst_iff, Sum.exists]
    show _ ↔ ∃ top, _
    rw [Bool.exists_bool]
    simp only [hv, hset, ← exists_height_iff]
    rfl

end FurtherTheorems.GeneralisedOrbifolds

end
