import Canon.Lemmas.RibbonGraph.Eval.Drawing.CouponDrawing
import Canon.Lemmas.RibbonGraph.EvalLaws.StandardCoupon
import Canon.RibbonGraph.Deformation
import Canon.RibbonGraph.ElementaryGraph

/-!
# Straightening the legs of a coupon

In the drawing `RibbonDiagramB.couponDrawing` of a coupon between two rows the square lies over the
middle half of the face, and the legs run inwards to it.  Officially an elementary ribbon graph
has straight vertical ribbons on the bases of its coupon,
`RibbonGraphB.Diagram.IsElementaryGraph`.  The square is made wider while the legs are
straightened, and the drawing becomes such a graph, with the same ribbon graph and the same colours.

## Main results

* `Published2.Links.RibbonGraph.exists_isElementaryGraph_isDeformableTo`: the drawing of a coupon
  can be deformed into an elementary ribbon graph.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonGraph

variable {C : Type u} {X Y : FreeMonoidalCategory (C × Bool)}

/-- The second coordinate of the free end of a leg. -/
def footY : Leg X Y → ℝ :=
  Sum.elim (rowY X) (rowY Y)

/-- A leg of a coupon with the part `l` of its bend: a straight vertical leg for `l = 0`, the leg of
the drawing for `l = 1`. -/
def bentLeg (p : Leg X Y) (l s : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, footY p + l * (legStep p.isRight s * (1 / 4 - footY p / 2)),
    (if p.isRight then 2 / 3 else 0) + s / 3)

/-- The whole bend gives the leg of the drawing. -/
theorem bentLeg_one (p : Leg X Y) (s : ℝ) : bentLeg p 1 s = legCurve p s := by
  rcases p with j | j <;> simp [bentLeg, legCurve, leg_apply, footY]

/-- A leg depends smoothly on its bend and on the parameter. -/
theorem contDiff_bentLeg (p : Leg X Y) : ContDiff ℝ ∞ fun z : ℝ × ℝ => bentLeg p z.1 z.2 :=
  contDiff_const.prodMk ((contDiff_const.add (contDiff_fst.mul
    (((contDiff_legStep _).comp contDiff_snd).mul contDiff_const))).prodMk
      (contDiff_const.add (contDiff_snd.div_const _)))

/-- The velocity of a leg. -/
theorem deriv_bentLeg (p : Leg X Y) (l s : ℝ) :
    deriv (bentLeg p l) s =
      (0, l * (deriv (legStep p.isRight) s * (1 / 4 - footY p / 2)), 1 / 3) := by
  have h1 : HasDerivAt (legStep p.isRight) (deriv (legStep p.isRight) s) s :=
    ((contDiff_legStep _).differentiable (by simp) s).hasDerivAt
  have h2 := ((h1.mul_const (1 / 4 - footY p / 2)).const_mul l).const_add (footY p)
  have h3 : HasDerivAt (fun s : ℝ => (if p.isRight then (2 / 3 : ℝ) else 0) + s / 3)
      (1 / 3 : ℝ) s := by
    simpa using ((hasDerivAt_id s).div_const 3).const_add (if p.isRight then (2 / 3 : ℝ) else 0)
  exact ((hasDerivAt_const s (1 / 2 : ℝ)).prodMk (h2.prodMk h3)).deriv

/-- The square of the coupon when its legs have the part `l` of their bend and the square of the
straight coupon keeps the distance `ε` from the sides. -/
def wideSquare (ε l : ℝ) : ℝ × ℝ → ℝ × ℝ × ℝ :=
  flatPlaque (1 / 2, ε + l * (1 / 4 - ε), 1 / 3) (1 - 2 * (ε + l * (1 / 4 - ε))) (1 / 3)

/-- The whole bend gives the square of the drawing. -/
theorem wideSquare_one (ε : ℝ) : wideSquare ε 1 = square := by
  rw [square_eq_flatPlaque, wideSquare]
  norm_num

/-- The place along the base of the square at which a leg over `y` is attached. -/
def basePlace (ε l y : ℝ) : ℝ :=
  (y + l * (1 / 4 - y / 2) - (ε + l * (1 / 4 - ε))) / (1 - 2 * (ε + l * (1 / 4 - ε)))

section Place

variable {ε l : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2) (hl : l ∈ Icc (0 : ℝ) 1)

include hε hε' hl

/-- The left side of the square lies in the left half. -/
theorem edge_mem : 0 < ε + l * (1 / 4 - ε) ∧ ε + l * (1 / 4 - ε) < 1 / 2 := by
  obtain ⟨h0, h1⟩ := hl
  constructor <;> nlinarith

/-- A leg away from the sides of the cube is attached inside the base. -/
theorem basePlace_mem {y : ℝ} (hy : ε < y) (hy' : y < 1 - ε) : basePlace ε l y ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := edge_mem hε hε' hl
  obtain ⟨hl0, hl1⟩ := hl
  have hw : 0 < 1 - 2 * (ε + l * (1 / 4 - ε)) := by linarith
  refine ⟨div_pos ?_ hw, (div_lt_one hw).2 ?_⟩
  · nlinarith
  · nlinarith

/-- The legs are attached in their order. -/
theorem strictMono_basePlace : StrictMono (basePlace ε l) := by
  intro y y' h
  obtain ⟨h0, h1⟩ := edge_mem hε hε' hl
  obtain ⟨hl0, hl1⟩ := hl
  refine div_lt_div_of_pos_right ?_ (by linarith)
  nlinarith

/-- A leg is attached to the base of the square on its side. -/
theorem isLegAt_bentLeg (p : Leg X Y) :
    IsLegAt (bentLeg p l) (fun _ => (1, 0, 0)) (wideSquare ε l) (!p.isRight) p.isRight
      (basePlace ε l (footY p)) := by
  obtain ⟨h0, h1⟩ := edge_mem hε hε' hl
  have hw : 1 - 2 * (ε + l * (1 / 4 - ε)) ≠ 0 := by linarith
  have hat : legStep p.isRight (level !p.isRight) = 1 :=
    legStep_of_attached _ (by cases p.isRight <;> norm_num [level])
  refine ⟨?_, ⟨0, 1, one_pos, ?_⟩, ?_⟩
  · rw [bentLeg, hat, wideSquare, flatPlaque]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show _ = _ + _ * basePlace ε l (footY p)
      rw [basePlace, mul_div_cancel₀ _ hw]
      ring
    · cases p.isRight <;> norm_num [level]
  · have hst : deriv (legStep p.isRight) (level !p.isRight) = 0 :=
      deriv_legStep_of_not_mem _ (by cases p.isRight <;> norm_num [level])
    rw [wideSquare, fderiv_flatPlaque, fderiv_flatPlaque, deriv_bentLeg, hst]
    cases p.isRight <;> simp [outward]
  · rw [wideSquare, det3_fderiv_flatPlaque]
    have : 0 < 1 - 2 * (ε + l * (1 / 4 - ε)) := by linarith
    simpa using this

end Place

/-- A leg is vertical near its free end. -/
theorem isVerticalEnd_bentLeg (p : Leg X Y) (l : ℝ) :
    IsVerticalEnd (bentLeg p l) (fun _ => (1, 0, 0)) p.isRight p.isRight (1 / 2, footY p)
      (1, 0) := by
  have hfree : ∀ s, (if p.isRight then 2 / 3 ≤ s else s ≤ 1 / 3) →
      (bentLeg p l s).2.1 = footY p := fun s hs => by
    show footY p + l * (legStep p.isRight s * _) = _
    rw [legStep_of_free _ hs, zero_mul, mul_zero, add_zero]
  have h : ∀ᶠ s in 𝓝 (level p.isRight), if p.isRight then 2 / 3 ≤ s else s ≤ 1 / 3 := by
    cases p.isRight
    · exact Iic_mem_nhds (by norm_num [level])
    · exact Ici_mem_nhds (by norm_num [level])
  refine ⟨Prod.ext rfl (Prod.ext (hfree _ h.self_of_nhds) ?_), rfl,
    mem_nhdsWithin_of_mem_nhds (h.mono fun s hs => ⟨rfl, hfree s hs, rfl⟩)⟩
  show (if p.isRight then (2 / 3 : ℝ) else 0) + level p.isRight / 3 = level p.isRight
  cases p.isRight <;> norm_num [level]

/-- Different legs are disjoint, and a point of a leg determines its parameter. -/
theorem bentLeg_injective {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) {p p' : Leg X Y} {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (h : bentLeg p l s = bentLeg p' l s') :
    p = p' ∧ s = s' := by
  have h3 : (if p.isRight then (2 / 3 : ℝ) else 0) + s / 3 =
      (if p'.isRight then (2 / 3 : ℝ) else 0) + s' / 3 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  have h2 : footY p + l * (legStep p.isRight s * (1 / 4 - footY p / 2)) =
      footY p' + l * (legStep p'.isRight s' * (1 / 4 - footY p' / 2)) :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h
  have hr : p.isRight = p'.isRight := by
    obtain ⟨a, b⟩ := hs
    obtain ⟨a', b'⟩ := hs'
    revert h3
    cases p.isRight <;> cases p'.isRight <;> norm_num <;> intro h <;> linarith
  rw [hr] at h2 h3
  obtain rfl : s = s' := by linarith
  refine ⟨?_, rfl⟩
  have hy : footY p = footY p' := by
    have a := legStep_nonneg p'.isRight s
    have b := legStep_le_one p'.isRight s
    obtain ⟨c, d⟩ := hl
    have e : (footY p - footY p') * (1 - l * legStep p'.isRight s / 2) = 0 := by linarith
    rcases mul_eq_zero.1 e with e | e
    · linarith
    · nlinarith
  rcases p with j | j <;> rcases p' with j' | j' <;> simp at hr
  · exact congrArg _ ((strictMono_rowY X).injective hy)
  · exact congrArg _ ((strictMono_rowY Y).injective hy)

/-- A leg meets the square only at its end there, on the base of its side. -/
theorem eq_level_of_eq {ε l : ℝ} {p : Leg X Y} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : bentLeg p l s = wideSquare ε l q) :
    s = level (!p.isRight) ∧ q.2 = level p.isRight := by
  have h3 : (if p.isRight then (2 / 3 : ℝ) else 0) + s / 3 = 1 / 3 + 1 / 3 * q.2 :=
    congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) h
  obtain ⟨a, b⟩ := hs
  obtain ⟨-, c, d⟩ := hq
  revert h3
  cases p.isRight <;> norm_num [level] <;> intro h <;> constructor <;> linarith

/-- Away from its free end a leg lies in the open cube. -/
theorem bentLeg_mem_openCube {ε l : ℝ} (hε : 0 < ε)
    (hX : ∀ p : Leg X Y, ε < footY p ∧ footY p < 1 - ε) (hl : l ∈ Icc (0 : ℝ) 1)
    {p : Leg X Y} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : s ≠ level p.isRight) :
    bentLeg p l s ∈ openCube := by
  obtain ⟨a, b⟩ := hX p
  obtain ⟨c, d⟩ := hl
  obtain ⟨e, e'⟩ := hs
  have u := mul_nonneg c (legStep_nonneg p.isRight s)
  have u' := mul_le_one₀ d (legStep_nonneg p.isRight s) (legStep_le_one p.isRight s)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1
    norm_num
  · show 0 < footY p + l * (legStep p.isRight s * (1 / 4 - footY p / 2))
    nlinarith
  · show footY p + l * (legStep p.isRight s * (1 / 4 - footY p / 2)) < 1
    nlinarith
  · show (if p.isRight then (2 / 3 : ℝ) else 0) + s / 3 ∈ Ioo (0 : ℝ) 1
    revert h
    cases p.isRight
    · intro h
      have : 0 < s := lt_of_le_of_ne e (Ne.symm h)
      norm_num
      constructor <;> linarith
    · intro h
      have : s < 1 := lt_of_le_of_ne e' h
      norm_num
      constructor <;> linarith

/-- A leg is attached to the base of the square on its side, by the end on the other side. -/
theorem mem_legs_iff {p : Leg X Y} {e top : Bool}
    (c : Fin (RibbonDiagramB.couponGraph X Y).coupons) :
    (legEquivFin X Y p, e) ∈ (RibbonDiagramB.couponGraph X Y).legs c top ↔
      top = p.isRight ∧ e = !p.isRight := by
  refine (mem_couponGraph_legs X Y).trans (mem_legList_iff.trans ?_)
  rcases p with j | j <;> cases top <;> simp

/-- The free end of a leg is the one away from the square. -/
theorem isFree_iff {p : Leg X Y} {e : Bool} :
    (RibbonDiagramB.couponGraph X Y).IsFree (legEquivFin X Y p, e) ↔ e = p.isRight := by
  refine ⟨fun h => ?_, fun h => ⟨rfl, fun c top hm => ?_⟩⟩
  · have := mt (mem_legs_iff (0 : Fin 1)).2 (h.2 (0 : Fin 1) p.isRight)
    revert this
    rcases p with j | j <;> cases e <;> simp
  · have := h.symm.trans ((mem_legs_iff c).1 hm).2
    revert this
    rcases p with j | j <;> simp

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing of a coupon with the part `l` of the bend of its legs. -/
def bentDrawing {ε l : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hX : ∀ p : Leg X Y, ε < footY p ∧ footY p < 1 - ε) (hl : l ∈ Icc (0 : ℝ) 1)
    (f : obj X ⟶ obj Y) : Diagram (boundary X) (boundary Y) where
  graph := couponGraph X Y
  colouring := (couponDrawing f).colouring
  strand r := bentLeg ((legEquivFin X Y).symm r) l
  framing _ _ := (1, 0, 0)
  plaque _ := wideSquare ε l
  boundary_covered := by
    intro top a ha
    obtain ⟨p, hp, h⟩ : ∃ p : Leg X Y, p.isRight = top ∧ a.1 = (1 / 2, footY p) := by
      cases top
      · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff X).1 ha
        exact ⟨.inl j, rfl, rfl⟩
      · obtain ⟨j, rfl⟩ := (mem_boundary_pts_iff Y).1 ha
        exact ⟨.inr j, rfl, rfl⟩
    refine ⟨(legEquivFin X Y p, top), isFree_iff.2 hp.symm, ?_⟩
    subst hp
    show bentLeg ((legEquivFin X Y).symm (legEquivFin X Y p)) l _ = _
    rw [Equiv.symm_apply_apply, h]
    exact (isVerticalEnd_bentLeg p l).1
  plaque_upward _ q hq := by
    rw [wideSquare, fderiv_flatPlaque]
    norm_num
  strand_contDiff _ := (contDiff_bentLeg _).comp (contDiff_const.prodMk contDiff_id)
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_flatPlaque _ _ _
  framing_independent r s hs := by
    rw [deriv_bentLeg, LinearIndependent.pair_iff]
    intro a b hab
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk_add_mk, zero_add, add_zero, mul_one,
      Prod.mk_eq_zero] at hab
    obtain ⟨h1, -, h3⟩ := hab
    exact ⟨by linarith, h1⟩
  plaque_immersion _ q hq := by
    obtain ⟨h0, h1⟩ := edge_mem hε hε' hl
    exact fderiv_flatPlaque_injective _ (by linarith) (by norm_num) q
  annular_periodic _ hr := absurd hr Bool.false_ne_true
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨h1, h2⟩ := bentLeg_injective hl hs hs' h
    exact ⟨(legEquivFin X Y).symm.injective h1, .inl h2⟩
  plaque_injective c c' q q' hq hq' h := by
    obtain ⟨h0, h1⟩ := edge_mem hε hε' hl
    exact ⟨Subsingleton.elim (α := Fin 1) c c',
      flatPlaque_injective _ (by linarith) (by norm_num) h⟩
  strand_plaque r c s q hs hq h := by
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective r
    rw [Equiv.symm_apply_apply] at h
    obtain ⟨h1, h2⟩ := eq_level_of_eq hs hq h
    exact ⟨!p.isRight, p.isRight, (mem_legs_iff c).2 ⟨rfl, rfl⟩, h1, h2⟩
  legs_attached c top := by
    have key {n : ℕ} (y : Fin n → ℝ) (hy : StrictMono y) (g : Fin n → Leg X Y)
        (hg : ∀ j, (g j).isRight = top ∧ footY (g j) = y j) :
        ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
          List.Forall₂ (fun b x => IsLegAt (bentLeg ((legEquivFin X Y).symm b.1) l)
            (fun _ => (1, 0, 0)) (wideSquare ε l) b.2 top x)
            ((List.ofFn fun j => (g j, !top)).map fun z => (legEquivFin X Y z.1, z.2)) xs := by
      refine ⟨List.ofFn fun j => basePlace ε l (y j), ?_, ?_,
        List.forall₂_map_left_iff.2 (forall₂_ofFn fun j => ?_)⟩
      · rw [List.sortedLT_iff_pairwise, List.pairwise_ofFn]
        exact fun i j hij => strictMono_basePlace hε hε' hl (hy hij)
      · intro x hx
        obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
        rw [← (hg j).2]
        exact basePlace_mem hε hε' hl (hX _).1 (hX _).2
      · obtain ⟨rfl, h2⟩ := hg j
        rw [Equiv.symm_apply_apply, ← h2]
        exact isLegAt_bentLeg hε hε' hl (g j)
    cases top
    · exact (key (rowY X) (strictMono_rowY X) .inl fun j => ⟨rfl, rfl⟩)
    · exact (key (rowY Y) (strictMono_rowY Y) .inr fun j => ⟨rfl, rfl⟩)
  strand_mem_openCube r s hs h := by
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective r
    rw [Equiv.symm_apply_apply]
    exact bentLeg_mem_openCube hε hX hl hs (h _ (isFree_iff.2 rfl))
  plaque_mem_openCube _ q hq := by
    obtain ⟨h0, h1⟩ := edge_mem hε hε' hl
    refine flatPlaque_mem_openCube ?_ ?_ hq
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨by norm_num, h0, by linarith⟩, by norm_num⟩
    · simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo]
      refine ⟨⟨by norm_num, by linarith, by linarith⟩, by norm_num⟩
  free_end b hb := by
    obtain ⟨r, e⟩ := b
    obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective r
    obtain rfl := isFree_iff.1 hb
    obtain ⟨top, a, ha, h1, h2, h3⟩ := (couponDrawing f).free_end _ hb
    have h4 : IsVerticalEnd (bentLeg p 1) (fun _ => (1, 0, 0)) p.isRight top a.1 a.2.1 := by
      have e : bentLeg p 1 = (couponDrawing f).strand (legEquivFin X Y p) := by
        funext s
        show _ = legCurve ((legEquivFin X Y).symm (legEquivFin X Y p)) s
        rw [Equiv.symm_apply_apply, bentLeg_one]
      exact e ▸ h3
    obtain ⟨rfl, e1, e2⟩ := IsVerticalEnd.unique h4 (isVerticalEnd_bentLeg p 1)
    refine ⟨_, a, ha, h1, h2, ?_⟩
    rw [Equiv.symm_apply_apply, e1, e2]
    exact isVerticalEnd_bentLeg p l

/-- Without a bend of its legs the drawing of a coupon is an elementary ribbon graph. -/
theorem isElementaryGraph_bentDrawing {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hX : ∀ p : Leg X Y, ε < footY p ∧ footY p < 1 - ε) (f : obj X ⟶ obj Y) :
    (bentDrawing hε hε' hX (left_mem_Icc.2 zero_le_one) f).IsElementaryGraph (0 : Fin 1) := by
  refine ⟨rfl, fun r => ?_, 1 / 2, fun r => ⟨footY ((legEquivFin X Y).symm r),
    fun s _ => ⟨rfl, ?_, rfl⟩⟩, fun q _ => rfl⟩
  · obtain ⟨p, rfl⟩ := (legEquivFin X Y).surjective r
    refine ⟨!p.isRight, p.isRight, (mem_legs_iff _).2 ⟨rfl, rfl⟩, ?_⟩
    show (bentLeg ((legEquivFin X Y).symm (legEquivFin X Y p)) 0 _).2.2 = _
    rw [Equiv.symm_apply_apply, Bool.not_not]
    exact congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) (isVerticalEnd_bentLeg p 0).1
  · show footY _ + 0 * _ = footY _
    rw [zero_mul, add_zero]

/-- **The drawing of a coupon can be deformed into an elementary ribbon graph**, whose coupon has
the colour of the drawing. -/
theorem exists_isElementaryGraph_isDeformableTo (f : obj X ⟶ obj Y) :
    ∃ (D : Diagram (boundary X) (boundary Y)) (c : Fin D.graph.coupons), D.IsElementaryGraph c ∧
      (couponDrawing f).IsDeformableTo D ∧
      Arrow.mk (D.colouring.coupon c) = Arrow.mk ((rowIso X).hom ≫ f ≫ (rowIso Y).inv) := by
  obtain ⟨a, ha, ha', h⟩ := (boundary X).exists_lt_snd_lt
  obtain ⟨b, hb, -, h'⟩ := (boundary Y).exists_lt_snd_lt
  have hε : 0 < min a b := lt_min ha hb
  have hε' : min a b < 1 / 2 := (min_le_left _ _).trans_lt ha'
  have hX (p : Leg X Y) : min a b < footY p ∧ footY p < 1 - min a b := by
    rcases p with j | j
    · obtain ⟨h₁, h₂⟩ := h _ ((mem_boundary_pts_iff X).2 ⟨j, rfl⟩)
      exact ⟨(min_le_left _ _).trans_lt h₁, h₂.trans_le (sub_le_sub_left (min_le_left _ _) 1)⟩
    · obtain ⟨h₁, h₂⟩ := h' _ ((mem_boundary_pts_iff Y).2 ⟨j, rfl⟩)
      exact ⟨(min_le_right _ _).trans_lt h₁, h₂.trans_le (sub_le_sub_left (min_le_right _ _) 1)⟩
  refine ⟨bentDrawing hε hε' hX (left_mem_Icc.2 zero_le_one) f, (0 : Fin 1),
    isElementaryGraph_bentDrawing hε hε' hX f, Relation.EqvGen.symm _ _ (.rel _ _ (.inr ?_)),
    Assembly.arrow_mk_eqToHom _ _ _⟩
  refine ⟨fun r z => bentLeg ((legEquivFin X Y).symm r) z.1 z.2, fun _ _ => (1, 0, 0),
    fun _ z => wideSquare (min a b) z.1 z.2, fun r => (contDiff_bentLeg _).contDiffOn,
    fun r => contDiffOn_const, fun c => ContDiff.contDiffOn ?_,
    fun t ht => ⟨bentDrawing hε hε' hX ht f, rfl⟩, rfl, ?_⟩
  · unfold wideSquare flatPlaque
    fun_prop
  · have h₁ : (couponDrawing f).strand = fun r => bentLeg ((legEquivFin X Y).symm r) 1 :=
      funext₂ fun r s => (bentLeg_one _ s).symm
    have h₂ : (couponDrawing f).plaque = fun _ => wideSquare (min a b) 1 :=
      funext fun _ => (wideSquare_one _).symm
    exact congrArg₂ (fun γ κ => (⟨RibbonDiagramB.couponGraph X Y, (couponDrawing f).colouring, γ,
      fun _ _ => (1, 0, 0), κ⟩ : Σ Γ : RibbonGraphB, Γ.Colouring C ×
        (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) × (Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ) ×
          (Fin Γ.coupons → ℝ × ℝ → ℝ × ℝ × ℝ))) h₁ h₂

end Published2.Links.RibbonGraph

end
