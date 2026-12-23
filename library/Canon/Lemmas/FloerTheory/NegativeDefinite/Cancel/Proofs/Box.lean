/-
A chart about the orbit joining a pair of critical points in a slab.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LowPart.Cancel

/-!
# The box about a connecting orbit

Two zeros of a gradient-like field in a slab, of neighbouring indices, are joined by one orbit.
Near it there are coordinates `(u, x)` in which `u` moves with a speed which is zero at `-1` and at
`0` and each coordinate of `x` grows or shrinks at unit rate.  The other orbits out of the lower
zero reach the upper level and those into the upper zero come from the lower level.  Upside down
the same holds with the two zeros interchanged.

## Main definitions

* `FloerTheory.NegativeDefinite.part s ε y`: the squared length of the coordinates with rate `s`.
* `FloerTheory.NegativeDefinite.IsPairBox`: the situation.

## Main results

* `FloerTheory.NegativeDefinite.IsPairBox.flip`: upside down.
* `FloerTheory.NegativeDefinite.IsPairBox.flow_axis_mem`: the axis is kept by the flow.
-/

noncomputable section

open Set Filter Function Canon Canon.MorseDynamics
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

variable {n : ℕ}

/-- The squared length of the coordinates off the axis with rate `s`. -/
def part (s : ℝ) (ε : Fin (n + 1) → ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ l, if l ≠ 0 ∧ ε l = s then y l ^ 2 else 0

/-- The field of the coordinates about a connecting orbit. -/
def pairVel (σ : ℝ → ℝ) (ε : Fin (n + 1) → ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun l => if l = 0 then σ (y 0) else ε l * y l

/-- A box about the axis. -/
def pairBox (ε : Fin (n + 1) → ℝ) (u₀ u₁ R : ℝ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {y | y 0 ∈ Icc u₀ u₁ ∧ part 1 ε y ≤ R ∧ part (-1) ε y ≤ R}

/-- The reflection of the axis which exchanges `-1` and `0`. -/
def axisFlip (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  y - (2 * y 0 + 1) • EuclideanSpace.single 0 1

section Coordinates

variable {σ : ℝ → ℝ} {ε : Fin (n + 1) → ℝ} {u₀ u₁ R s : ℝ}
  {y : EuclideanSpace ℝ (Fin (n + 1))}

/-- The squared lengths are not negative. -/
theorem part_nonneg : 0 ≤ part s ε y :=
  Finset.sum_nonneg fun l _ => by split_ifs <;> positivity

/-- A coordinate of a part is bounded by its length. -/
theorem sq_le_part {l : Fin (n + 1)} (hl : l ≠ 0) (hs : ε l = s) : y l ^ 2 ≤ part s ε y := by
  refine le_trans (le_of_eq (if_pos ⟨hl, hs⟩).symm)
    (Finset.single_le_sum (f := fun i => if i ≠ 0 ∧ ε i = s then y i ^ 2 else 0)
      (fun i _ => ?_) (Finset.mem_univ l))
  split_ifs <;> positivity

/-- The squared lengths are continuous. -/
theorem continuous_part : Continuous (part s ε) :=
  continuous_finsetSum _ fun l _ => by split_ifs <;> fun_prop

/-- The squared lengths are smooth. -/
theorem contDiff_part : ContDiff ℝ ∞ (part s ε) :=
  ContDiff.sum fun l _ => by
    split_ifs
    · exact (contDiff_euclidean.1 contDiff_id l).pow 2
    · exact contDiff_const

/-- The parts vanish on the axis. -/
theorem part_single (u : ℝ) : part s ε (EuclideanSpace.single 0 u) = 0 :=
  Finset.sum_eq_zero fun l _ => by
    by_cases h : l ≠ 0 ∧ ε l = s
    · simp [h]
    · exact if_neg h

/-- A point whose parts vanish is on the axis. -/
theorem eq_single_of_part (hε : ∀ l, l ≠ 0 → ε l = 1 ∨ ε l = -1) (h₁ : part 1 ε y = 0)
    (h₂ : part (-1) ε y = 0) : y = EuclideanSpace.single 0 (y 0) := by
  ext l
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  rw [PiLp.single_apply, if_neg hl]
  refine sq_eq_zero_iff.1 (le_antisymm ?_ (sq_nonneg _))
  rcases hε l hl with h | h
  · exact h₁ ▸ sq_le_part hl h
  · exact h₂ ▸ sq_le_part hl h

/-- The speed along the axis. -/
theorem pairVel_apply_zero : pairVel σ ε y 0 = σ (y 0) := by simp [pairVel]

/-- The rates off the axis. -/
theorem pairVel_apply {l : Fin (n + 1)} (hl : l ≠ 0) : pairVel σ ε y l = ε l * y l := by
  simp [pairVel, hl]

/-- A box is compact. -/
theorem isCompact_pairBox (hε : ∀ l, l ≠ 0 → ε l = 1 ∨ ε l = -1) :
    IsCompact (pairBox ε u₀ u₁ R) := by
  have hclosed : IsClosed (pairBox ε u₀ u₁ R) :=
    ((isClosed_Icc.preimage (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      y 0)).inter ((isClosed_le continuous_part continuous_const).inter
        (isClosed_le continuous_part continuous_const)))
  refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (n + 1))))
    (r := Real.sqrt ((n + 1) * (u₀ ^ 2 + u₁ ^ 2 + |R|)))).subset fun y hy =>
      mem_closedBall_zero_iff.2 ?_
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hb : ∀ l, ‖y l‖ ^ 2 ≤ u₀ ^ 2 + u₁ ^ 2 + |R| := fun l => by
    rw [Real.norm_eq_abs, sq_abs]
    rcases eq_or_ne l 0 with rfl | hl
    · rcases le_total 0 (y 0) with h | h
      · nlinarith [hy.1.2, sq_nonneg u₀, abs_nonneg R]
      · nlinarith [hy.1.1, sq_nonneg u₁, abs_nonneg R]
    · rcases hε l hl with h | h
      · linarith [(sq_le_part (y := y) hl h).trans hy.2.1, le_abs_self R, sq_nonneg u₀,
          sq_nonneg u₁]
      · linarith [(sq_le_part (y := y) hl h).trans hy.2.2, le_abs_self R, sq_nonneg u₀,
          sq_nonneg u₁]
  refine (Finset.sum_le_sum fun l _ => hb l).trans (le_of_eq ?_)
  simp
  ring

/-- The reflected coordinate along the axis. -/
theorem axisFlip_zero : axisFlip y 0 = -1 - y 0 := by
  simp [axisFlip]
  ring

/-- The reflection keeps the other coordinates. -/
theorem axisFlip_of_ne {l : Fin (n + 1)} (hl : l ≠ 0) : axisFlip y l = y l := by
  simp [axisFlip, hl]

/-- The reflection is an involution. -/
theorem axisFlip_axisFlip : axisFlip (axisFlip y) = y := by
  ext l
  rcases eq_or_ne l 0 with rfl | hl
  · rw [axisFlip_zero, axisFlip_zero]; ring
  · rw [axisFlip_of_ne hl, axisFlip_of_ne hl]

/-- The reflection exchanges the parts when the rates change sign. -/
theorem part_axisFlip : part s (fun l => -ε l) (axisFlip y) = part (-s) ε y :=
  Finset.sum_congr rfl fun l _ => by
    by_cases h : l ≠ 0 ∧ ε l = -s
    · rw [if_pos h, if_pos ⟨h.1, by linarith [h.2]⟩, axisFlip_of_ne h.1]
    · rw [if_neg h, if_neg fun h' => h ⟨h'.1, by linarith [h'.2]⟩]

/-- The reflection as a homeomorphism. -/
def axisFlipHomeomorph (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) where
  toFun := axisFlip
  invFun := axisFlip
  left_inv _ := axisFlip_axisFlip
  right_inv _ := axisFlip_axisFlip
  continuous_toFun := by unfold axisFlip; fun_prop
  continuous_invFun := by unfold axisFlip; fun_prop

/-- The reflection is smooth. -/
theorem contDiff_axisFlip : ContDiff ℝ ∞ (axisFlip (n := n)) :=
  contDiff_id.sub (((contDiff_const.mul
    ((EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff)).add contDiff_const).smul contDiff_const)

/-- The derivative of the reflection. -/
theorem hasFDerivAt_axisFlip : HasFDerivAt axisFlip
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n + 1))) -
      ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 0 1)) y :=
  (hasFDerivAt_id y).sub ((((EuclideanSpace.proj (0 : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt (x := y)).const_mul 2 |>.add_const
      1).smul_const _)

end Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  [IsManifold (𝓡 (n + 1)) ∞ M]

/-- In the slab of `f` between `b` and `c` the part `O` has two zeros of `X`, at `-1` and `0` on
the axis of the chart `e`, in whose box about the axis the field has speed `σ` along it and rates
`ε` off it.  Apart from the segment between them the orbits out of `-1` reach the upper level and
those into `0` come from the lower one. -/
structure IsPairBox (f : M → ℝ) (X : M → EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ → M → M)
    (O : Set M) (b c : ℝ) (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    (σ : ℝ → ℝ) (ε : Fin (n + 1) → ℝ) (u₀ u₁ R : ℝ) : Prop where
  isFlowOf : IsFlowOf φ X
  contMDiff_height : ContMDiff (𝓡 (n + 1)) 𝓘(ℝ, ℝ) ∞ f
  contMDiff_field : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)).tangent ∞
    fun x => (⟨x, X x⟩ : TangentBundle (𝓡 (n + 1)) M)
  lt : b < c
  isOpen : IsOpen O
  mem_Ioo : ∀ x ∈ O, f x ∈ Ioo b c
  mem_of_mem_closure : ∀ x ∈ closure O, f x ∈ Ioo b c → x ∈ O
  rise_level : ∀ x, f x = b ∨ f x = c → 0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x (X x)
  rise : ∀ x ∈ O, x ≠ e.symm (EuclideanSpace.single 0 (-1)) →
    x ≠ e.symm (EuclideanSpace.single 0 0) → 0 < differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x (X x)
  mem_atlas : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M
  sign : ∀ l, l ≠ 0 → ε l = 1 ∨ ε l = -1
  left_lt : u₀ < -1
  right_pos : 0 < u₁
  radius_pos : 0 < R
  box_subset : pairBox ε u₀ u₁ R ⊆ e.target
  box_mem : e.symm '' pairBox ε u₀ u₁ R ⊆ O
  continuous_speed : Continuous σ
  speed_zero : σ (-1) = 0 ∧ σ 0 = 0
  speed_neg : ∀ u ∈ Icc u₀ u₁, u < -1 ∨ 0 < u → σ u < 0
  field : ∀ y ∈ e.target,
    differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y (pairVel σ ε y) = X (e.symm y)
  ascends : ∀ y ∈ pairBox ε u₀ u₁ R, part (-1) ε y = 0 → y 0 ≤ 0 →
    (part 1 ε y = 0 → y 0 < -1) → ∃ t, c < f (φ t (e.symm y))
  descends : ∀ y ∈ pairBox ε u₀ u₁ R, part 1 ε y = 0 → -1 ≤ y 0 →
    (part (-1) ε y = 0 → 0 < y 0) → ∃ t, f (φ t (e.symm y)) < b

namespace IsPairBox

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {O : Set M}
  {b c : ℝ} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ}
  {ε : Fin (n + 1) → ℝ} {u₀ u₁ R : ℝ} (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R)

include h

/-- A shorter box. -/
theorem mono {v₀ v₁ : ℝ} (h₀ : u₀ ≤ v₀) (h₁ : v₁ ≤ u₁) (hv₀ : v₀ < -1) (hv₁ : 0 < v₁) :
    IsPairBox f X φ O b c e σ ε v₀ v₁ R := by
  have hsub : pairBox ε v₀ v₁ R ⊆ pairBox ε u₀ u₁ R := fun y hy =>
    ⟨⟨h₀.trans hy.1.1, hy.1.2.trans h₁⟩, hy.2⟩
  exact { h with
    left_lt := hv₀
    right_pos := hv₁
    box_subset := hsub.trans h.box_subset
    box_mem := (image_mono hsub).trans h.box_mem
    speed_neg := fun u hu => h.speed_neg u ⟨h₀.trans hu.1, hu.2.trans h₁⟩
    ascends := fun y hy => h.ascends y (hsub hy)
    descends := fun y hy => h.descends y (hsub hy) }

/-- **Upside down** the zeros are interchanged. -/
theorem flip : IsPairBox (fun x => -f x) (fun x => -X x) (fun t => φ (-t)) O (-c) (-b)
    (e.transHomeomorph (axisFlipHomeomorph n)) (fun u => σ (-1 - u)) (fun l => -ε l)
    (-1 - u₁) (-1 - u₀) R := by
  set e' := e.transHomeomorph (axisFlipHomeomorph n)
  have hsymm : ∀ y, e'.symm y = e.symm (axisFlip y) := fun y => rfl
  have hbox : ∀ y, y ∈ pairBox (fun l => -ε l) (-1 - u₁) (-1 - u₀) R →
      axisFlip y ∈ pairBox ε u₀ u₁ R := fun y hy => by
    have h1 := part_axisFlip (s := -1) (ε := fun l => -ε l) (y := y)
    have h2 := part_axisFlip (s := 1) (ε := fun l => -ε l) (y := y)
    simp only [neg_neg] at h1 h2
    refine ⟨?_, h2.trans_le hy.2.2, h1.trans_le hy.2.1⟩
    rw [axisFlip_zero]
    exact ⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩
  have hsingle : ∀ u : ℝ, axisFlip (EuclideanSpace.single (0 : Fin (n + 1)) u) =
      EuclideanSpace.single 0 (-1 - u) := fun u => by
    ext l
    rcases eq_or_ne l 0 with rfl | hl
    · simp [axisFlip_zero]
    · simp [axisFlip_of_ne hl, hl]
  have hdneg : ∀ x, differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun z => -f z) x (-X x) =
      differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x (X x) := fun x => by
    have e : differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) (fun z => -f z) x =
        -differential (𝓡 (n + 1)) 𝓘(ℝ, ℝ) f x := mfderiv_neg
    simp [e]
  refine
    { isFlowOf := h.isFlowOf.reverse
      contMDiff_height := h.contMDiff_height.neg
      contMDiff_field := h.contMDiff_field.neg_section
      lt := neg_lt_neg h.lt
      isOpen := h.isOpen
      mem_Ioo := fun x hx => ⟨neg_lt_neg (h.mem_Ioo x hx).2, neg_lt_neg (h.mem_Ioo x hx).1⟩
      mem_of_mem_closure := fun x hx hv =>
        h.mem_of_mem_closure x hx ⟨by linarith [hv.2], by linarith [hv.1]⟩
      rise_level := fun x hx => by
        rw [hdneg]
        exact h.rise_level x (by rcases hx with hx | hx <;> [right; left] <;> linarith)
      rise := fun x hx h1 h0 => by
        rw [hdneg]
        rw [hsymm, hsingle] at h1 h0
        norm_num at h1 h0
        exact h.rise x hx h0 h1
      mem_atlas := ?_
      sign := fun l hl => (h.sign l hl).symm.imp (fun e => by simp [e]) fun e => by simp [e]
      left_lt := by linarith [h.right_pos]
      right_pos := by linarith [h.left_lt]
      radius_pos := h.radius_pos
      box_subset := fun y hy => h.box_subset (hbox y hy)
      box_mem := by
        rintro _ ⟨y, hy, rfl⟩
        exact h.box_mem ⟨_, hbox y hy, (hsymm y).symm⟩
      continuous_speed := h.continuous_speed.comp (by fun_prop)
      speed_zero := by norm_num [h.speed_zero]
      speed_neg := fun u hu hout => h.speed_neg _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
        (hout.symm.imp (fun h' => by linarith) fun h' => by linarith)
      field := fun y hy => ?_
      ascends := fun y hy h₂ hu hex => ?_
      descends := fun y hy h₁ hu hex => ?_ }
  · exact e'.mem_maximalAtlas_of_contMDiffOn
      (contDiff_axisFlip.contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas h.mem_atlas))
      ((contMDiffOn_symm_of_mem_maximalAtlas h.mem_atlas).comp
        contDiff_axisFlip.contMDiff.contMDiffOn fun _ hy => hy)
  · have hy' : axisFlip y ∈ e.target := hy
    rw [hsymm]
    have hcomp : differential (𝓡 (n + 1)) (𝓡 (n + 1)) e'.symm y =
        (differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm (axisFlip y)).comp (fderiv ℝ axisFlip y) := by
      show mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (e.symm ∘ axisFlip) y = _
      rw [mfderiv_comp y ((mdifferentiable_chart h.mem_atlas).mdifferentiableAt_symm hy')
        (hasFDerivAt_axisFlip.differentiableAt.mdifferentiableAt), mfderiv_eq_fderiv]
      rfl
    rw [hcomp, ContinuousLinearMap.comp_apply, hasFDerivAt_axisFlip.fderiv,
      ← h.field _ hy', ← map_neg]
    congr 1
    ext l
    rcases eq_or_ne l 0 with rfl | hl
    · simp [pairVel, axisFlip_zero]
      ring
    · simp [pairVel, axisFlip_of_ne hl, hl]
  · have h1 := part_axisFlip (s := -1) (ε := fun l => -ε l) (y := y)
    have h2 := part_axisFlip (s := 1) (ε := fun l => -ε l) (y := y)
    simp only [neg_neg] at h1 h2
    obtain ⟨t, ht⟩ := h.descends _ (hbox y hy) (h2.trans h₂)
      (by rw [axisFlip_zero]; linarith)
      (fun he => by
        have := hex (h1 ▸ he)
        rw [axisFlip_zero]; linarith)
    exact ⟨-t, by rw [hsymm, neg_neg]; linarith⟩
  · have h1 := part_axisFlip (s := -1) (ε := fun l => -ε l) (y := y)
    have h2 := part_axisFlip (s := 1) (ε := fun l => -ε l) (y := y)
    simp only [neg_neg] at h1 h2
    obtain ⟨t, ht⟩ := h.ascends _ (hbox y hy) (h1.trans h₁)
      (by rw [axisFlip_zero]; linarith)
      (fun he => by
        have := hex (h2 ▸ he)
        rw [axisFlip_zero]; linarith)
    exact ⟨-t, by rw [hsymm, neg_neg]; linarith⟩

/-- The two points of rest are fixed. -/
theorem flow_rest [T2Space M] {u : ℝ} (hu : u = -1 ∨ u = 0) (t : ℝ) :
    φ t (e.symm (EuclideanSpace.single 0 u)) = e.symm (EuclideanSpace.single 0 u) := by
  refine h.isFlowOf.eq_self_of_field_eq_zero h.contMDiff_field ?_ t
  have hy : EuclideanSpace.single 0 u ∈ pairBox ε u₀ u₁ R :=
    ⟨by rcases hu with rfl | rfl <;> constructor <;> simp <;>
      linarith [h.left_lt, h.right_pos],
      (part_single u).trans_le h.radius_pos.le, (part_single u).trans_le h.radius_pos.le⟩
  have hz : pairVel σ ε (EuclideanSpace.single 0 u) = 0 := by
    ext l
    rcases eq_or_ne l 0 with rfl | hl
    · rcases hu with rfl | rfl <;> simp [pairVel, h.speed_zero]
    · simp [pairVel, hl]
  rw [← h.field _ (h.box_subset hy), hz, map_zero]

end IsPairBox

/-- The coordinates of an orbit of a field read in a chart. -/
theorem hasDerivAt_coord {θ : ℝ → M → M} {Z : M → EuclideanSpace ℝ (Fin (n + 1))}
    (hθ : IsFlowOf θ Z) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M)
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hV : ∀ y ∈ e.target, differential (𝓡 (n + 1)) (𝓡 (n + 1)) e.symm y (V y) = Z (e.symm y))
    {x : M} {t : ℝ} (ht : θ t x ∈ e.source) (l : Fin (n + 1)) :
    HasDerivAt (fun r => e (θ r x) l) (V (e (θ t x)) l) t := by
  have hg : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) e (θ t x) :=
    (mdifferentiable_chart he).mdifferentiableAt ht
  have hval : differential (𝓡 (n + 1)) (𝓡 (n + 1)) e (θ t x) (Z (θ t x)) = V (e (θ t x)) := by
    have h1 := hV _ (e.map_source ht)
    have h2 := differential_mfderiv_symm he (e.map_source ht) (V (e (θ t x)))
    rw [h1] at h2
    rwa [e.left_inv ht] at h2
  have hcomp : HasFDerivAt (fun r => e (θ r x))
      ((differential (𝓡 (n + 1)) (𝓡 (n + 1)) e (θ t x)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ (Z (θ t x)))) t := by
    have hm : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 (n + 1)) (fun r => e (θ r x)) t
        ((differential (𝓡 (n + 1)) (𝓡 (n + 1)) e (θ t x)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (Z (θ t x)))) := by
      refine (hg.hasMFDerivAt.comp t (hθ.isIntegralCurve x t)).congr_mfderiv
        (ContinuousLinearMap.ext fun a => ?_)
      rfl
    exact hasMFDerivAt_iff_hasFDerivAt.1 hm
  refine ((EuclideanSpace.proj l :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hcomp.hasDerivAt).congr_deriv ?_
  simp [hval]

/-- The squared lengths of the two parts grow and shrink at twice unit rate. -/
theorem hasDerivAt_part {ε : Fin (n + 1) → ℝ} {c : ℝ → EuclideanSpace ℝ (Fin (n + 1))}
    {t s : ℝ} (hc : ∀ l, l ≠ 0 → HasDerivAt (fun r => c r l) (ε l * c t l) t) :
    HasDerivAt (fun r => part s ε (c r)) (2 * s * part s ε (c t)) t := by
  have hsum : HasDerivAt (fun r => part s ε (c r))
      (∑ l, if l ≠ 0 ∧ ε l = s then 2 * s * c t l ^ 2 else 0) t := by
    refine HasDerivAt.fun_sum fun l _ => ?_
    by_cases h : l ≠ 0 ∧ ε l = s
    · simp only [if_pos h]
      refine ((hc l h.1).pow 2).congr_deriv ?_
      rw [h.2]
      push_cast
      ring
    · simp only [if_neg h]
      exact hasDerivAt_const t 0
  refine hsum.congr_deriv ?_
  rw [part, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

/-- A solution of `v' = k v` on an interval is its initial value times the exponential. -/
theorem eq_exp_mul {v : ℝ → ℝ} {k a b : ℝ} (hv : ∀ t ∈ Icc a b, HasDerivAt v (k * v t) t)
    {t : ℝ} (ht : t ∈ Icc a b) : v t = Real.exp (k * (t - a)) * v a := by
  have hd : ∀ r ∈ Icc a b, HasDerivAt (fun r => Real.exp (-(k * (r - a))) * v r) 0 r := by
    intro r hr
    have h1 : HasDerivAt (fun r => -(k * (r - a))) (-k) r :=
      ((((hasDerivAt_id' r).sub_const a).const_mul k).fun_neg).congr_deriv (by ring)
    refine (h1.exp.mul (hv r hr)).congr_deriv ?_
    ring
  have h := constant_of_has_deriv_right_zero
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hd r (Ico_subset_Icc_self hr)).hasDerivWithinAt) t ht
  simp only [sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul] at h
  rw [← h, ← mul_assoc, ← Real.exp_add]
  simp

namespace IsPairBox

variable {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin (n + 1))} {φ : ℝ → M → M} {O : Set M}
  {b c : ℝ} {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ}
  {ε : Fin (n + 1) → ℝ} {u₀ u₁ R : ℝ}

/-- The axis from the lower zero to a point not before the upper one is kept by the flow. -/
theorem flow_axis_mem [T2Space M] (h : IsPairBox f X φ O b c e σ ε u₀ u₁ R) {r u : ℝ}
    (hr : r ∈ Icc 0 u₁) (hu : u ∈ Icc (-1) r) {t : ℝ} (ht : 0 ≤ t) :
    ∃ v ∈ Icc (-1) r, φ t (e.symm (EuclideanSpace.single 0 u)) =
      e.symm (EuclideanSpace.single 0 v) := by
  have hsingle : Continuous fun v : ℝ =>
      (EuclideanSpace.single 0 v : EuclideanSpace ℝ (Fin (n + 1))) :=
    MorseDynamics.continuous_single_zero
  have hseg : ∀ v ∈ Icc (-1) r,
      (EuclideanSpace.single 0 v : EuclideanSpace ℝ (Fin (n + 1))) ∈ pairBox ε u₀ u₁ R :=
    fun v hv => ⟨⟨by simp; linarith [hv.1, h.left_lt], by simp; linarith [hv.2, hr.2]⟩,
      (part_single v).trans_le h.radius_pos.le, (part_single v).trans_le h.radius_pos.le⟩
  set S := (fun v => e.symm (EuclideanSpace.single 0 v)) '' Icc (-1) r
  have hS : IsClosed S := (isCompact_Icc.image_of_continuousOn
    (e.continuousOn_symm.comp hsingle.continuousOn fun v hv => h.box_subset (hseg v hv))).isClosed
  set x := e.symm (EuclideanSpace.single 0 u)
  have hcx : Continuous fun t => φ t x :=
    h.isFlowOf.continuous.comp (continuous_id.prodMk continuous_const)
  suffices Icc 0 t ⊆ (fun t => φ t x) ⁻¹' S by
    obtain ⟨v, hv, e'⟩ := this (right_mem_Icc.2 ht)
    exact ⟨v, hv, e'.symm⟩
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin
    ((hS.preimage hcx).inter isClosed_Icc) ?_ fun s hs => ?_
  · simp only [mem_preimage, h.isFlowOf.map_zero]
    exact ⟨u, hu, rfl⟩
  obtain ⟨v, hv, hsv⟩ := hs.1
  -- a point of rest stays
  by_cases hrest : v = -1 ∨ v = 0
  · refine Eventually.of_forall fun s' => ⟨v, hv, ?_⟩
    show e.symm (EuclideanSpace.single 0 v) = φ s' x
    have hsv' : e.symm (EuclideanSpace.single 0 v) = φ s x := hsv
    rw [show s' = (s' - s) + s by ring, h.isFlowOf.map_add, ← hsv', h.flow_rest hrest]
  push Not at hrest
  have hsv : e.symm (EuclideanSpace.single 0 v) = φ s x := hsv
  have hsrc : φ s x ∈ e.source := hsv ▸ e.map_target (h.box_subset (hseg v hv))
  have hes : e (φ s x) = EuclideanSpace.single 0 v := by
    rw [← hsv]
    exact e.right_inv (h.box_subset (hseg v hv))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 ((e.open_source.preimage hcx).mem_nhds hsrc)
  set w := fun r => e (φ r x)
  have hder : ∀ r ∈ Ico s (s + δ), ∀ l, HasDerivAt (fun q => w q l) (pairVel σ ε (w r) l) r :=
    fun q hq l => hasDerivAt_coord h.isFlowOf h.mem_atlas h.field
      (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
        linarith [hq.1, hq.2])) l
  have hoff : ∀ q ∈ Ico s (s + δ), ∀ l, l ≠ 0 → w q l = 0 := fun q hq l hl => by
    rw [eq_exp_mul (v := fun q => w q l) (k := ε l) (a := s) (b := q)
      (fun q' hq' => by
        simpa [pairVel_apply hl] using hder q' ⟨hq'.1, hq'.2.trans_lt hq.2⟩ l)
      ⟨hq.1, le_rfl⟩]
    simp [w, hes, hl]
  have h0 : HasDerivAt (fun q => w q 0) (σ v) s := by
    simpa [pairVel_apply_zero, w, hes] using hder s ⟨le_rfl, by linarith⟩ 0
  have hlo : ∀ᶠ q in 𝓝[>] s, -1 < w q 0 :=
    (h0.continuousAt.eventually (eventually_gt_nhds (by
      simp only [w, hes]; simp
      exact lt_of_le_of_ne hv.1 (Ne.symm hrest.1)))).filter_mono nhdsWithin_le_nhds
  have hhi : ∀ᶠ q in 𝓝[>] s, w q 0 ≤ r := by
    rcases hv.2.eq_or_lt with e' | e'
    · have hneg : σ v < 0 := h.speed_neg v
        ⟨by linarith [h.left_lt, hv.1], e'.trans_le hr.2⟩
        (Or.inr (lt_of_le_of_ne (e'.symm ▸ hr.1) (Ne.symm hrest.2)))
      have hs0 : w s 0 = r := by simp [w, hes, e']
      filter_upwards [((hasDerivAt_iff_tendsto_slope.1 h0).mono_left
          (nhdsWithin_mono s fun q (hq : s < q) => (hq.ne' : q ≠ s))).eventually
          (eventually_lt_nhds hneg), self_mem_nhdsWithin] with q hq (hsq : s < q)
      rw [slope_def_field, hs0] at hq
      rcases div_neg_iff.1 hq with h' | h' <;> linarith [h'.1, h'.2]
    · exact ((h0.continuousAt.eventually (eventually_lt_nhds (show w s 0 < r by
        simp [w, hes, e']))).filter_mono nhdsWithin_le_nhds).mono fun q hq => hq.le
  filter_upwards [hlo, hhi, Ioo_mem_nhdsGT (show s < s + δ by linarith)] with q h1 h2 h3
  refine ⟨w q 0, ⟨h1.le, h2⟩, ?_⟩
  have hw : w q = EuclideanSpace.single 0 (w q 0) := by
    ext l
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · simp [hl, hoff q ⟨h3.1.le, h3.2⟩ l hl]
  show e.symm (EuclideanSpace.single 0 (w q 0)) = φ q x
  rw [← hw]
  exact e.left_inv (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;>
    linarith [h3.1, h3.2]))

end IsPairBox

end FloerTheory.NegativeDefinite
