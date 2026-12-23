/-
Stacking relative 2-handlebodies.
-/
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Map

/-!
# Composition of relative 2-handlebodies

A relative 2-handlebody built on `M_{s,t}` and one built on `M_{t,u}` are glued along the thickened
`M_t` at the top of the first and at the bottom of the second.  On the front face the second slab is
put on the first one.  The two half-balls that are the feet of a handle of `M_t` on the ceiling of
the first slab, and those on the floor of the second one, become two full balls: the handle of
`M_t × [0, 1]` becomes a 1-handle of the composite.

## Main definitions

* `FurtherNotions.RelativeHandlebody.Handlebody.stack`: the composite.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.trace_stack`: the framed link of the composite is drawn
  as the union of the two framed links.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-! ### Translations and standard feet -/

/-- The coordinates of a raised point. -/
theorem raise_apply (z : ℝ) (p : Space) (i : Fin 3) :
    raise z p i = p i + if i = 2 then z else 0 := by
  simp [raise]

/-- Raising a point keeps its first coordinate. -/
@[simp] theorem raise_apply_zero (z : ℝ) (p : Space) : raise z p 0 = p 0 := by
  simp [raise_apply]

/-- Raising a point keeps its second coordinate. -/
@[simp] theorem raise_apply_one (z : ℝ) (p : Space) : raise z p 1 = p 1 := by
  simp [raise_apply]

/-- Raising a point by `z` adds `z` to its height. -/
@[simp] theorem raise_apply_two (z : ℝ) (p : Space) : raise z p 2 = p 2 + z := by
  simp [raise_apply]

/-- Raising is smooth. -/
theorem contDiff_raise (z : ℝ) : ContDiff ℝ ∞ (raise z) :=
  contDiff_id.add contDiff_const

/-- Raising is injective. -/
theorem injective_raise (z : ℝ) : Injective (raise z) :=
  add_left_injective _

/-- Raising by zero is the identity. -/
theorem raise_zero : raise 0 = id := by
  ext p i
  simp [raise_apply]

/-- Raising twice is raising by the sum. -/
theorem raise_raise (z z' : ℝ) (p : Space) : raise z (raise z' p) = raise (z' + z) p := by
  ext i
  fin_cases i <;> simp [raise_apply, add_assoc]

/-- Raising does not change the derivative of a map to space. -/
theorem fderiv_raise_comp (z : ℝ) (f : Space → Space) (v : Space) :
    fderiv ℝ (fun w => raise z (f w)) v = fderiv ℝ f v :=
  fderiv_add_const _

/-- The derivative of raising is the identity. -/
theorem fderiv_raise (z : ℝ) (v : Space) :
    fderiv ℝ (raise z) v = ContinuousLinearMap.id ℝ Space :=
  (fderiv_raise_comp z id v).trans fderiv_id

/-- The attaching maps `F`, raised by `z`. -/
def raiseFeet (z : ℝ) (F : Set AttachingMap) : Set AttachingMap :=
  (fun φ b v => raise z (φ b v)) '' F

/-- Raised feet are feet. -/
theorem IsFeet.raise {F : Set AttachingMap} (h : IsFeet F) (z : ℝ) : IsFeet (raiseFeet z F) where
  finite := h.finite.image _
  contDiff := by
    rintro _ ⟨φ, hφ, rfl⟩ b
    exact (contDiff_raise z).comp (h.contDiff φ hφ b)
  injective := by
    rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩ b c v hv w hw e
    obtain ⟨rfl, h1, h2⟩ := h.injective φ hφ ψ hψ b c v hv w hw (injective_raise z e)
    exact ⟨rfl, h1, h2⟩
  det_false_pos := by
    rintro _ ⟨φ, hφ, rfl⟩ v hv
    rw [fderiv_raise_comp]
    exact h.det_false_pos φ hφ v hv
  det_true_neg := by
    rintro _ ⟨φ, hφ, rfl⟩ v hv
    rw [fderiv_raise_comp]
    exact h.det_true_neg φ hφ v hv

/-- The union of two families of feet that are disjoint apart from common members. -/
theorem IsFeet.union {F F' : Set AttachingMap} (h : IsFeet F) (h' : IsFeet F')
    (hd : ∀ φ ∈ F, ∀ ψ ∈ F', ∀ b c, ∀ v ∈ closedBall (0 : Space) 2, ∀ w ∈ closedBall (0 : Space) 2,
      φ b v = ψ c w → φ ∈ F' ∨ ψ ∈ F) : IsFeet (F ∪ F') where
  finite := h.finite.union h'.finite
  contDiff φ hφ := hφ.elim (h.contDiff φ) (h'.contDiff φ)
  injective := by
    have key : ∀ φ ∈ F, ∀ ψ ∈ F', ∀ b c, ∀ v ∈ closedBall (0 : Space) 2,
        ∀ w ∈ closedBall (0 : Space) 2, φ b v = ψ c w → φ = ψ ∧ b = c ∧ v = w :=
      fun φ hφ ψ hψ b c v hv w hw e => (hd φ hφ ψ hψ b c v hv w hw e).elim
        (fun hφ' => h'.injective φ hφ' ψ hψ b c v hv w hw e)
        fun hψ' => h.injective φ hφ ψ hψ' b c v hv w hw e
    rintro φ (hφ | hφ) ψ (hψ | hψ) b c v hv w hw e
    · exact h.injective φ hφ ψ hψ b c v hv w hw e
    · exact key φ hφ ψ hψ b c v hv w hw e
    · obtain ⟨h1, h2, h3⟩ := key ψ hψ φ hφ c b w hw v hv e.symm
      exact ⟨h1.symm, h2.symm, h3.symm⟩
    · exact h'.injective φ hφ ψ hψ b c v hv w hw e
  det_false_pos φ hφ := hφ.elim (h.det_false_pos φ) (h'.det_false_pos φ)
  det_true_neg φ hφ := hφ.elim (h.det_true_neg φ) (h'.det_true_neg φ)

/-- A raised standard foot is the standard foot at the raised height. -/
theorem raise_standardFoot (z : ℝ) (i : ℕ) (z' : ℝ) :
    (fun b v => raise z (standardFoot i z' b v)) = standardFoot i (z' + z) := by
  ext b v j
  cases b <;> fin_cases j <;> simp [standardFoot, raise_apply] <;> ring

/-- Raised standard feet are the standard feet at the raised height. -/
theorem raiseFeet_standardFeet (z : ℝ) (n : ℕ) (z' : ℝ) :
    raiseFeet z (standardFeet n z') = standardFeet n (z' + z) := by
  ext φ
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, raise_standardFoot z i z'⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, ⟨i, hi, rfl⟩, raise_standardFoot z i z'⟩

/-- The standard feet at height `z` are those at height zero, raised by `z`. -/
theorem standardFeet_eq_raiseFeet (n : ℕ) (z : ℝ) :
    standardFeet n z = raiseFeet z (standardFeet n 0) := by
  rw [raiseFeet_standardFeet, zero_add]

/-- Raising respects unions of families of feet. -/
theorem raiseFeet_union (z : ℝ) (F F' : Set AttachingMap) :
    raiseFeet z (F ∪ F') = raiseFeet z F ∪ raiseFeet z F' :=
  image_union _ _ _

/-- The height of a point of a standard foot. -/
theorem standardFoot_apply_two (i : ℕ) (z : ℝ) (b : Bool) (v : Space) :
    standardFoot i z b v 2 = z + v 2 / 8 := by
  cases b <;> rfl

/-- The centre of a standard foot lies at its height. -/
theorem standardFoot_zero_two (i : ℕ) (z : ℝ) (b : Bool) : standardFoot i z b 0 2 = z := by
  simp [standardFoot_apply_two]

/-- The height of a point of the ball of radius two is at most two in absolute value. -/
theorem abs_apply_two_le {v : Space} (hv : v ∈ closedBall (0 : Space) 2) : |v 2| ≤ 2 :=
  (PiLp.norm_apply_le v 2).trans (mem_closedBall_zero_iff.1 hv)

/-- The points of the standard feet at height `z` have heights within `1 / 4` of `z`. -/
theorem abs_sub_le_of_mem_standardFeet {n : ℕ} {z : ℝ} {φ : AttachingMap}
    (hφ : φ ∈ standardFeet n z) (b : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2) :
    |φ b v 2 - z| ≤ 1 / 4 := by
  obtain ⟨i, -, rfl⟩ := hφ
  rw [standardFoot_apply_two, add_sub_cancel_left, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
  linarith [abs_apply_two_le hv]

/-- The balls of the standard feet lie near the plane of their centres. -/
theorem abs_sub_le_of_mem_balls {n : ℕ} {z : ℝ} {p : Space} (hp : p ∈ balls (standardFeet n z)) :
    |p 2 - z| ≤ 1 / 4 := by
  obtain ⟨φ, hφ, b, v, hv, rfl⟩ := hp
  exact abs_sub_le_of_mem_standardFeet hφ b hv

/-- The handles of a handlebody are among those of its region. -/
theorem OneHandlebody.mem_feet {s t : ℕ} (V : OneHandlebody s t) {φ : AttachingMap}
    (hφ : φ ∈ V.handles) : φ ∈ V.region.feet :=
  Or.inl (Or.inr hφ)

/-- The coordinates of an inverted vector. -/
theorem invert_apply (v : Space) (i : Fin 3) : invert v i = (‖v‖ ^ 2)⁻¹ * v i := by
  simp [invert, EuclideanGeometry.inversion, dist_eq_norm]

/-- A map of space induces an embedding of front boundaries when it carries feet to feet and the
other feet do not meet the image of the region. -/
theorem Region.isEmbedding_of_feet {R R' : Region} {g : Space → Space} (hg : ContDiff ℝ ∞ g)
    (hi : Injective g) (hd : ∀ p, Injective (fderiv ℝ g p))
    (hc : ∀ p ∈ R.carrier, g p ∈ R'.carrier)
    (hf : ∀ φ ∈ R.feet, (fun b v => g (φ b v)) ∈ R'.feet)
    (hf' : ∀ ψ ∈ R'.feet, ∀ b, ∀ v ∈ closedBall (0 : Space) 2, ∀ p ∈ R.carrier, ψ b v = g p →
      ∃ φ ∈ R.feet, ψ = fun b v => g (φ b v))
    (hs : ∀ φ ∈ R.feet, ∀ b, ∀ v ∈ shell, φ b v ∈ R.carrier → φ (!b) (invert v) ∈ R.carrier) :
    R.IsEmbedding R' g where
  contDiff := hg
  injective_fderiv p _ := hd p
  mem_outside p hp := by
    refine ⟨hc p hp.1, fun h => ?_⟩
    simp only [mem_iUnion] at h
    obtain ⟨ψ, hψ, b, v, hv, e⟩ := h
    obtain ⟨φ, hφ, rfl⟩ := hf' ψ hψ b v (closedBall_subset_closedBall (by norm_num) hv) p hp.1 e
    exact hp.2 (mem_biUnion hφ (mem_iUnion.2 ⟨b, v, hv, hi e⟩))
  rel_iff p hp q hq := by
    constructor
    · rintro (e | ⟨ψ, hψ, b, v, hv, e, e'⟩)
      · exact Or.inl (hi e)
      · obtain ⟨φ, hφ, rfl⟩ := hf' ψ hψ b v (mem_closedBall_of_mem_shell hv) p hp.1 e.symm
        exact Or.inr ⟨φ, hφ, b, v, hv, hi e, hi e'⟩
    · rintro (rfl | ⟨φ, hφ, b, v, hv, rfl, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨_, hf φ hφ, b, v, hv, rfl, rfl⟩
  exists_eq_of_rel p hp q hq h := by
    obtain rfl | ⟨ψ, hψ, b, v, hv, e, rfl⟩ := h
    · exact ⟨p, hp, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := hf' ψ hψ b v (mem_closedBall_of_mem_shell hv) p hp.1 e.symm
    obtain rfl := hi e
    refine ⟨φ (!b) (invert v), ⟨hs φ hφ b v hv hp.1, fun h => ?_⟩, rfl⟩
    simp only [mem_iUnion] at h
    obtain ⟨ψ, hψ, c, w, hw, e'⟩ := h
    obtain ⟨-, -, rfl⟩ := R.isFeet.injective ψ hψ φ hφ c (!b) w
      (closedBall_subset_closedBall (by norm_num) hw) _
      (mem_closedBall_of_mem_shell (invert_mem_shell hv)) e'
    exact (invert_mem_shell hv).1.not_ge (mem_closedBall_zero_iff.1 hw)

/-! ### Stacking -/

namespace OneHandlebody

variable {s t u : ℕ} (V : OneHandlebody s t) (V' : OneHandlebody t u)

/-- The height of the slab is positive. -/
theorem height_pos : 0 < V.height :=
  one_pos.trans_le V.one_le_height

/-- The feet of the region are the standard feet on the floor, those of the handles and the standard
feet on the ceiling. -/
theorem region_feet : V.region.feet = standardFeet s 0 ∪ V.handles ∪ standardFeet t V.height :=
  rfl

/-- The region lies strictly between the floor and the ceiling. -/
theorem mem_region_carrier {p : Space} : p ∈ V.region.carrier ↔ 0 < p 2 ∧ p 2 < V.height :=
  Iff.rfl

variable {V} in
/-- The balls of the feet lie below the ceiling, except those of the feet on the ceiling. -/
theorem apply_two_lt {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (hφ' : φ ∉ standardFeet t V.height)
    (b : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2) : φ b v 2 < V.height := by
  obtain (hφ | hφ) | hφ := hφ
  · have := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)
    linarith [V.one_le_height]
  · exact (V.mem_slab φ hφ b v hv).2
  · exact absurd hφ hφ'

variable {V} in
/-- The balls of the feet lie above the floor, except those of the feet on the floor. -/
theorem apply_two_pos {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (hφ' : φ ∉ standardFeet s 0)
    (b : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2) : 0 < φ b v 2 := by
  obtain (hφ | hφ) | hφ := hφ
  · exact absurd hφ hφ'
  · exact (V.mem_slab φ hφ b v hv).1
  · have := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)
    linarith [V.one_le_height]

variable {V} in
/-- The identifications preserve the slab. -/
theorem apply_invert_mem_carrier {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (b : Bool) {v : Space}
    (hv : v ∈ shell) (h : φ b v ∈ V.region.carrier) : φ (!b) (invert v) ∈ V.region.carrier := by
  have hv' := mem_closedBall_of_mem_shell (invert_mem_shell hv)
  have hpos : 0 < (‖v‖ ^ 2)⁻¹ := inv_pos.2 (pow_pos (norm_pos_iff.2 (ne_zero_of_mem_shell hv)) 2)
  rw [mem_region_carrier] at h ⊢
  obtain (hφ | hφ) | hφ := hφ
  · have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ (!b) hv')
    obtain ⟨i, -, rfl⟩ := hφ
    rw [standardFoot_apply_two] at h h1 ⊢
    rw [invert_apply] at h1 ⊢
    have h2 : 0 < (‖v‖ ^ 2)⁻¹ * v 2 := mul_pos hpos (by linarith [h.1])
    exact ⟨by linarith, by linarith [V.one_le_height]⟩
  · exact V.mem_slab φ hφ _ _ hv'
  · have h1 := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ (!b) hv')
    obtain ⟨i, -, rfl⟩ := hφ
    rw [standardFoot_apply_two] at h h1 ⊢
    rw [invert_apply] at h1 ⊢
    have h2 : (‖v‖ ^ 2)⁻¹ * v 2 < 0 := mul_neg_of_pos_of_neg hpos (by linarith [h.2])
    exact ⟨by linarith [V.one_le_height], by linarith⟩

/-- The feet on the floor, of the handles and on the ceiling of the stacked slabs are the feet of
the first region and the raised feet of the second one. -/
theorem stack_feet : standardFeet s 0 ∪ (V.handles ∪ standardFeet t V.height ∪
    raiseFeet V.height V'.handles) ∪ standardFeet u (V.height + V'.height) =
      V.region.feet ∪ raiseFeet V.height V'.region.feet := by
  rw [region_feet, region_feet, raiseFeet_union, raiseFeet_union, raiseFeet_standardFeet,
    raiseFeet_standardFeet, zero_add, add_comm V'.height]
  ext φ
  simp only [mem_union]
  tauto

/-- The 1-handles of the composite: those of the two handlebodies and those of the thickened `M_t`
between them. -/
def stack : OneHandlebody s u where
  height := V.height + V'.height
  one_le_height := by linarith [V.one_le_height, V'.one_le_height]
  handles := V.handles ∪ standardFeet t V.height ∪ raiseFeet V.height V'.handles
  isFeet := by
    rw [stack_feet]
    refine V.isFeet.union (V'.isFeet.raise V.height) fun φ hφ ψ hψ b c v hv w hw e => ?_
    by_cases h1 : φ ∈ standardFeet t V.height
    · rw [standardFeet_eq_raiseFeet] at h1
      exact Or.inl (image_mono (subset_union_left.trans subset_union_left) h1)
    obtain ⟨ψ, hψ, rfl⟩ := hψ
    by_cases h2 : ψ ∈ standardFeet t 0
    · exact Or.inr (Or.inr ((standardFeet_eq_raiseFeet t V.height).ge (mem_image_of_mem _ h2)))
    have h3 := apply_two_lt hφ h1 b hv
    have h4 := apply_two_pos hψ h2 c hw
    rw [e, raise_apply_two] at h3
    linarith
  mem_slab := by
    have h1 := V.one_le_height
    have h2 := V'.one_le_height
    rintro φ ((hφ | hφ) | ⟨φ, hφ, rfl⟩) b v hv
    · have h := V.mem_slab φ hφ b v hv
      exact ⟨h.1, lt_trans h.2 (lt_add_of_pos_right _ V'.height_pos)⟩
    · have h := abs_le.1 (abs_sub_le_of_mem_standardFeet hφ b hv)
      exact ⟨show 0 < φ b v 2 by linarith, show φ b v 2 < _ by linarith⟩
    · have h := V'.mem_slab φ hφ b v hv
      have h3 : 0 < φ b v 2 := h.1
      have h4 : φ b v 2 < V'.height := h.2
      exact ⟨show 0 < raise V.height (φ b v) 2 by rw [raise_apply_two]; linarith,
        show raise V.height (φ b v) 2 < _ by rw [raise_apply_two]; linarith⟩

/-- The feet of the composite are those of the first handlebody and the raised feet of the second
one. -/
theorem stack_region_feet :
    (V.stack V').region.feet = V.region.feet ∪ raiseFeet V.height V'.region.feet :=
  stack_feet V V'

/-- The first handlebody is the lower part of the composite. -/
theorem isEmbedding_id : V.region.IsEmbedding (V.stack V').region id := by
  refine Region.isEmbedding_of_feet contDiff_id injective_id (fun p => ?_) (fun p hp => ?_)
    (fun φ hφ => ?_) (fun ψ hψ b v hv p hp e => ?_)
    fun φ hφ b v hv => apply_invert_mem_carrier hφ b hv
  · rw [fderiv_id]
    exact injective_id
  · rw [mem_region_carrier] at hp ⊢
    exact ⟨hp.1, hp.2.trans (lt_add_of_pos_right _ V'.height_pos)⟩
  · rw [stack_region_feet]
    exact Or.inl hφ
  · rw [stack_region_feet] at hψ
    obtain hψ | ⟨ψ, hψ, rfl⟩ := hψ
    · exact ⟨ψ, hψ, rfl⟩
    by_cases h : ψ ∈ standardFeet t 0
    · exact ⟨_, Or.inr ((standardFeet_eq_raiseFeet t V.height).ge (mem_image_of_mem _ h)), rfl⟩
    · have h1 := apply_two_pos hψ h b hv
      have h2 := ((mem_region_carrier V).1 hp).2
      rw [← id_eq p, ← e, raise_apply_two] at h2
      linarith

/-- The second handlebody is the upper part of the composite. -/
theorem isEmbedding_raise : V'.region.IsEmbedding (V.stack V').region (raise V.height) := by
  refine Region.isEmbedding_of_feet (contDiff_raise _) (injective_raise _) (fun p => ?_)
    (fun p hp => ?_) (fun φ hφ => ?_) (fun ψ hψ b v hv p hp e => ?_)
    fun φ hφ b v hv => apply_invert_mem_carrier hφ b hv
  · rw [fderiv_raise]
    exact injective_id
  · rw [mem_region_carrier] at hp ⊢
    rw [raise_apply_two, add_comm]
    exact ⟨add_pos V.height_pos hp.1, (add_lt_add_iff_left _).2 hp.2⟩
  · rw [stack_region_feet]
    exact Or.inr (mem_image_of_mem _ hφ)
  · rw [stack_region_feet] at hψ
    obtain hψ | ⟨ψ, hψ, rfl⟩ := hψ
    · by_cases h : ψ ∈ standardFeet t V.height
      · rw [standardFeet_eq_raiseFeet] at h
        obtain ⟨φ, hφ, rfl⟩ := h
        exact ⟨φ, Or.inl (Or.inl hφ), rfl⟩
      · have h1 := apply_two_lt hψ h b hv
        have h2 := ((mem_region_carrier V').1 hp).1
        rw [e, raise_apply_two] at h1
        linarith
    · exact ⟨ψ, hψ, rfl⟩

end OneHandlebody

namespace Handlebody

variable {s t u : ℕ} (W : Handlebody s t) (W' : Handlebody t u)

/-- The links of the two handlebodies are disjoint in the composite. -/
theorem disjoint_image_map : Disjoint
    ((W.isEmbedding_id W'.toOneHandlebody).mapLink W.link :
      Set (W.toOneHandlebody.stack W'.toOneHandlebody).region.Front)
    ((W.isEmbedding_raise W'.toOneHandlebody).mapLink W'.link) := by
  rw [← Region.disjoint_trace_iff, Region.IsEmbedding.trace_mapLink,
    Region.IsEmbedding.trace_mapLink, image_id, disjoint_left]
  rintro _ hp ⟨q, hq, rfl⟩
  have h1 := ((OneHandlebody.mem_region_carrier _).1 (Region.trace_subset _ hp).1).2
  have h2 := ((OneHandlebody.mem_region_carrier _).1 (Region.trace_subset _ hq).1).1
  rw [raise_apply_two] at h1
  linarith

/-- The **composite** of two relative 2-handlebodies: the second slab is put on the first one.  The
handles are those of the two handlebodies and the 1-handles of the thickened `M_t` between them. -/
def stack : Handlebody s u where
  toOneHandlebody := W.toOneHandlebody.stack W'.toOneHandlebody
  link :=
    { carrier := (W.isEmbedding_id W'.toOneHandlebody).map '' W.link ∪
        (W.isEmbedding_raise W'.toOneHandlebody).map '' W'.link
      exists_bands := by
        obtain ⟨n, b, hb, hL⟩ := ((W.isEmbedding_id W'.toOneHandlebody).mapLink W.link).exists_bands
        obtain ⟨m, c, hc, hL'⟩ :=
          ((W.isEmbedding_raise W'.toOneHandlebody).mapLink W'.link).exists_bands
        refine ⟨n + m, Fin.append b c, hb.append hc ?_, ?_⟩
        · rw [← hL, ← hL']
          exact W.disjoint_image_map W'
        · rw [bandSet_append, ← hL, ← hL']
          rfl }

/-- The framed link of the composite is drawn as the union of the two framed links. -/
theorem trace_stack : (W.stack W').trace = W.trace ∪ raise W.height '' W'.trace :=
  (Region.trace_union _ _).trans (congrArg₂ (· ∪ ·)
    (((W.isEmbedding_id W'.toOneHandlebody).trace_image _).trans (image_id _))
    ((W.isEmbedding_raise W'.toOneHandlebody).trace_image _))

end Handlebody

end FurtherNotions.RelativeHandlebody

end
