import Canon.Bridge.Proofs.Clasper.SlabCommutator.Interpolation
import Canon.Lemmas.Skein.CompressInterval
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Motion
import Canon.Topology.Knot.Kontsevich.Tangle
import Canon.Topology.Knot.Tangle.Category

/-!
# Tangles in a slab and tangles in a box

A tangle of `Canon.Tangle n m` lies in the slab `ℝ² × [0, 1]`; its ends are the points `(k, 0, 0)`
with `1 ≤ k ≤ n` and `(k, 0, 1)` with `1 ≤ k ≤ m`, and its arcs are vertical near them. A tangle of
`Tangle X` lies in a box `[0, w] × [-1, 1] × [0, h]` of any size and ends at any points of the two
segments `y = 0` of the lower and the upper face.

The tangles in the slab that lie in the box of width `w` are the tangles in the box of width `w` and
height one with the ends `1`, `2`, ... and with vertical arcs near them. This restriction loses
little: each tangle in the slab is isotopic to one in a box, and each tangle in a box that is
vertical near its ends is equivalent to one with the height one and the ends `1`, `2`, ... Tangles
in a box that are not vertical near their ends are not covered by the other notion.

## Main definitions

* `Published.Links.SlabTangle.tangleEquiv`: the bijection between the two sets of tangles.

## Main results

* `Published.Links.SlabTangle.curve_toTangle`, `Published.Links.SlabTangle.image_toTangle`: the
  curves and the images of corresponding tangles agree.
* `Published.Links.SlabTangle.exists_isIsotopic_inBox`: tangles in the slab can be moved into a box.
* `Published.Links.SlabTangle.exists_equivalent_isStandard`: the size of the box and the places of
  the end points can be changed.
* `Published.Links.SlabTangle.not_verticalNearEnds_twist`: a tangle in a box that is not vertical
  near its ends.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff Real

namespace Published.Links.SlabTangle

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable function that is constant on a set with unique derivatives has derivative zero
there. -/
theorem deriv_eq_zero {f : ℝ → E} (hf : Differentiable ℝ f) {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    {c : E} {t : ℝ} (h : ∀ u ∈ s, f u = c) (ht : t ∈ s) : deriv f t = 0 := by
  rw [← (hf t).derivWithin (hs t ht), derivWithin_congr (f := fun _ => c) h (h t ht)]
  simp

/-- A differentiable function with derivative zero on an interval has equal values at its ends. -/
theorem eq_of_deriv_eq_zero {f : ℝ → E} (hf : Differentiable ℝ f) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, deriv f u = 0) : f b = f a :=
  constant_of_has_deriv_right_zero hf.continuous.continuousOn
    (fun u hu => h u (Ico_subset_Icc_self hu) ▸ (hf u).hasDerivAt.hasDerivWithinAt) b ⟨hab, le_rfl⟩

/-- Finitely many positive numbers have a positive lower bound. -/
theorem exists_pos_forall_lt {ι : Type*} [Finite ι] {δ : ι → ℝ} (hδ : ∀ i, 0 < δ i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε < δ i := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, ε < δ i :=
    eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hδ i))
  obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  exact ⟨ε, h3, h2⟩

/-- Two forms of the condition that functions are constant near the ends of the unit interval. -/
theorem exists_const_iff {ι : Type*} [Finite ι] {f : ι → ℝ → E} (hf : ∀ i, Differentiable ℝ (f i)) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ i, ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1, deriv (f i) s = 0) ↔
      ∀ i (b : Fin 2), ∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, |t - ((b : ℕ) : ℝ)| < ε →
        f i t = f i ((b : ℕ) : ℝ) := by
  constructor
  · rintro ⟨ε, hε, h⟩ i b
    refine ⟨ε, hε, fun t ht hb => ?_⟩
    fin_cases b
    · refine (eq_of_deriv_eq_zero (hf i) ht.1 fun u hu => h i u (.inl ⟨hu.1, ?_⟩)).trans (by simp)
      have := (abs_lt.1 hb).2
      simp at this
      linarith [hu.2]
    · refine .trans ?_ (by simp : f i 1 = _)
      refine (eq_of_deriv_eq_zero (hf i) ht.2 fun u hu => h i u (.inr ⟨?_, hu.2⟩)).symm
      have := (abs_lt.1 hb).1
      simp at this
      linarith [hu.1]
  · intro h
    choose δ hδ h using h
    obtain ⟨ε, hε, hεδ⟩ := exists_pos_forall_lt (ι := ι × Fin 2) (δ := fun p => min (δ p.1 p.2) 1)
      fun p => lt_min (hδ p.1 p.2) one_pos
    refine ⟨ε, hε, fun i s hs => ?_⟩
    rcases hs with hs | hs
    · have h0 := lt_min_iff.1 (hεδ (i, 0))
      refine deriv_eq_zero (hf i) (uniqueDiffOn_Icc hε) (c := f i 0) (fun u hu => ?_) hs
      simpa using h i 0 u ⟨hu.1, by linarith [hu.2]⟩ (by
        rw [abs_lt]
        constructor <;> simp <;> linarith [hu.1, hu.2])
    · have h0 := lt_min_iff.1 (hεδ (i, 1))
      refine deriv_eq_zero (hf i) (uniqueDiffOn_Icc (by linarith : 1 - ε < 1)) (c := f i 1)
        (fun u hu => ?_) hs
      simpa using h i 1 u ⟨by linarith [hu.1], hu.2⟩ (by
        rw [abs_lt]
        constructor <;> simp <;> linarith [hu.1, hu.2])

end Constant

/-- The arcs of a tangle in a box are vertical near their end points exactly when their first two
coordinates are constant there. -/
theorem verticalNearEnds_iff {X : TangleSkeleton} (T : Tangle X) :
    T.VerticalNearEnds ↔ ∀ j (b : Fin 2), ∃ ε > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |t - ((b : ℕ) : ℝ)| < ε → T.arc j t 0 = T.arc j ((b : ℕ) : ℝ) 0 ∧
        T.arc j t 1 = T.arc j ((b : ℕ) : ℝ) 1 := by
  have hd (j : Fin X.arcs) (t : ℝ) : HasDerivAt (fun t => (T.arc j t 0, T.arc j t 1))
      (deriv (T.arc j) t 0, deriv (T.arc j) t 1) t := by
    have h := ((T.arc_contDiff j).differentiable (by simp) t).hasDerivAt
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h).prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t h)
  have key := exists_const_iff fun j t => (hd j t).differentiableAt
  rw [Tangle.VerticalNearEnds]
  simpa only [(hd _ _).deriv, Prod.mk_eq_zero, Prod.mk.injEq] using key

variable {n m : ℕ} {w : ℝ}

/-- A tangle in the slab lies in the box of width `w` when the first coordinates of its points are
between `0` and `w`, and the second ones between `-1` and `1`. -/
def InBox (w : ℝ) (T : Canon.Tangle n m) : Prop :=
  ∀ c, ∀ t ∈ T.domain c, T.curve c t 0 ∈ Ioo 0 w ∧ T.curve c t 1 ∈ Ioo (-1 : ℝ) 1

/-- The skeleton of a tangle in the slab: its arcs and circles, and the end points of its arcs. -/
def skeleton (T : Canon.Tangle n m) : TangleSkeleton where
  circles := T.numCircles
  arcs := T.numArcs
  top := m
  bottom := n
  ends := ((Equiv.refl _).prodCongr finTwoEquiv.symm).trans (T.endpoint.trans (Equiv.sumComm _ _))

/-- A tangle in a box has the shape of a tangle in the slab: its height is one, its end points on
either face have the first coordinates `1`, `2`, ..., and its arcs are vertical near them. -/
structure IsStandard (w : ℝ) {X : TangleSkeleton} (T : Tangle X) : Prop where
  width_eq : T.width = w
  height_eq : T.height = 1
  bottomX_eq : ∀ k, T.bottomX k = k + 1
  topX_eq : ∀ k, T.topX k = k + 1
  verticalNearEnds : T.VerticalNearEnds

/-- A circle takes all its values at the parameters between zero and one. -/
theorem circle_fract (T : Canon.Tangle n m) (i : Fin T.numCircles) (t : ℝ) :
    T.circle i (Int.fract t) = T.circle i t := by
  have := ((T.periodic_circle i).int_mul ⌊t⌋).sub_eq t
  rwa [mul_one] at this

/-- The points of a circle of a tangle in a box. -/
theorem InBox.circle {T : Canon.Tangle n m} (hT : InBox w T) (i : Fin T.numCircles) (t : ℝ) :
    T.circle i t 0 ∈ Ioo 0 w ∧ T.circle i t 1 ∈ Ioo (-1 : ℝ) 1 := by
  have h := hT (.inr i) (Int.fract t) ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  rwa [show T.curve (.inr i) (Int.fract t) = T.circle i t from circle_fract T i t] at h

/-- The end points of a tangle in a box. -/
theorem InBox.boundaryPoint {T : Canon.Tangle n m} (hT : InBox w T) (k : Fin n ⊕ Fin m) :
    Canon.tangleBoundaryPoint k 0 ∈ Ioo 0 w := by
  obtain ⟨⟨j, b⟩, rfl⟩ := T.endpoint.surjective k
  rw [← T.arc_endpoint]
  exact (hT (.inl j) b (by fin_cases b <;> simp [Canon.Tangle.domain])).1

/-- A tangle in the slab that lies in the box of width `w`, as a tangle in this box. -/
def toTangle (hw : 0 < w) (T : Canon.Tangle n m) (hT : InBox w T) : Tangle (skeleton T) where
  width := w
  height := 1
  width_pos := hw
  height_pos := one_pos
  circ i z := T.circle i (Complex.arg (z : ℂ) / (2 * π))
  arc := T.arc
  circ_contDiff i := by
    rw [funext fun t => TangleB.periodic_apply_arg_exp (T.periodic_circle i) t]
    exact (T.contDiff_circle i).comp (contDiff_id.div_const _)
  arc_contDiff := T.contDiff_arc
  circ_deriv_ne_zero i t := by
    rw [funext fun t => TangleB.periodic_apply_arg_exp (T.periodic_circle i) t]
    simp only [div_eq_inv_mul]
    rw [deriv_comp_mul_left]
    exact smul_ne_zero (by positivity) (T.deriv_circle_ne_zero i _)
  arc_deriv_ne_zero := T.deriv_arc_ne_zero
  injective := by
    have hf := circle_fract T
    have hm (u : ℝ) : Int.fract u ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    rintro (⟨j, z⟩ | ⟨i, t⟩) (⟨j', z'⟩ | ⟨i', t'⟩) h
    · dsimp only [Sum.elim_inl] at h
      rw [← hf j, ← hf j'] at h
      have e := T.injOn (x₁ := (.inr j, _)) (x₂ := (.inr j', _)) (hm _) (hm _) h
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      obtain rfl := Sum.inr.inj h1
      obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h2
      have e : Circle.exp (Complex.arg (z : ℂ)) = Circle.exp (Complex.arg (z' : ℂ)) := by
        refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
        field_simp at hk
        linarith
      rw [Circle.exp_arg, Circle.exp_arg] at e
      rw [e]
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      rw [← hf j] at h
      have e := T.injOn (x₁ := (.inr j, _)) (x₂ := (.inl i', _)) (hm _) t'.2 h
      exact absurd (congrArg Prod.fst e) Sum.inr_ne_inl
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at h
      rw [← hf j'] at h
      have e := T.injOn (x₁ := (.inl i, _)) (x₂ := (.inr j', _)) t.2 (hm _) h
      exact absurd (congrArg Prod.fst e) Sum.inl_ne_inr
    · have e := T.injOn (x₁ := (.inl i, _)) (x₂ := (.inl i', _)) t.2 t'.2 h
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      rw [Sum.inl.inj h1, Subtype.ext h2]
  topX k := k + 1
  bottomX k := k + 1
  topX_strictMono k l h := by simpa using h
  bottomX_strictMono k l h := by simpa using h
  topX_mem k := hT.boundaryPoint (.inr k)
  bottomX_mem k := hT.boundaryPoint (.inl k)
  arc_end j b := by
    have h := T.arc_endpoint j (finTwoEquiv.symm b)
    have hb : (((finTwoEquiv.symm b : Fin 2) : ℕ) : ℝ) = if b then 1 else 0 := by
      cases b
      · exact Nat.cast_zero
      · exact Nat.cast_one
    rw [← hb, h]
    change _ = Sum.elim _ _ (Sum.swap (T.endpoint (j, finTwoEquiv.symm b)))
    rcases T.endpoint (j, finTwoEquiv.symm b) with k | k <;> rfl
  circ_mem i z := ⟨(hT.circle i _).1, (hT.circle i _).2, T.circle_mem_slab i _⟩
  arc_mem j s hs := ⟨(hT (.inl j) s ⟨hs.1.le, hs.2.le⟩).1, (hT (.inl j) s ⟨hs.1.le, hs.2.le⟩).2,
    T.arc_mem_slab j s hs⟩

/-- The parameters `t` in `[0, 1)` with different points `e^{2πit}` are different. -/
theorem eq_of_exp_eq {t t' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (ht' : t' ∈ Ico (0 : ℝ) 1)
    (h : Circle.exp (2 * π * t) = Circle.exp (2 * π * t')) : t = t' := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have hk' : t = t' + k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  refine (Int.fract_eq_self.2 ht).symm.trans (Eq.trans ?_ (Int.fract_eq_self.2 ht'))
  rw [hk', Int.fract_add_intCast]

/-- A tangle in a box of the shape of a tangle in the slab, as a tangle in the slab. -/
def ofTangle {X : TangleSkeleton} (T : Tangle X) (hT : IsStandard w T) :
    Canon.Tangle X.bottom X.top where
  numArcs := X.arcs
  numCircles := X.circles
  arc := T.arc
  circle i t := T.circ i (Circle.exp (2 * π * t))
  contDiff_arc := T.arc_contDiff
  contDiff_circle i := (T.circ_contDiff i).comp (contDiff_const.mul contDiff_id)
  periodic_circle i t := by
    dsimp only
    rw [mul_add, mul_one, Circle.periodic_exp]
  deriv_arc_ne_zero := T.arc_deriv_ne_zero
  deriv_circle_ne_zero i t := by
    rw [deriv_comp_mul_left (f := fun s => T.circ i (Circle.exp s))]
    exact smul_ne_zero (by positivity) (T.circ_deriv_ne_zero i _)
  injOn := by
    rintro ⟨i | j, t⟩ ht ⟨i' | j', t'⟩ ht' h
    · have e := @T.injective (.inr (i, ⟨t, ht⟩)) (.inr (i', ⟨t', ht'⟩)) h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact Prod.ext (congrArg Sum.inl h1) (congrArg Subtype.val h2)
    · exact absurd (@T.injective (.inr (i, ⟨t, ht⟩)) (.inl (j', _)) h) Sum.inr_ne_inl
    · exact absurd (@T.injective (.inl (j, _)) (.inr (i', ⟨t', ht'⟩)) h) Sum.inl_ne_inr
    · have e := @T.injective (.inl (j, _)) (.inl (j', _)) h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Sum.inl.inj e)
      exact Prod.ext (congrArg Sum.inr h1) (eq_of_exp_eq ht ht' h2)
  arc_mem_slab j t ht := hT.height_eq ▸ (T.arc_mem j t ht).2.2
  circle_mem_slab j t := hT.height_eq ▸ (T.circ_mem j _).2.2
  endpoint := ((Equiv.refl _).prodCongr finTwoEquiv).trans (X.ends.trans (Equiv.sumComm _ _))
  arc_endpoint j b := by
    have h := T.arc_end j (finTwoEquiv b)
    have hb : ((b : ℕ) : ℝ) = if finTwoEquiv b then 1 else 0 := by
      fin_cases b
      · exact Nat.cast_zero
      · exact Nat.cast_one
    rw [hb, h]
    change _ = Canon.tangleBoundaryPoint (Sum.swap (X.ends (j, finTwoEquiv b)))
    rcases X.ends (j, finTwoEquiv b) with k | k
    · simp [Canon.tangleBoundaryPoint, hT.topX_eq, hT.height_eq]
    · simp [Canon.tangleBoundaryPoint, hT.bottomX_eq]
  vertical_near_endpoint := (verticalNearEnds_iff T).1 hT.verticalNearEnds

/-- The tangle in the box has the shape of a tangle in the slab. -/
theorem isStandard_toTangle (hw : 0 < w) (T : Canon.Tangle n m) (hT : InBox w T) :
    IsStandard w (toTangle hw T hT) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, (verticalNearEnds_iff _).2 T.vertical_near_endpoint⟩

/-- The tangle in the slab lies in the box. -/
theorem inBox_ofTangle {X : TangleSkeleton} (T : Tangle X) (hT : IsStandard w T) :
    InBox w (ofTangle T hT) := by
  rintro (j | i) t ht
  · have hend (j : Fin X.arcs) (b : Bool) : T.arc j (if b then 1 else 0) 0 ∈ Ioo 0 w ∧
        T.arc j (if b then 1 else 0) 1 ∈ Ioo (-1 : ℝ) 1 := by
      rw [T.arc_end]
      rcases X.ends (j, b) with k | k
      · exact ⟨hT.width_eq ▸ T.topX_mem k, by simp⟩
      · exact ⟨hT.width_eq ▸ T.bottomX_mem k, by simp⟩
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · exact hend j false
    rcases eq_or_lt_of_le ht.2 with rfl | h1
    · exact hend j true
    have h := T.arc_mem j t ⟨h0, h1⟩
    exact ⟨hT.width_eq ▸ h.1, h.2.1⟩
  · have h := T.circ_mem i (Circle.exp (2 * π * t))
    exact ⟨hT.width_eq ▸ h.1, h.2.1⟩

/-- The standard boundary points are different. -/
theorem injective_boundaryPoint :
    Injective (Canon.tangleBoundaryPoint : Fin n ⊕ Fin m → EuclideanSpace ℝ (Fin 3)) := by
  rintro (k | k) (l | l) h <;>
    simp [Canon.tangleBoundaryPoint, Fin.val_inj] at h <;> rw [h]

/-- A tangle in the slab is determined by its curves. -/
theorem mk_congr {T T' : Canon.Tangle n m} (ha : T.numArcs = T'.numArcs)
    (hc : T.numCircles = T'.numCircles)
    (h1 : ∀ i t, T.arc i t = T'.arc (Fin.cast ha i) t)
    (h2 : ∀ i t, T.circle i t = T'.circle (Fin.cast hc i) t) : T = T' := by
  have h3 (i : Fin T.numArcs) (b : Fin 2) : T.endpoint (i, b) = T'.endpoint (Fin.cast ha i, b) := by
    have h := T.arc_endpoint i b
    rw [h1, T'.arc_endpoint] at h
    exact (injective_boundaryPoint h).symm
  obtain ⟨a, c, arc, circle, _, _, _, _, _, _, _, _, e, _, _⟩ := T
  obtain ⟨a', c', arc', circle', _, _, _, _, _, _, _, _, e', _, _⟩ := T'
  dsimp only at ha hc
  subst ha hc
  obtain rfl : arc = arc' := funext fun i => funext fun t => h1 i t
  obtain rfl : circle = circle' := funext fun i => funext fun t => h2 i t
  obtain rfl : e = e' := Equiv.ext fun p => h3 p.1 p.2
  rfl

/-- Passing from the slab to the box and back gives the same tangle. -/
theorem ofTangle_toTangle (hw : 0 < w) (T : Canon.Tangle n m) (hT : InBox w T) :
    ofTangle (toTangle hw T hT) (isStandard_toTangle hw T hT) = T := by
  refine mk_congr (T' := T) rfl rfl (fun i t => rfl) fun i t => ?_
  refine (TangleB.periodic_apply_arg_exp (T.periodic_circle i) (2 * π * t)).trans ?_
  rw [mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-- The skeleton of a tangle in the box is found again in the slab. -/
theorem skeleton_ofTangle {X : TangleSkeleton} (T : Tangle X) (hT : IsStandard w T) :
    skeleton (ofTangle T hT) = X := by
  obtain ⟨c, a, t, b, e⟩ := X
  refine congrArg (TangleSkeleton.mk c a t b) (Equiv.ext fun p => ?_)
  change Sum.swap (Sum.swap (e (p.1, finTwoEquiv (finTwoEquiv.symm p.2)))) = _
  rw [Equiv.apply_symm_apply, Sum.swap_swap]
  rfl

/-- Tangles in a box with the same curves are equal. -/
theorem sigma_ext {X Y : TangleSkeleton} (h : X = Y) {T : Tangle X} {T' : Tangle Y}
    (hw : T.width = T'.width) (hh : T.height = T'.height) (hb : HEq T.bottomX T'.bottomX)
    (ht : HEq T.topX T'.topX) (hc : HEq T.circ T'.circ) (ha : HEq T.arc T'.arc) :
    (⟨X, T⟩ : Σ X, Tangle X) = ⟨Y, T'⟩ := by
  subst h
  cases T
  cases T'
  simp only [heq_eq_eq] at hw hh hb ht hc ha
  subst hw hh hb ht hc ha
  rfl

/-- Passing from the box to the slab and back gives the same tangle. -/
theorem toTangle_ofTangle (hw : 0 < w) {X : TangleSkeleton} (T : Tangle X) (hT : IsStandard w T) :
    (⟨_, toTangle hw (ofTangle T hT) (inBox_ofTangle T hT)⟩ : Σ X, Tangle X) = ⟨X, T⟩ := by
  refine sigma_ext (skeleton_ofTangle T hT) hT.width_eq.symm hT.height_eq.symm
    (heq_of_eq (funext fun k => (hT.bottomX_eq k).symm))
    (heq_of_eq (funext fun k => (hT.topX_eq k).symm))
    (heq_of_eq (funext fun i => funext fun z => ?_)) HEq.rfl
  change T.circ i (Circle.exp (2 * π * (Complex.arg (z : ℂ) / (2 * π)))) = T.circ i z
  rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]

/-- **Tangles in a slab and tangles in a box.** The tangles of `Canon.Tangle` that lie in the box of
width `w` correspond to the tangles of `Tangle` in this box that have the height one, the end points
`1`, `2`, ... on either face and vertical arcs near them. Corresponding tangles have the same arcs,
the same end points and, with the parameter `t` for the point `e^{2πit}`, the same circles. -/
def tangleEquiv (hw : 0 < w) :
    {T : Σ p : ℕ × ℕ, Canon.Tangle p.1 p.2 // InBox w T.2} ≃
      {T : Σ X : TangleSkeleton, Tangle X // IsStandard w T.2} where
  toFun T := ⟨⟨_, toTangle hw T.1.2 T.2⟩, isStandard_toTangle hw T.1.2 T.2⟩
  invFun T := ⟨⟨(_, _), ofTangle T.1.2 T.2⟩, inBox_ofTangle T.1.2 T.2⟩
  left_inv T := Subtype.ext (Sigma.ext rfl (heq_of_eq (ofTangle_toTangle hw T.1.2 T.2)))
  right_inv T := Subtype.ext (toTangle_ofTangle hw T.1.2 T.2)

/-- The curves of corresponding tangles agree; a circle is run with the parameter `2πt` in the box
and with the parameter `t` in the slab. -/
theorem curve_toTangle (hw : 0 < w) (T : Canon.Tangle n m) (hT : InBox w T) (c : T.Component)
    (t : ℝ) : (toTangle hw T hT).curve c.swap (c.elim (fun _ => t) fun _ => 2 * π * t) =
      T.curve c t := by
  rcases c with j | i
  · rfl
  · refine (TangleB.periodic_apply_arg_exp (T.periodic_circle i) (2 * π * t)).trans ?_
    rw [mul_div_cancel_left₀ _ (by positivity)]
    rfl

/-- Corresponding tangles cover the same subset of space. -/
theorem image_toTangle (hw : 0 < w) (T : Canon.Tangle n m) (hT : InBox w T) :
    (toTangle hw T hT).image = T.image := by
  refine Subset.antisymm ?_ (iUnion_subset fun c => ?_)
  · rintro _ ⟨⟨i, z⟩ | ⟨j, t⟩, rfl⟩
    · exact mem_iUnion.2 ⟨.inr i, Int.fract _, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        circle_fract T i _⟩
    · exact mem_iUnion.2 ⟨.inl j, t, t.2, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    rw [← curve_toTangle hw T hT]
    rcases c with j | i
    · exact ⟨.inr (j, ⟨t, ht⟩), rfl⟩
    · exact ⟨.inl (i, Circle.exp (2 * π * t)), rfl⟩

/-- The twist of two strands is a tangle in a box of height one with its end points at the places
`1` and `2` that is not vertical near them. -/
theorem not_verticalNearEnds_twist : ¬ (FramedTangle.twist 2).toTangle.VerticalNearEnds := by
  rintro ⟨ε, hε, h⟩
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((FramedTangle.twist 2).arc_contDiff (0 : Fin 2)).differentiable (by simp) 0).hasDerivAt
  rw [show EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) _ = 0 from
    (h (0 : Fin 2) 0 (.inl ⟨le_rfl, hε.le⟩)).1] at h0
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id 0).const_add 1
  refine one_ne_zero (h1.unique (h0.congr_of_eventuallyEq (.of_forall fun s => ?_)))
  simp [FramedTangle.twist, FramedTangle.twistArc]

/-- An increasing function with values between `0` and `w` that fixes `1`, `2`, ..., `k`. -/
theorem exists_compress {k : ℕ} (hw : 0 < w) (hk : k < w) :
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 < deriv p x) ∧ (∀ x, p x ∈ Ioo 0 w) ∧
      ∀ i < k, p (i + 1) = i + 1 := by
  obtain ⟨p, hp, hp', hpw, hpe⟩ := Skein.Bigon.exists_compressLineIcc (l := 0) (r := w)
    (lo := min 1 (w / 2)) (hi := max k (w / 2)) (lt_min one_pos (half_pos hw))
    ((min_le_right _ _).trans (le_max_right _ _)) (max_lt hk (half_lt_self hw))
  refine ⟨p, hp, hp', hpw, fun i hi => hpe _ ⟨(min_le_left _ _).trans (by simp), ?_⟩⟩
  exact le_trans (by exact_mod_cast hi) (le_max_left _ _)

/-- A mean of positive numbers is positive. -/
theorem blend_pos {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : c ∈ Icc (0 : ℝ) 1) :
    0 < (1 - c) * x + c * y := by
  rcases hc.1.eq_or_lt with rfl | h0
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hc.2]) hx.le) (mul_pos h0 hy)

/-- A mean of two increasing functions is increasing. -/
theorem blend_lt {x y x' y' c : ℝ} (hx : x < x') (hy : y < y') (hc : c ∈ Icc (0 : ℝ) 1) :
    (1 - c) * x + c * y < (1 - c) * x' + c * y' := by
  have := blend_pos (sub_pos.2 hx) (sub_pos.2 hy) hc
  linarith

section Squeeze

variable {p q : ℝ → ℝ}

/-- The straight isotopy from the identity to the map `(x, y, z) ↦ (p x, q y, z)`. -/
def squeeze (p q : ℝ → ℝ) (u : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - u) * v 0 + u * p (v 0), (1 - u) * v 1 + u * q (v 1), v 2]

/-- The derivative of a function between the identity and another one, along a curve. -/
theorem blend_hasDerivAt (hp : Differentiable ℝ p) (u : ℝ) {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun t => (1 - u) * f t + u * p (f t)) (((1 - u) + u * deriv p (f t)) * f') t := by
  have h := (hf.const_mul (1 - u)).add (((hp (f t)).hasDerivAt.comp t hf).const_mul u)
  exact h.congr_deriv (by ring)

/-- The stages of a squeeze are injective. -/
theorem squeeze_injective (hp : StrictMono p) (hq : StrictMono q) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : Injective (squeeze p q u) := fun v w h => by
  have hm {r : ℝ → ℝ} (hr : StrictMono r) : StrictMono fun x => (1 - u) * x + u * r x :=
    fun x y h => blend_lt h (hr h) hu
  have h0 := (hm hp).injective (congrArg (fun x => x 0) h)
  have h1 := (hm hq).injective (congrArg (fun x => x 1) h)
  have h2 : v 2 = w 2 := congrArg (fun x => x 2) h
  ext k
  fin_cases k
  exacts [h0, h1, h2]

/-- The stages of a squeeze keep curves immersed. -/
theorem deriv_squeeze_ne_zero (hp : ContDiff ℝ ∞ p) (hp' : ∀ x, 0 < deriv p x)
    (hq : ContDiff ℝ ∞ q) (hq' : ∀ y, 0 < deriv q y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hs : DifferentiableAt ℝ (fun t => squeeze p q u (γ t)) t) (hd : deriv γ t ≠ 0) :
    deriv (fun t => squeeze p q u (γ t)) t ≠ 0 := fun h => hd (by
  have hk (k : Fin 3) : HasDerivAt (fun t => γ t k) (deriv γ t k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hk' (k : Fin 3) : HasDerivAt (fun t => squeeze p q u (γ t) k) 0 t := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt
    rwa [h, map_zero] at this
  have hpos {r : ℝ → ℝ} (hr : ∀ x, 0 < deriv r x) (x : ℝ) : 1 - u + u * deriv r x ≠ 0 := by
    simpa using (blend_pos one_pos (hr x) hu).ne'
  have h0 := (hk' 0).unique (blend_hasDerivAt (hp.differentiable (by simp)) u (hk 0))
  have h1 := (hk' 1).unique (blend_hasDerivAt (hq.differentiable (by simp)) u (hk 1))
  have h2 := (hk' 2).unique (hk 2)
  ext k
  fin_cases k
  · exact (mul_eq_zero.1 h0.symm).resolve_left (hpos hp' _)
  · exact (mul_eq_zero.1 h1.symm).resolve_left (hpos hq' _)
  · exact h2.symm)

/-- A squeeze along a smooth curve is smooth in the time and the parameter. -/
theorem contDiff_squeeze (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => squeeze p q x.1 (γ x.2) := by
  have h (k : Fin 3) : ContDiff ℝ ∞ fun x : ℝ × ℝ => γ x.2 k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (hγ.comp contDiff_snd)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((contDiff_const.sub contDiff_fst).mul (h 0)).add (contDiff_fst.mul (hp.comp (h 0)))
  · exact ((contDiff_const.sub contDiff_fst).mul (h 1)).add (contDiff_fst.mul (hq.comp (h 1)))
  · exact h 2

/-- A squeeze fixes the points whose coordinates are fixed by the two functions. -/
theorem squeeze_eq {v : EuclideanSpace ℝ (Fin 3)} (h0 : p (v 0) = v 0) (h1 : q (v 1) = v 1)
    (u : ℝ) : squeeze p q u v = v := by
  ext k
  fin_cases k
  · change (1 - u) * v 0 + u * p (v 0) = v 0
    rw [h0]
    ring
  · change (1 - u) * v 1 + u * q (v 1) = v 1
    rw [h1]
    ring
  · rfl

/-- The motion of a tangle in the slab that is given by a squeeze. -/
def squeezeMotion (T : Canon.Tangle n m) (hp : ContDiff ℝ ∞ p) (hp' : ∀ x, 0 < deriv p x)
    (hpe : ∀ e : Fin n ⊕ Fin m, p (Canon.tangleBoundaryPoint e 0) = Canon.tangleBoundaryPoint e 0)
    (hq : ContDiff ℝ ∞ q) (hq' : ∀ y, 0 < deriv q y) (hq0 : q 0 = 0) : T.Motion where
  curve c x := squeeze p q x.1 (T.curve c x.2)
  contDiff c := contDiff_squeeze hp hq (T.contDiff_curve c)
  admits u hu := by
    have hA := T.admits_curve
    have hs (c : T.Component) : ContDiff ℝ ∞ fun t => squeeze p q u (T.curve c t) :=
      (contDiff_squeeze hp hq (T.contDiff_curve c)).comp (contDiff_const.prodMk contDiff_id)
    have hqe (e : Fin n ⊕ Fin m) :
        q (Canon.tangleBoundaryPoint e 1) = Canon.tangleBoundaryPoint e 1 := by
      rcases e with e | e <;> exact hq0
    exact {
      contDiff := hs
      periodic := fun i t => congrArg (squeeze p q u) (T.periodic_circle i t)
      deriv_ne_zero := fun c t ht => deriv_squeeze_ne_zero hp hp' hq hq' hu
        ((T.contDiff_curve c).differentiable (by simp) t) ((hs c).differentiable (by simp) t)
        (hA.deriv_ne_zero c t ht)
      eq_imp := fun c d s hs t ht h => hA.eq_imp c d s hs t ht
        (squeeze_injective (strictMono_of_deriv_pos hp') (strictMono_of_deriv_pos hq') hu h)
      arc_mem_slab := T.arc_mem_slab
      circle_mem_slab := T.circle_mem_slab
      arc_endpoint := fun i b => by
        refine (congrArg (squeeze p q u) (T.arc_endpoint i b)).trans ?_
        exact squeeze_eq (hpe _) (hqe _) u
      vertical := fun i b => by
        obtain ⟨ε, hε, h⟩ := T.vertical_near_endpoint i b
        exact ⟨ε, hε, fun t ht htb => ⟨congrArg (fun x => (1 - u) * x + u * p x) (h t ht htb).1,
          congrArg (fun x => (1 - u) * x + u * q x) (h t ht htb).2⟩⟩ }
  fixed := by
    choose ε hε h using T.vertical_near_endpoint
    obtain ⟨δ, hδ, hδε⟩ := exists_pos_forall_lt (ι := Fin T.numArcs × Fin 2) fun e => hε e.1 e.2
    have hfix (i : Fin T.numArcs) (b : Fin 2) (u t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (htb : |t - ((b : ℕ) : ℝ)| < δ) :
        squeeze p q u (T.curve (.inl i) t) = T.curve (.inl i) t := by
      obtain ⟨h0, h1⟩ := h i b t ht (htb.trans (hδε (i, b)))
      rw [T.arc_endpoint] at h0 h1
      refine squeeze_eq (v := T.arc i t) (h0 ▸ hpe _) ?_ u
      rw [h1]
      rcases T.endpoint (i, b) with e | e <;> exact hq0
    refine ⟨δ, hδ, fun i u _ t ht htδ => ?_⟩
    obtain ⟨b, hb⟩ : ∃ b : Fin 2, |t - ((b : ℕ) : ℝ)| < δ := by
      rcases htδ with h | h
      · exact ⟨0, by rw [abs_lt]; constructor <;> simp <;> linarith [ht.1]⟩
      · exact ⟨1, by rw [abs_lt]; constructor <;> simp <;> linarith [ht.2]⟩
    exact (hfix i b u t ht hb).trans (hfix i b 0 t ht hb).symm

end Squeeze

/-- **Every tangle in the slab is isotopic to a tangle in a box**, for each width that leaves room
for the end points. -/
theorem exists_isIsotopic_inBox (hw : 0 < w) (hn : n < w) (hm : m < w) (T : Canon.Tangle n m) :
    ∃ T' : Canon.Tangle n m, InBox w T' ∧ T.IsIsotopic T' := by
  obtain ⟨p, hp, hp', hpw, hpe⟩ := exists_compress (k := max n m) hw
    (by exact_mod_cast max_lt hn hm)
  obtain ⟨q, hq, hq', hqw, hqe⟩ := Skein.Bigon.exists_compressLineIcc (l := -1) (r := 1)
    (lo := 0) (hi := 0) (by norm_num) le_rfl one_pos
  have hb : ∀ e : Fin n ⊕ Fin m,
      p (Canon.tangleBoundaryPoint e 0) = Canon.tangleBoundaryPoint e 0
    | .inl e => hpe e (e.isLt.trans_le (le_max_left _ _))
    | .inr e => hpe e (e.isLt.trans_le (le_max_right _ _))
  let H := squeezeMotion T hp hp' hb hq hq' (hqe 0 ⟨le_rfl, le_rfl⟩)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hH (c : T.Component) (t : ℝ) : squeeze p q 0 (T.curve c t) = T.curve c t := by
    ext k
    fin_cases k <;> simp [squeeze]
  have hT : H.member h0 = T :=
    mk_congr (T' := T) rfl rfl (fun i t => hH (.inl i) t) fun i t => hH (.inr i) t
  refine ⟨H.member h1, fun c t _ => ?_,
    hT.subst (motive := fun S => S.IsIsotopic (H.member h1)) (H.isIsotopic_member h0 h1)⟩
  have hc : (H.member h1).curve c t = squeeze p q 1 (T.curve c t) := by
    rcases c with c | c <;> rfl
  rw [hc]
  have e0 : squeeze p q 1 (T.curve c t) 0 = p (T.curve c t 0) := by simp [squeeze]
  have e1 : squeeze p q 1 (T.curve c t) 1 = q (T.curve c t 1) := by simp [squeeze]
  exact ⟨e0 ▸ hpw _, e1 ▸ hqw _⟩

/-- An increasing function with values between `0` and `w` that carries given points to `1`, `2`,
... -/
theorem exists_line {k : ℕ} {x : Fin k → ℝ} (hx : StrictMono x) (hw : 0 < w) (hk : k < w) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 < deriv f x) ∧ (∀ x, f x ∈ Ioo 0 w) ∧
      ∀ i, f (x i) = i + 1 := by
  obtain ⟨g, hg, hg', hgx⟩ := Canon.SlabTangle.exists_increasing_apply_eq hx
    (b := fun i => (i : ℝ) + 1) fun i j h => by simpa using h
  obtain ⟨p, hp, hp', hpw, hpe⟩ := exists_compress hw hk
  refine ⟨p ∘ g, hp.comp hg, fun t => ?_, fun t => hpw _, fun i => ?_⟩
  · rw [deriv_comp t (hp.differentiable (by simp) _) (hg.differentiable (by simp) _)]
    exact mul_pos (hp' _) (hg' _)
  · rw [comp_apply, hgx, hpe i i.isLt]

section Normalise

variable {f g μ : ℝ → ℝ}

/-- The function that is `f` at the levels with `μ = 0` and `g` at the levels with `μ = 1`. -/
def shift (f g μ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - μ (v 2)) * f (v 0) + μ (v 2) * g (v 0)

/-- A map of space that preserves the levels. -/
def levelMap (f g μ : ℝ → ℝ) (a b : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(1 - a) * v 0 + a * shift f g μ v, v 1, b * v 2]

/-- The first map is the identity. -/
theorem levelMap_zero_one (v : EuclideanSpace ℝ (Fin 3)) : levelMap f g μ 0 1 v = v := by
  ext k
  fin_cases k <;> simp [levelMap]

/-- The map of space is injective. -/
theorem levelMap_injective (hf : StrictMono f) (hg : StrictMono g) (hμ : ∀ z, μ z ∈ Icc (0 : ℝ) 1)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 0 < b) : Injective (levelMap f g μ a b) :=
  fun v w h => by
  have h2 : v 2 = w 2 := mul_left_cancel₀ hb.ne' (congrArg (fun x => x 2) h)
  have h1 : v 1 = w 1 := congrArg (fun x => x 1) h
  have h0 : (1 - a) * v 0 + a * shift f g μ v = (1 - a) * w 0 + a * shift f g μ w :=
    congrArg (fun x => x 0) h
  have hm : StrictMono fun x => (1 - a) * x + a * ((1 - μ (w 2)) * f x + μ (w 2) * g x) :=
    fun x y h => blend_lt h (blend_lt (hf h) (hg h) (hμ _)) ha
  simp only [shift, h2] at h0
  have h0' := hm.injective h0
  ext k
  fin_cases k
  exacts [h0', h1, h2]

/-- The map of space keeps curves immersed. -/
theorem deriv_levelMap_ne_zero (hf : Differentiable ℝ f) (hf' : ∀ x, 0 < deriv f x)
    (hg : Differentiable ℝ g) (hg' : ∀ x, 0 < deriv g x) (hμd : Differentiable ℝ μ)
    (hμ : ∀ z, μ z ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : 0 < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hγ : DifferentiableAt ℝ γ t)
    (hs : DifferentiableAt ℝ (fun t => levelMap f g μ a b (γ t)) t) (hd : deriv γ t ≠ 0) :
    deriv (fun t => levelMap f g μ a b (γ t)) t ≠ 0 := fun h => hd (by
  have hk (k : Fin 3) : HasDerivAt (fun t => γ t k) (deriv γ t k) t :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hγ.hasDerivAt
  have hk' (k : Fin 3) : HasDerivAt (fun t => levelMap f g μ a b (γ t) k) 0 t := by
    have := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t hs.hasDerivAt
    rwa [h, map_zero] at this
  have h2 : deriv γ t 2 = 0 :=
    (mul_eq_zero.1 ((hk' 2).unique ((hk 2).const_mul b)).symm).resolve_left hb.ne'
  have h1 := (hk' 1).unique (hk 1)
  have hμt := (hμd (γ t 2)).hasDerivAt.comp t (hk 2)
  rw [h2, mul_zero] at hμt
  have h0 := (hk' 0).unique (((hk 0).const_mul (1 - a)).add (((((hμt.const_sub 1).mul
    ((hf (γ t 0)).hasDerivAt.comp t (hk 0)))).add (hμt.mul
      ((hg (γ t 0)).hasDerivAt.comp t (hk 0)))).const_mul a))
  simp only [comp_apply, neg_zero, zero_mul, zero_add] at h0
  have hpos := blend_pos one_pos (blend_pos (hf' (γ t 0)) (hg' (γ t 0)) (hμ (γ t 2))) ha
  have h0' : deriv γ t 0 = 0 :=
    (mul_eq_zero.1 (by linear_combination -h0)).resolve_left hpos.ne'
  ext k
  fin_cases k
  exacts [h0', h1.symm, h2])

/-- The map of space is smooth in its parameters and the point. -/
theorem contDiff_levelMap (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hμ : ContDiff ℝ ∞ μ)
    {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => levelMap f g μ (a x.1) (b x.1) (γ x.2) := by
  have h (k : Fin 3) : ContDiff ℝ ∞ fun x : ℝ × ℝ => γ x.2 k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp (hγ.comp contDiff_snd)
  have ha' := ha.comp (contDiff_fst (E := ℝ) (F := ℝ))
  have hb' := hb.comp (contDiff_fst (E := ℝ) (F := ℝ))
  have hμ' := hμ.comp (h 2)
  refine contDiff_euclidean.2 fun k => ?_
  fin_cases k
  · exact ((contDiff_const.sub ha').mul (h 0)).add (ha'.mul
      (((contDiff_const.sub hμ').mul (hf.comp (h 0))).add (hμ'.mul (hg.comp (h 0)))))
  · exact h 1
  · exact hb'.mul (h 2)

/-- The image of a smooth curve is smooth. -/
theorem contDiff_levelMap_comp (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hμ : ContDiff ℝ ∞ μ)
    (a b : ℝ) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) :
    ContDiff ℝ ∞ fun t => levelMap f g μ a b (γ t) :=
  (contDiff_levelMap hf hg hμ (contDiff_const (c := a)) (contDiff_const (c := b)) hγ).comp
    ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)

/-- A mean of numbers in intervals lies in the mean of the intervals. -/
theorem blend_mem {x y r s c : ℝ} (hx : x ∈ Ioo 0 r) (hy : y ∈ Ioo 0 s) (hc : c ∈ Icc (0 : ℝ) 1) :
    (1 - c) * x + c * y ∈ Ioo 0 ((1 - c) * r + c * s) :=
  ⟨blend_pos hx.1 hy.1 hc, blend_lt hx.2 hy.2 hc⟩

/-- Functions that bring a tangle in a box to the width `w` and the height one and its end points
to the places `1`, `2`, ...: the first one acts at the levels near the bottom, the second one at the
levels near the top, and the third one is the weight of the second one. -/
structure IsNormaliser (w : ℝ) {X : TangleSkeleton} (T : Tangle X) (f g μ : ℝ → ℝ) : Prop where
  contDiff_left : ContDiff ℝ ∞ f
  contDiff_right : ContDiff ℝ ∞ g
  contDiff_weight : ContDiff ℝ ∞ μ
  deriv_left_pos : ∀ x, 0 < deriv f x
  deriv_right_pos : ∀ x, 0 < deriv g x
  left_mem : ∀ x, f x ∈ Ioo 0 w
  right_mem : ∀ x, g x ∈ Ioo 0 w
  left_bottomX : ∀ k, f (T.bottomX k) = k + 1
  right_topX : ∀ k, g (T.topX k) = k + 1
  weight_mem : ∀ z, μ z ∈ Icc (0 : ℝ) 1
  weight_zero : μ =ᶠ[𝓝 0] fun _ => 0
  weight_height : μ =ᶠ[𝓝 T.height] fun _ => 1

variable {X : TangleSkeleton} {T : Tangle X}

/-- There are such functions for each width that leaves room for the end points. -/
theorem exists_isNormaliser (hw : 0 < w) (hb : X.bottom < w) (ht : X.top < w) (T : Tangle X) :
    ∃ f g μ : ℝ → ℝ, IsNormaliser w T f g μ := by
  obtain ⟨f, hf, hf', hfw, hfb⟩ := exists_line T.bottomX_strictMono hw hb
  obtain ⟨g, hg, hg', hgw, hgt⟩ := exists_line T.topX_strictMono hw ht
  have hh := T.height_pos
  refine ⟨f, g, fun z => Real.smoothTransition (3 / T.height * z - 1), hf, hg,
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    hf', hg', hfw, hgw, hfb, hgt, fun z =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, ?_, ?_⟩
  · filter_upwards [Iio_mem_nhds (by positivity : 0 < T.height / 3)] with z hz
    refine Real.smoothTransition.zero_of_nonpos ?_
    have := mul_lt_mul_of_pos_left (mem_Iio.1 hz) (by positivity : 0 < 3 / T.height)
    rw [div_mul_div_cancel₀' (by norm_num), div_self hh.ne'] at this
    linarith
  · filter_upwards [Ioi_mem_nhds (by linarith : 2 / 3 * T.height < T.height)] with z hz
    refine Real.smoothTransition.one_of_one_le ?_
    have := mul_lt_mul_of_pos_left (mem_Ioi.1 hz) (by positivity : 0 < 3 / T.height)
    rw [show 3 / T.height * (2 / 3 * T.height) = 2 by field_simp] at this
    linarith

/-- The images of the points of the open box. -/
theorem IsNormaliser.levelMap_mem (h : IsNormaliser w T f g μ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tangleBoxInterior T.width T.height) :
    levelMap f g μ a ((1 - a) + a / T.height) v ∈
      tangleBoxInterior ((1 - a) * T.width + a * w) ((1 - a) * T.height + a) := by
  obtain ⟨h0, h1, h2⟩ := hv
  refine ⟨blend_mem h0 ?_ ha, h1, ?_⟩
  · have := blend_mem (h.left_mem (v 0)) (h.right_mem (v 0)) (h.weight_mem (v 2))
    rwa [← add_mul, sub_add_cancel, one_mul] at this
  · have hz : v 2 / T.height ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos h2.1 T.height_pos, (div_lt_one T.height_pos).2 h2.2⟩
    have := blend_mem h2 hz ha
    rw [mul_one] at this
    convert this using 1
    change ((1 - a) + a / T.height) * v 2 = _
    ring

/-- The factor of the levels is positive. -/
theorem factor_pos (T : Tangle X) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    0 < (1 - a) + a / T.height := by
  simpa [div_eq_mul_inv] using blend_pos one_pos (inv_pos.2 T.height_pos) ha

/-- The images of immersed curves are immersed. -/
theorem IsNormaliser.deriv_ne_zero (h : IsNormaliser w T f g μ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (hd : deriv γ t ≠ 0) :
    deriv (fun t => levelMap f g μ a ((1 - a) + a / T.height) (γ t)) t ≠ 0 :=
  deriv_levelMap_ne_zero (h.contDiff_left.differentiable (by simp)) h.deriv_left_pos
    (h.contDiff_right.differentiable (by simp)) h.deriv_right_pos
    (h.contDiff_weight.differentiable (by simp)) h.weight_mem ha (factor_pos T ha)
    (hγ.differentiable (by simp) t) ((contDiff_levelMap_comp h.contDiff_left h.contDiff_right
      h.contDiff_weight _ _ hγ).differentiable (by simp) t) hd

/-- The stages of the passage to the width `w` and the height one. -/
def IsNormaliser.stage (h : IsNormaliser w T f g μ) (hw : 0 < w) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) : Tangle X where
  width := (1 - a) * T.width + a * w
  height := (1 - a) * T.height + a
  width_pos := blend_pos T.width_pos hw ha
  height_pos := by simpa using blend_pos T.height_pos one_pos ha
  circ i z := levelMap f g μ a ((1 - a) + a / T.height) (T.circ i z)
  arc j t := levelMap f g μ a ((1 - a) + a / T.height) (T.arc j t)
  circ_contDiff i := contDiff_levelMap_comp h.contDiff_left h.contDiff_right h.contDiff_weight _ _
    (T.circ_contDiff i)
  arc_contDiff j := contDiff_levelMap_comp h.contDiff_left h.contDiff_right h.contDiff_weight _ _
    (T.arc_contDiff j)
  circ_deriv_ne_zero i t := h.deriv_ne_zero ha (T.circ_contDiff i) (T.circ_deriv_ne_zero i t)
  arc_deriv_ne_zero j t ht := h.deriv_ne_zero ha (T.arc_contDiff j) (T.arc_deriv_ne_zero j t ht)
  injective := by
    have H := (levelMap_injective (strictMono_of_deriv_pos h.deriv_left_pos)
      (strictMono_of_deriv_pos h.deriv_right_pos) h.weight_mem ha (factor_pos T ha)).comp
        T.injective
    rwa [Sum.comp_elim] at H
  topX k := (1 - a) * T.topX k + a * g (T.topX k)
  bottomX k := (1 - a) * T.bottomX k + a * f (T.bottomX k)
  topX_strictMono k l hkl := blend_lt (T.topX_strictMono hkl)
    (strictMono_of_deriv_pos h.deriv_right_pos (T.topX_strictMono hkl)) ha
  bottomX_strictMono k l hkl := blend_lt (T.bottomX_strictMono hkl)
    (strictMono_of_deriv_pos h.deriv_left_pos (T.bottomX_strictMono hkl)) ha
  topX_mem k := blend_mem (T.topX_mem k) (h.right_mem _) ha
  bottomX_mem k := blend_mem (T.bottomX_mem k) (h.left_mem _) ha
  arc_end j b := by
    rw [T.arc_end]
    rcases X.ends (j, b) with k | k
    · ext l
      have := T.height_pos.ne'
      fin_cases l <;> simp [levelMap, shift, h.weight_height.self_of_nhds, add_mul, this]
    · ext l
      fin_cases l <;> simp [levelMap, shift, h.weight_zero.self_of_nhds]
  circ_mem i z := h.levelMap_mem ha (T.circ_mem i z)
  arc_mem j t ht := h.levelMap_mem ha (T.arc_mem j t ht)

/-- **Every tangle in a box that is vertical near its ends is equivalent to one of the shape of a
tangle in the slab**, for each width that leaves room for the end points. -/
theorem exists_equivalent_isStandard (hw : 0 < w) (hb : X.bottom < w) (ht : X.top < w)
    (T : Tangle X) (hT : T.VerticalNearEnds) :
    ∃ T' : Tangle X, IsStandard w T' ∧ T.Equivalent T' := by
  obtain ⟨f, g, μ, h⟩ := exists_isNormaliser hw hb ht T
  have hm (u : ℝ) : Real.smoothTransition u ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  refine ⟨h.stage hw (hm 1), ⟨?_, ?_, fun k => ?_, fun k => ?_, ?_⟩,
    fun u => h.stage hw (hm u), ?_, rfl, fun i => ?_, fun j => ?_⟩
  · simp [IsNormaliser.stage]
  · simp [IsNormaliser.stage]
  · simp [IsNormaliser.stage, h.left_bottomX]
  · simp [IsNormaliser.stage, h.right_topX]
  · refine (verticalNearEnds_iff _).2 fun j b => ?_
    obtain ⟨ε, hε, hv⟩ := (verticalNearEnds_iff T).1 hT j b
    have hμ : ∀ᶠ t in 𝓝 ((b : ℕ) : ℝ), μ (T.arc j t 2) = μ (T.arc j ((b : ℕ) : ℝ) 2) := by
      have hc : Continuous fun t => T.arc j t 2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp (T.arc_contDiff j).continuous
      have hz : T.arc j ((b : ℕ) : ℝ) 2 = T.height ∨ T.arc j ((b : ℕ) : ℝ) 2 = 0 := by
        have hb : ((b : ℕ) : ℝ) = if finTwoEquiv b then 1 else 0 := by
          fin_cases b
          · exact Nat.cast_zero
          · exact Nat.cast_one
        rw [hb, T.arc_end]
        rcases X.ends (j, finTwoEquiv b) with k | k
        · exact .inl rfl
        · exact .inr rfl
      refine hc.continuousAt.eventually (p := fun z => μ z = μ (T.arc j ((b : ℕ) : ℝ) 2)) ?_
      dsimp only
      rcases hz with hz | hz <;> rw [hz]
      · exact h.weight_height.mono fun z hz => hz.trans h.weight_height.self_of_nhds.symm
      · exact h.weight_zero.mono fun z hz => hz.trans h.weight_zero.self_of_nhds.symm
    obtain ⟨δ, hδ, hδμ⟩ := Metric.eventually_nhds_iff.1 hμ
    refine ⟨min ε δ, lt_min hε hδ, fun t ht htb => ?_⟩
    obtain ⟨h0, h1⟩ := hv t ht (htb.trans_le (min_le_left _ _))
    have h2 := hδμ (htb.trans_le (min_le_right _ _))
    refine ⟨?_, h1⟩
    simp only [IsNormaliser.stage, levelMap, shift, h0, h2]
    rfl
  · refine eq_of_heq (Sigma.mk.inj (sigma_ext (X := X) rfl ?_ ?_ (heq_of_eq (funext fun k => ?_))
      (heq_of_eq (funext fun k => ?_)) (heq_of_eq (funext fun i => funext fun z => ?_))
      (heq_of_eq (funext fun j => funext fun t => ?_)))).2
    all_goals simp [IsNormaliser.stage, levelMap_zero_one]
  · exact contDiff_levelMap h.contDiff_left h.contDiff_right h.contDiff_weight
      Real.smoothTransition.contDiff ((contDiff_const.sub Real.smoothTransition.contDiff).add
        (Real.smoothTransition.contDiff.div_const _)) (T.circ_contDiff i)
  · exact contDiff_levelMap h.contDiff_left h.contDiff_right h.contDiff_weight
      Real.smoothTransition.contDiff ((contDiff_const.sub Real.smoothTransition.contDiff).add
        (Real.smoothTransition.contDiff.div_const _)) (T.arc_contDiff j)

end Normalise

end Published.Links.SlabTangle
