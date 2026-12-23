/-
Cyclic coverings as crosswise gluings.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.BundleSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.CyclicCover
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ShortCollar

/-!
# Gluing one more sheet

A closed manifold with a map to the circle is cut along the fibre over `1`, and so is its cyclic
covering with `k` sheets, over one of the preimages.  Glued crosswise they make up the covering with
`k + 1` sheets.

## Main definitions

* `InstantonKnot.CyclicCover.glue k τ`: the points of the covering with one more sheet.
* `InstantonKnot.CyclicCover.lift k τ u`: a collar of the fibre, in the covering.

## Main results

* `InstantonKnot.CyclicCover.isCrossGluing`: the crosswise gluing.
-/

open scoped Manifold ContDiff
open Set Function Topology Real

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### Angles -/

/-- Angles that differ by less than a turn and give one point are equal. -/
theorem eq_of_circleExp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (h1 : s - t < 2 * π)
    (h2 : t - s < 2 * π) : s = t :=
  Circle.exp_injOn_Icc (a := min s t) (b := max s t)
    (by rw [max_sub_min_eq_abs]; exact abs_lt.2 ⟨by linarith, by linarith⟩)
    ⟨min_le_left s t, le_max_left s t⟩ ⟨min_le_right s t, le_max_right s t⟩ h

/-- The angle between `-π` and `π` of the opposite point. -/
def cutAngle (z : Circle) : ℝ := Complex.arg ((-z : Circle) : ℂ)

theorem cutAngle_mem (z : Circle) : cutAngle z ∈ Ioc (-π) π := Complex.arg_mem_Ioc _

theorem circleExp_cutAngle (z : Circle) : Circle.exp (cutAngle z) = -z := Circle.exp_arg _

theorem circleExp_pi : Circle.exp π = -1 := Circle.ext (by simp)

theorem circleExp_cutAngle_add (z : Circle) : Circle.exp (cutAngle z + π) = z := by
  rw [Circle.exp_add, circleExp_cutAngle, circleExp_pi, neg_mul_neg, mul_one]

theorem circleExp_cutAngle_sub (z : Circle) : Circle.exp (cutAngle z - π) = z := by
  rw [Circle.exp_sub, circleExp_cutAngle, circleExp_pi, neg_div_neg_eq, div_one]

/-- The angle of a point between `-2 π` and `0`. -/
theorem cutAngle_circleExp_sub {t : ℝ} (ht : t ∈ Ioc (-(2 * π)) 0) :
    cutAngle (Circle.exp t) - π = t := by
  have h := cutAngle_mem (Circle.exp t)
  exact eq_of_circleExp_eq (circleExp_cutAngle_sub _) (by linarith [ht.1, h.2])
    (by linarith [ht.2, h.1])

/-- The angle of a point between `0` and `2 π`. -/
theorem cutAngle_circleExp_add {t : ℝ} (ht : t ∈ Ioc 0 (2 * π)) :
    cutAngle (Circle.exp t) + π = t := by
  have h := cutAngle_mem (Circle.exp t)
  exact eq_of_circleExp_eq (circleExp_cutAngle_add _) (by linarith [ht.1, h.2])
    (by linarith [ht.2, h.1])

theorem continuousAt_cutAngle {z : Circle} (hz : z ≠ 1) : ContinuousAt cutAngle z := by
  have h : ((-z : Circle) : ℂ) ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => hz ?_, Circle.coe_ne_zero _⟩
    rw [← circleExp_cutAngle_add z, cutAngle, h, ← two_mul, Circle.exp_two_pi]
  exact (Complex.continuousAt_arg h).comp (f := fun z : Circle => -(z : ℂ))
    (continuous_neg.comp continuous_subtype_val).continuousAt

namespace CyclicCover

variable {Y : Type} [TopologicalSpace Y] {k : ℕ} {τ : C(Y, Circle)}

/-- A map to a covering is continuous where its composites with the projection and the root are. -/
theorem continuousAt_of_comp {X : Type*} [TopologicalSpace X] {f : X → CyclicCover k τ} {x : X}
    (h : ContinuousAt (proj ∘ f) x) (h' : ContinuousAt (root ∘ f) x) : ContinuousAt f x :=
  (IsInducing.subtypeVal (t := {p : Y × Circle | p.2 ^ k = τ p.1})).continuousAt_iff.2
    (h.prodMk h')

/-- The covering with `k` sheets, cut over `1`, in that with one more. -/
def toNext (p : CyclicCover k τ) : CyclicCover (k + 1) τ :=
  ⟨(p.proj, Circle.exp (k * (cutAngle p.root - π) / (k + 1))), by
    rw [← Circle.exp_natCast_mul, Nat.cast_succ, mul_div_cancel₀ _ k.cast_add_one_ne_zero,
      Circle.exp_natCast_mul, circleExp_cutAngle_sub, root_pow]⟩

variable (k) in
/-- The manifold, cut over `1`, as one of the sheets. -/
def toSheet (τ : C(Y, Circle)) (y : Y) : CyclicCover (k + 1) τ :=
  ⟨(y, Circle.exp ((cutAngle (τ y) + π) / (k + 1))), by
    rw [← Circle.exp_natCast_mul, Nat.cast_succ, mul_div_cancel₀ _ k.cast_add_one_ne_zero,
      circleExp_cutAngle_add]⟩

theorem root_toNext {p : CyclicCover k τ} {t : ℝ} (ht : t ∈ Ioc (-(2 * π)) 0)
    (h : Circle.exp t = p.root) : (toNext p).root = Circle.exp (k * t / (k + 1)) := by
  change Circle.exp (k * (cutAngle p.root - π) / (k + 1)) = _
  rw [← h, cutAngle_circleExp_sub ht]

theorem root_toSheet {y : Y} {t : ℝ} (ht : t ∈ Ioc 0 (2 * π)) (h : Circle.exp t = τ y) :
    (toSheet k τ y).root = Circle.exp (t / (k + 1)) := by
  change Circle.exp ((cutAngle (τ y) + π) / (k + 1)) = _
  rw [← h, cutAngle_circleExp_add ht]

variable [NeZero k]

theorem bijective_elim : Bijective (Sum.elim (toNext (k := k)) (toSheet k τ)) := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.2 (NeZero.pos k)
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  refine ⟨Injective.sumElim (fun p q h => ?_) (fun y z h => congrArg proj h) fun p y h => ?_,
    fun q => ?_⟩
  · have h1 := cutAngle_mem p.root
    have h2 := cutAngle_mem q.root
    have h3 := eq_of_circleExp_eq (congrArg root h)
      (by rw [← sub_div, div_lt_iff₀ hk1]; nlinarith [pi_pos, h1.1, h1.2, h2.1, h2.2])
      (by rw [← sub_div, div_lt_iff₀ hk1]; nlinarith [pi_pos, h1.1, h1.2, h2.1, h2.2])
    rw [div_left_inj' hk1.ne', mul_right_inj' hk.ne'] at h3
    exact ext (congrArg proj h :) (by
      rw [← circleExp_cutAngle_sub p.root, h3, circleExp_cutAngle_sub])
  · have h1 := cutAngle_mem p.root
    have h2 := cutAngle_mem (τ y)
    have h3 := eq_of_circleExp_eq (congrArg root h)
      (by rw [← sub_div, div_lt_iff₀ hk1]; nlinarith [pi_pos, h1.1, h1.2, h2.1, h2.2])
      (by rw [← sub_div, div_lt_iff₀ hk1]; nlinarith [pi_pos, h1.1, h1.2, h2.1, h2.2])
    rw [div_left_inj' hk1.ne'] at h3
    nlinarith [h1.2, h2.1]
  · obtain ⟨t, ht, h⟩ := Circle.periodic_exp.exists_mem_Ioc two_pi_pos (Complex.arg q.root)
      (2 * π / (k + 1) - 2 * π)
    rw [Circle.exp_arg] at h
    have h1 : Circle.exp ((k + 1) * t) = τ q.proj := by
      rw [← q.root_pow, h, ← Circle.exp_natCast_mul, Nat.cast_succ]
    have h2 : (k + 1) * t ≤ 2 * π := by
      have := ht.2
      rw [sub_add_cancel, le_div_iff₀ hk1] at this
      linarith
    rcases le_or_gt t 0 with h0 | h0
    · have h3 : -(2 * π) < (k + 1) * t / k := by
        have := ht.1
        rw [lt_div_iff₀ hk]
        rw [div_sub' hk1.ne', div_lt_iff₀ hk1] at this
        linarith
      have h4 : Circle.exp ((k + 1) * t / k) ^ k = τ q.proj := by
        rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hk.ne', h1]
      refine ⟨.inl ⟨(q.proj, Circle.exp ((k + 1) * t / k)), h4⟩, ext rfl ?_⟩
      refine (root_toNext ⟨h3, ?_⟩ rfl).trans ?_
      · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk1.le h0) hk.le
      · rw [h, mul_div_cancel₀ _ hk.ne', mul_div_cancel_left₀ _ hk1.ne']
    · refine ⟨.inr q.proj, ext rfl ?_⟩
      refine (root_toSheet ⟨mul_pos hk1 h0, h2⟩ h1).trans ?_
      rw [h, mul_div_cancel_left₀ _ hk1.ne']

variable (k τ) in
/-- The covering with one more sheet is made of the covering and the manifold. -/
def glue : CyclicCover k τ ⊕ Y ≃ CyclicCover (k + 1) τ := Equiv.ofBijective _ bijective_elim

/-! ### Collars -/

variable {S : Type} [TopologicalSpace S] {u : S × ℝ → Y}

omit [NeZero k] in
/-- A collar of the fibre on which the map is not `-1`, over the neighbourhood of one of the
preimages of `1`. -/
def lift (k : ℕ) [NeZero k] (τ : C(Y, Circle)) (u : S × ℝ → Y) (m : ℤ) (p : S × ℝ) :
    CyclicCover k τ :=
  ⟨(u p, Circle.exp ((Complex.arg (τ (u p)) + m * (2 * π)) / k)), by
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (NeZero.ne k)),
      Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]⟩

/-- A point with the root `1` is in the middle of the lifted collar. -/
theorem root_eq_one_iff (h : IsShortCollar τ u) (q : CyclicCover k τ) :
    q.root = 1 ↔ q ∈ range fun p => lift k τ u 0 (p, 0) := by
  have h2 (p : S) : (lift k τ u 0 (p, 0)).root = 1 := by
    have h2 : τ (u (p, 0)) = 1 := Circle.coe_eq_one.1 ((h.eq_one_iff _).2 ⟨p, rfl⟩)
    simp only [lift, root, h2]
    simp
  refine ⟨fun h1 => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := (h.eq_one_iff q.proj).1
      (Circle.coe_eq_one.2 (by rw [← root_pow, h1, one_pow]))
    exact ⟨p, ext hp ((h2 p).trans h1.symm)⟩
  · rintro ⟨p, rfl⟩
    exact h2 p

omit [TopologicalSpace S] in
theorem im_root_lift (p : S × ℝ) :
    ((lift k τ u 0 p).root : ℂ).im = sin (Complex.arg (τ (u p)) / k) := by
  simp only [lift, root, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Int.cast_zero, zero_mul,
    add_zero]

/-- The root is dual to the middle of the lifted collar. -/
theorem isDual_lift (h : IsShortCollar τ u) :
    IsDual (fun p : CyclicCover k τ => (p.root : ℂ)) (lift k τ u 0) where
  continuous := continuous_subtype_val.comp continuous_root
  norm_eq_one _ := Circle.norm_coe _
  eq_one_iff q := Circle.coe_eq_one.trans (root_eq_one_iff h q)
  im_pos p := by
    have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (NeZero.pos k)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := h.arg_pos p ht
    rw [im_root_lift]
    refine sin_pos_of_pos_of_lt_pi (by positivity) ((div_le_self h1.le hk).trans_lt ?_)
    linarith [(abs_lt.1 (h.abs_arg_lt (p, t))).2, pi_pos]
  im_neg p := by
    have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (NeZero.pos k)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 := h.arg_neg p ht
    rw [im_root_lift]
    refine sin_neg_of_neg_of_neg_pi_lt (div_neg_of_neg_of_pos h1 (by positivity)) ?_
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [(abs_lt.1 (h.abs_arg_lt (p, t))).1, pi_pos]

/-! ### The gluing -/

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
  [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {o : Manifold.Orientation (𝓡 3) Y}
  {o₁ : Manifold.Orientation (𝓡 3) (CyclicCover k τ)}
  {o₂ : Manifold.Orientation (𝓡 3) (CyclicCover (k + 1) τ)}

/-- A map to a covering is a local diffeomorphism and keeps the orientation where it is continuous
and its composite with the projection does so. -/
theorem isLocalDiffeomorphAt_and_preservesAt {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) ∞ X]
    {oX : Manifold.Orientation (𝓡 3) X} (ho : o₁.Preserves o proj) {f : X → CyclicCover k τ} {x : X}
    (hf : ContinuousAt f x) (h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (proj ∘ f) x)
    (h' : oX.PreservesAt o (proj ∘ f) x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x ∧ oX.PreservesAt o₁ f x := by
  have h1 := isLocalDiffeomorph_proj (k := k) (τ := τ) (𝓡 3) (f x)
  have h2 := IsLocalDiffeomorphAt.of_comp_left hf h1 h
  exact ⟨h2, .of_comp_left (ho _) h' (h1.mdifferentiableAt (by simp))
    (h2.mdifferentiableAt (by simp))⟩

/-- The lifted collar is smooth. -/
theorem isLocalDiffeomorph_lift (h : IsShortCollar τ u)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (m : ℤ) :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (lift k τ u m) := fun p => by
  refine IsLocalDiffeomorphAt.of_comp_left (q := proj) (continuousAt_of_comp ?_ ?_)
    (isLocalDiffeomorph_proj (𝓡 3) _) (hu p)
  · exact h.isOpenEmbedding.continuous.continuousAt
  · exact Circle.exp.continuous.continuousAt.comp
      ((h.continuous_arg.continuousAt.add continuousAt_const).div_const _)

/-- **The covering with one more sheet** is glued crosswise from the covering and the manifold. -/
theorem isCrossGluing (h : IsShortCollar τ u)
    (hu : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ u) (h₁ : o₁.Preserves o proj)
    (h₂ : o₂.Preserves o proj) :
    IsCrossGluing o₁ o o₂ (lift k τ u 0) u (lift (k + 1) τ u 0) (lift (k + 1) τ u 1)
      (glue k τ) := by
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (NeZero.pos k)
  have hk0 : (0 : ℝ) < k := zero_lt_one.trans_le hk
  have hk1 : (0 : ℝ) < k + 1 := by linarith
  have ha := fun p => abs_lt.1 (h.abs_arg_lt p)
  refine isCrossGluing_of_isLocalDiffeomorphAt (isLocalDiffeomorph_lift h hu 0)
    (fun p q e => h.isOpenEmbedding.injective (congrArg proj e)) hu h.isOpenEmbedding.injective
    (isLocalDiffeomorph_lift h hu 0) (isLocalDiffeomorph_lift h hu 1)
    (Injective.sumElim (fun p q e => h.isOpenEmbedding.injective (congrArg proj e))
      (fun p q e => h.isOpenEmbedding.injective (congrArg proj e)) fun p q e => ?_)
    (fun p t ht => ext rfl ?_) (fun p t ht => ext rfl ?_) (fun p t ht => ext rfl ?_)
    (fun p t ht => ext rfl ?_) (fun q hq => ?_) fun y hy => ?_
  · obtain rfl := h.isOpenEmbedding.injective (congrArg proj e)
    have h3 := congrArg root e
    simp only [lift, root] at h3
    have h4 := eq_of_circleExp_eq h3
      (by rw [← sub_div, div_lt_iff₀ (by positivity)]; push_cast; nlinarith [pi_pos])
      (by rw [← sub_div, div_lt_iff₀ (by positivity)]; push_cast; nlinarith [pi_pos])
    rw [div_left_inj' (by positivity)] at h4
    push_cast at h4
    linarith [pi_pos]
  · have h1 := h.arg_nonpos p ht
    refine (root_toNext ⟨?_, ?_⟩ rfl).trans ?_
    · rw [lt_div_iff₀ hk0]
      push_cast
      nlinarith [pi_pos, ha (p, t)]
    · rw [div_le_iff₀ hk0]
      push_cast
      linarith
    · simp only [lift, root]
      rw [mul_div_cancel₀ _ hk0.ne', Nat.cast_succ]
  · have h1 := h.arg_pos p ht
    refine (root_toNext (t := Complex.arg (τ (u (p, t))) / k - 2 * π) ⟨?_, ?_⟩ ?_).trans ?_
    · linarith [div_pos h1 hk0]
    · rw [sub_nonpos, div_le_iff₀ hk0]
      nlinarith [pi_pos, ha (p, t)]
    · rw [Circle.exp_sub_two_pi]
      simp only [lift, root]
      simp
    · simp only [lift, root]
      rw [← Circle.exp_sub_two_pi ((_ + _) / _)]
      congr 1
      push_cast
      field_simp
      ring
  · have h1 := h.arg_nonpos p ht
    refine (root_toSheet (t := Complex.arg (τ (u (p, t))) + 2 * π) ⟨?_, ?_⟩ ?_).trans ?_
    · linarith [ha (p, t)]
    · linarith
    · rw [Circle.exp_add_two_pi, Circle.exp_arg]
    · simp only [lift, root]
      simp
  · have h1 := h.arg_pos p ht
    refine (root_toSheet ⟨h1, ?_⟩ (Circle.exp_arg _)).trans ?_
    · linarith [ha (p, t)]
    · simp only [lift, root]
      simp
  · have h1 : q.root ≠ 1 := (root_eq_one_iff h q).not.2 hq
    have h3 := isLocalDiffeomorph_proj (k := k) (τ := τ) (𝓡 3)
    refine isLocalDiffeomorphAt_and_preservesAt h₂ (continuousAt_of_comp
      continuous_proj.continuousAt ?_) (h3 q) (h₁ q)
    exact Circle.exp.continuous.continuousAt.comp ((continuousAt_const.mul
      ((((continuousAt_cutAngle h1).comp continuous_root.continuousAt)).sub
        continuousAt_const)).div_const _)
  · have h1 : τ y ≠ 1 := fun h1 => hy ((h.eq_one_iff y).1 (Circle.coe_eq_one.2 h1))
    refine isLocalDiffeomorphAt_and_preservesAt h₂ (continuousAt_of_comp continuousAt_id ?_)
      ((Diffeomorph.refl (𝓡 3) Y ∞).isLocalDiffeomorph y) (o.preservesAt_id y)
    exact Circle.exp.continuous.continuousAt.comp ((((continuousAt_cutAngle h1).comp
      τ.continuous.continuousAt).add continuousAt_const).div_const _)

end CyclicCover

end FurtherProofs.InstantonKnot
