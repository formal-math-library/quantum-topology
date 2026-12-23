/-
Tents: piecewise linear pushes with small constants.
-/
import Canon.Lemmas.FloerLinks.SameLink.Motion
import Mathlib.Analysis.Normed.Group.Pointwise
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tents

Composites, maxima and minima of maps that are piecewise affine along every line are again
piecewise affine along every line.  So a tent over a convex polygon, `max 0` of the least of
finitely many affine functions, gives pushes that fix the points off the polygon and carry the
cone from an apex onto the cone from a nearby apex, and a clipping retracts small squares about
finitely many points to their centres.

## Main results

* `FloerLinks.SameLink.IsPLOnLines.comp`, `IsPLOnLines.max`, `IsPLOnLines.min`.
* `FloerLinks.SameLink.exists_pushes_move`: pushes that move the apex of a cone.
* `FloerLinks.SameLink.exists_push_const_near`: a push made constant near finitely many points.
-/

open Set Filter Topology AffineMap Metric

open scoped NNReal

namespace FloerLinks.SameLink

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-! ### Closure properties -/

/-- An affine map along a line is affine in the parameter between the breaks. -/
theorem IsAffineOffBreaks.eq_lineMap {c : ℝ → V} {S : Finset ℝ} (h : IsAffineOffBreaks c S)
    {x y r : ℝ} (hxy : x < y) (hz : ∀ z ∈ S, z ≤ x ∨ y ≤ z) (hr : r ∈ Icc x y) :
    c r = lineMap (c x) (c y) ((r - x) / (y - x)) := by
  have hpos : 0 < y - x := sub_pos.2 hxy
  have h' := h x y hxy.le hz ((r - x) / (y - x))
    ⟨div_nonneg (sub_nonneg.2 hr.1) hpos.le, (div_le_one hpos).2 (by linarith [hr.2])⟩
  rwa [show lineMap x y ((r - x) / (y - x)) = r by
    rw [lineMap_apply_ring', div_mul_cancel₀ _ hpos.ne', sub_add_cancel]] at h'

/-- Composites of piecewise affine maps. -/
theorem IsPLOnLines.comp {f : ℝ × ℝ → V} {g : ℝ × ℝ → ℝ × ℝ} (hf : IsPLOnLines f)
    (hg : IsPLOnLines g) : IsPLOnLines (f ∘ g) := by
  classical
  intro a b
  obtain ⟨S, hS⟩ := hg a b
  set c := fun r : ℝ => g (lineMap a b r) with hc
  -- the gap of an interval is named by the breaks below it
  let key : ℝ → Finset ℝ := fun x => S.filter (· ≤ x)
  let gap : Finset ℝ → ℝ × ℝ → Prop := fun K P =>
    P.1 < P.2 ∧ (∀ z ∈ S, z ≤ P.1 ∨ P.2 ≤ z) ∧ key P.1 = K
  choose T hT using fun P : ℝ × ℝ => hf (c P.1) (c P.2)
  have hP : ∀ K, ∃ P : ℝ × ℝ, (∃ P', gap K P') → gap K P := fun K => by
    by_cases h : ∃ P', gap K P'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose P hP using hP
  refine ⟨S ∪ S.powerset.biUnion fun K => (T (P K)).image fun t =>
    (P K).1 + t * ((P K).2 - (P K).1), fun x y hxy hz s hs => ?_⟩
  rcases hxy.eq_or_lt with rfl | hlt
  · simp [lineMap_same]
  have hzS : ∀ z ∈ S, z ≤ x ∨ y ≤ z := fun z hz' => hz z (Finset.mem_union_left _ hz')
  set K := key x with hK
  obtain ⟨hP₁, hP₂, hP₃⟩ := hP K ⟨(x, y), hlt, hzS, rfl⟩
  set x₀ := (P K).1
  set y₀ := (P K).2
  have hiff : ∀ z ∈ S, (z ≤ x₀ ↔ z ≤ x) := fun z hz' => by
    have h := congrArg (z ∈ ·) hP₃
    simpa [key, hK, hz'] using h
  set X := min x x₀
  set Y := max y y₀
  have hXY : X < Y := (min_le_left x x₀).trans_lt (hlt.trans_le (le_max_left y y₀))
  have hgap : ∀ z ∈ S, z ≤ X ∨ Y ≤ z := fun z hz' => by
    by_cases h : z ≤ x
    · exact Or.inl (le_min h ((hiff z hz').2 h))
    · refine Or.inr (max_le ((hzS z hz').resolve_left h) ?_)
      exact (hP₂ z hz').resolve_left fun h' => h ((hiff z hz').1 h')
  -- inside the long interval the inner map follows the line through its two chosen values
  let ρ : ℝ → ℝ := fun r => (r - x₀) / (y₀ - x₀)
  have hd : y₀ - x₀ ≠ 0 := (sub_pos.2 hP₁).ne'
  have hline : ∀ r ∈ Icc X Y, c r = lineMap (c x₀) (c y₀) (ρ r) := by
    intro r hr
    rw [hS.eq_lineMap hXY hgap hr,
      hS.eq_lineMap hXY hgap ⟨min_le_right _ _, hP₁.le.trans (le_max_right y y₀)⟩,
      hS.eq_lineMap hXY hgap ⟨(min_le_right x x₀).trans hP₁.le, le_max_right _ _⟩,
      ← apply_lineMap (lineMap (c X) (c Y) : ℝ →ᵃ[ℝ] ℝ × ℝ)]
    congr 1
    rw [lineMap_apply_ring']
    have hXY' : Y - X ≠ 0 := (sub_pos.2 hXY).ne'
    simp only [ρ]
    field_simp
    ring
  have hmem : ∀ r ∈ Icc x y, r ∈ Icc X Y := fun r hr =>
    ⟨(min_le_left _ _).trans hr.1, hr.2.trans (le_max_left _ _)⟩
  have hr : lineMap x y s ∈ Icc x y := by
    rw [lineMap_apply_ring']
    constructor <;> nlinarith [hs.1, hs.2]
  show f (c (lineMap x y s)) = lineMap (f (c x)) (f (c y)) s
  rw [hline _ (hmem _ hr), hline x (hmem x ⟨le_rfl, hlt.le⟩), hline y (hmem y ⟨hlt.le, le_rfl⟩)]
  have hρ : ρ (lineMap x y s) = lineMap (ρ x) (ρ y) s := by
    simp only [ρ, lineMap_apply_ring']
    field_simp
    ring
  rw [hρ]
  refine hT (P K) (ρ x) (ρ y)
    (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hP₁).le) (fun t ht => ?_) s hs
  have hpos : 0 < y₀ - x₀ := sub_pos.2 hP₁
  have := hz (x₀ + t * (y₀ - x₀)) (Finset.mem_union_right _ (Finset.mem_biUnion.2
    ⟨K, Finset.mem_powerset.2 (Finset.filter_subset _ _), Finset.mem_image.2 ⟨t, ht, rfl⟩⟩))
  simp only [ρ]
  rcases this with h | h
  · exact Or.inl ((le_div_iff₀ hpos).2 (by linarith))
  · exact Or.inr ((div_le_iff₀ hpos).2 (by linarith))

/-- Constant maps. -/
theorem isPLOnLines_const (v : V) : IsPLOnLines fun _ => v :=
  isPLOnLines_affineMap (AffineMap.const ℝ (ℝ × ℝ) v)

/-- Linear maps after piecewise affine ones. -/
theorem IsPLOnLines.linear_comp {f : ℝ × ℝ → V} (hf : IsPLOnLines f) (L : V →ₗ[ℝ] W) :
    IsPLOnLines fun x => L (f x) :=
  hf.linear_comp₂ hf (L.comp (LinearMap.fst ℝ V V))

/-- A multiple of a fixed vector. -/
theorem IsPLOnLines.smul_const {f : ℝ × ℝ → ℝ} (hf : IsPLOnLines f) (v : V) :
    IsPLOnLines fun x => f x • v :=
  hf.linear_comp (LinearMap.toSpanSingleton ℝ V v)

/-- Differences of piecewise affine maps. -/
theorem IsPLOnLines.sub {f g : ℝ × ℝ → V} (hf : IsPLOnLines f) (hg : IsPLOnLines g) :
    IsPLOnLines fun x => f x - g x :=
  hf.linear_comp₂ hg (LinearMap.fst ℝ V V - LinearMap.snd ℝ V V)

/-- Finite sums of piecewise affine maps. -/
theorem IsPLOnLines.sum {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → V}
    (hf : ∀ i ∈ s, IsPLOnLines (f i)) : IsPLOnLines fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPLOnLines_const (0 : V)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The greater coordinate is piecewise affine. -/
theorem isPLOnLines_max : IsPLOnLines fun x : ℝ × ℝ => max x.1 x.2 := by
  intro a b
  let δ : ℝ → ℝ := fun r => (lineMap a b r).1 - (lineMap a b r).2
  have hδ : ∀ r, δ r = (a.1 - a.2) + r * ((b.1 - b.2) - (a.1 - a.2)) := fun r => by
    simp [δ, lineMap_apply_module]
    ring
  set σ := (b.1 - b.2) - (a.1 - a.2)
  set τ := a.1 - a.2
  refine ⟨{-τ / σ}, fun x y hxy hz s hs => ?_⟩
  have hside : (0 ≤ δ x ∧ 0 ≤ δ y) ∨ (δ x ≤ 0 ∧ δ y ≤ 0) := by
    simp only [hδ]
    rcases lt_trichotomy σ 0 with hσ | hσ | hσ
    · rcases hz _ (Finset.mem_singleton_self _) with h | h
      · rw [div_le_iff_of_neg hσ] at h
        exact Or.inr ⟨by linarith, by nlinarith⟩
      · rw [le_div_iff_of_neg hσ] at h
        exact Or.inl ⟨by nlinarith, by linarith⟩
    · rcases le_total 0 τ with h | h
      · exact Or.inl ⟨by simp [hσ, h], by simp [hσ, h]⟩
      · exact Or.inr ⟨by simp [hσ, h], by simp [hσ, h]⟩
    · rcases hz _ (Finset.mem_singleton_self _) with h | h
      · rw [div_le_iff₀ hσ] at h
        exact Or.inl ⟨by linarith, by nlinarith⟩
      · rw [le_div_iff₀ hσ] at h
        exact Or.inr ⟨by nlinarith, by linarith⟩
  have hs' : lineMap (δ x) (δ y) s = δ (lineMap x y s) := by
    simp only [hδ, lineMap_apply_ring']
    ring
  obtain ⟨h0, h1⟩ := hs
  have hfst : (lineMap a b (lineMap x y s)).1 =
      lineMap (lineMap a b x).1 (lineMap a b y).1 s := by
    simp [lineMap_apply_module]
    ring
  have hsnd : (lineMap a b (lineMap x y s)).2 =
      lineMap (lineMap a b x).2 (lineMap a b y).2 s := by
    simp [lineMap_apply_module]
    ring
  rw [lineMap_apply_ring'] at hs'
  rcases hside with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · have hm : 0 ≤ δ (lineMap x y s) := by rw [← hs']; nlinarith
    simp only [δ, sub_nonneg] at hx hy hm
    show max _ _ = lineMap (max _ _) (max _ _) s
    rw [max_eq_left hm, max_eq_left hx, max_eq_left hy, hfst]
  · have hm : δ (lineMap x y s) ≤ 0 := by rw [← hs']; nlinarith
    simp only [δ, sub_nonpos] at hx hy hm
    show max _ _ = lineMap (max _ _) (max _ _) s
    rw [max_eq_right hm, max_eq_right hx, max_eq_right hy, hsnd]

/-- The maximum of piecewise affine functions. -/
theorem IsPLOnLines.max {f g : ℝ × ℝ → ℝ} (hf : IsPLOnLines f) (hg : IsPLOnLines g) :
    IsPLOnLines fun x => max (f x) (g x) :=
  isPLOnLines_max.comp (hf.linear_comp₂ hg LinearMap.id)

/-- The minimum of piecewise affine functions. -/
theorem IsPLOnLines.min {f g : ℝ × ℝ → ℝ} (hf : IsPLOnLines f) (hg : IsPLOnLines g) :
    IsPLOnLines fun x => min (f x) (g x) := by
  rw [funext fun x => eq_sub_of_add_eq (min_add_max (f x) (g x))]
  exact (hf.add hg).sub (hf.max hg)

/-- The least of finitely many functions and `1`. -/
theorem isPLOnLines_foldMin {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    (hf : ∀ i ∈ s, IsPLOnLines (f i)) : IsPLOnLines fun x => s.fold min 1 fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPLOnLines_const (1 : ℝ)
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).min
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The least of finitely many Lipschitz functions and `1`. -/
theorem lipschitzWith_foldMin {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ} {C : ℝ≥0}
    (hf : ∀ i ∈ s, LipschitzWith C (f i)) :
    LipschitzWith C fun x => s.fold min 1 fun i => f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (LipschitzWith.const (1 : ℝ)).weaken zero_le
  | insert i s hi ih =>
    simp only [Finset.fold_insert hi]
    simpa using (hf i (Finset.mem_insert_self i s)).min
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-! ### Moving the apex of a cone -/

/-- Pushes with constants up to `L`, each prefix fixing the points off the open polygon
`{x | ∀ i, 0 < ℓ i x}`, carry `v` to `w` and every cone segment from `v` to the boundary linearly
onto one from the new apex. -/
theorem exists_pushes_move {ι : Type*} [Finite ι] (ℓ : ι → (ℝ × ℝ) →ᵃ[ℝ] ℝ) {v w : ℝ × ℝ}
    (hv : ∀ i, 0 < ℓ i v) (hw : ∀ i, 0 < ℓ i w) {L : ℝ≥0} (hL : 0 < L) :
    ∃ l : List (ℝ × ℝ → ℝ × ℝ),
      (∀ d ∈ l, IsPush d ∧ LipschitzWith L d ∧ ∀ x, ∃ t : ℝ, d x = t • (w - v)) ∧
      (∀ j x i, ℓ i x ≤ 0 → motion (l.take j) x = x) ∧ motion l v = w ∧
      ∀ j, ∃ u ∈ segment ℝ v w, ∀ z, (∀ i, 0 ≤ ℓ i z) → (∃ i, ℓ i z = 0) →
        ∀ s ∈ Icc (0 : ℝ) 1, motion (l.take j) (lineMap v z s) = lineMap u z s := by
  classical
  cases nonempty_fintype ι
  -- a common Lipschitz bound for the tents with apex between `v` and `w`
  have hLip : ∀ i, ∃ C : ℝ≥0, LipschitzWith C (ℓ i) := fun i =>
    ⟨‖LinearMap.toContinuousLinearMap (ℓ i).linear‖₊, LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm, show ℓ i x - ℓ i y = (ℓ i).linear (x - y) from
        ((ℓ i).linearMap_vsub x y).symm]
      exact (LinearMap.toContinuousLinearMap (ℓ i).linear).le_opNorm (x - y)⟩
  choose C hC using hLip
  let m : ι → ℝ := fun i => min (ℓ i v) (ℓ i w)
  have hm : ∀ i, 0 < m i := fun i => lt_min (hv i) (hw i)
  let B : ℝ≥0 := Finset.univ.sup fun i => C i / Real.toNNReal (m i)
  obtain ⟨N, hN⟩ := exists_nat_gt ((B : ℝ) * ‖w - v‖ / min (L : ℝ) 2⁻¹)
  let n : ℕ := N + 1
  let δ : ℝ × ℝ := (n : ℝ)⁻¹ • (w - v)
  let p : ℕ → ℝ × ℝ := fun j => lineMap v w ((j : ℝ) / n)
  have hn : (0 : ℝ) < n := by simp [n]; positivity
  have hps : ∀ j ≤ n, p j ∈ segment ℝ v w := fun j hj => by
    rw [segment_eq_image_lineMap]
    exact ⟨_, ⟨by positivity, (div_le_one hn).2 (by exact_mod_cast hj)⟩, rfl⟩
  have hpm : ∀ j ≤ n, ∀ i, m i ≤ ℓ i (p j) := fun j hj i => by
    simp only [p, apply_lineMap, lineMap_apply_ring', m]
    have h0 : (0 : ℝ) ≤ (j : ℝ) / n := by positivity
    have h1 : (j : ℝ) / n ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hj)
    nlinarith [min_le_left (ℓ i v) (ℓ i w), min_le_right (ℓ i v) (ℓ i w)]
  have hpp : ∀ j < n, ∀ i, 0 < ℓ i (p j) := fun j hj i => (hm i).trans_le (hpm j hj.le i)
  let tent : ℕ → ℝ × ℝ → ℝ := fun j x =>
    max 0 (Finset.univ.fold min 1 fun i => ℓ i x / ℓ i (p j))
  have htent0 : ∀ j < n, ∀ x i, ℓ i x ≤ 0 → tent j x = 0 := fun j hj x i hx => by
    refine max_eq_left (le_trans ?_ (div_nonpos_of_nonpos_of_nonneg hx (hpp j hj i).le))
    exact ((Finset.le_fold_min _).1 le_rfl).2 i (Finset.mem_univ i)
  have htent1 : ∀ j < n, ∀ z, (∀ i, 0 ≤ ℓ i z) → (∃ i, ℓ i z = 0) → ∀ s ∈ Icc (0 : ℝ) 1,
      tent j (lineMap (p j) z s) = 1 - s := by
    rintro j hj z hz ⟨i₀, hi₀⟩ s ⟨hs0, hs1⟩
    have hval : ∀ i, ℓ i (lineMap (p j) z s) / ℓ i (p j) =
        (1 - s) + s * (ℓ i z / ℓ i (p j)) := fun i => by
      have := (hpp j hj i).ne'
      rw [apply_lineMap, lineMap_apply_ring']
      field_simp
      ring
    refine le_antisymm (max_le (by linarith) ?_) (le_max_of_le_right ?_)
    · refine ((Finset.le_fold_min _).1 le_rfl).2 i₀ (Finset.mem_univ i₀) |>.trans ?_
      rw [hval, hi₀, zero_div, mul_zero, add_zero]
    · refine (Finset.le_fold_min _).2 ⟨by linarith, fun i _ => ?_⟩
      rw [hval]
      linarith [mul_nonneg hs0 (div_nonneg (hz i) (hpp j hj i).le)]
  have htentv : ∀ j < n, tent j (p j) = 1 := fun j hj => by
    refine le_antisymm (max_le zero_le_one ((Finset.le_fold_min _).1 le_rfl).1) ?_
    refine le_max_of_le_right ((Finset.le_fold_min _).2 ⟨le_rfl, fun i _ => ?_⟩)
    rw [div_self (hpp j hj i).ne']
  have hpush : ∀ j < n, IsPush (fun x => tent j x • δ) ∧
      LipschitzWith L fun x => tent j x • δ := by
    intro j hj
    have hq : LipschitzWith B (tent j) := by
      have h : LipschitzWith B fun x => Finset.univ.fold min 1 fun i => ℓ i x / ℓ i (p j) :=
        lipschitzWith_foldMin _ fun i _ => LipschitzWith.of_dist_le_mul fun x y => by
          have hi : ((C i / Real.toNNReal (m i) : ℝ≥0) : ℝ) ≤ B :=
            NNReal.coe_le_coe.2 (Finset.le_sup (f := fun i => C i / Real.toNNReal (m i))
              (Finset.mem_univ i))
          rw [NNReal.coe_div, Real.coe_toNNReal _ (hm i).le] at hi
          rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (hpp j hj i), ← Real.dist_eq]
          refine le_trans ?_ (mul_le_mul_of_nonneg_right hi dist_nonneg)
          rw [div_mul_eq_mul_div]
          exact div_le_div₀ (by positivity) ((hC i).dist_le_mul x y) (hm i) (hpm j hj.le i)
      simpa [tent] using h.const_max 0
    let K : ℝ≥0 := B * ‖δ‖₊
    have hK : LipschitzWith K fun x => tent j x • δ := LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm, NNReal.coe_mul, coe_nnnorm,
        mul_right_comm]
      exact mul_le_mul_of_nonneg_right (hq.dist_le_mul x y) (norm_nonneg δ)
    have hKle : (K : ℝ) ≤ min (L : ℝ) 2⁻¹ := by
      have hmin : 0 < min (L : ℝ) 2⁻¹ := lt_min (by exact_mod_cast hL) (by norm_num)
      rw [div_lt_iff₀ hmin] at hN
      simp only [K, δ, NNReal.coe_mul, coe_nnnorm, norm_smul, norm_inv, RCLike.norm_natCast]
      rw [show (B : ℝ) * ((n : ℝ)⁻¹ * ‖w - v‖) = (B : ℝ) * ‖w - v‖ / n by ring,
        div_le_iff₀ hn]
      simp only [n, Nat.cast_add, Nat.cast_one]
      nlinarith
    refine ⟨⟨?_, K, ?_, hK⟩, hK.weaken (NNReal.coe_le_coe.1 (hKle.trans (min_le_left _ _)))⟩
    · exact (((isPLOnLines_const 0).max (isPLOnLines_foldMin _ fun i _ =>
        (isPLOnLines_affineMap (ℓ i)).linear_comp
          (LinearMap.mulRight ℝ (ℓ i (p j))⁻¹) |> fun h => by
            simpa [div_eq_mul_inv] using h))).smul_const δ
    · exact NNReal.coe_lt_coe.1 ((hKle.trans (min_le_right _ _)).trans_lt (by norm_num))
  let l : List (ℝ × ℝ → ℝ × ℝ) := (List.range n).map fun j x => tent j x • δ
  have hstep : ∀ j < n, ∀ x, motion (l.take (j + 1)) x =
      motion (l.take j) x + tent j (motion (l.take j) x) • δ := fun j hj x => by
    have hlen : j < l.length := by simpa [l] using hj
    rw [List.take_succ_eq_append_getElem hlen, motion_append]
    simp [l]
  have hfix : ∀ j ≤ n, ∀ x i, ℓ i x ≤ 0 → motion (l.take j) x = x := by
    intro j
    induction j with
    | zero => intros; simp
    | succ j ih =>
      intro hj x i hx
      rw [hstep j hj, ih (Nat.le_of_succ_le hj) x i hx, htent0 j hj x i hx, zero_smul, add_zero]
  have hcone : ∀ j ≤ n, motion (l.take j) v = p j ∧ ∀ z, (∀ i, 0 ≤ ℓ i z) → (∃ i, ℓ i z = 0) →
      ∀ s ∈ Icc (0 : ℝ) 1, motion (l.take j) (lineMap v z s) = lineMap (p j) z s := by
    intro j
    induction j with
    | zero => intro; simp [p]
    | succ j ih =>
      intro hj
      obtain ⟨ih₁, ih₂⟩ := ih (Nat.le_of_succ_le hj)
      have hp : p (j + 1) = p j + δ := by
        simp only [p, δ, lineMap_apply_module', Nat.cast_add, Nat.cast_one, add_div, add_smul,
          one_div]
        abel
      refine ⟨by rw [hstep j hj, ih₁, htentv j hj, one_smul, hp], fun z hz hz' s hs => ?_⟩
      rw [hstep j hj, ih₂ z hz hz' s hs, htent1 j hj z hz hz' s hs, hp]
      simp only [lineMap_apply_module, smul_add]
      abel
  have hlen : l.length = n := by simp [l]
  have hbig : ∀ j, n ≤ j → l.take j = l.take n := fun j hj => by
    rw [List.take_of_length_le (hlen.trans_le hj), List.take_of_length_le hlen.le]
  refine ⟨l, fun d hd => ?_, fun j x i hx => ?_, ?_, fun j => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    exact ⟨(hpush j (List.mem_range.1 hj)).1, (hpush j (List.mem_range.1 hj)).2,
      fun x => ⟨_, smul_smul _ _ _⟩⟩
  · rcases le_total j n with hj | hj
    · exact hfix j hj x i hx
    · rw [hbig j hj]
      exact hfix n le_rfl x i hx
  · have h := (hcone n le_rfl).1
    rwa [List.take_of_length_le hlen.le,
      show p n = w by simp [p]] at h
  · rcases le_total j n with hj | hj
    · exact ⟨p j, hps j hj, (hcone j hj).2⟩
    · rw [hbig j hj]
      exact ⟨p n, hps n le_rfl, (hcone n le_rfl).2⟩

/-! ### Retracting small squares to their centres -/

/-- The displacement towards `c` that takes the square of radius `ρ` to `c` and fixes the outside
of the double square. -/
def squareClip (c : ℝ × ℝ) (ρ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let h := max 0 (min ρ (2 * ρ - ‖x - c‖))
  (max (-h) (min h (x.1 - c.1)), max (-h) (min h (x.2 - c.2)))

/-- The clipping vanishes off the double square. -/
theorem squareClip_eq_zero {c : ℝ × ℝ} {ρ : ℝ} {x : ℝ × ℝ} (hx : 2 * ρ ≤ dist x c) :
    squareClip c ρ x = 0 := by
  have h : max 0 (min ρ (2 * ρ - ‖x - c‖)) = 0 :=
    max_eq_left ((min_le_right _ _).trans (by rw [← dist_eq_norm]; linarith))
  simp only [squareClip, h, neg_zero]
  refine Prod.ext ?_ ?_ <;> exact max_eq_left (min_le_left _ _)

/-- Inside the square the clipping is the whole way to `c`. -/
theorem squareClip_eq_sub {c : ℝ × ℝ} {ρ : ℝ} {x : ℝ × ℝ} (hx : dist x c ≤ ρ) :
    squareClip c ρ x = x - c := by
  rw [dist_eq_norm] at hx
  have h : max 0 (min ρ (2 * ρ - ‖x - c‖)) = ρ := by
    rw [min_eq_left (by linarith), max_eq_right (le_trans (norm_nonneg _) hx)]
  have h1 : |x.1 - c.1| ≤ ρ := (norm_fst_le (x - c)).trans hx
  have h2 : |x.2 - c.2| ≤ ρ := (norm_snd_le (x - c)).trans hx
  rw [abs_le] at h1 h2
  simp only [squareClip, h]
  refine Prod.ext ?_ ?_
  · show max (-ρ) (min ρ (x.1 - c.1)) = x.1 - c.1
    rw [min_eq_right h1.2, max_eq_right h1.1]
  · show max (-ρ) (min ρ (x.2 - c.2)) = x.2 - c.2
    rw [min_eq_right h2.2, max_eq_right h2.1]

/-- The clipping does not increase distances. -/
theorem lipschitzWith_squareClip (c : ℝ × ℝ) (ρ : ℝ) : LipschitzWith 1 (squareClip c ρ) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul]
  set a := max 0 (min ρ (2 * ρ - ‖x - c‖))
  set b := max 0 (min ρ (2 * ρ - ‖y - c‖))
  have hab : |a - b| ≤ dist x y := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)
    rw [show 2 * ρ - ‖x - c‖ - (2 * ρ - ‖y - c‖) = ‖y - c‖ - ‖x - c‖ by ring, dist_eq_norm,
      norm_sub_rev x y]
    simpa using abs_norm_sub_norm_le (y - c) (x - c)
  have key : ∀ s t : ℝ, |s - t| ≤ dist x y →
      |max (-a) (min a s) - max (-b) (min b t)| ≤ dist x y := fun s t h => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · rwa [neg_sub_neg, abs_sub_comm]
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le hab h)
  rw [Prod.dist_eq]
  refine max_le (key _ _ ?_) (key _ _ ?_)
  · rw [sub_sub_sub_cancel_right]
    exact le_max_left _ _
  · rw [sub_sub_sub_cancel_right]
    exact le_max_right _ _

/-- The clipping is piecewise affine. -/
theorem isPLOnLines_squareClip (c : ℝ × ℝ) (ρ : ℝ) : IsPLOnLines (squareClip c ρ) := by
  have hfst : IsPLOnLines fun x : ℝ × ℝ => x.1 - c.1 :=
    (isPLOnLines_affineMap (AffineMap.fst : (ℝ × ℝ) →ᵃ[ℝ] ℝ)).sub (isPLOnLines_const c.1)
  have hsnd : IsPLOnLines fun x : ℝ × ℝ => x.2 - c.2 :=
    (isPLOnLines_affineMap (AffineMap.snd : (ℝ × ℝ) →ᵃ[ℝ] ℝ)).sub (isPLOnLines_const c.2)
  have habs : ∀ {f : ℝ × ℝ → ℝ}, IsPLOnLines f → IsPLOnLines fun x => |f x| := fun hf => by
    simpa [abs_eq_max_neg] using hf.max (hf.linear_comp (-LinearMap.id))
  have hnorm : IsPLOnLines fun x : ℝ × ℝ => ‖x - c‖ := by
    simpa [Prod.norm_def, Real.norm_eq_abs] using (habs hfst).max (habs hsnd)
  have hh := (isPLOnLines_const (0 : ℝ)).max
    ((isPLOnLines_const ρ).min ((isPLOnLines_const (2 * ρ)).sub hnorm))
  have hneg := hh.linear_comp (-LinearMap.id)
  exact (hneg.max (hh.min hfst)).linear_comp₂ (hneg.max (hh.min hsnd)) LinearMap.id

/-- A displacement with a small constant is changed near finitely many points off a closed set `F`
into one that is constant near each of them. -/
theorem exists_push_const_near {d : ℝ × ℝ → ℝ × ℝ} {L : ℝ≥0} (hd : IsPLOnLines d)
    (hdL : LipschitzWith L d) (hL : 3 * L < 1) {C : Set (ℝ × ℝ)} (hC : C.Finite)
    {F : Set (ℝ × ℝ)} (hF : IsClosed F) (hCF : Disjoint C F) :
    ∃ d' : ℝ × ℝ → ℝ × ℝ, IsPush d' ∧ LipschitzWith (3 * L) d' ∧ EqOn d' d F ∧
      (∀ c ∈ C, ∀ᶠ x in 𝓝 c, d' x = d c) ∧ ∀ x, d' x ∈ range d := by
  classical
  -- squares with disjoint doubles off `F`
  have hpos : ∀ c ∈ C, ∃ r > 0, ∀ x ∈ F ∪ (C \ {c}), r ≤ dist x c := fun c hc => by
    have hcl : IsClosed (F ∪ (C \ {c})) := hF.union (hC.sdiff).isClosed
    have hmem : c ∉ F ∪ (C \ {c}) := fun h =>
      h.elim (fun h => hCF.notMem_of_mem_left hc h) fun h => h.2 rfl
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl c hmem
    exact ⟨r, hr, fun x hx => not_lt.1 fun h => hball h hx⟩
  choose! r hr hrF using hpos
  obtain ⟨ρ, hρ, hρr⟩ : ∃ ρ > 0, ∀ c ∈ C, 4 * ρ ≤ r c := by
    rcases C.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun c hc => hc.elim⟩
    · obtain ⟨c₀, hc₀, hmin⟩ := hC.exists_minimalFor r C hne
      refine ⟨r c₀ / 4, by linarith [hr c₀ hc₀], fun c hc => ?_⟩
      rcases le_total (r c₀) (r c) with h | h
      · linarith
      · linarith [hmin hc h]
  set s := hC.toFinset
  let S : ℝ × ℝ → ℝ × ℝ := fun x => ∑ c ∈ s, squareClip c ρ x
  have hone : ∀ x c, c ∈ C → dist x c < 2 * ρ → S x = squareClip c ρ x := fun x c hc hx =>
    Finset.sum_eq_single_of_mem c (hC.mem_toFinset.2 hc) fun c' hc' hne => by
      refine squareClip_eq_zero ?_
      have h := hrF c hc c' (Or.inr ⟨hC.mem_toFinset.1 hc', hne⟩)
      linarith [hρr c hc, dist_triangle c' x c, dist_comm c' x]
  have hnone : ∀ x, (∀ c ∈ C, 2 * ρ ≤ dist x c) → S x = 0 := fun x hx =>
    Finset.sum_eq_zero fun c hc => squareClip_eq_zero (hx c (hC.mem_toFinset.1 hc))
  have hSle : ∀ x y, dist (S x) (S y) ≤ 2 * dist x y := by
    have hl : ∀ c x y, dist (squareClip c ρ x) (squareClip c ρ y) ≤ dist x y := fun c x y => by
      simpa using (lipschitzWith_squareClip c ρ).dist_le_mul x y
    intro x y
    by_cases hx : ∀ c ∈ C, 2 * ρ ≤ dist x c <;> by_cases hy : ∀ c ∈ C, 2 * ρ ≤ dist y c
    · rw [hnone x hx, hnone y hy, dist_self]
      positivity
    · push Not at hy
      obtain ⟨c, hc, hyc⟩ := hy
      rw [hnone x hx, hone y c hc hyc, ← squareClip_eq_zero (hx c hc)]
      linarith [hl c x y, dist_nonneg (x := x) (y := y)]
    · push Not at hx
      obtain ⟨c, hc, hxc⟩ := hx
      rw [hone x c hc hxc, hnone y hy, ← squareClip_eq_zero (hy c hc)]
      linarith [hl c x y, dist_nonneg (x := x) (y := y)]
    · push Not at hx hy
      obtain ⟨c, hc, hxc⟩ := hx
      obtain ⟨c', hc', hyc⟩ := hy
      rw [hone x c hc hxc, hone y c' hc' hyc]
      by_cases hne : c' = c
      · subst hne
        linarith [hl c' x y, dist_nonneg (x := x) (y := y)]
      · have h := hrF c hc c' (Or.inr ⟨hc', hne⟩)
        have hfar : ∀ u, dist u c' < 2 * ρ → squareClip c ρ u = 0 := fun u hu =>
          squareClip_eq_zero (by linarith [hρr c hc, dist_triangle c' u c, dist_comm c' u])
        have hfar' : squareClip c' ρ x = 0 :=
          squareClip_eq_zero (by linarith [hρr c hc, dist_triangle c' x c, dist_comm c' x])
        calc dist (squareClip c ρ x) (squareClip c' ρ y)
            ≤ dist (squareClip c ρ x) 0 + dist 0 (squareClip c' ρ y) := dist_triangle _ _ _
          _ = dist (squareClip c ρ x) (squareClip c ρ y) +
              dist (squareClip c' ρ x) (squareClip c' ρ y) := by rw [hfar y hyc, hfar']
          _ ≤ 2 * dist x y := by linarith [hl c x y, hl c' x y]
  have hr3 : LipschitzWith 3 fun x => x - S x := LipschitzWith.of_dist_le_mul fun x y => by
    refine (dist_sub_sub_le x (S x) y (S y)).trans ?_
    push_cast
    linarith [hSle x y]
  have hPL : IsPLOnLines fun x => x - S x :=
    (isPLOnLines_affineMap (AffineMap.id ℝ (ℝ × ℝ))).sub
      (IsPLOnLines.sum s fun c _ => isPLOnLines_squareClip c ρ)
  have hLip : LipschitzWith (3 * L) (d ∘ fun x => x - S x) := by
    simpa [mul_comm] using hdL.comp hr3
  refine ⟨d ∘ fun x => x - S x, ⟨hd.comp hPL, 3 * L, hL, hLip⟩, hLip, fun x hx => ?_,
    fun c hc => ?_, fun x => ⟨_, rfl⟩⟩
  · show d (x - S x) = d x
    rw [hnone x fun c hc => by linarith [hρr c hc, hrF c hc x (Or.inl hx), hρ], sub_zero]
  · filter_upwards [Metric.closedBall_mem_nhds c hρ] with x hx
    rw [Metric.mem_closedBall] at hx
    show d (x - S x) = d c
    rw [hone x c hc (by linarith), squareClip_eq_sub hx, sub_sub_cancel]

end FloerLinks.SameLink
