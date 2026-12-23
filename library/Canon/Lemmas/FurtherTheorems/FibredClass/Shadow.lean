/-
Heights along the orbits of a stretch map, compared with those of nearby continuous maps.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Between
import Canon.Lemmas.Surface.FlatCover.Stretched

/-!
# Heights along pseudo-Anosov orbits

Let `Φ` stretch the flat cover `D` by the factor `c > 1`, let `Z n` be continuous maps that follow
the orbits of `Φ` up to a bounded error in each step, and let `h` be a function that changes at most
linearly along the leaves.  `Φ ^ n` makes a horizontal segment around `x` longer by the factor
`c ^ n`, and when the segment is long, the images of its ends under `Z n` and `Φ ^ n` are nearer
than that.  So the image of the segment under `Z n` crosses each vertical leaf close to `Φ ^ n x`,
and it does so at a bounded distance, as the vertical distances are contracted.  If `h` does not
decrease from a point to its image under `Z n`, it decreases by a bounded amount only along the
orbits of `Φ`.

## Main definition

* `FurtherTheorems.FibredClass.IsCoarse`: at most linear change along the leaves.

## Main results

* `FurtherTheorems.FibredClass.exists_forall_le_of_meets`: a bound from crossings of leaves.
* `FurtherTheorems.FibredClass.exists_forall_le_of_projection`: the comparison for maps `Z n` into a
  larger space, such as the universal cover of a surface of which `D` covers a piece.
-/

open Complex Filter Topology Set Surface Surface.FlatCover FurtherTheorems.PseudoAnosov

namespace FurtherTheorems.FibredClass

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {Φ : X ≃ₜ X} {θ : G ≃* G} {c C : ℝ} {h : X → ℝ}

/-- The function `h` changes along a leaf segment of length `a` by at most `C (a + 1)`. -/
def IsCoarse (D : FlatCover G X) (h : X → ℝ) (C : ℝ) : Prop :=
  ∀ g a b, a ≤ b → D.IsHSeg g (Icc a b) ∨ D.IsVSeg g (Icc a b) →
    |h (g a) - h (g b)| ≤ C * (b - a + 1)

/-- The change between two parameters of a leaf. -/
theorem IsCoarse.abs_sub_le (hh : IsCoarse D h C) {g : ℝ → X} {s : Set ℝ} (hs : s.OrdConnected)
    (hg : D.IsHSeg g s ∨ D.IsVSeg g s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    |h (g a) - h (g b)| ≤ C * (|a - b| + 1) := by
  rcases le_total a b with hab | hab
  · rw [abs_sub_comm a, abs_of_nonneg (sub_nonneg.2 hab)]
    exact hh g a b hab (hg.imp (·.mono (hs.out ha hb)) (·.mono (hs.out ha hb)))
  · rw [abs_sub_comm (h _), abs_of_nonneg (sub_nonneg.2 hab)]
    exact hh g b a hab (hg.imp (·.mono (hs.out hb ha)) (·.mono (hs.out hb ha)))

omit [TopologicalSpace X] in
/-- Let a map `f` multiply all distances by `c`.  A sequence that follows `f` up to a bounded error
in each step stays as near to the orbit as the powers of `c` allow. -/
theorem dist_iterate_le {d : X → X → ℝ} (hd : ∀ x y z, d x z ≤ d x y + d y z) {f : X → X} {R c : ℝ}
    (hf : ∀ x y, d (f x) (f y) = c * d x y) (hc : 0 ≤ c) {z : ℕ → X} {x : X} (h0 : d (z 0) x ≤ R)
    (hz : ∀ n, d (z (n + 1)) (f (z n)) ≤ R) (n : ℕ) :
    d (z n) (f^[n] x) ≤ R * ∑ i ∈ Finset.range (n + 1), c ^ i := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ']
    have h1 := hd (z (n + 1)) (f (z n)) (f (f^[n] x))
    rw [hf] at h1
    have h3 : ∑ i ∈ Finset.range (n + 1), c ^ (i + 1) = c * ∑ i ∈ Finset.range (n + 1), c ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => pow_succ' c i
    rw [h3]
    nlinarith [mul_le_mul_of_nonneg_left ih hc, hz n]

variable [T2Space X]

/-- **A bound from crossings.**  Let a power of the stretch map carry a point of a complete
horizontal leaf to a point of a complete vertical leaf, and suppose that in each such case there are
points near these two, on the same leaves, whose heights are in the right order up to a constant.
Then the heights decrease along the orbits of the stretch map by a bounded amount only. -/
theorem exists_forall_le_of_meets (hΦ : D.IsStretch Φ θ c) (hc : 1 < c) (hcont : Continuous h)
    (hC : 0 ≤ C) (hh : IsCoarse D h C) {r₁ r₂ : ℝ} {a : ℕ → ℝ}
    (hX : ∀ (n : ℕ) l m t₀, D.IsHSeg l univ → D.IsVSeg m univ → m 0 = (Φ ^ n) (l t₀) →
      ∃ t s, |t - t₀| ≤ r₁ ∧ |s| ≤ r₂ ∧ h (l t) ≤ h (m s) + a n) :
    ∃ C', ∀ (n : ℕ) x, h x ≤ h ((Φ ^ n) x) + a n + C' := by
  refine ⟨C * (r₁ + 1) + C * (r₂ + 1) + 4 * (C * 2), fun n => ?_⟩
  have hc0 : 0 < c ^ n := pow_pos (one_pos.trans hc) n
  have hc1 : 1 ≤ c ^ n := one_le_pow₀ hc.le
  have hΦn := hΦ.pow n
  have hlen : ∀ {a b : ℝ}, a ≤ b → C * (a + 1) ≤ C * (b + 1) := fun hab => by gcongr
  -- it suffices to treat regular points
  suffices hreg : ∀ x, (∀ q, D.point q ≠ some x) → h x ≤ h ((Φ ^ n) x) + a n +
      (C * (r₁ + 1) + C * (r₂ + 1) + 4 * (C * 2)) by
    intro x
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 : ∀ᶠ y in 𝓝 x, h x - h ((Φ ^ n) x) < h y - h ((Φ ^ n) y) + ε := by
      have : Continuous fun y => h y - h ((Φ ^ n) y) + ε := by fun_prop
      exact this.continuousAt.eventually_const_lt (by linarith)
    obtain ⟨y, hy, hyr⟩ := exists_regular_mem D x h1
    have := hreg y hyr
    change h x - h ((Φ ^ n) x) < h y - h ((Φ ^ n) y) + ε at hy
    linarith
  intro x hx
  -- a complete horizontal leaf close to `x`
  obtain ⟨r, hr, F, hF, hF0, -⟩ := exists_square hx univ_mem
  have hv : D.IsVSeg (fun t : ℝ => F ((t : ℂ) * I)) (Ico 0 r) := by
    simpa using isVSeg_comp hF 1 0 (s := Ico 0 r) fun t ht => show _ ∈ _ ×ℂ _ from
      ⟨by simpa using hr, by simp; constructor <;> linarith [ht.1, ht.2]⟩
  set v : ℝ → X := fun t => F ((t : ℂ) * I)
  have hv0 : v 0 = x := by simp [v, hF0]
  obtain ⟨δ, hδ, l, hl, hl0⟩ := hv.exists_complete (lt_min hr one_pos) fun t ht =>
    ⟨ht.1.le, ht.2.trans_le (min_le_left _ _)⟩
  have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_right _ _)
  have hδr : δ ∈ Ico 0 r := ⟨hδ.1.le, hδ.2.trans_le (min_le_left _ _)⟩
  -- a complete vertical leaf very close to `x`
  obtain ⟨t₀, ht₀, m, hm, hm0⟩ := hl.exists_complete (inv_pos.2 hc0) (subset_univ _)
  obtain ⟨t, s, ht, hs, hle⟩ := hX n l (fun s => (Φ ^ n) (m (s * c ^ n))) t₀ hl
    (hm.stretch_univ hΦn hc0.ne') (by simp [hm0])
  have hinv : (c ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hc1
  have key1 : h x ≤ h (l 0) + C * 2 := by
    have := hh.abs_sub_le ordConnected_Ico (Or.inr hv) ⟨le_rfl, hr⟩ hδr
    rw [hv0, ← hl0, zero_sub, abs_neg, abs_of_pos hδ.1] at this
    linarith [(abs_le.1 this).2, hlen hδ1]
  have key2 : h (l 0) ≤ h (l t₀) + C * 2 := by
    have := hh.abs_sub_le ordConnected_univ (Or.inl hl) (mem_univ 0) (mem_univ t₀)
    rw [zero_sub, abs_neg, abs_of_pos ht₀.1] at this
    linarith [(abs_le.1 this).2, hlen (ht₀.2.le.trans hinv)]
  have key3 : h (l t₀) ≤ h (l t) + C * (r₁ + 1) := by
    have := hh.abs_sub_le ordConnected_univ (Or.inl hl) (mem_univ t₀) (mem_univ t)
    rw [abs_sub_comm t₀] at this
    linarith [(abs_le.1 this).2, hlen ht]
  have key4 : h ((Φ ^ n) (m (s * c ^ n))) ≤ h ((Φ ^ n) (l t₀)) + C * (r₂ + 1) := by
    have := hh.abs_sub_le ordConnected_univ (Or.inr (hm.stretch_univ hΦn hc0.ne')) (mem_univ s)
      (mem_univ 0)
    simp only [sub_zero, zero_mul, hm0] at this
    linarith [(abs_le.1 this).2, hlen hs]
  have key5 : h ((Φ ^ n) (l t₀)) ≤ h ((Φ ^ n) (l 0)) + C * 2 := by
    have hl' := hl.stretch hΦn
    have := hh.abs_sub_le (isPreconnected_univ.image (c ^ n * ·) (by fun_prop)).ordConnected
      (Or.inl hl') (mem_image_of_mem _ (mem_univ t₀)) (mem_image_of_mem _ (mem_univ 0))
    simp only [mul_zero, zero_div, sub_zero, mul_div_cancel_left₀ _ hc0.ne',
      abs_of_pos (mul_pos hc0 ht₀.1)] at this
    have h2 : c ^ n * t₀ ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ht₀.2.le hc0.le
      rwa [mul_inv_cancel₀ hc0.ne'] at this
    linarith [(abs_le.1 this).2, hlen h2]
  have key6 : h ((Φ ^ n) (l 0)) ≤ h ((Φ ^ n) x) + C * 2 := by
    have hv' := hv.stretch hΦn
    have := hh.abs_sub_le (isPreconnected_Ico.image (· / c ^ n) (by fun_prop)).ordConnected
      (Or.inr hv') (mem_image_of_mem _ hδr) (mem_image_of_mem _ ⟨le_rfl, hr⟩)
    simp only [zero_div, sub_zero, zero_mul, div_mul_cancel₀ _ hc0.ne', hv0,
      abs_of_pos (div_pos hδ.1 hc0)] at this
    rw [show v δ = l 0 from hl0.symm] at this
    have h2 : δ / c ^ n ≤ 1 := (div_le_one hc0).2 (hδ1.trans hc1)
    linarith [(abs_le.1 this).2, hlen h2]
  linarith

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Heights along the orbits of a pseudo-Anosov piece.**  Let the flat cover `X` lie in a space
`Y` with a projection `ρ` onto `X`, such that each complete vertical leaf also separates `Y`.  Let
`Z n` be continuous maps which after projection follow the orbits of the stretch map up to a bounded
error in each step.  If a function which changes at most linearly along the leaves decreases by at
most `a n` from a point to its image under `Z n`, it decreases along the orbits of the stretch map
by at most `a n` and a constant. -/
theorem exists_forall_le_of_projection (P : D.IsIrreducible) (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hc : 1 < c) {Y : Type*} [TopologicalSpace Y] {i : X → Y}
    {ρ : Y → X} (hρ : ∀ x, ρ (i x) = x) {Z : ℕ → X → Y} (hZ : ∀ n, Continuous (Z n)) {h : Y → ℝ}
    (hcont : Continuous (h ∘ i)) (hC : 0 ≤ C) (hh : IsCoarse D (h ∘ i) C) {R K : ℝ} {a : ℕ → ℝ}
    (hv₀ : ∀ x, vdist D (ρ (Z 0 x)) x ≤ R) (hu₀ : ∀ x, vdist D.rotate (ρ (Z 0 x)) x ≤ R)
    (hv : ∀ n x, vdist D (ρ (Z (n + 1) x)) (Φ (ρ (Z n x))) ≤ R)
    (hu : ∀ n x, vdist D.rotate (ρ (Z (n + 1) x)) (Φ (ρ (Z n x))) ≤ R)
    (hsep : ∀ m U W, D.IsVSeg m univ → IsSidePair (range m) U W → ∃ U' W' : Set Y, IsOpen U' ∧
      IsOpen W' ∧ Disjoint U' W' ∧ (i '' range m)ᶜ ⊆ U' ∪ W' ∧
        ∀ y, K < vdist D.rotate (ρ y) (m 0) → (ρ y ∈ U → y ∈ U') ∧ (ρ y ∈ W → y ∈ W'))
    (hle : ∀ n x, h (i x) ≤ h (Z n x) + a n) :
    ∃ C', ∀ (n : ℕ) x, h (i x) ≤ h (i ((Φ ^ n) x)) + a n + C' := by
  have hc0 : 0 < c := one_pos.trans hc
  have hc1 : 0 < c - 1 := sub_pos.2 hc
  have hpow : ∀ n : ℕ, ((Φ ^ n : X ≃ₜ X) : X → X) = Φ^[n] := fun n =>
    hom_coe_pow (fun f : X ≃ₜ X => (f : X → X)) rfl (fun _ _ => rfl) Φ n
  have scale : ∀ (E : FlatCover G X) (k : ℝ), 0 < k → E.IsStretch Φ θ k →
      E.IsStretch Φ.symm θ.symm k⁻¹ → ∀ x y, vdist E (Φ x) (Φ y) = k⁻¹ * vdist E x y := by
    intro E k hk h1 h2 x y
    refine (vdist_stretch_le hk h1 x y).antisymm ?_
    have := vdist_stretch_le (inv_pos.2 hk) h2 (Φ x) (Φ y)
    rw [Φ.symm_apply_apply, Φ.symm_apply_apply, inv_inv] at this
    rwa [inv_mul_le_iff₀ hk]
  have hsv := scale D c hc0 hΦ hΦ'
  have hsu := scale D.rotate c⁻¹ (inv_pos.2 hc0) hΦ.rotate hΦ'.rotate
  simp only [inv_inv] at hsu
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  have hR : 0 ≤ R := (vdist_nonneg D _ _).trans (hv₀ x₀)
  refine exists_forall_le_of_meets (h := h ∘ i) (r₁ := R * c / (c - 1) + 1 + |K|)
    (r₂ := R * (c / (c - 1))) hΦ hc hcont hC hh fun n l m t₀ hl hm hm0 => ?_
  have hcn : 1 ≤ c ^ n := one_le_pow₀ hc.le
  have hcn0 : c ^ n ≠ 0 := (one_pos.trans_le hcn).ne'
  set r := R * c / (c - 1) + 1 + |K|
  have hr : 0 < r := by positivity
  have hr₁ : |t₀ + r - t₀| = r := by rw [add_sub_cancel_left, abs_of_pos hr]
  have hr₂ : |t₀ - r - t₀| = r := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr]
  -- the image of the horizontal leaf
  have hln : D.IsHSeg (fun t => (Φ ^ n) (l (t / c ^ n))) univ := by
    have := hl.stretch (hΦ.pow n)
    rwa [image_univ, (mul_left_surjective₀ hcn0).range_eq] at this
  obtain ⟨hpair, -, -⟩ := leaf_sides P.rotate (isHSeg_rotate_univ.2 hm) ordConnected_univ
    (isVSeg_rotate.2 hln) (t := c ^ n * t₀) (t₁ := c ^ n * (t₀ - r)) (t₂ := c ^ n * (t₀ + r))
    (mem_univ _) (mem_univ _) (by gcongr; linarith) (by gcongr; linarith)
    ⟨0, by simp [hm0, mul_div_cancel_left₀ _ hcn0]⟩
  simp only [mul_div_cancel_left₀ _ hcn0] at hpair
  -- the ends of a long horizontal segment stay on their sides
  have hend : ∀ t, |t - t₀| = r → vdist D.rotate (ρ (Z n (l t))) ((Φ ^ n) (l t)) + |K| <
      vdist D.rotate ((Φ ^ n) (l t)) (m 0) := fun t ht => by
    have h1 := dist_iterate_le (z := fun n => ρ (Z n (l t))) (vdist_triangle D.rotate) hsu hc0.le
      (hu₀ (l t)) (fun n => hu n (l t)) n
    have h2 := vdist_vseg P.rotate (isVSeg_rotate.2 hln) ordConnected_univ (mem_univ (c ^ n * t))
      (mem_univ (c ^ n * t₀))
    simp only [mul_div_cancel_left₀ _ hcn0, ← mul_sub, abs_mul, ht,
      abs_of_pos (one_pos.trans_le hcn)] at h2
    rw [← hpow, geom_sum_eq hc.ne', mul_div_assoc', mul_sub, sub_div, mul_one, pow_succ'] at h1
    rw [hm0, h2]
    have h3 : c ^ n * r = R * (c * c ^ n) / (c - 1) + c ^ n + c ^ n * |K| := by
      simp only [r]; ring
    have h4 : 0 ≤ R / (c - 1) := by positivity
    nlinarith [abs_nonneg K]
  have hmem : ∀ {A B : Set X} {t}, IsSidePair (range m) A B → |t - t₀| = r → (Φ ^ n) (l t) ∈ A →
      ρ (Z n (l t)) ∈ A := fun {A B t} hAB ht hA =>
    mem_side_of_vdist_lt (isHSeg_rotate_univ.2 hm) hAB hA (t := 0)
      (by rw [vdist_comm]; linarith [hend t ht, abs_nonneg K])
  have hfar : ∀ t, |t - t₀| = r → K < vdist D.rotate (ρ (Z n (l t))) (m 0) := fun t ht => by
    have h1 := vdist_triangle D.rotate ((Φ ^ n) (l t)) (ρ (Z n (l t))) (m 0)
    rw [vdist_comm D.rotate ((Φ ^ n) (l t)) (ρ _)] at h1
    linarith [hend t ht, le_abs_self K]
  have hnot : ∀ t, |t - t₀| = r → (Φ ^ n) (l t) ∉ range m := fun t ht hmt => by
    have h1 := vdist_leaf (isHSeg_rotate_univ.2 hm) ((Φ ^ n) (l t)) hmt 0
    rw [vdist_self] at h1
    linarith [hend t ht, abs_nonneg K, vdist_nonneg D.rotate (ρ (Z n (l t))) ((Φ ^ n) (l t))]
  obtain ⟨U', W', hU', hW', hd, hcov, hUW⟩ := hsep m _ _ hm hpair
  have hup := (hUW _ (hfar _ hr₁)).1 (hmem hpair hr₁ (mem_connectedComponentIn (hnot _ hr₁)))
  have hdown := (hUW _ (hfar _ hr₂)).2 (hmem hpair.symm hr₂ (mem_connectedComponentIn (hnot _ hr₂)))
  -- so the image of the segment crosses the leaf
  obtain ⟨t, ht, _, ⟨s, rfl⟩, hs⟩ :
      ∃ t ∈ Icc (t₀ - r) (t₀ + r), Z n (l t) ∈ i '' range m := by
    by_contra! hno
    let p : ℝ → Y := fun t => Z n (l t)
    have hconn : IsPreconnected (p '' Icc (t₀ - r) (t₀ + r)) :=
      isPreconnected_Icc.image p ((hZ n).comp_continuousOn
        (hl.continuousOn.mono (subset_univ _)))
    have hsub : p '' Icc (t₀ - r) (t₀ + r) ⊆ U' :=
      hconn.subset_left_of_subset_union hU' hW' hd (by rintro _ ⟨t, ht, rfl⟩; exact hcov (hno t ht))
        ⟨_, mem_image_of_mem p (right_mem_Icc.2 (by linarith)), hup⟩
    exact disjoint_left.1 hd (hsub (mem_image_of_mem p (left_mem_Icc.2 (by linarith)))) hdown
  refine ⟨t, s, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
  · -- and it does so near the orbit
    have h1 := vdist_vseg P hm ordConnected_univ (mem_univ s) (mem_univ 0)
    have h2 := dist_iterate_le (z := fun n => ρ (Z n (l t))) (vdist_triangle D) hsv
      (inv_nonneg.2 hc0.le) (hv₀ (l t)) (fun n => hv n (l t)) n
    have h3 := vdist_hseg hln ordConnected_univ (mem_univ (c ^ n * t)) (mem_univ (c ^ n * t₀))
    simp only [mul_div_cancel_left₀ _ hcn0] at h3
    rw [← hs, hρ, ← hpow] at h2
    rw [sub_zero, hm0] at h1
    rw [← h1]
    refine (vdist_triangle D _ ((Φ ^ n) (l t)) _).trans ?_
    rw [h3, add_zero]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hR)
    have hci : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
    refine ((summable_geometric_of_lt_one (inv_nonneg.2 hc0.le) hci).sum_le_tsum _
      fun i _ => by positivity).trans_eq ?_
    rw [tsum_geometric_of_lt_one (inv_nonneg.2 hc0.le) hci]
    field_simp
  · have := hle n (l t)
    rwa [← hs] at this

end FurtherTheorems.FibredClass
