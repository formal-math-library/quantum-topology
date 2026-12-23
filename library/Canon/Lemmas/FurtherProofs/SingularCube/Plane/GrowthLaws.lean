/-
The maps of growing regions between links.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Families
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowingRegions
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Join
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.SimpleZeros

/-!
# Laws of growing regions

In a chart of a 3-manifold a link lies over the zeros of a function on a plane.  The function grows
or shrinks, and the map of the surface which results only depends on the two links, up to sign.

## Main results

* `FurtherProofs.SingularCube.LinkGroups.IsGrowth.exists_eq_smul`: **the map of a growth is
  unique** up to sign.
* `FurtherProofs.SingularCube.LinkGroups.IsGrowth.exists_eq_smul_self`: if nothing changes, the
  map is the identity up to sign.
* `FurtherProofs.SingularCube.LinkGroups.IsGrowth.exists_apply_eq`: **composites**.
* `FurtherProofs.SingularCube.LinkGroups.IsGrowth.exists_eq_smul_of_segment`: **isotopies** which
  grow have an inverse up to sign.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

section Changes

variable {Y : Type*} {κ : ℂ × ℝ → Y} {f f' g g' : ℂ → ℝ} {L L' : Set Y}

/-- The surface of a change in its chart. -/
theorem mem_changeSurface_iff (hκ : Injective κ) {t : ℝ} {q : ℂ × ℝ} :
    (t, κ q) ∈ changeSurface κ f f' L ↔
      f q.1 + Real.smoothTransition t * (f' q.1 - f q.1) = 0 ∧ q.2 = 0 := by
  have h2 := Real.smoothTransition.pos_denom t
  have h3 : expNegInvGlue (1 - t) * f q.1 + expNegInvGlue t * f' q.1 =
      (expNegInvGlue t + expNegInvGlue (1 - t)) *
        (f q.1 + Real.smoothTransition t * (f' q.1 - f q.1)) := by
    simp only [Real.smoothTransition]
    field_simp
    ring
  constructor
  · rintro (h4 | ⟨z, hz, hz'⟩)
    · exact (h4.2 (mem_range_self q)).elim
    · obtain rfl := hκ hz
      exact ⟨(mul_eq_zero.1 (h3 ▸ hz')).resolve_left h2.ne', rfl⟩
  · rintro ⟨h4, h5⟩
    exact Or.inr ⟨q.1, congrArg κ (Prod.ext rfl h5.symm), by rw [h3, h4, mul_zero]⟩

/-- The surface of a change off its chart. -/
theorem mem_changeSurface_iff_of_notMem {t : ℝ} {y : Y} (hy : y ∉ range κ) :
    (t, y) ∈ changeSurface κ f f' L ↔ y ∈ L :=
  ⟨fun h => h.elim And.left fun ⟨_, hz, _⟩ => (hy ⟨_, hz⟩).elim, fun h => .inl ⟨h, hy⟩⟩

/-- The opposite functions have the same surface. -/
theorem changeSurface_neg : changeSurface κ (-f) (-f') L = changeSurface κ f f' L := by
  ext p
  refine or_congr_right (exists_congr fun z => and_congr_right fun _ => ?_)
  rw [Pi.neg_apply, Pi.neg_apply, mul_neg, mul_neg, ← neg_add, neg_eq_zero]

namespace IsChange

/-- The opposite functions. -/
theorem neg (h : IsChange κ f f' L L') : IsChange κ (-f) (-f') L L' where
  contDiff := h.contDiff.neg
  contDiff' := h.contDiff'.neg
  fderiv_ne_zero hz := by simpa [fderiv_neg] using h.fderiv_ne_zero (neg_eq_zero.1 hz)
  fderiv_ne_zero' hz := by simpa [fderiv_neg] using h.fderiv_ne_zero' (neg_eq_zero.1 hz)
  eventuallyEq := h.eventuallyEq.neg
  mem_iff p := by simpa using h.mem_iff p
  mem_iff' p := by simpa using h.mem_iff' p
  mem_iff_mem := h.mem_iff_mem

/-- One change after another. -/
theorem trans {f'' : ℂ → ℝ} {L'' : Set Y} (h : IsChange κ f f' L L')
    (h' : IsChange κ f' f'' L' L'') : IsChange κ f f'' L L'' where
  contDiff := h.contDiff
  contDiff' := h'.contDiff'
  fderiv_ne_zero := h.fderiv_ne_zero
  fderiv_ne_zero' := h'.fderiv_ne_zero'
  eventuallyEq := h'.eventuallyEq.trans h.eventuallyEq
  mem_iff := h.mem_iff
  mem_iff' := h'.mem_iff'
  mem_iff_mem hy := (h.mem_iff_mem hy).trans (h'.mem_iff_mem hy)

/-- Two changes between the same links start from functions with the same zeros. -/
theorem haveSameZeros (h : IsChange κ f f' L L') (h' : IsChange κ g g' L L') :
    HaveSameZeros f g where
  contDiff := h.contDiff
  contDiff' := h'.contDiff
  fderiv_ne_zero := h.fderiv_ne_zero
  fderiv_ne_zero' := h'.fderiv_ne_zero
  eq_zero_iff z := by simpa using (h.mem_iff (z, 0)).symm.trans (h'.mem_iff (z, 0))

/-- The opposite change. -/
theorem symm (h : IsChange κ f f' L L') : IsChange κ f' f L' L where
  contDiff := h.contDiff'
  contDiff' := h.contDiff
  fderiv_ne_zero := h.fderiv_ne_zero'
  fderiv_ne_zero' := h.fderiv_ne_zero
  eventuallyEq := h.eventuallyEq.symm
  mem_iff := h.mem_iff'
  mem_iff' := h.mem_iff
  mem_iff_mem hy := (h.mem_iff_mem hy).symm

/-- Where a growing or shrinking function does not change, its derivative does not change. -/
theorem fderiv_eq (h : IsChange κ f f' L L') (hff' : f ≤ f' ∨ f' ≤ f) {z : ℂ} (hz : f z = f' z) :
    fderiv ℝ f z = fderiv ℝ f' z := by
  rw [eq_comm, ← sub_eq_zero, ← fderiv_fun_sub (h.contDiff'.differentiable (by simp) z)
    (h.contDiff.differentiable (by simp) z)]
  refine IsLocalExtr.fderiv_eq_zero (hff'.imp (fun h1 => ?_) fun h1 => ?_)
  · exact Eventually.of_forall fun w => by simpa [hz] using h1 w
  · exact Eventually.of_forall fun w => by simpa [hz] using h1 w

end IsChange

end Changes

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ : Set Y} {T : LinkGroups U L₀} {κ : ℂ × ℝ → Y} {L L' : Set Y}

/-- Nothing changes. -/
theorem LinkGroups.IsGrowth.exists_eq_smul_self {m : T.Group L →+ T.Group L}
    (h : T.IsGrowth κ L L m) : ∃ s : ℤˣ, ∀ x, m x = s • x := by
  obtain ⟨f, f', h, hff', hm⟩ := h
  have h1 := h.haveSameZeros h.symm
  have h2 := h.haveSameZeros h
  have h0 : ∀ z, 0 ≤ f z * f' z := h2.nonneg_of_eventually h1 (fun z => mul_self_nonneg _)
    (h.eventuallyEq.mono fun z hz => by rw [hz])
  refine T.exists_eq_smul hm fun t _ y => ?_
  by_cases hy : y ∈ range κ
  swap
  · exact mem_changeSurface_iff_of_notMem hy
  obtain ⟨q, rfl⟩ := hy
  have h3 (z : ℂ) := h1.add_eq_zero_iff h0 (expNegInvGlue.nonneg (1 - t)) (expNegInvGlue.nonneg t)
    ((Real.smoothTransition.pos_denom t).trans_eq (add_comm _ _)) z
  constructor
  · rintro (h4 | ⟨z, hz, hz'⟩)
    · exact h4.1
    · exact (show κ (z, 0) = κ q from hz) ▸ (h.mem_iff (z, 0)).2 ⟨(h3 z).1 hz', rfl⟩
  · intro hq
    have h4 := (h.mem_iff q).1 hq
    exact .inr ⟨q.1, congrArg κ (Prod.ext rfl h4.2.symm), (h3 q.1).2 h4.1⟩

variable [T2Space Y]

/-- Two changes between the same links whose functions have the same signs. -/
private theorem exists_eq_smul_of_nonneg (hκ : IsChartOff U κ) {f f' g g' : ℂ → ℝ}
    (h : IsChange κ f f' L L') (h' : IsChange κ g g' L L') (hff' : f ≤ f' ∨ f' ≤ f)
    (hgg' : g ≤ g' ∨ g' ≤ g)
    (h0 : ∀ z, 0 ≤ f z * g z) (h0' : ∀ z, 0 ≤ f' z * g' z) {m m' : T.Group L →+ T.Group L'}
    (hm : T.IsMap (changeSurface κ f f' L) (-1) 2 L L' m)
    (hm' : T.IsMap (changeSurface κ g g' L) (-1) 2 L L' m') : ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  let A (s : ℝ) (z : ℂ) : ℝ := (1 - s) * f z + s * g z
  let A' (s : ℝ) (z : ℂ) : ℝ := (1 - s) * f' z + s * g' z
  let F (s : ℝ) : ℝ × ℂ → ℝ := passage (A s) (A' s) (A' s) 1 0 0
  have hfg := h.haveSameZeros h'
  have hfg' := h.symm.haveSameZeros h'.symm
  have hc := h.contDiff
  have hc' := h.contDiff'
  have hg := h'.contDiff
  have hg' := h'.contDiff'
  have hS := Real.smoothTransition.contDiff (n := ⊤)
  have hF (s : ℝ) (p : ℝ × ℂ) :
      F s p = A s p.2 + Real.smoothTransition p.1 * (A' s p.2 - A s p.2) := by
    simp [F, passage]
  obtain ⟨K, hK, hfK⟩ := mem_cocompact.1 (h.eventuallyEq.and h'.eventuallyEq)
  have hF0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) (hp : p.1 ∈ Icc (-1 : ℝ) 2)
      (hp0 : F s p = 0) : fderiv ℝ (F s) p ≠ 0 := by
    have hs0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hs1 : 0 < 1 - s + s := by simp
    have hA (z : ℂ) : fderiv ℝ (A s) z = (1 - s) • fderiv ℝ f z + s • fderiv ℝ g z :=
      (((hc.differentiable (by simp) z).hasFDerivAt.const_mul _).add
        ((hg.differentiable (by simp) z).hasFDerivAt.const_mul _)).fderiv
    have hA' (z : ℂ) : fderiv ℝ (A' s) z = (1 - s) • fderiv ℝ f' z + s • fderiv ℝ g' z :=
      (((hc'.differentiable (by simp) z).hasFDerivAt.const_mul _).add
        ((hg'.differentiable (by simp) z).hasFDerivAt.const_mul _)).fderiv
    refine fderiv_passage_ne_zero (by fun_prop) (by fun_prop) (by fun_prop) one_pos le_rfl
      (fun hz => ?_) (fun hz => ?_) (fun hz => ?_) (fun hz hz' => ?_) (fun _ _ => rfl) (by simp) hp0
    · rw [hA]
      exact hfg.add_fderiv_ne_zero h0 hs0 hs.1 hs1 ((hfg.add_eq_zero_iff h0 hs0 hs.1 hs1 _).1 hz)
    · rw [hA']
      exact hfg'.add_fderiv_ne_zero h0' hs0 hs.1 hs1
        ((hfg'.add_eq_zero_iff h0' hs0 hs.1 hs1 _).1 hz)
    · rw [hA']
      exact hfg'.add_fderiv_ne_zero h0' hs0 hs.1 hs1
        ((hfg'.add_eq_zero_iff h0' hs0 hs.1 hs1 _).1 hz)
    · have h1 := (hfg.add_eq_zero_iff h0 hs0 hs.1 hs1 _).1 hz
      have h2 := (hfg'.add_eq_zero_iff h0' hs0 hs.1 hs1 _).1 hz'
      rw [hA, hA', h.fderiv_eq hff' (h1.trans h2.symm), h'.fderiv_eq hgg'
        (((hfg.eq_zero_iff _).1 h1).trans ((hfg'.eq_zero_iff _).1 h2).symm)]
  have hFK (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) (hp : p ∉ Icc (0 : ℝ) 1 ×ˢ K) :
      F s p = 0 ↔ F 0 p = 0 := by
    have hs0 : 0 ≤ 1 - s := sub_nonneg.2 hs.2
    have hs1 : 0 < 1 - s + s := by simp
    have hA : A s p.2 = 0 ↔ f p.2 = 0 := hfg.add_eq_zero_iff h0 hs0 hs.1 hs1 _
    have hA' : A' s p.2 = 0 ↔ f' p.2 = 0 := hfg'.add_eq_zero_iff h0' hs0 hs.1 hs1 _
    rw [hF, hF]
    rcases lt_or_ge p.1 0 with h1 | h1
    · simpa [Real.smoothTransition.zero_of_nonpos h1.le, A] using hA
    rcases lt_or_ge 1 p.1 with h2 | h2
    · simpa [Real.smoothTransition.one_of_one_le h2.le, A'] using hA'
    · have h3 := hfK fun h3 => hp ⟨⟨h1, h2⟩, h3⟩
      have h4 : A' s p.2 = A s p.2 := by simp [A, A', h3.1, h3.2]
      have h5 : A' 0 p.2 = A 0 p.2 := by simp [A, A', h3.1, h3.2]
      rw [h4, h5]
      simpa [A] using hA
  have hFs : ContDiff ℝ ∞ (uncurry F) := by
    have h1 : uncurry F = fun p : ℝ × ℝ × ℂ => (1 - p.1) * f p.2.2 + p.1 * g p.2.2 +
        Real.smoothTransition p.2.1 * ((1 - p.1) * f' p.2.2 + p.1 * g' p.2.2 -
          ((1 - p.1) * f p.2.2 + p.1 * g p.2.2)) := funext fun p => hF p.1 p.2
    rw [h1]
    fun_prop
  obtain ⟨j, hj, hjD⟩ := exists_diffeomorph_of_family hκ (by norm_num) hFs hF0
    (isCompact_Icc.prod hK)
    (prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)) hFK
    (D := changeSurface κ f f' L) (D' := changeSurface κ g g' L)
    (fun t _ q => by rw [mem_changeSurface_iff hκ.injective, hF]; simp [A, A'])
    (fun t _ q => by rw [mem_changeSurface_iff hκ.injective, hF]; simp [A, A'])
    fun t _ y hy => by rw [mem_changeSurface_iff_of_notMem hy, mem_changeSurface_iff_of_notMem hy]
  exact T.exists_eq_of_diffeomorph j hm hm' hj hjD

/-- **The map of a growth** is unique up to sign. -/
theorem LinkGroups.IsGrowth.exists_eq_smul (hκ : IsChartOff U κ)
    {m m' : T.Group L →+ T.Group L'} (h : T.IsGrowth κ L L' m) (h' : T.IsGrowth κ L L' m') :
    ∃ s : ℤˣ, ∀ x, m' x = s • m x := by
  obtain ⟨f, f', h, hff', hm⟩ := h
  obtain ⟨g, g', h', hgg', hm'⟩ := h'
  have he : ∀ᶠ z in cocompact ℂ, f' z * g' z = f z * g z := by
    filter_upwards [h.eventuallyEq, h'.eventuallyEq] with z hz hz'
    rw [hz, hz']
  rcases (h.haveSameZeros h').nonneg_or_nonpos with h0 | h0
  · exact exists_eq_smul_of_nonneg hκ h h' hff' hgg' h0 ((h.haveSameZeros h').nonneg_of_eventually
      (h.symm.haveSameZeros h'.symm) h0 he) hm hm'
  · have h0' (z : ℂ) : 0 ≤ f z * (-g) z := by simpa using h0 z
    refine exists_eq_smul_of_nonneg hκ h h'.neg hff' (hgg'.symm.imp neg_le_neg neg_le_neg) h0'
      ((h.haveSameZeros h'.neg).nonneg_of_eventually (h.symm.haveSameZeros h'.neg.symm) h0' ?_) hm
      (by rwa [changeSurface_neg])
    filter_upwards [he] with z hz
    simpa using hz

/-- Equality up to sign is symmetric. -/
private theorem exists_eq_smul_symm {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {m m' : G →+ H} (h : ∃ s : ℤˣ, ∀ x, m' x = s • m x) : ∃ s : ℤˣ, ∀ x, m x = s • m' x :=
  h.imp fun s hs x => by rw [hs, smul_smul, Int.units_mul_self, one_smul]

/-- The map of a growth is that of any growing function between the two links. -/
theorem LinkGroups.IsGrowth.exists_isMap (hκ : IsChartOff U κ) {m : T.Group L →+ T.Group L'}
    (h : T.IsGrowth κ L L' m) {f f' : ℂ → ℝ} (hf : IsChange κ f f' L L')
    (hff' : f ≤ f' ∨ f' ≤ f) : ∃ n, T.IsMap (changeSurface κ f f' L) (-1) 2 L L' n ∧
      ∃ s : ℤˣ, ∀ x, m x = s • n x := by
  obtain ⟨_, _, _, _, hm⟩ := id h
  obtain ⟨n, hn⟩ := T.exists_isMap (hf.isSurface hκ hff' (T.isSurface hm).isSubmanifoldAt_left
    fun y => (T.isSurface hm).mem_left_iff)
  exact ⟨n, hn, exists_eq_smul hκ ⟨_, _, hf, hff', hn⟩ h⟩

/-- One change after another, when a family of moving curves leads to their surface from a surface
whose map is known. -/
private theorem exists_apply_eq_of_family (hκ : IsChartOff U κ) {f₁ f₂ f₃ : ℂ → ℝ}
    {L₁ L₂ L₃ : Set Y} (h₁₂ : IsChange κ f₁ f₂ L₁ L₂) {m : T.Group L₁ →+ T.Group L₂}
    {m' : T.Group L₂ →+ T.Group L₃} {m'' : T.Group L₁ →+ T.Group L₃}
    (hm : T.IsMap (changeSurface κ f₁ f₂ L₁) (-1) 2 L₁ L₂ m)
    (hm' : T.IsMap (changeSurface κ f₂ f₃ L₂) (-1) 2 L₂ L₃ m') {F : ℝ → ℝ × ℂ → ℝ}
    (hF : ContDiff ℝ ∞ (uncurry F))
    (hF0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : ℝ × ℂ, F s p = 0 → fderiv ℝ (F s) p ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) (hFK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∉ Icc (0 : ℝ) 4 ×ˢ K, F s p = 0 ↔ F 0 p = 0)
    (hF₁ : F 1 = passage f₁ f₂ f₃ 1 0 (-3)) {D : Set (ℝ × Y)} (hm'' : T.IsMap D (-1) 5 L₁ L₃ m'')
    (hD : ∀ t q, (t, κ q) ∈ D ↔ F 0 (t, q.1) = 0 ∧ q.2 = 0)
    (hDL : ∀ t, ∀ y ∉ range κ, (t, y) ∈ D ↔ y ∈ L₁) : ∃ s : ℤˣ, ∀ x, m' (m x) = s • m'' x := by
  have hb : (2 : ℝ) + -3 = -1 := by norm_num
  have hb' : (2 : ℝ) - -3 = 5 := by norm_num
  have hl := ((T.isSurface hm).join_left (T.isSurface hm') hb).eventually_left
  have hr := ((T.isSurface hm).join_right (T.isSurface hm') hb).eventually_right
  have hD' (t : ℝ) (q : ℂ × ℝ) : (t, κ q) ∈ joinSurface (changeSurface κ f₁ f₂ L₁)
      (changeSurface κ f₂ f₃ L₂) 2 (-3) ↔ F 1 (t, q.1) = 0 ∧ q.2 = 0 := by
    rw [hF₁, passage, one_mul, add_zero]
    rcases le_or_gt t 2 with ht | ht
    · rw [mem_joinSurface_of_le (p := (t, κ q)) ht, mem_changeSurface_iff hκ.injective,
        Real.smoothTransition.zero_of_nonpos (x := t + -3) (by linarith), zero_mul, add_zero]
    · rw [mem_joinSurface_of_lt (p := (t, κ q)) ht, mem_changeSurface_iff hκ.injective,
        Real.smoothTransition.one_of_one_le (x := t) (by linarith), one_mul, add_sub_cancel]
  have hKI : Icc (0 : ℝ) 4 ×ˢ K ⊆ Ioo (-1) 5 ×ˢ univ :=
    prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) (subset_univ _)
  obtain ⟨j, hj, hjD⟩ := exists_diffeomorph_of_family hκ (by norm_num) hF
    (fun s hs p _ => hF0 s hs p) (isCompact_Icc.prod hK) hKI hFK (fun t _ => hD t)
    (fun t _ => hD' t) fun t _ y hy => by
      rw [hDL t y hy]
      rcases le_or_gt t 2 with ht | ht
      · rw [mem_joinSurface_of_le (p := (t, y)) ht, mem_changeSurface_iff_of_notMem hy]
      · rw [mem_joinSurface_of_lt (p := (t, y)) ht, mem_changeSurface_iff_of_notMem hy,
          h₁₂.mem_iff_mem hy]
  have hs := (T.isSurface hm'').of_diffeomorph hl (by rwa [hb'] at hr) j hj hjD
  rw [← hb'] at hs
  obtain ⟨n, hn, u, hu⟩ := T.exists_isMap_join hm hm' hb hs
  rw [hb'] at hn
  obtain ⟨v, hv⟩ := T.exists_eq_of_diffeomorph j hm'' hn hj hjD
  exact ⟨u * v, fun x => by rw [hu, hv, smul_smul]⟩

/-- **Composites** of growing regions. -/
theorem LinkGroups.IsGrowth.exists_apply_eq (hκ : IsChartOff U κ) {L₁ L₂ L₃ : Set Y}
    {f₁ f₂ f₃ : ℂ → ℝ} (h₁₂ : IsChange κ f₁ f₂ L₁ L₂) (h₂₃ : IsChange κ f₂ f₃ L₂ L₃)
    (hf : f₁ ≤ f₂ ∧ f₂ ≤ f₃ ∨ f₃ ≤ f₂ ∧ f₂ ≤ f₁) {m : T.Group L₁ →+ T.Group L₂}
    {m' : T.Group L₂ →+ T.Group L₃} {m'' : T.Group L₁ →+ T.Group L₃} (h : T.IsGrowth κ L₁ L₂ m)
    (h' : T.IsGrowth κ L₂ L₃ m') (h'' : T.IsGrowth κ L₁ L₃ m'') :
    ∃ s : ℤˣ, ∀ x, m' (m x) = s • m'' x := by
  have hf₁₂ : f₁ ≤ f₂ ∨ f₂ ≤ f₁ := hf.imp And.left And.right
  have hf₂₃ : f₂ ≤ f₃ ∨ f₃ ≤ f₂ := hf.imp And.right And.left
  have hf₁₃ : f₁ ≤ f₃ ∨ f₃ ≤ f₁ := hf.imp (fun h => h.1.trans h.2) fun h => h.1.trans h.2
  have h₁₃ := h₁₂.trans h₂₃
  obtain ⟨n₁₂, hn₁₂, s, hs⟩ := h.exists_isMap hκ h₁₂ hf₁₂
  obtain ⟨n₂₃, hn₂₃, s', hs'⟩ := h'.exists_isMap hκ h₂₃ hf₂₃
  obtain ⟨n₁₃, hn₁₃, s'', hs''⟩ := h''.exists_isMap hκ h₁₃ hf₁₃
  -- the surface of the third change with another time
  have hD : IsSurface U L₀ {p | (1 / 2 * p.1 + -(1 / 2), p.2) ∈ changeSurface κ f₁ f₃ L₁} (-1) 5 L₁
      L₃ := by
    refine IsSurface.comp_time (by norm_num) ?_
    norm_num
    exact T.isSurface hn₁₃
  obtain ⟨n, hn⟩ := T.exists_isMap hD
  let F (s : ℝ) : ℝ × ℂ → ℝ :=
    passage f₁ f₂ f₃ ((1 + s) / 2) ((1 + s) / 2 * (s - 1)) (-((1 + s) / 2 * (1 + 2 * s)))
  obtain ⟨K, hK, hfK⟩ := mem_cocompact.1 (h₁₂.eventuallyEq.and h₂₃.eventuallyEq)
  have hFs : ContDiff ℝ ∞ (uncurry F) := by
    have h1 : uncurry F = fun p : ℝ × ℝ × ℂ => f₁ p.2.2 +
        Real.smoothTransition ((1 + p.1) / 2 * p.2.1 + (1 + p.1) / 2 * (p.1 - 1)) *
          (f₂ p.2.2 - f₁ p.2.2) +
        Real.smoothTransition ((1 + p.1) / 2 * p.2.1 + -((1 + p.1) / 2 * (1 + 2 * p.1))) *
          (f₃ p.2.2 - f₂ p.2.2) := rfl
    have hc₁ := h₁₂.contDiff
    have hc₂ := h₂₃.contDiff
    have hc₃ := h₂₃.contDiff'
    have hS := Real.smoothTransition.contDiff (n := ⊤)
    rw [h1]
    fun_prop
  have hF0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) (hp : F s p = 0) :
      fderiv ℝ (F s) p ≠ 0 := by
    have hs0 := hs.1
    refine fderiv_passage_ne_zero h₁₂.contDiff h₂₃.contDiff h₂₃.contDiff' (by positivity)
      (by nlinarith) h₁₂.fderiv_ne_zero h₂₃.fderiv_ne_zero h₂₃.fderiv_ne_zero'
      (fun h1 h2 => h₁₂.fderiv_eq hf₁₂ (h1.trans h2.symm))
      (fun h1 h2 => h₂₃.fderiv_eq hf₂₃ (h1.trans h2.symm)) ?_ hp
    rcases hf with hf | hf
    · exact mul_nonneg (sub_nonneg.2 (hf.1 _)) (sub_nonneg.2 (hf.2 _))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hf.2 _)) (sub_nonpos.2 (hf.1 _))
  have hFz {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t < 0) (z : ℂ) : F s (t, z) = f₁ z := by
    obtain ⟨hs0, hs1⟩ := hs
    simp only [F, passage]
    rw [Real.smoothTransition.zero_of_nonpos (by nlinarith),
      Real.smoothTransition.zero_of_nonpos (by nlinarith), zero_mul, zero_mul, add_zero, add_zero]
  have hFo {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : 4 < t) (z : ℂ) : F s (t, z) = f₃ z := by
    obtain ⟨hs0, hs1⟩ := hs
    simp only [F, passage]
    rw [Real.smoothTransition.one_of_one_le (by nlinarith),
      Real.smoothTransition.one_of_one_le (by nlinarith), one_mul, one_mul, add_sub_cancel,
      add_sub_cancel]
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hFK (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) (hp : p ∉ Icc (0 : ℝ) 4 ×ˢ K) :
      F s p = 0 ↔ F 0 p = 0 := by
    rcases lt_or_ge p.1 0 with h1 | h1
    · rw [hFz hs h1, hFz h0 h1]
    rcases lt_or_ge 4 p.1 with h2 | h2
    · rw [hFo hs h2, hFo h0 h2]
    · have h3 := hfK fun h3 => hp ⟨⟨h1, h2⟩, h3⟩
      simp [F, passage, h3.1, h3.2]
  obtain ⟨u, hu⟩ := exists_apply_eq_of_family hκ h₁₂ hn₁₂ hn₂₃ hFs hF0 hK hFK (by
      simp only [F]
      norm_num) hn (fun t q => by
      refine (mem_changeSurface_iff hκ.injective).trans (and_congr_left fun _ => Eq.congr_left ?_)
      simp only [F, passage]
      norm_num
      ring) fun t y => mem_changeSurface_iff_of_notMem
  have hn' := T.exists_eq_of_time (τ := fun t => 1 / 2 * t + -(1 / 2)) (by fun_prop)
    (fun t => by simp) hn (by norm_num; exact hn₁₃) fun t _ y => Iff.rfl
  obtain ⟨v, hv⟩ := exists_eq_smul_symm ⟨s'', hs''⟩
  obtain ⟨w, hw⟩ := exists_eq_smul_symm hn'
  refine ⟨s' * (s * (u * (w * v))), fun x => ?_⟩
  rw [hs', hs, Units.smul_def s, map_zsmul, ← Units.smul_def, hu, hw, hv]
  simp only [smul_smul]

/-- **Isotopies** which grow have an inverse up to sign. -/
theorem LinkGroups.IsGrowth.exists_eq_smul_of_segment (hκ : IsChartOff U κ) {L L' : Set Y}
    {f f' : ℂ → ℝ} (hf : IsChange κ f f' L L') (hff' : f ≤ f' ∨ f' ≤ f)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (1 - s) * f z + s * f' z = 0 →
      (1 - s) • fderiv ℝ f z + s • fderiv ℝ f' z ≠ 0)
    {m : T.Group L →+ T.Group L'} {m' : T.Group L' →+ T.Group L} (h : T.IsGrowth κ L L' m)
    (h' : T.IsGrowth κ L' L m') : ∃ s : ℤˣ, ∀ x, m' (m x) = s • x := by
  obtain ⟨n, hn, s, hs⟩ := h.exists_isMap hκ hf hff'
  obtain ⟨n', hn', s', hs'⟩ := h'.exists_isMap hκ hf.symm hff'.symm
  have hc := hf.contDiff
  have hc' := hf.contDiff'
  -- the product with the first link
  have hD : IsSurface U L₀ {p | p.2 ∈ L} (-1) 5 L L :=
    hκ.isSurface (F := fun p => f p.2) (hc.comp contDiff_snd) (by norm_num) (fun t _ z hz h1 => by
      refine hf.fderiv_ne_zero hz ?_
      have h2 : HasFDerivAt (fun p : ℝ × ℂ => f p.2) (0 : ℝ × ℂ →L[ℝ] ℝ) (t, z) :=
        h1 ▸ ((hc.comp contDiff_snd).differentiable (by simp) (t, z)).hasFDerivAt
      exact (h2.comp z (hasFDerivAt_prodMk_right t z)).fderiv.trans
        (ContinuousLinearMap.zero_comp _)) (.inl fun _ _ _ _ => le_rfl)
      (.of_forall fun _ _ => Iff.rfl) (.of_forall fun _ _ => Iff.rfl)
      (.of_forall fun _ _ => Iff.rfl) (fun _ => hf.mem_iff) hf.mem_iff hf.mem_iff
      (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (T.isSurface hn).isSubmanifoldAt_left
      fun _ => (T.isSurface hn).mem_left_iff
  obtain ⟨i, hi⟩ := T.exists_isMap hD
  let c (t : ℝ) : ℝ := Real.smoothTransition t - Real.smoothTransition (t + -3)
  let F (s : ℝ) (p : ℝ × ℂ) : ℝ := f p.2 + s * c p.1 * (f' p.2 - f p.2)
  have hc01 (t : ℝ) : c t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 (Real.smoothTransition.monotone (by linarith)),
      (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)⟩
  have hcc : ContDiff ℝ ∞ c := by
    have hS := Real.smoothTransition.contDiff (n := ⊤)
    fun_prop
  have hFs : ContDiff ℝ ∞ (uncurry F) := by
    have h1 : uncurry F = fun p : ℝ × ℝ × ℂ =>
      f p.2.2 + p.1 * c p.2.1 * (f' p.2.2 - f p.2.2) := rfl
    rw [h1]
    fun_prop
  have hF0 (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) (hp : F s p = 0) :
      fderiv ℝ (F s) p ≠ 0 := by
    intro h1
    have h2 : HasFDerivAt (F s) (0 : ℝ × ℂ →L[ℝ] ℝ) (p.1, p.2) :=
      h1 ▸ ((show ContDiff ℝ ∞ (F s) by fun_prop).differentiable (by simp) p).hasFDerivAt
    have h3 := (((hc.differentiable (by simp) p.2).hasFDerivAt).add
      (((hc'.differentiable (by simp) p.2).hasFDerivAt.sub
        (hc.differentiable (by simp) p.2).hasFDerivAt).const_mul (s * c p.1))).unique
      (h2.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))
    refine h0 (s * c p.1) ⟨mul_nonneg hs.1 (hc01 _).1, mul_le_one₀ hs.2 (hc01 _).1 (hc01 _).2⟩ p.2
      (by linear_combination hp) ?_
    rw [ContinuousLinearMap.zero_comp] at h3
    rw [← h3]
    module
  obtain ⟨K, hK, hfK⟩ := mem_cocompact.1 hf.eventuallyEq
  have hFK (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × ℂ) (hp : p ∉ Icc (0 : ℝ) 4 ×ˢ K) :
      F s p = 0 ↔ F 0 p = 0 := by
    rcases lt_or_ge p.1 0 with h1 | h1
    · simp [F, c, Real.smoothTransition.zero_of_nonpos h1.le,
        Real.smoothTransition.zero_of_nonpos (x := p.1 + -3) (by linarith)]
    rcases lt_or_ge 4 p.1 with h2 | h2
    · simp [F, c, Real.smoothTransition.one_of_one_le (x := p.1) (by linarith),
        Real.smoothTransition.one_of_one_le (x := p.1 + -3) (by linarith)]
    · have h3 : f' p.2 = f p.2 := hfK fun h3 => hp ⟨⟨h1, h2⟩, h3⟩
      simp [F, h3]
  obtain ⟨u, hu⟩ := exists_apply_eq_of_family hκ hf hn hn' hFs hF0 hK hFK (funext fun p => by
      simp only [F, c, passage, one_mul, add_zero]
      ring) hi (fun t q => by simpa [F] using hf.mem_iff q) fun _ _ _ => Iff.rfl
  obtain ⟨w, hw⟩ := T.exists_eq_smul hi fun _ _ _ => Iff.rfl
  refine ⟨s' * (s * (u * w)), fun x => ?_⟩
  rw [hs', hs, Units.smul_def s, map_zsmul, ← Units.smul_def, hu, hw]
  simp only [smul_smul]

end FurtherProofs.SingularCube
