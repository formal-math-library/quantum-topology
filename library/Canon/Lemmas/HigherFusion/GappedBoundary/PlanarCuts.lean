/-
Planar surfaces with prescribed cuts.
-/
import Canon.HigherFusion.GappedBoundary.FramedCircle

/-!
# Planar surfaces with prescribed cuts

The planar bordisms between circles are graphs `t₁ = h(x, t₀)` of heights over the plane. Over a cut,
an interval `[c, c + 1]` of heights, the surface is prescribed: it is the disjoint union of graphs
that are given, those of round circles or of a sheet, and so it is as regular there as they are.
Between the cuts it is free. At each point of the plane these are convex conditions on the height, so
any surfaces with the same cuts are joined by straight homotopies, and these again by straight
homotopies.

Surfaces are built by filling holes: a disc of a surface is replaced by a smaller surface, further
down, with the same rim.

## Main definitions

* `HigherFusion.IsCut g c h`: from `c` to `c + 1` the graph of `h` is that of the functions
  `g i + c`.
* `HigherFusion.fillHoles h g k c`: the height `h` with the heights `k i + c` in the discs
  `g i < 7 / 4`.
* `HigherFusion.discHeight D`: the height of the circle round a disc of the plane.

## Main results

* `HigherFusion.IsCut.sum`: a convex combination of heights with the same cuts has these cuts.
* `HigherFusion.IsCut.exists_fderiv_ne_zero`: a height is regular at a regular cut.
* `HigherFusion.IsCut.fillHoles`, `HigherFusion.isCut_fillHoles`: the cuts of a surface with filled
  holes above and below the rims.
-/

open Real Set

open scoped ContDiff Topology

noncomputable section

namespace HigherFusion

variable {ι κ : Type*} {g k : ι → ℝ × ℝ → ℝ} {c : ℝ} {h : ℝ × ℝ → ℝ}

/-- From the height `c` to `c + 1`, with a margin, the graph of `h` is the disjoint union of the
graphs of the functions `g i + c`. -/
structure IsCut (g : ι → ℝ × ℝ → ℝ) (c : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  /-- Near the cut the height is one of the given ones. -/
  near {i : ι} {q : ℝ × ℝ} : -1 / 8 < g i q → g i q < 9 / 8 → h q = g i q + c
  /-- Below the cut it is below. -/
  below {i : ι} {q : ℝ × ℝ} : g i q ≤ -1 / 8 → h q < c
  /-- Above the cut it is above. -/
  above {q : ℝ × ℝ} : (∀ i, 9 / 8 ≤ g i q) → c + 1 < h q

namespace IsCut

/-- A point at a height in the cut lies on one of the given graphs, and near it. -/
theorem exists_mem (hc : IsCut g c h) {q : ℝ × ℝ} (h0 : c ≤ h q) (h1 : h q ≤ c + 1) :
    ∃ i, g i q ∈ Icc 0 1 := by
  by_contra! H
  have hlow (i : ι) : -1 / 8 < g i q := by
    by_contra! hi
    exact absurd (hc.below hi) h0.not_gt
  refine absurd (hc.above fun i => ?_) h1.not_gt
  by_contra! hi
  have e := hc.near (hlow i) hi
  exact H i ⟨by linarith, by linarith⟩

/-- In the cut the graph of `h` is the union of the given graphs. -/
theorem eq_iff (hc : IsCut g c h) {q : ℝ × ℝ} {t : ℝ} (h0 : c ≤ t) (h1 : t ≤ c + 1) :
    h q = t ↔ ∃ i, g i q + c = t := by
  constructor
  · rintro rfl
    obtain ⟨i, hi⟩ := hc.exists_mem h0 h1
    exact ⟨i, (hc.near (by linarith [hi.1]) (by linarith [hi.2])).symm⟩
  · rintro ⟨i, rfl⟩
    exact hc.near (by linarith) (by linarith)

/-- A convex combination of heights with the same cuts has these cuts. -/
theorem sum [Fintype κ] {c : κ → ℝ} {h : κ → ℝ × ℝ → ℝ} (hc : ∀ a, IsCut g (c a) (h a))
    {w : κ → ℝ} (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) :
    IsCut g (∑ a, w a * c a) fun q => ∑ a, w a * h a q := by
  obtain ⟨b, hb⟩ : ∃ b, 0 < w b := by
    by_contra! H
    exact zero_ne_one ((Finset.sum_eq_zero fun a _ => (H a).antisymm (hw a)).symm.trans hs)
  refine ⟨fun {i q} h0 h1 => ?_, fun {i q} h0 => ?_, fun {q} h1 => ?_⟩
  · calc ∑ a, w a * h a q = ∑ a, (w a * g i q + w a * c a) :=
          Finset.sum_congr rfl fun a _ => by rw [(hc a).near h0 h1, mul_add]
      _ = g i q + ∑ a, w a * c a := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
  · exact Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left ((hc a).below h0).le (hw a))
      ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left ((hc b).below h0) hb⟩
  · calc ∑ a, w a * c a + 1 = ∑ a, w a * (c a + 1) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, one_mul]
      _ < ∑ a, w a * h a q :=
          Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left ((hc a).above h1).le (hw a))
            ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left ((hc b).above h1) hb⟩

/-- Where the given functions are regular the height is regular at the cut. -/
theorem exists_fderiv_ne_zero (hc : IsCut g c h) (hg : ∀ i, Continuous (g i))
    (hr : ∀ i q, g i q ∈ Icc 0 1 → ∃ v, fderiv ℝ (g i) q v ≠ 0) {q : ℝ × ℝ} (h0 : c ≤ h q)
    (h1 : h q ≤ c + 1) : ∃ v, fderiv ℝ h q v ≠ 0 := by
  obtain ⟨i, hi⟩ := hc.exists_mem h0 h1
  obtain ⟨v, hv⟩ := hr i q hi
  have e : h =ᶠ[𝓝 q] fun p => g i p + c := by
    filter_upwards [(hg i).continuousAt.eventually (lt_mem_nhds (show (-1 / 8 : ℝ) < g i q by
      linarith [hi.1])), (hg i).continuousAt.eventually (gt_mem_nhds (show g i q < 9 / 8 by
      linarith [hi.2]))] with p hp hp'
    exact hc.near hp hp'
  exact ⟨v, by rwa [e.fderiv_eq, fderiv_add_const]⟩

/-- The given graphs may be listed in another way. -/
theorem of_surjective {φ : κ → ι} (hφ : φ.Surjective) (hc : IsCut (g ∘ φ) c h) : IsCut g c h := by
  refine ⟨fun {i q} h0 h1 => ?_, fun {i q} h0 => ?_, fun h1 => hc.above fun a => h1 (φ a)⟩
  · obtain ⟨a, rfl⟩ := hφ i
    exact hc.near h0 h1
  · obtain ⟨a, rfl⟩ := hφ i
    exact hc.below h0

end IsCut

/-- Every graph is its own cut. -/
theorem isCut_self (h : ℝ × ℝ → ℝ) (c : ℝ) : IsCut (fun (_ : Unit) q => h q - c) c h :=
  ⟨fun _ _ => (sub_add_cancel _ _).symm, fun h0 => by linarith, fun h1 => by linarith [h1 ()]⟩

variable [Fintype ι]

/-- The height `h` with the heights `k i + c` put into the discs `g i < 7 / 4`. Up to `5 / 4` the new
height is `k i + c`, and from there to `7 / 4` it changes into `h`. -/
def fillHoles (h : ℝ × ℝ → ℝ) (g k : ι → ℝ × ℝ → ℝ) (c : ℝ) (q : ℝ × ℝ) : ℝ :=
  h q + ∑ i, smoothTransition (7 / 2 - 2 * g i q) * (k i q + c - h q)

/-- Filling holes keeps a height smooth. -/
theorem contDiff_fillHoles (hh : ContDiff ℝ ∞ h) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hk : ∀ i, ContDiff ℝ ∞ (k i)) : ContDiff ℝ ∞ (fillHoles h g k c) :=
  hh.add (ContDiff.sum fun i _ => (smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (hg i)))).mul (((hk i).add contDiff_const).sub hh))

/-- Outside the holes nothing changes. -/
theorem fillHoles_of_le {q : ℝ × ℝ} (hq : ∀ i, 7 / 4 ≤ g i q) : fillHoles h g k c q = h q := by
  rw [fillHoles, Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [smoothTransition.zero_of_nonpos (by linarith [hq i]), zero_mul]

/-- Over a hole the new height lies between the old one and the one put in. -/
theorem fillHoles_of_lt (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q) {i : ι}
    {q : ℝ × ℝ} (hq : g i q < 7 / 4) : fillHoles h g k c q =
      h q + smoothTransition (7 / 2 - 2 * g i q) * (k i q + c - h q) := by
  rw [fillHoles, Finset.sum_eq_single i (fun j _ hj => ?_) fun hi => (hi (Finset.mem_univ i)).elim]
  rw [smoothTransition.zero_of_nonpos (by linarith [hd hj.symm q hq]), zero_mul]

/-- Well inside a hole the new height is the one put in. -/
theorem fillHoles_of_le_of_pairwise
    (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q) {i : ι} {q : ℝ × ℝ}
    (hq : g i q ≤ 5 / 4) : fillHoles h g k c q = k i q + c := by
  rw [fillHoles_of_lt hd (i := i) (by linarith), smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Over a hole the new height is below a bound when the old one and the one put in are. -/
theorem fillHoles_lt (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q) {i : ι}
    {q : ℝ × ℝ} (hq : g i q < 7 / 4) {b : ℝ} (h0 : h q < b) (h1 : k i q + c < b) :
    fillHoles h g k c q < b := by
  rw [fillHoles_of_lt hd hq]
  exact (convex_Iio b).add_smul_sub_mem h0 h1 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Over a hole the new height is above a bound when the old one and the one put in are. -/
theorem le_fillHoles (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q) {i : ι}
    {q : ℝ × ℝ} (hq : g i q < 7 / 4) {b : ℝ} (h0 : b ≤ h q) (h1 : b ≤ k i q + c) :
    b ≤ fillHoles h g k c q := by
  rw [fillHoles_of_lt hd hq]
  exact (convex_Ici b).add_smul_sub_mem h0 h1 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- Over a hole the new height is strictly above a bound when the old one and the one put in are. -/
theorem lt_fillHoles (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q) {i : ι}
    {q : ℝ × ℝ} (hq : g i q < 7 / 4) {b : ℝ} (h0 : b < h q) (h1 : b < k i q + c) :
    b < fillHoles h g k c q := by
  rw [fillHoles_of_lt hd hq]
  exact (convex_Ioi b).add_smul_sub_mem h0 h1 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

/-- A cut above the holes stays. -/
theorem IsCut.fillHoles {e : κ → ℝ × ℝ → ℝ} {d : ℝ} (he : IsCut e d h)
    (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q)
    (hb : ∀ i q, g i q < 7 / 4 → (∃ a, e a q ≤ -1 / 8) ∧ ∀ a, -1 / 8 < e a q → 9 / 8 ≤ e a q)
    (hk : ∀ i q, g i q < 7 / 4 → k i q + c < d) : IsCut e d (fillHoles h g k c) := by
  refine ⟨fun {a q} h0 h1 => ?_, fun {a q} h0 => ?_, fun {q} h1 => ?_⟩
  · rw [fillHoles_of_le, he.near h0 h1]
    intro i
    by_contra! hi
    exact absurd ((hb i q hi).2 a h0) h1.not_ge
  · by_cases H : ∀ i, 7 / 4 ≤ g i q
    · rw [fillHoles_of_le H]
      exact he.below h0
    · push Not at H
      obtain ⟨i, hi⟩ := H
      exact fillHoles_lt hd hi (he.below h0) (hk i q hi)
  · rw [fillHoles_of_le]
    · exact he.above h1
    intro i
    by_contra! hi
    obtain ⟨a, ha⟩ := (hb i q hi).1
    linarith [h1 a]

/-- A cut below the holes consists of the old one and those of the surfaces put in. -/
theorem isCut_fillHoles {e : κ → ℝ × ℝ → ℝ} {d : ℝ} (he : IsCut e d h)
    (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q) {β : ι → Type*}
    {f : ∀ i, β i → ℝ × ℝ → ℝ} (hf : ∀ i, IsCut (f i) (d - c) (k i))
    (ha : ∀ i q, g i q < 7 / 4 → ∀ a, 9 / 8 ≤ e a q)
    (hk : ∀ i b q, f i b q < 9 / 8 → g i q ≤ 5 / 4) :
    IsCut (Sum.elim e fun b : Σ i, β i => f b.1 b.2) d (fillHoles h g k c) := by
  refine ⟨fun {a q} h0 h1 => ?_, fun {a q} h0 => ?_, fun {q} h1 => ?_⟩
  · rcases a with a | ⟨i, b⟩
    · rw [fillHoles_of_le, he.near h0 h1]
      · rfl
      intro i
      by_contra! hi
      exact absurd (ha i q hi a) h1.not_ge
    · rw [fillHoles_of_le_of_pairwise hd (hk i b q h1), (hf i).near h0 h1]
      exact (add_assoc _ _ _).trans (congrArg _ (sub_add_cancel d c))
  · rcases a with a | ⟨i, b⟩
    · rw [fillHoles_of_le]
      · exact he.below h0
      intro i
      by_contra! hi
      have h2 : e a q ≤ -1 / 8 := h0
      linarith [ha i q hi a]
    · have h2 : f i b q ≤ -1 / 8 := h0
      rw [fillHoles_of_le_of_pairwise hd (hk i b q (by linarith))]
      linarith [(hf i).below h2]
  · by_cases H : ∀ i, 7 / 4 ≤ g i q
    · rw [fillHoles_of_le H]
      exact he.above fun a => h1 (.inl a)
    · push Not at H
      obtain ⟨i, hi⟩ := H
      refine lt_fillHoles hd hi (he.above fun a => h1 (.inl a)) ?_
      linarith [(hf i).above fun b => h1 (.inr ⟨i, b⟩)]

/-- A surface with holes runs from the rims of the holes, lowered by `2`, upwards. -/
theorem isCut_fillHoles_self {e : κ → ℝ × ℝ → ℝ} (he : IsCut e (-2) h)
    (hd : Pairwise fun i j => ∀ q, g i q < 7 / 4 → 7 / 4 ≤ g j q)
    (ha : ∀ i q, g i q < 7 / 4 → ∀ a, 9 / 8 ≤ e a q) :
    IsCut (Sum.elim e g) (-2) (fillHoles h g g (-2)) := by
  refine IsCut.of_surjective (φ := Sum.map id fun b : Σ _ : ι, Unit => b.1)
    (Function.surjective_id.sumMap fun i => ⟨⟨i, ()⟩, rfl⟩) ?_
  have h0 := isCut_fillHoles he hd (k := g) (β := fun _ => Unit) (f := fun i _ => g i) (c := -2)
    (fun i => by simpa using isCut_self (g i) 0) ha fun i _ q hq => by linarith
  convert h0 using 1
  funext a
  rcases a with a | a <;> rfl

/-- The height of the circle round a disc of the plane, an ellipse with the centre `D.2`: along `x`
and `t₀` it rises with the steepnesses `D.1`, from `-1 / 2` at the centre. -/
def discHeight (D : (ℝ × ℝ) × ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  D.1.1 * (q.1 - D.2.1) ^ 2 + D.1.2 * (q.2 - D.2.2) ^ 2 - 1 / 2

/-- The bounding circle is the circle round the disc of steepness `64` about `(0, 1 / 2)`. -/
theorem circleHeight_eq_discHeight : circleHeight = discHeight ((64, 64), 0, 1 / 2) := by
  funext q
  simp [circleHeight, discHeight, mul_add]

/-- The height of a disc is smooth. -/
theorem contDiff_discHeight (D : (ℝ × ℝ) × ℝ × ℝ) : ContDiff ℝ ∞ (discHeight D) := by
  unfold discHeight
  fun_prop

/-- The height of a disc is regular except at the centre. -/
theorem exists_fderiv_discHeight_ne_zero {D : (ℝ × ℝ) × ℝ × ℝ} {q : ℝ × ℝ}
    (hq : -1 / 2 < discHeight D q) : ∃ v, fderiv ℝ (discHeight D) q v ≠ 0 := by
  refine ⟨q - D.2, ?_⟩
  have h1 (v : ℝ × ℝ) : HasDerivAt (fun s : ℝ => discHeight D (q + s • v))
      (2 * (D.1.1 * (q.1 - D.2.1) * v.1 + D.1.2 * (q.2 - D.2.2) * v.2)) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => q.1 + s * v.1 - D.2.1) v.1 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add q.1).sub_const D.2.1
    have h3 : HasDerivAt (fun s : ℝ => q.2 + s * v.2 - D.2.2) v.2 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const v.2).const_add q.2).sub_const D.2.2
    exact (((h2.pow 2).const_mul D.1.1).add ((h3.pow 2).const_mul D.1.2)).sub_const (1 / 2)
      |>.congr_deriv (by norm_num; ring)
  have h4 := (((contDiff_discHeight D).differentiable (by simp)) q).hasFDerivAt.hasLineDerivAt
    (q - D.2)
  rw [h4.unique (h1 _)]
  unfold discHeight at hq
  simp only [Prod.fst_sub, Prod.snd_sub]
  intro h
  nlinarith

end HigherFusion

end
