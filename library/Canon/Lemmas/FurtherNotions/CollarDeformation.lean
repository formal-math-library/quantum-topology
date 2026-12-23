import Canon.FactorizationHomology.IntervalAlgebra
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Deformations along the collar of a gluing

Let `f` be a continuous real function on a space `X` with a product structure over `(-1, 1)`: a
homeomorphism `e` of the part of `X` over the open interval with `(-1, 1) × F`, over the interval.
Points over the open interval can be moved along the line, and if the points near the ends stay
where they are, this is continuous on all of `X`.  So an isotopy equivalence of disc-like open
subsets of `[-1, 1]` gives a homotopy equivalence of the parts of `X` over them.

## Main definitions and results

* `FurtherNotions.CollarDeformation.slide`: the point moved to a given level.
* `FurtherNotions.CollarDeformation.IsCore`: a segment towards which an interval is pushed into a
  smaller one.
* `FurtherNotions.CollarDeformation.flow`: the deformation towards cores.
* `FurtherNotions.CollarDeformation.exists_homotopyEquiv_of_isIsotopyEquivalence`: the theorem.
-/

open Set Topology Filter

noncomputable section

namespace FurtherNotions.CollarDeformation

variable {X F Y : Type*} [TopologicalSpace X] [TopologicalSpace F] [TopologicalSpace Y] {f : X → ℝ}
  (e : f ⁻¹' Ioo (-1 : ℝ) 1 ≃ₜ Ioo (-1 : ℝ) 1 × F)

open Classical in
/-- The point `x` moved along the line to the level `s`, if both its level and `s` are in the open
interval, and `x` otherwise. -/
def slide (x : X) (s : ℝ) : X :=
  if h : f x ∈ Ioo (-1 : ℝ) 1 ∧ s ∈ Ioo (-1 : ℝ) 1 then (e.symm (⟨s, h.2⟩, (e ⟨x, h.1⟩).2)).1
  else x

variable {e}

/-- Inside the collar a point is slid along its collar line to the level `s`. -/
theorem slide_of_mem {x : X} {s : ℝ} (hx : f x ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    slide e x s = (e.symm (⟨s, hs⟩, (e ⟨x, hx⟩).2)).1 :=
  dif_pos ⟨hx, hs⟩

/-- Outside the collar no point is slid. -/
theorem slide_of_notMem {x : X} {s : ℝ} (hx : f x ∉ Ioo (-1 : ℝ) 1) : slide e x s = x :=
  dif_neg fun h => hx h.1

variable (he : ∀ p, ((e p).1 : ℝ) = f p.1)

include he in
/-- A point moved to its own level stays. -/
theorem slide_self (x : X) : slide e x (f x) = x := by
  by_cases hx : f x ∈ Ioo (-1 : ℝ) 1
  · rw [slide_of_mem hx hx]
    have h : (⟨f x, hx⟩, (e ⟨x, hx⟩).2) = e ⟨x, hx⟩ := Prod.ext (Subtype.ext (he ⟨x, hx⟩).symm) rfl
    rw [h, e.symm_apply_apply]
  · exact slide_of_notMem hx

include he in
/-- The level of a moved point. -/
theorem apply_slide {x : X} {s : ℝ} (hx : f x ∈ Ioo (-1 : ℝ) 1) (hs : s ∈ Ioo (-1 : ℝ) 1) :
    f (slide e x s) = s := by
  rw [slide_of_mem hx hs, ← he, e.apply_symm_apply]

include he in
/-- Points can be moved continuously along the line as long as those near the ends stay. -/
theorem continuous_slide (hf : Continuous f) {p : Y → X} (hp : Continuous p) {g : Y → ℝ}
    (hg : Continuous g) (hmem : ∀ y, f (p y) ∈ Ioo (-1 : ℝ) 1 → g y ∈ Ioo (-1 : ℝ) 1)
    (hend : ∀ y, f (p y) ∉ Ioo (-1 : ℝ) 1 → ∀ᶠ z in 𝓝 y, g z = f (p z)) :
    Continuous fun y => slide e (p y) (g y) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : f (p y) ∈ Ioo (-1 : ℝ) 1
  · have hO : IsOpen {z | f (p z) ∈ Ioo (-1 : ℝ) 1} := isOpen_Ioo.preimage (hf.comp hp)
    refine ContinuousOn.continuousAt (s := {z | f (p z) ∈ Ioo (-1 : ℝ) 1}) ?_ (hO.mem_nhds hy)
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun z : {z | f (p z) ∈ Ioo (-1 : ℝ) 1} =>
        (e.symm (⟨g z.1, hmem z.1 z.2⟩, (e ⟨p z.1, z.2⟩).2)).1 := by
      refine continuous_subtype_val.comp (e.symm.continuous.comp (Continuous.prodMk
        ((hg.comp continuous_subtype_val).subtype_mk _) (continuous_snd.comp
          (e.continuous.comp ((hp.comp continuous_subtype_val).subtype_mk _)))))
    exact h.congr fun z => (slide_of_mem z.2 (hmem z.1 z.2)).symm
  · exact hp.continuousAt.congr ((hend y hy).mono fun z hz => (hz ▸ slide_self he (p z)).symm)

/-! ### Moving towards a core -/

/-- The point `s` moved by the proportion `μ` towards the nearest point of `[a, b]`. -/
def towards (a b μ s : ℝ) : ℝ :=
  s + μ * (max a (min b s) - s)

variable {a b μ s : ℝ}

/-- At time zero nothing is moved. -/
theorem towards_zero : towards a b 0 s = s := by
  simp [towards]

/-- The points of the core stay where they are. -/
theorem towards_of_mem (hs : s ∈ Icc a b) : towards a b μ s = s := by
  simp [towards, min_eq_right hs.2, max_eq_right hs.1]

/-- The nearest point of the core lies in the core. -/
theorem clamp_mem (hab : a ≤ b) : max a (min b s) ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

/-- A moved point stays in an order-connected set that contains the core. -/
theorem towards_mem {I : Set ℝ} (hI : I.OrdConnected) (hab : a ≤ b) (hc : Icc a b ⊆ I)
    (h0 : 0 ≤ μ) (h1 : μ ≤ 1) (hs : s ∈ I) : towards a b μ s ∈ I := by
  have h := hI.convex hs (hc (clamp_mem (s := s) hab)) (sub_nonneg.2 h1) h0 (sub_add_cancel 1 μ)
  have h' : towards a b μ s = (1 - μ) • s + μ • max a (min b s) := by
    simp only [towards, smul_eq_mul]
    ring
  rwa [h']

/-- A point of the open interval that moves by less than the whole distance stays there. -/
theorem towards_mem_Ioo (hab : a ≤ b) (ha : -1 ≤ a) (hb : b ≤ 1) (h0 : 0 ≤ μ) (h1 : μ < 1)
    (hs : s ∈ Ioo (-1 : ℝ) 1) : towards a b μ s ∈ Ioo (-1 : ℝ) 1 := by
  have hc := clamp_mem (s := s) hab
  have h' : towards a b μ s = (1 - μ) * s + μ * max a (min b s) := by
    simp only [towards]
    ring
  rw [h']
  constructor <;> nlinarith [hc.1, hc.2, hs.1, hs.2]

/-- The segment `[a, b]` is a core of the interval `I` in the larger interval `I'`: moving by the
proportion `μ` towards it brings `I'` into `I`, and it contains a neighbourhood of the end points
`-1` and `1` that lie in `I'`. -/
structure IsCore (I I' : Set ℝ) (a b μ : ℝ) : Prop where
  le : a ≤ b
  subset : Icc a b ⊆ I
  nonneg : 0 ≤ μ
  lt_one : μ < 1
  left : -1 ∈ I' → a = -1 ∧ -1 < b
  right : 1 ∈ I' → b = 1 ∧ a < 1
  mem : ∀ s ∈ I', towards a b μ s ∈ I

/-- An interval open in `[-1, 1]` has a core in a larger one that contains no more of the end
points `-1` and `1`, and not both of them. -/
theorem exists_isCore {I I' : Set ℝ} (hne : I.Nonempty)
    (hopen : ∃ O : Set ℝ, IsOpen O ∧ I = O ∩ Icc (-1 : ℝ) 1) (hI'J : I' ⊆ Icc (-1 : ℝ) 1)
    (hnot : -1 ∈ I' → 1 ∉ I') (hends : ∀ x ∈ I', x = -1 ∨ x = 1 → x ∈ I) :
    ∃ a b μ, IsCore I I' a b μ := by
  obtain ⟨m, hm⟩ := hne
  obtain ⟨O, hO, rfl⟩ := hopen
  have key : ∃ a b, a ≤ b ∧ Icc a b ⊆ O ∩ Icc (-1 : ℝ) 1 ∧ (-1 ∈ I' → a = -1 ∧ -1 < b) ∧
      (1 ∈ I' → b = 1 ∧ a < 1) := by
    by_cases h₀ : -1 ∈ I'
    · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO (-1) (hends _ h₀ (Or.inl rfl)).1
      refine ⟨-1, -1 + min (ε / 2) 1, by linarith [lt_min (half_pos hε) one_pos],
        fun x hx => ⟨hb ?_, hx.1, ?_⟩, fun _ => ⟨rfl, by linarith [lt_min (half_pos hε) one_pos]⟩,
        fun h => (hnot h₀ h).elim⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hx.1, hx.2, min_le_left (ε / 2) 1]
      · linarith [hx.2, min_le_right (ε / 2) 1]
    · by_cases h₁ : 1 ∈ I'
      · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO 1 (hends _ h₁ (Or.inr rfl)).1
        refine ⟨1 - min (ε / 2) 1, 1, by linarith [lt_min (half_pos hε) one_pos],
          fun x hx => ⟨hb ?_, ?_, hx.2⟩, fun h => (h₀ h).elim,
          fun _ => ⟨rfl, by linarith [lt_min (half_pos hε) one_pos]⟩⟩
        · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor <;> linarith [hx.1, hx.2, min_le_left (ε / 2) 1]
        · linarith [hx.1, min_le_right (ε / 2) 1]
      · exact ⟨m, m, le_rfl, by simpa using hm, fun h => (h₀ h).elim, fun h => (h₁ h).elim⟩
  obtain ⟨a, b, hab, hc, hl, hr⟩ := key
  obtain ⟨δ, hδ, hδO⟩ := isCompact_Icc.exists_thickening_subset_open hO
    (hc.trans inter_subset_left)
  have h1 : max 0 (1 - δ / 4) < 1 := max_lt one_pos (by linarith)
  refine ⟨a, b, max 0 (1 - δ / 4), hab, hc, le_max_left _ _, h1, hl, hr,
    fun s hs => ⟨hδO ?_, towards_mem ordConnected_Icc hab (hc.trans inter_subset_right)
      (le_max_left _ _) h1.le (hI'J hs)⟩⟩
  have hs' := hI'J hs
  have hm' := clamp_mem (s := s) hab
  have hm'' := (hc hm').2
  refine Metric.mem_thickening_iff.2 ⟨_, hm', ?_⟩
  have h : towards a b (max 0 (1 - δ / 4)) s - max a (min b s) =
      (1 - max 0 (1 - δ / 4)) * (s - max a (min b s)) := by
    simp only [towards]
    ring
  have h2 : |s - max a (min b s)| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [hs'.1, hs'.2, hm''.1, hm''.2]
  rw [Real.dist_eq, h, abs_mul, abs_of_pos (sub_pos.2 h1)]
  nlinarith [le_max_right 0 (1 - δ / 4), abs_nonneg (s - max a (min b s))]

/-! ### The deformation -/

section Flow

variable {ι : Type*} {κ : Y → ι} {I I' : ι → Set ℝ} {a b μ : ι → ℝ} {p : Y → X}

variable (e) in
/-- The deformation, over a space `Y` with a map `p` to `X`, towards cores that depend on a label
of the points of `Y`. -/
def flow (κ : Y → ι) (a b μ : ι → ℝ) (p : Y → X) (z : unitInterval × Y) : X :=
  slide e (p z.2) (towards (a (κ z.2)) (b (κ z.2)) (z.1 * μ (κ z.2)) (f (p z.2)))

/-- A core of a part of `[-1, 1]` has its ends in `[-1, 1]`. -/
theorem IsCore.mem_Icc {I I' : Set ℝ} {a b μ : ℝ} (h : IsCore I I' a b μ)
    (hI : I ⊆ Icc (-1 : ℝ) 1) : -1 ≤ a ∧ b ≤ 1 :=
  ⟨(hI (h.subset (left_mem_Icc.2 h.le))).1, (hI (h.subset (right_mem_Icc.2 h.le))).2⟩

variable (hcore : ∀ i, IsCore (I i) (I' i) (a i) (b i) (μ i)) (hI : ∀ i, I i ⊆ Icc (-1 : ℝ) 1)
  (hI' : ∀ i, I' i ⊆ Icc (-1 : ℝ) 1) (hmem : ∀ y, f (p y) ∈ I' (κ y))

include he in
omit [TopologicalSpace Y] in
/-- The deformation begins with the given map. -/
theorem flow_zero (y : Y) : flow e κ a b μ p (0, y) = p y := by
  simp only [flow, Set.Icc.coe_zero, zero_mul, towards_zero, slide_self he]

include he hcore hI hI' hmem in
omit [TopologicalSpace Y] in
/-- The level of a point of the deformation. -/
theorem apply_flow (z : unitInterval × Y) : f (flow e κ a b μ p z) =
    towards (a (κ z.2)) (b (κ z.2)) (z.1 * μ (κ z.2)) (f (p z.2)) := by
  obtain ⟨t, y⟩ := z
  have h := hcore (κ y)
  by_cases hy : f (p y) ∈ Ioo (-1 : ℝ) 1
  · exact apply_slide he hy (towards_mem_Ioo h.le (h.mem_Icc (hI _)).1 (h.mem_Icc (hI _)).2
      (mul_nonneg t.2.1 h.nonneg) ((mul_le_of_le_one_left h.nonneg t.2.2).trans_lt h.lt_one) hy)
  · refine (congrArg f (slide_of_notMem hy)).trans (towards_of_mem ?_).symm
    have hy' := hI' _ (hmem y)
    rcases hy'.1.eq_or_lt with h₁ | h₁
    · obtain ⟨ha, hb⟩ := h.left (h₁ ▸ hmem y)
      exact ⟨(ha.trans h₁).le, h₁ ▸ hb.le⟩
    · have h₂ : f (p y) = 1 := hy'.2.eq_or_lt.resolve_right fun h₂ => hy ⟨h₁, h₂⟩
      obtain ⟨hb, ha⟩ := h.right (h₂ ▸ hmem y)
      exact ⟨h₂ ▸ ha.le, (h₂.trans hb.symm).le⟩

include he hcore hI hI' hmem in
/-- The deformation is continuous in time and point. -/
theorem continuous_flow (hf : Continuous f) (hp : Continuous p) (hκ : IsLocallyConstant κ) :
    Continuous (flow e κ a b μ p) := by
  have hc : ∀ c : ι → ℝ, Continuous fun z : unitInterval × Y => c (κ z.2) := fun c =>
    (hκ.comp c).continuous.comp continuous_snd
  have hl : Continuous fun z : unitInterval × Y => f (p z.2) := hf.comp (hp.comp continuous_snd)
  refine continuous_slide he hf (hp.comp continuous_snd) (hl.add (((continuous_subtype_val.comp
    continuous_fst).mul (hc μ)).mul (((hc a).max ((hc b).min hl)).sub hl))) (fun z hz => ?_)
    fun z hz => ?_
  · have h := hcore (κ z.2)
    exact towards_mem_Ioo h.le (h.mem_Icc (hI _)).1 (h.mem_Icc (hI _)).2
      (mul_nonneg z.1.2.1 h.nonneg) ((mul_le_of_le_one_left h.nonneg z.1.2.2).trans_lt h.lt_one) hz
  · have h := hcore (κ z.2)
    have hz' := hI' _ (hmem z.2)
    have hev : ∀ᶠ w : unitInterval × Y in 𝓝 z, κ w.2 = κ z.2 :=
      continuous_snd.continuousAt.eventually (hκ.eventually_eq z.2)
    have key : ∀ᶠ w : unitInterval × Y in 𝓝 z, f (p w.2) ∈ Icc (a (κ z.2)) (b (κ z.2)) := by
      rcases hz'.1.eq_or_lt with h₁ | h₁
      · obtain ⟨ha, hb⟩ := h.left (h₁ ▸ hmem z.2)
        filter_upwards [hl.continuousAt.eventually (gt_mem_nhds (h₁ ▸ hb))] with w hw
        exact ⟨ha ▸ (hI' _ (hmem w.2)).1, hw.le⟩
      · have h₂ : f (p z.2) = 1 := hz'.2.eq_or_lt.resolve_right fun h₂ => hz ⟨h₁, h₂⟩
        obtain ⟨hb, ha⟩ := h.right (h₂ ▸ hmem z.2)
        filter_upwards [hl.continuousAt.eventually (lt_mem_nhds (h₂ ▸ ha))] with w hw
        exact ⟨hw.le, hb ▸ (hI' _ (hmem w.2)).2⟩
    filter_upwards [hev, key] with w hw hw'
    rw [← hw] at hw'
    exact towards_of_mem hw'

include he hcore hI hI' hmem in
omit [TopologicalSpace Y] in
/-- At the end of the deformation the points lie in the smaller intervals. -/
theorem apply_flow_one_mem (y : Y) : f (flow e κ a b μ p (1, y)) ∈ I (κ y) := by
  rw [apply_flow he hcore hI hI' hmem, Set.Icc.coe_one, one_mul]
  exact (hcore _).mem _ (hmem y)

include he hcore hI hI' hmem in
omit [TopologicalSpace Y] in
/-- The deformation preserves order-connected sets that contain the core. -/
theorem apply_flow_mem (t : unitInterval) (y : Y) {K : Set ℝ} (hK : K.OrdConnected)
    (hIK : I (κ y) ⊆ K) (hy : f (p y) ∈ K) : f (flow e κ a b μ p (t, y)) ∈ K := by
  have h := hcore (κ y)
  rw [apply_flow he hcore hI hI' hmem]
  exact towards_mem hK h.le (h.subset.trans hIK) (mul_nonneg t.2.1 h.nonneg)
    ((mul_le_of_le_one_left h.nonneg t.2.2).trans h.lt_one.le) hy

end Flow

/-- A subspace into which the whole space can be pushed, staying in it once there, is homotopy
equivalent to the space by its inclusion. -/
theorem exists_homotopyEquiv {A : Type*} [TopologicalSpace A] {j : C(A, Y)} (hj : IsEmbedding j)
    (H : C(unitInterval × Y, Y)) (h₀ : ∀ y, H (0, y) = y) (h₁ : ∀ y, H (1, y) ∈ range j)
    (h : ∀ t x, H (t, j x) ∈ range j) :
    ∃ E : ContinuousMap.HomotopyEquiv A Y, E.toFun = j := by
  choose r hr using h₁
  choose k hk using h
  have hrc : Continuous r := hj.continuous_iff.2 <| by
    have : j ∘ r = fun y => H (1, y) := funext hr
    rw [this]
    fun_prop
  have hkc : Continuous fun z : unitInterval × A => k z.1 z.2 := hj.continuous_iff.2 <| by
    have : (j ∘ fun z : unitInterval × A => k z.1 z.2) = fun z => H (z.1, j z.2) :=
      funext fun z => hk z.1 z.2
    rw [this]
    fun_prop
  refine ⟨⟨j, ⟨r, hrc⟩, ⟨ContinuousMap.Homotopy.symm ⟨⟨_, hkc⟩, fun x => ?_, fun x => ?_⟩⟩,
    ⟨ContinuousMap.Homotopy.symm ⟨H, h₀, fun y => (hr y).symm⟩⟩⟩, rfl⟩
  · exact hj.injective ((hk 0 x).trans (h₀ _))
  · exact hj.injective ((hk 1 x).trans (hr _).symm)

open FactorizationHomology.IntervalOp

variable (hf : Continuous f)

include he hf in
/-- The part of the space over a disc-like open subset of `[-1, 1]` is homotopy equivalent to the
part over a larger one, by the inclusion, when the inclusion of the two subsets is an isotopy
equivalence. -/
theorem exists_homotopyEquiv_of_isIsotopyEquivalence {V V' : Set ℝ}
    (h : IsIsotopyEquivalence (Icc (-1 : ℝ) 1) V V') :
    ∃ E : ContinuousMap.HomotopyEquiv (f ⁻¹' V) (f ⁻¹' V'),
      E.toFun = ⟨inclusion (preimage_mono h.subset), continuous_inclusion _⟩ := by
  have hsub := h.subset
  obtain ⟨k, I, I', hI, hd, rfl, rfl⟩ := h
  have hcore : ∀ i, ∃ a b μ, IsCore (I i) (I' i) a b μ := fun i => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hI i
    refine exists_isCore h₁.2.1 h₁.2.2.2.1 h₂.1 (fun h h' => h₂.2.2.2.2
      (subset_antisymm h₂.1 (h₂.2.2.1.out h h') ▸ isCompact_Icc)) fun x hx hx' => h₄ x hx ?_
    rcases hx' with rfl | rfl
    · exact Or.inl (isLeast_Icc (by norm_num))
    · exact Or.inr (isGreatest_Icc (by norm_num))
  choose a b μ hcore using hcore
  choose κ hκ using fun y : f ⁻¹' ⋃ i, I' i => mem_iUnion.1 y.2
  have hκ' : IsLocallyConstant κ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_
    obtain ⟨O, hO, hOI⟩ := (hI (κ y)).2.1.2.2.2.1
    have hy : f y.1 ∈ O := (hOI.subset (hκ y)).1
    filter_upwards [(hf.comp continuous_subtype_val).continuousAt.eventually (hO.mem_nhds hy)]
      with z hz
    by_contra hne
    exact disjoint_left.1 (hd hne) (hκ z) (hOI.symm.subset ⟨hz, (hI _).2.1.1 (hκ z)⟩)
  have hJ : ∀ i, I i ⊆ Icc (-1 : ℝ) 1 := fun i => (hI i).1.1
  have hJ' : ∀ i, I' i ⊆ Icc (-1 : ℝ) 1 := fun i => (hI i).2.1.1
  have hmem : ∀ t (y : f ⁻¹' ⋃ i, I' i), f (flow e κ a b μ Subtype.val (t, y)) ∈ I' (κ y) :=
    fun t y => apply_flow_mem he hcore hJ hJ' hκ t y (hI _).2.1.2.2.1 (hI _).2.2.1 (hκ y)
  refine exists_homotopyEquiv (j := ⟨inclusion (preimage_mono hsub), continuous_inclusion _⟩)
    (IsEmbedding.inclusion (preimage_mono hsub)) ⟨fun z => ⟨flow e κ a b μ Subtype.val z,
      mem_iUnion.2 ⟨_, hmem z.1 z.2⟩⟩, (continuous_flow he hcore hJ hJ' hκ hf
        continuous_subtype_val hκ').subtype_mk _⟩
    (fun y => Subtype.ext (flow_zero he y)) (fun y => ⟨⟨_, mem_iUnion.2
      ⟨_, apply_flow_one_mem he hcore hJ hJ' hκ y⟩⟩, rfl⟩) fun t y => ⟨⟨_, mem_iUnion.2 ⟨_,
        apply_flow_mem he hcore hJ hJ' hκ t _ (hI _).1.2.2.1 subset_rfl ?_⟩⟩, rfl⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 y.2
  have h : κ (inclusion (preimage_mono hsub) y) = i := by
    by_contra hne
    exact disjoint_left.1 (hd hne) (hκ _) ((hI i).2.2.1 hi)
  exact h ▸ hi

end FurtherNotions.CollarDeformation
