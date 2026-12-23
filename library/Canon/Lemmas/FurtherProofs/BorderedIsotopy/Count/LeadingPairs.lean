/-
The pairs of generators born with a finger.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.CountBoundary
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Count.OrderLower

/-!
# Pairs of generators

The two crossings of a finger lie on one β-circle and on one α-curve.  So a generator passes through
at most one of them and can be moved to the other, and those that pass through neither are the
generators of the diagram below.

## Main definitions

* `BorderedFloer.Isotopy.BirthDisc.IsFinger.pairs`: the generators and the pairs.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

/-- A connected set covered by closed sets that do not meet in it lies in one of them. -/
theorem subset_of_isPreconnected {X ι : Type*} [TopologicalSpace X] [Finite ι] {C : ι → Set X}
    (hC : ∀ i, IsClosed (C i)) {L : Set X} (hL : IsPreconnected L) (hsub : L ⊆ ⋃ i, C i)
    (hdis : ∀ i j, i ≠ j → ∀ x ∈ L, x ∈ C i → x ∉ C j) (i : ι) {a : X} (ha : a ∈ L) (h : a ∈ C i) :
    L ⊆ C i := by
  have hclosed : IsClosed (⋃ j ∈ {j | j ≠ i}, C j) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hC j
  have hcov : L ⊆ C i ∪ ⋃ j ∈ {j | j ≠ i}, C j := fun x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hx)
    by_cases e : j = i
    · exact .inl (e ▸ hj)
    · exact .inr (mem_biUnion e hj)
  have hempty : L ∩ (C i ∩ ⋃ j ∈ {j | j ≠ i}, C j) = ∅ := eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx.2.2
    exact hdis i j (Ne.symm hj) x hx.1 hx.2.1 hxj
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hL _ _ (hC i) hclosed hcov hempty with
    h' | h'
  · exact h'
  · obtain ⟨j, hj, haj⟩ := mem_iUnion₂.1 (h' ha)
    exact absurd haj (hdis i j (Ne.symm hj) a ha h)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {D : BirthDisc H}

namespace BirthDisc

/-- The β-circles cross the line over the two crossings. -/
theorem IsFinger.profile_eq_one_iff (hD : D.IsFinger) {x : ℝ} :
    D.profile x = 1 ↔ x = 1 ∨ x = -1 := by
  rw [← sq_eq_one_iff]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · linarith [hD.profile_eq x (by linarith)]
    · linarith [hD.profile_lt x h1]
  · intro h
    rw [hD.profile_eq x (by linarith), h]
    norm_num

/-- The crossings in the disc. -/
theorem IsFinger.mem_curves_iff (hD : D.IsFinger) {a : H.Surface} (ha : a ∈ D.chart.source) :
    a ∈ H.alphaSet ∩ H.betaSet ↔ a = D.corner 1 ∨ a = D.corner (-1) := by
  have key : ∀ s : ℝ, a = D.corner s ↔ (D.chart a).re = s ∧ (D.chart a).im = 1 := fun s => by
    constructor
    · rintro rfl
      rw [corner, D.chart.right_inv (D.mem_target _)]
      simp
    · rintro ⟨h1, h2⟩
      rw [corner, ← D.chart.left_inv ha]
      congr 1
      exact Complex.ext (by simp [h1]) (by simp [h2])
  rw [mem_inter_iff, D.mem_alphaSet_iff a ha, D.mem_betaSet_iff a ha, key, key]
  have h1 : (1 : ℝ) = D.profile (D.chart a).re ↔ (D.chart a).re = 1 ∨ (D.chart a).re = -1 :=
    eq_comm.trans hD.profile_eq_one_iff
  constructor
  · rintro ⟨h2, h3⟩
    exact (h1.1 (h2 ▸ h3)).imp (fun h => ⟨h, h2⟩) fun h => ⟨h, h2⟩
  · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
    exacts [⟨h3, h3.trans (h1.2 (.inl h2))⟩, ⟨h3, h3.trans (h1.2 (.inr h2))⟩]

/-- **Both crossings lie on the same curves.** -/
theorem IsFinger.corner_mem_iff (hD : D.IsFinger) :
    (∀ j, D.corner 1 ∈ range (H.beta j) ↔ D.corner (-1) ∈ range (H.beta j)) ∧
      ∀ i, D.corner 1 ∈ range (DomainFiniteness.alphaCurve H i) ↔
        D.corner (-1) ∈ range (DomainFiniteness.alphaCurve H i) := by
  have hβ : IsPreconnected (range fun x : ℝ => D.chart.symm (x + D.profile x * Complex.I)) :=
    isPreconnected_range (D.continuous_symm.comp (Complex.continuous_ofReal.add
      ((Complex.continuous_ofReal.comp D.contDiff_profile.continuous).mul continuous_const)))
  have hα : IsPreconnected (range fun x : ℝ => D.chart.symm (x + Complex.I)) :=
    isPreconnected_range (D.continuous_symm.comp (Complex.continuous_ofReal.add continuous_const))
  have hne : ∀ a ∈ range fun x : ℝ => D.chart.symm (x + Complex.I), a ≠ H.puncture := by
    rintro _ ⟨x, rfl⟩ h
    exact D.puncture_notMem (h ▸ D.chart.map_target (D.mem_target _))
  have hmem : ∀ s : ℝ, s = 1 ∨ s = -1 →
      D.corner s ∈ range fun x : ℝ => D.chart.symm (x + D.profile x * Complex.I) := fun s hs =>
    ⟨s, by simp [hD.profile_eq_one_iff.2 hs, corner]⟩
  have h1 := subset_of_isPreconnected (C := fun j => range (H.beta j))
    (fun j => (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed) hβ
    (by
      rintro _ ⟨x, rfl⟩
      exact (D.symm_mem_betaSet_iff _).2 (by simp))
    (fun i j hij x _ hi hj => disjoint_left.1 (H.circle_spec.2.2.1 hij) hi hj)
  have h2 := subset_of_isPreconnected (C := fun i => range (DomainFiniteness.alphaCurve H i))
    (fun i => (isCompact_range (DomainFiniteness.alphaCurve_spec H i).1.continuous).isClosed) hα
    (fun a ha => by
      obtain ⟨i, s, hs⟩ := DomainFiniteness.exists_alphaCurve H (p := a) (by
        obtain ⟨x, rfl⟩ := ha
        exact (D.symm_mem_alphaSet_iff _).2 (by simp)) (hne a ha)
      exact mem_iUnion.2 ⟨i, s, hs⟩)
    (fun i j hij a ha hi hj => hij (DomainFiniteness.eq_of_mem_range_alphaCurve H (hne a ha) hi hj))
  exact ⟨fun j => ⟨fun h => h1 j (hmem _ (.inl rfl)) h (hmem _ (.inr rfl)),
    fun h => h1 j (hmem _ (.inr rfl)) h (hmem _ (.inl rfl))⟩,
    fun i => ⟨fun h => h2 i ⟨_, rfl⟩ h ⟨_, rfl⟩, fun h => h2 i ⟨_, rfl⟩ h ⟨_, rfl⟩⟩⟩

open Classical in
variable (D) in
/-- The generator moved from one crossing to the other. -/
def swapSet (x : Set H.Surface) : Set H.Surface :=
  Equiv.swap (D.corner 1) (D.corner (-1)) '' x

/-- Moving twice does nothing. -/
theorem swapSet_swapSet (x : Set H.Surface) : D.swapSet (D.swapSet x) = x := by
  classical
  rw [swapSet, swapSet, image_image]
  convert image_id x with a
  exact Equiv.swap_apply_self _ _ a

/-- The moved generator is a generator. -/
theorem IsFinger.isGenerator_swapSet (hD : D.IsFinger) {x : Set H.Surface} (hx : H.IsGenerator x) :
    H.IsGenerator (D.swapSet x) := by
  classical
  set π := Equiv.swap (D.corner 1) (D.corner (-1))
  obtain ⟨h1, h2⟩ := hD.corner_mem_iff
  have hS : ∀ {S : Set H.Surface}, (D.corner 1 ∈ S ↔ D.corner (-1) ∈ S) → ∀ a, π a ∈ S ↔ a ∈ S := by
    intro S hS a
    by_cases ha : a = D.corner 1
    · rw [ha, Equiv.swap_apply_left, hS]
    by_cases ha' : a = D.corner (-1)
    · rw [ha', Equiv.swap_apply_right, hS]
    · rw [Equiv.swap_apply_of_ne_of_ne ha ha']
  have hu : ∀ {S : Set H.Surface}, (D.corner 1 ∈ S ↔ D.corner (-1) ∈ S) →
      (∃! a, a ∈ x ∧ a ∈ S) → ∃! a, a ∈ π '' x ∧ a ∈ S := fun hS' h => by
    rw [π.bijective.existsUnique_iff]
    simpa only [π.injective.mem_set_image, hS hS'] using h
  have hc : ∀ s : ℝ, D.corner s ∈ D.chart.source := fun s => D.chart.map_target (D.mem_target _)
  have h0 : (D.corner 1 ∈ (H.alphaSet \ {H.puncture}) ∩ H.betaSet ↔
      D.corner (-1) ∈ (H.alphaSet \ {H.puncture}) ∩ H.betaSet) := by
    have h3 := (hD.mem_curves_iff (hc 1)).2 (.inl rfl)
    have h4 := (hD.mem_curves_iff (hc (-1))).2 (.inr rfl)
    exact iff_of_true ⟨⟨h3.1, fun h => D.puncture_notMem (h ▸ hc 1)⟩, h3.2⟩
      ⟨⟨h4.1, fun h => D.puncture_notMem (h ▸ hc (-1))⟩, h4.2⟩
  refine ⟨?_, fun j => hu (h1 j) (hx.2.1 j), fun i => hu (h2 (.inl i)) (hx.2.2.1 i), fun i => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact (hS h0 a).2 (hx.1 ha)
  · rintro _ ⟨⟨a, ha, rfl⟩, ha'⟩ _ ⟨⟨b, hb, rfl⟩, hb'⟩
    exact congrArg π (hx.2.2.2 i ⟨ha, (hS (h2 (.inr i)) a).1 ha'⟩ ⟨hb, (hS (h2 (.inr i)) b).1 hb'⟩)

/-- The crossings of the finger lie in its disc. -/
theorem corner_mem_disc {s : ℝ} (hs : s = 1 ∨ s = -1) : D.corner s ∈ D.disc := by
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · rcases hs with rfl | rfl <;> simpa using D.one_lt_size.le
  · simpa using D.one_lt_size.le

/-- The moved set passes through the other crossing. -/
theorem corner_mem_swapSet_iff {x : Set H.Surface} :
    (D.corner 1 ∈ D.swapSet x ↔ D.corner (-1) ∈ x) ∧
      (D.corner (-1) ∈ D.swapSet x ↔ D.corner 1 ∈ x) := by
  classical
  have h := fun a => (Equiv.swap (D.corner 1) (D.corner (-1))).injective.mem_set_image
    (s := x) (a := a)
  have h1 := h (D.corner (-1))
  have h2 := h (D.corner 1)
  rw [Equiv.swap_apply_right] at h1
  rw [Equiv.swap_apply_left] at h2
  exact ⟨h1, h2⟩

/-- Other points are not moved. -/
theorem mem_swapSet_iff {x : Set H.Surface} {a : H.Surface} (h : a ≠ D.corner 1)
    (h' : a ≠ D.corner (-1)) : a ∈ D.swapSet x ↔ a ∈ x := by
  classical
  have e := (Equiv.swap (D.corner 1) (D.corner (-1))).injective.mem_set_image (s := x) (a := a)
  rwa [Equiv.swap_apply_of_ne_of_ne h h'] at e

/-- No generator passes through both crossings. -/
theorem IsFinger.corner_notMem (hD : D.IsFinger) {x : Set H.Surface} (hx : H.IsGenerator x)
    (h : D.corner 1 ∈ x) : D.corner (-1) ∉ x := fun h' => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hx.1 h).2
  have e := (hx.2.1 j).unique ⟨h, hj⟩ ⟨h', (hD.corner_mem_iff.1 j).1 hj⟩
  have e' := congrArg Complex.re (D.chart.symm.injOn (D.mem_target _) (D.mem_target _) e)
  norm_num at e'

variable (D) in
/-- The generators through the second crossing. -/
def PairIndex : Type := {x : H.Generator // D.corner 1 ∈ x.1}

/-- A generator of the diagram below passes through no crossing of the finger. -/
theorem corner_notMem_ofLower (x : D.twisted.lower.Generator) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    D.corner s ∉ (TwistedDiagram.ofLower x).1 := fun h =>
  disjoint_left.1 (TwistedDiagram.isGenerator_lower_iff.1 x.2).2 h (corner_mem_disc hs)

/-- The generators of the diagram below and the two of each pair as generators. -/
def IsFinger.unpair (hD : D.IsFinger) :
    (D.twisted.lower.Generator ⊕ D.PairIndex) ⊕ D.PairIndex → H.Generator :=
  Sum.elim (Sum.elim TwistedDiagram.ofLower Subtype.val) fun x =>
    ⟨D.swapSet x.1.1, hD.isGenerator_swapSet x.1.2⟩

/-- These are all generators, each once. -/
theorem IsFinger.bijective_unpair (hD : D.IsFinger) : Function.Bijective hD.unpair := by
  have h1 : ∀ x : D.PairIndex, D.corner (-1) ∈ D.swapSet x.1.1 := fun x =>
    corner_mem_swapSet_iff.2.2 x.2
  have hc : ∀ {s t}, hD.unpair s = hD.unpair t → ∀ p, p ∈ (hD.unpair s).1 → p ∈ (hD.unpair t).1 :=
    fun h p => by rw [h]; exact id
  refine ⟨?_, fun x => ?_⟩
  · rintro ((x | x) | x) ((y | y) | y) h
    · rw [TwistedDiagram.ofLower_injective h]
    · exact absurd (hc h.symm _ y.2) (corner_notMem_ofLower x (.inl rfl))
    · exact absurd (hc h.symm _ (h1 y)) (corner_notMem_ofLower x (.inr rfl))
    · exact absurd (hc h _ x.2) (corner_notMem_ofLower y (.inl rfl))
    · rw [show x = y from Subtype.ext h]
    · exact absurd (hc h.symm _ (h1 y)) (hD.corner_notMem x.1.2 x.2)
    · exact absurd (hc h _ (h1 x)) (corner_notMem_ofLower y (.inr rfl))
    · exact absurd (hc h _ (h1 x)) (hD.corner_notMem y.1.2 y.2)
    · have h2 : D.swapSet (D.swapSet x.1.1) = D.swapSet (D.swapSet y.1.1) :=
        congrArg D.swapSet (congrArg Subtype.val h)
      rw [swapSet_swapSet, swapSet_swapSet] at h2
      rw [show x = y from Subtype.ext (Subtype.ext h2)]
  · by_cases hx : D.corner 1 ∈ x.1
    · exact ⟨.inl (.inr ⟨x, hx⟩), rfl⟩
    by_cases hx' : D.corner (-1) ∈ x.1
    · exact ⟨.inr ⟨⟨D.swapSet x.1, hD.isGenerator_swapSet x.2⟩, corner_mem_swapSet_iff.1.2 hx'⟩,
        Subtype.ext (swapSet_swapSet _)⟩
    · refine ⟨.inl (.inl ⟨x.1, TwistedDiagram.isGenerator_lower_iff.2 ⟨x.2,
        disjoint_left.2 fun a ha had => ?_⟩⟩), rfl⟩
      rcases (hD.mem_curves_iff (D.disc_subset had)).1 ⟨(x.2.1 ha).1.1, (x.2.1 ha).2⟩ with rfl | rfl
      exacts [hx ha, hx' ha]

/-- **The generators of a birth**: those of the diagram below, and pairs. -/
def IsFinger.pairs (hD : D.IsFinger) :
    H.Generator ≃ (D.twisted.lower.Generator ⊕ D.PairIndex) ⊕ D.PairIndex :=
  (Equiv.ofBijective _ hD.bijective_unpair).symm

end BirthDisc

end BorderedFloer.Isotopy
