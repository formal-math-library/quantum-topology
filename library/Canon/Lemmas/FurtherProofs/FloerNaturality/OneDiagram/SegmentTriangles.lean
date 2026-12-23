/-
What the families over the triangle of given paths determine does not depend on the marked points,
the open set and the metric.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.ShrunkData
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.SegmentTaming

/-!
# Families over the triangle and the data

A family over the triangle whose paths at the vertices are nearly symmetric for two metrics, and
which is nearly symmetric for one metric between them, is nearly symmetric for the metrics near it:
off the ends only a compact part of the triangle is left.  So whatever the families for each choice
of marked points, open set and metric determine is the same for all choices.

## Main results

* `FurtherProofs.FloerNaturality.eventually_isTriangleFamily_segment`: families stay families.
* `FurtherProofs.FloerNaturality.eq_of_segment`: what is determined at each parameter of a segment
  and persists is constant.
* `FurtherProofs.FloerNaturality.IsTriangleData`: the data for three given paths.
* `FurtherProofs.FloerNaturality.eq_of_isTriangleFamily`: independence of the data.
-/

noncomputable section

open Bundle Set Filter Function HeegaardFloer FloerAnalysis Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

/-- What is determined at each parameter of the unit interval and persists near it is constant. -/
theorem eq_of_segment {M : Type*} {P : Icc (0 : ℝ) 1 → M → Prop} (hex : ∀ u, ∃ m, P u m)
    (huniq : ∀ u m m', P u m → P u m' → m = m') (hopen : ∀ u m, P u m → ∀ᶠ u' in 𝓝 u, P u' m)
    {m m' : M} {u u' : Icc (0 : ℝ) 1} (h : P u m) (h' : P u' m') : m = m' := by
  choose f hf using hex
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun u =>
    (hopen u _ (hf u)).mono fun u' hu' => huniq u' _ _ (hf u') hu'
  rw [huniq u _ _ h (hf u), huniq u' _ _ h' (hf u')]
  exact hloc.apply_eq_of_preconnectedSpace u u'

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} {B B' : Set S} {V V' : Set (SymmetricProductSpace S d)}
  {g g' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {T T' : ℝ} {F F' : ℂ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- **A family over the triangle is one for all nearby metrics**, when its paths at the vertices
are nearly symmetric for both ends of the segment. -/
theorem eventually_isTriangleFamily_segment [CompactSpace S] (hg : IsInvariantI g)
    (hg' : IsInvariantI g') (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab)
    (hab' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g' Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc)
    (hbc' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g' Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac)
    (hac' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g' Jac) {u₀ : Icc (0 : ℝ) 1}
    (hF : IsTriangleFamily a b c B V (segmentMetric g g' u₀) Jab Jbc Jac T F) :
    ∀ᶠ u in 𝓝 u₀, IsTriangleFamily a b c B V (segmentMetric g g' u) Jab Jbc Jac T F := by
  set C : Set ℂ := Metric.closedBall (0 : ℂ) 1 \
    (incomingEnd T ∪ (Complex.I * ·) ⁻¹' incomingEnd T ∪ outgoingEnd T) with hC
  have hCs : C ⊆ puncturedTriangle := sdiff_ends_subset T
  have h0 : (0 : ℂ) ∈ puncturedTriangle := ⟨by simp, by simp [eq_comm]⟩
  obtain ⟨-, -, hVo, hdiag, -⟩ := (hF.2.1 0 h0).1.1
  filter_upwards [eventually_forall_isNearlySymmetricPathFor_segment hVo hdiag hg hg'
    (isCompact_sdiff_ends T) (hF.1.continuousOn.mono (prod_mono hCs subset_rfl))
    fun z hz => (hF.2.1 z (hCs hz)).1.2] with u hu
  have hI := isInvariantI_segmentMetric hg hg' u
  refine ⟨hF.1, fun z hz => ?_, hF.2.2⟩
  have hn : IsNearlySymmetricPathFor SymmetricProductSpace.mk V (segmentMetric g g' u)
      fun _ => F z := by
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
    have hne : z ≠ -Complex.I ∧ z ≠ -1 ∧ z ≠ Complex.I := by simpa using hz.2
    by_cases hzC : z ∈ C
    · exact hu z hzC
    simp only [hC, Set.mem_sdiff, hz.1, true_and, not_not, mem_union, mem_preimage] at hzC
    rcases hzC with (h | h) | h
    · rw [hF.2.2.1 z hz h]
      exact isNearlySymmetricPathFor_const (isNearlySymmetricPathFor_segment hab hab' u)
        (stripCoordinate_mem_Icc_of_norm_le hz' hne.1 hne.2.2)
    · rw [hF.2.2.2.1 z hz h]
      refine isNearlySymmetricPathFor_const (isNearlySymmetricPathFor_segment hbc hbc' u)
        (stripCoordinate_mem_Icc_of_norm_le (by simpa using hz') (fun e => hne.2.1 ?_) fun e => ?_)
      · exact mul_left_cancel₀ Complex.I_ne_zero (by simpa using e)
      · rw [e, incomingEnd, mem_ofPred_eq, Complex.I_mul_I, add_neg_cancel, norm_zero] at h
        exact absurd h (by positivity : (0 : ℝ) ≤ _).not_gt
    · rw [hF.2.2.2.2 z hz h]
      exact isNearlySymmetricPathFor_const (isNearlySymmetricPathFor_segment hac hac' u)
        (stripCoordinate_mem_Icc_of_norm_le hz' hne.1 hne.2.2)
  obtain ⟨⟨⟨hf1, hd1, ho1, hi1, hb1, ht1, -⟩, -⟩, ⟨hf2, hd2, ho2, hi2, hb2, ht2, -⟩, -⟩ :=
    hF.2.1 z hz
  exact ⟨⟨⟨hf1, hd1, ho1, hi1, hb1, ht1, hI⟩, hn⟩, ⟨hf2, hd2, ho2, hi2, hb2, ht2, hI⟩, hn⟩

/-- The marked points, the open set and the metric are data for three families of curves, and the
three paths are nearly symmetric for them. -/
structure IsTriangleData (a b c : Fin d → Set S) (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) (B : Set S)
    (V : Set (SymmetricProductSpace S d))
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) : Prop where
  left : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g
  right : IsNearlySymmetric.Data SymmetricProductSpace.mk b c B V g
  ab : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jab
  bc : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jbc
  ac : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Jac

/-- The unions of the marked points and of the open sets of two data, with a Hermitian metric, are
data. -/
theorem isNearlySymmetricData_union (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g)
    (h' : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B' V' g')
    {g'' : ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g'') :
    IsNearlySymmetric.Data SymmetricProductSpace.mk a b (B ∪ B') (V ∪ V') g'' := by
  obtain ⟨hf, hd, ho, hi, hb, ht, -⟩ := h
  obtain ⟨hf', hd', ho', -, hb', ht', -⟩ := h'
  refine ⟨hf.union hf', disjoint_union_left.2 ⟨hd, hd'⟩, ho.union ho', hi.trans subset_union_left,
    ?_, disjoint_union_left.2 ⟨ht, ht'⟩, hg⟩
  rintro _ ⟨p, ⟨k, hk | hk⟩, rfl⟩
  exacts [Or.inl (hb ⟨p, ⟨k, hk⟩, rfl⟩), Or.inr (hb' ⟨p, ⟨k, hk⟩, rfl⟩)]

/-- A path that is nearly symmetric for two open sets and metrics is so for the union and the
metrics between them. -/
theorem isNearlySymmetricPathFor_union_segment
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    (h : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (h' : IsNearlySymmetricPathFor SymmetricProductSpace.mk V' g' J) (u : Icc (0 : ℝ) 1) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk (V ∪ V') (segmentMetric g g' u) J :=
  have hI := fun s hs x (hx : x ∈ V ∪ V') => hx.elim (h.2.1 s hs x) (h'.2.1 s hs x)
  isNearlySymmetricPathFor_segment
    ⟨h.1, hI, fun s hs p hp => h.2.2 s hs p fun hV => hp (Or.inl hV)⟩
    ⟨h.1, hI, fun s hs p hp => h'.2.2 s hs p fun hV => hp (Or.inr hV)⟩ u

/-- The data between two data. -/
theorem IsTriangleData.segment (h : IsTriangleData a b c Jab Jbc Jac B V g)
    (h' : IsTriangleData a b c Jab Jbc Jac B' V' g') (u : Icc (0 : ℝ) 1) :
    IsTriangleData a b c Jab Jbc Jac (B ∪ B') (V ∪ V') (segmentMetric g g' u) where
  left := isNearlySymmetricData_union h.left h'.left
    (isInvariantI_segmentMetric h.left.2.2.2.2.2.2 h'.left.2.2.2.2.2.2 u)
  right := isNearlySymmetricData_union h.right h'.right
    (isInvariantI_segmentMetric h.left.2.2.2.2.2.2 h'.left.2.2.2.2.2.2 u)
  ab := isNearlySymmetricPathFor_union_segment h.ab h'.ab u
  bc := isNearlySymmetricPathFor_union_segment h.bc h'.bc u
  ac := isNearlySymmetricPathFor_union_segment h.ac h'.ac u

/-- A family over the triangle is one for fewer marked points and a smaller open set. -/
theorem isTriangleFamily_of_subset (h : IsTriangleData a b c Jab Jbc Jac B V g) (hV : V ⊆ V')
    (hF : IsTriangleFamily a b c B' V' g Jab Jbc Jac T F) :
    IsTriangleFamily a b c B V g Jab Jbc Jac T F := by
  have hdiag := h.left.2.2.2.1
  exact ⟨hF.1, fun z hz =>
    ⟨⟨h.left, FarFloer.Sutured.isNearlySymmetricPathFor_mono hdiag hV (hF.2.1 z hz).1.2⟩, h.right,
      FarFloer.Sutured.isNearlySymmetricPathFor_mono hdiag hV (hF.2.1 z hz).1.2⟩, hF.2.2⟩

/-- **Independence of the data.**  Let `R` be a condition on the marked points and the open set
that passes to unions.  If for all data with `R` the families over the triangle with three given
paths determine something, it is the same for all data. -/
theorem eq_of_isTriangleFamily [CompactSpace S] {M : Type*}
    {Q : (ℂ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → M → Prop}
    {R : Set S → Set (SymmetricProductSpace S d) → Prop}
    (hR : ∀ B V B' V', R B V → R B' V' → R (B ∪ B') (V ∪ V'))
    (hex : ∀ B V g, IsTriangleData a b c Jab Jbc Jac B V g → R B V →
      ∃ T F m, IsTriangleFamily a b c B V g Jab Jbc Jac T F ∧ Q F m)
    (huniq : ∀ B V g, IsTriangleData a b c Jab Jbc Jac B V g → R B V → ∀ T F m T' F' m',
      IsTriangleFamily a b c B V g Jab Jbc Jac T F → Q F m →
      IsTriangleFamily a b c B V g Jab Jbc Jac T' F' → Q F' m' → m = m')
    (h : IsTriangleData a b c Jab Jbc Jac B V g) (hBV : R B V)
    (h' : IsTriangleData a b c Jab Jbc Jac B' V' g') (hBV' : R B' V') {m m' : M}
    (hF : IsTriangleFamily a b c B V g Jab Jbc Jac T F) (hm : Q F m)
    (hF' : IsTriangleFamily a b c B' V' g' Jab Jbc Jac T' F') (hm' : Q F' m') : m = m' := by
  have hu := h.segment h'
  have hRu := hR _ _ _ _ hBV hBV'
  obtain ⟨T₀, F₀, m₀, hF₀, hm₀⟩ := hex _ _ _ (hu ⟨0, left_mem_Icc.2 zero_le_one⟩) hRu
  obtain ⟨T₁, F₁, m₁, hF₁, hm₁⟩ := hex _ _ _ (hu ⟨1, right_mem_Icc.2 zero_le_one⟩) hRu
  have hseg : m₀ = m₁ := by
    refine eq_of_segment (P := fun u m => ∃ T F, IsTriangleFamily a b c (B ∪ B') (V ∪ V')
      (segmentMetric g g' u) Jab Jbc Jac T F ∧ Q F m) (fun u => ?_) (fun u m m' => ?_)
      (fun u m => ?_) ⟨T₀, F₀, hF₀, hm₀⟩ ⟨T₁, F₁, hF₁, hm₁⟩
    · obtain ⟨T, F, m, hF, hm⟩ := hex _ _ _ (hu u) hRu
      exact ⟨m, T, F, hF, hm⟩
    · rintro ⟨T, F, hF, hm⟩ ⟨T', F', hF', hm'⟩
      exact huniq _ _ _ (hu u) hRu _ _ _ _ _ _ hF hm hF' hm'
    · rintro ⟨T, F, hF, hm⟩
      have h0 := hu ⟨0, left_mem_Icc.2 zero_le_one⟩
      have h1 := hu ⟨1, right_mem_Icc.2 zero_le_one⟩
      rw [segmentMetric_zero] at h0
      rw [segmentMetric_one] at h1
      exact (eventually_isTriangleFamily_segment h.left.2.2.2.2.2.2 h'.left.2.2.2.2.2.2 h0.ab h1.ab
        h0.bc h1.bc h0.ac h1.ac hF).mono fun u' hu' => ⟨T, F, hu', hm⟩
  rw [segmentMetric_zero] at hF₀
  rw [segmentMetric_one] at hF₁
  exact (huniq _ _ _ h hBV _ _ _ _ _ _ hF hm
    (isTriangleFamily_of_subset h subset_union_left hF₀) hm₀).trans (hseg.trans
      (huniq _ _ _ h' hBV' _ _ _ _ _ _ (isTriangleFamily_of_subset h' subset_union_right hF₁) hm₁
        hF' hm'))

end FurtherProofs.FloerNaturality
