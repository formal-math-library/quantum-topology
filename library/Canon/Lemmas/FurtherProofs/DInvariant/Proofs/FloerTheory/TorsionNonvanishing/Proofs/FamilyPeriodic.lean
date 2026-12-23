import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.FlatTranslates
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.KernelDomains
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.Realisation
import Canon.Lemmas.Skein.SubBand

/-!
# The periodic domains of the windings

A periodic domain has one jump along each circle, and the combination of the circles by these
jumps is null in homology.  The circles of a winding of the set `A` are homotopic to the cores of
their indices or, outside `A`, to the dual circles.  So the periodic domains of the frame give
those of the winding with exponent one in one direction of `A` and none in the others, and a
periodic domain of the winding with all exponents zero does not jump on the dual circles, as
these meet the cores once, so is zero.  Thus exponents are coordinates on the periodic domains
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and
applications*, Section 10).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.exists_null_jumps`,
  `exists_periodic_of_null`: periodic domains and null combinations.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.eq_zero_of_null`: a
  null combination of a winding without its wound circles is zero.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.exists_periodicBasis`:
  the periodic domains of a winding, with their jumps. -/

open scoped Manifold ContDiff Topology Real ComplexConjugate

open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.GenusDetection FurtherProofs.DInvariant.FloerAnalysis.GenusDetection
  FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g : ℕ} {a b : Fin g → Circle → S} {z : S}

/-- The combination of two families by `x` and `y` turns no map to the circle in total. -/
def IsNullCombination (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i))
    (x y : Fin g → ℤ) : Prop :=
  ∀ u : C(S, Circle), ∑ i, x i * Circle.degree (u.comp ⟨a i, ha i⟩) +
    ∑ i, y i * Circle.degree (u.comp ⟨b i, hb i⟩) = 0

/-- **The jumps of a periodic domain** are one on each circle and give a null combination. -/
theorem exists_null_jumps (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) (hab : IsTransversePair a b) {f : S → ℤ}
    (hf : IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f) :
    ∃ x y : Fin g → ℤ,
      IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous x y ∧
      (∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump f (a i) θ (x i)) ∧
      (∀ j θ, b j (Circle.exp θ) ∉ circleSet a → HasJump f (b j) θ (y j)) ∧
      ((∀ i, x i = 0) → (∀ j, y j = 0) → ∀ p ∉ circleSet a ∪ circleSet b, f p = 0) := by
  classical
  have := hS.connectedSpace
  have := ChartedSpace.locallyConnectedSpace ℂ S
  have fa := ha.isCurveFamily
  have fb := hb.isCurveFamily
  have hcl : IsClosed (circleSet a ∪ circleSet b) :=
    (DomainBoundary.isClosed_curves fa).union (DomainBoundary.isClosed_curves fb)
  have hcross : ∀ p ∈ circleSet a ∩ circleSet b,
      ∃ c, IsCrossingChart univ (circleSet a) (circleSet b) p c := by
    rintro p ⟨h1, h2⟩
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h1
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 h2
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    obtain ⟨φ, rfl⟩ := Circle.exp_surjective w
    obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ := exists_straightening_crossing
      (n := 1) one_ne_zero fa fb hab.crosses fa.contMDiff fb.contMDiff hw.symm (U := univ)
      Filter.univ_mem
    exact ⟨_, CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax⟩
  have hs : IsSplit (circleSet a) (circleSet b) f := isSplit_of_isPeriodicDomain
    (DomainBoundary.isClosed_curves fa) (DomainBoundary.isClosed_curves fb) hcross hf
  choose x hx using exists_hasJump_of_isSplit fa fb hab.crosses (f := f) hs
  choose y hy using exists_hasJump_of_isSplit fb fa (isTransversePair_comm hab).crosses
    (f := f) fun p => by
      obtain ⟨U, hU, hpU, G, H, hG, hH, hGH⟩ := hs p
      exact ⟨U, hU, hpU, H, G, hH, hG, fun w hw => (hGH w ⟨hw.1, fun e => hw.2
        (e.elim Or.inr Or.inl)⟩).trans (add_comm _ _)⟩
  have hloc : ∀ p ∉ circleSet a ∪ circleSet b, ∀ᶠ w in 𝓝 p, f w = f p := fun p hp =>
    HS.eventually_eq_of_components hcl
      (fun u hu v hv => hf.1 u ⟨mem_univ u, hu⟩ v (by rwa [← compl_eq_univ_sdiff])) hp
  refine ⟨x, y, fun u => ?_, hx, hy, fun hx0 hy0 p hp => ?_⟩
  · set C : Fin 2 → Fin g → Circle → S := ![a, b] with hC
    have hCf : ∀ i, IsCurveFamily (C i) := fun i => by fin_cases i <;> assumption
    choose H hH using fun i l => Surgery.exists_isCircleLift u ((hCf i).continuous l)
    have key := sum_jump_mul_degree_eq_zero hCf (f := f) (A := ![x, y]) (u := u) (H := H)
      (fun i j hij l m => ?_) (fun p hp => hloc p fun h' => hp ?_) (fun i l θ hθ => ?_) hH
      (n := fun i l => Circle.degree (u.comp ⟨C i l, (hCf i).continuous l⟩))
      (fun i l θ => Circle.lift_add_two_pi (f := u.comp ⟨C i l, (hCf i).continuous l⟩) (hH i l).1
        (hH i l).2 θ)
    · rw [Fin.sum_univ_two] at key
      simpa [hC] using key
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact ((finite_crossings fa fb hab.crosses l m).image fun e => a l e.1).subset
            (fun x hx => by
              obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
              exact ⟨(s, t), ht.symm, rfl⟩)
        | exact ((finite_crossings fb fa (isTransversePair_comm hab).crosses l m).image
            fun e => b l e.1).subset (fun x hx => by
              obtain ⟨⟨s, rfl⟩, t, ht⟩ := hx
              exact ⟨(s, t), ht.symm, rfl⟩)
    · rcases h' with h' | h' <;> obtain ⟨l, hl⟩ := mem_iUnion.1 h'
      exacts [mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨l, hl⟩⟩, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨l, hl⟩⟩]
    · fin_cases i
      · exact hx l θ fun e => hθ (mem_iUnion₂.2 ⟨1, by decide, e⟩)
      · exact hy l θ fun e => hθ (mem_iUnion₂.2 ⟨0, by decide, e⟩)
  · have e := eq_of_forall_hasJump_zero fa fb hab.crosses (f := f) (fun q hq => hloc q hq)
      (fun i θ hθ => hx0 i ▸ hx i θ fun e => let ⟨j, hj⟩ := mem_iUnion.1 e; hθ j hj)
      (fun i θ hθ => hy0 i ▸ hy i θ fun e => let ⟨j, hj⟩ := mem_iUnion.1 e; hθ j hj)
      (p := p) (q := z) hp (fun h => h.elim ha.2.2.2 hb.2.2.2)
    exact e.trans (hf.2.1 z (mem_singleton z))

/-- **A null combination is the boundary of a periodic domain.** -/
theorem exists_periodic_of_null (hS : _root_.Surface.IsOfType S g 0 0) (ha : IsAttachingFamily a z)
    (hb : IsAttachingFamily b z) {x y : Fin g → ℤ}
    (h : IsNullCombination ha.isCurveFamily.continuous hb.isCurveFamily.continuous x y) :
    ∃ f : S → ℤ, IsPeriodicDomain univ (circleSet a) (circleSet b) {z} f ∧
      (∀ i θ, a i (Circle.exp θ) ∉ circleSet b → HasJump f (a i) θ (x i)) ∧
      ∀ j θ, b j (Circle.exp θ) ∉ circleSet a → HasJump f (b j) θ (y j) := by
  classical
  have hemb : ∀ i : Fin g ⊕ Fin g,
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (Sum.elim a b i) := Sum.rec ha.1 hb.1
  obtain ⟨f, hfz, hsplit, hjump⟩ := exists_potential hS ha (c := Sum.elim a b) hemb
    (n := Sum.elim x y) fun u => by simpa [Fintype.sum_sum_type] using h u
  have hs := hsplit (Finset.univ.filter fun i => i.isLeft)
  have hA : (⋃ i ∈ Finset.univ.filter (fun i : Fin g ⊕ Fin g => i.isLeft),
      range (Sum.elim a b i)) = circleSet a := by
    ext p
    simp [circleSet]
  have hB : (⋃ i ∉ Finset.univ.filter (fun i : Fin g ⊕ Fin g => i.isLeft),
      range (Sum.elim a b i)) = circleSet b := by
    ext p
    simp [circleSet]
  rw [hA, hB] at hs
  refine ⟨f, isPeriodicDomain_of_isSplit hs (by simpa using hfz),
    fun i θ hθ => hjump (Sum.inl i) θ ?_, fun j θ hθ => hjump (Sum.inr j) θ ?_⟩
  · rintro (l | l) hl
    · exact fun h => disjoint_left.1 (ha.2.1 fun e => hl (congrArg Sum.inl e.symm))
        (mem_range_self _) h
    · exact fun h => hθ (mem_iUnion.2 ⟨l, h⟩)
  · rintro (l | l) hl
    · exact fun h => hθ (mem_iUnion.2 ⟨l, h⟩)
    · exact fun h => disjoint_left.1 (hb.2.1 fun e => hl (congrArg Sum.inr e.symm))
        (mem_range_self _) h

omit [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S] in
/-- Homotopic circles have the same degrees under maps to the circle. -/
theorem degree_comp_eq_of_homotopy {γ γ' : C(Circle, S)} {H : ℝ × Circle → S} (hH : Continuous H)
    (h₀ : ∀ u, H (0, u) = γ u) (h₁ : ∀ u, H (1, u) = γ' u) (u : C(S, Circle)) :
    Circle.degree (u.comp γ') = Circle.degree (u.comp γ) :=
  (Circle.degree_eq_of_homotopic ⟨{
    toFun := fun p : unitInterval × Circle => u (H ((p.1 : ℝ), p.2))
    continuous_toFun := u.continuous.comp
      (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    map_zero_left := fun z => by simp [h₀]
    map_one_left := fun z => by simp [h₁] }⟩).symm

namespace WindFrame

open _root_.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerAnalysis.Surgery

open FloerAnalysis.Isotopy (IsBand)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **The exponent of a periodic domain** is the opposite of its jump on the wound circle. -/
theorem IsWoundArc.exponent_eq_neg {γ : Fin d → Circle → X} {i : Fin k} {σ ρ : ℝ → ℝ}
    (hA : F.IsWoundArc γ n i σ ρ) (hγ : IsCurveFamily γ) {f : X → ℤ} {c : ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet γ) {F.z} f)
    (hj : ∀ θ, γ (F.idx i) (Circle.exp θ) ∉ circleSet F.lower → HasJump f (γ (F.idx i)) θ c) :
    F.exponent f i = -c :=
  IsArcJump.exponent_eq (u := 1) (v := 1) (J := fun _ => c)
    ⟨fun p hp q hq => hf.1 p ⟨mem_univ p, hp⟩ q (by rwa [← compl_eq_univ_sdiff]),
      fun t ht hl => hj _ (by rwa [hA.apply_exp t ht]), fun _ _ _ _ _ => by ring⟩ hA hγ

/-- **The tips in a periodic domain**: the multiplicity is the level times the opposite of the
exponent. -/
theorem IsWoundArc.apply_tipPoint_of_isPeriodicDomain {γ : Fin d → Circle → X} {i : Fin k}
    {σ ρ : ℝ → ℝ} (hA : F.IsWoundArc γ n i σ ρ) (hγ : IsCurveFamily γ) {f : X → ℤ} {c : ℤ}
    (hf : IsPeriodicDomain univ (circleSet F.lower) (circleSet γ) {F.z} f)
    (hj : ∀ θ, γ (F.idx i) (Circle.exp θ) ∉ circleSet F.lower → HasJump f (γ (F.idx i)) θ c)
    {l : ℤ} (hl : |l| ≤ |n|) : f (F.tipPoint n l i) = -(l * F.exponent f i) := by
  have hz : f F.z = 0 := hf.2.1 F.z (mem_singleton _)
  rw [IsArcJump.apply_tipPoint_eq (u := 1) (v := 1) (J := fun _ => c)
    ⟨fun p hp q hq => hf.1 p ⟨mem_univ p, hp⟩ q (by rwa [← compl_eq_univ_sdiff]),
      fun t ht hl' => hj _ (by rwa [hA.apply_exp t ht]), fun _ _ _ _ _ => by ring⟩ hA hγ rfl hl,
    hz, zero_sub]

omit [RiemannSurface X] in
variable (F) in
/-- Without turns and heights the circles of the indices in `A` and of the others are cores. -/
theorem family_zero_eq_core {j : Fin d} (hj : ∀ i ∉ A, F.idx i ≠ j) :
    F.family A 0 0 j = F.core j := by
  rw [← F.family_univ_zero]
  by_cases hr : j ∈ range F.idx
  · obtain ⟨i, rfl⟩ := hr
    rw [family, family, F.windBand_of_mem 0 (by_contra fun hi => hj i hi rfl),
      F.windBand_of_mem 0 (Finset.mem_univ i)]
  · rw [family, family, F.windBand_of_notMem_range A 0 hr, F.windBand_of_notMem_range _ 0 hr]

/-- A dual circle meets its core once, transversally. -/
theorem degree_dualCircle_ne_zero {i : Fin k} (hi : i ∉ A) {u : C(X, Circle)}
    (hu : IsDualMap (F.core (F.idx i)) u) (hc : Continuous (F.family A 0 0 (F.idx i))) :
    Circle.degree (u.comp ⟨F.family A 0 0 (F.idx i), hc⟩) ≠ 0 := by
  have hb := F.isBand_band (F.idx i)
  have hd := F.isBand_dual i
  have hn := F.isBand_nearBand i
  set c := F.core (F.idx i) with hcd
  set μ := F.family A 0 0 (F.idx i) with hμd
  have hμ' : μ = graphCircle (F.nearBand i) 0 := by
    rw [hμd, family, F.windBand_of_notMem 0 hi]; rfl
  have hμs : ∀ s : ℝ, μ (Circle.exp s) = F.dual i (s, -3 / 4) := fun s => by
    rw [hμ']
    refine (Manifold.circleDescent_exp (hn.periodic_graph (h := 0) fun _ => rfl) s).trans ?_
    simp [nearBand, subBand]
  have he : c = graphCircle (F.band (F.idx i)) 0 := rfl
  have hce : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c :=
    hb.isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hμe : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ μ := hμ' ▸
    hn.isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hset : ∀ s t, c s = μ t → s = Circle.exp (-3 / 4) ∧ t = 1 := by
    intro s t h
    obtain ⟨r, rfl⟩ := Circle.exp_surjective t
    rw [hμs] at h
    obtain ⟨θ, hθ, rfl⟩ := (F.isRadius i).eq_exp s (r, -3 / 4) (by norm_num) h
    rw [he, (F.isRadius i).apply_exp θ hθ] at h
    obtain ⟨h1, l, hl⟩ := hd.injective (0, θ) (r, -3 / 4) hθ (by norm_num) h
    simp only at h1 hl
    exact ⟨by rw [h1], Circle.exp_eq_one.2 ⟨-l, by push_cast; linarith⟩⟩
  have hmeet : c (Circle.exp (-3 / 4)) = μ 1 := by
    rw [← Circle.exp_zero, hμs, he, (F.isRadius i).apply_exp _ (by norm_num)]
  have him : (conj (velocity c (Circle.exp (-3 / 4))) * velocity μ 1).im ≠ 0 := by
    have hv₁ := hd.velocity_eq (c := c) (q := fun θ => ((0 : ℝ), θ)) (θ := -3 / 4)
      ((hce.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      ((hasDerivAt_const (-3 / 4 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id _))
      (by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds
          (show |(-3 / 4 : ℝ)| < 1 by norm_num)] with θ hθ
        rw [he]; exact (F.isRadius i).apply_exp θ hθ)
    have hv₂ := hd.velocity_eq (c := μ) (q := fun s => (s, (-3 / 4 : ℝ))) (θ := (0 : ℝ))
      ((hμe.contMDiff.comp contMDiff_circleExp).of_le (by simp))
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)) (Eventually.of_forall hμs)
    rw [Circle.exp_zero] at hv₂
    rw [hv₁, hv₂]
    exact hd.im_conj_mul_ne_zero (by norm_num) (by norm_num)
  rw [degree_eq_algebraicIntersection hce hμe (fun s t h => by
    obtain ⟨rfl, rfl⟩ := hset s t h
    rw [crossingSign_eq_lineSign him]
    exact Units.ne_zero _) hu, algebraicIntersection,
    show {q : Circle × Circle | c q.1 = μ q.2} = {(Circle.exp (-3 / 4), 1)} from
      eq_singleton_iff_unique_mem.2 ⟨hmeet, fun q hq =>
        Prod.ext (hset _ _ hq).1 (hset _ _ hq).2⟩,
    finsum_mem_singleton, crossingSign_eq_lineSign him]
  exact Units.ne_zero _

namespace IsWinding

variable (hw : F.IsWinding n h)

include hw

/-- The circles of a winding are attaching circles at the base point. -/
theorem isAttachingFamily (A : Finset (Fin k)) : IsAttachingFamily (F.family A n h) F.z :=
  F.isAttachingFamily_family A n hw.isSmallTranslate.contDiff hw.isSmallTranslate.periodic
    hw.isSmallTranslate.abs_lt fun hc => hw.z_notMem A (.inr hc)

/-- The degrees along the circles of a winding are those without turns and heights. -/
theorem degree_family [CompactSpace X] (A : Finset (Fin k)) (u : C(X, Circle)) (j : Fin d)
    (hc : Continuous (F.family A n h j)) (hc₀ : Continuous (F.family A 0 0 j)) :
    Circle.degree (u.comp ⟨F.family A n h j, hc⟩) =
      Circle.degree (u.comp ⟨F.family A 0 0 j, hc₀⟩) := by
  obtain ⟨H, hH, h₀, h₁⟩ := F.exists_homotopy_family A n
    (fun l => (hw.isSmallTranslate.contDiff l).continuous) hw.isSmallTranslate.periodic j
  exact degree_comp_eq_of_homotopy hH h₀ h₁ u

/-- Away from the dual circles they are those along the cores. -/
theorem degree_family_eq_core [CompactSpace X] {j : Fin d} (hj : ∀ i ∉ A, F.idx i ≠ j)
    (u : C(X, Circle)) (hc : Continuous (F.family A n h j)) (hc₀ : Continuous (F.core j)) :
    Circle.degree (u.comp ⟨F.family A n h j, hc⟩) = Circle.degree (u.comp ⟨F.core j, hc₀⟩) := by
  have e := F.family_zero_eq_core hj
  rw [hw.degree_family A u j hc (e ▸ hc₀)]
  congr 2
  exact ContinuousMap.ext fun w => congrFun e w

/-- A combination without the dual circles turns as that of the cores. -/
theorem sum_degree_family [CompactSpace X] (hc : IsAttachingFamily F.core F.z) (w : Fin d → ℤ)
    (hw' : ∀ i ∉ A, w (F.idx i) = 0) (u : C(X, Circle)) :
    ∑ j, w j * Circle.degree
        (u.comp ⟨F.family A n h j, (hw.isAttachingFamily A).isCurveFamily.continuous j⟩) =
      ∑ j, w j * Circle.degree (u.comp ⟨F.core j, hc.isCurveFamily.continuous j⟩) :=
  Finset.sum_congr rfl fun j _ => by
    by_cases hj : ∀ i ∉ A, F.idx i ≠ j
    · rw [hw.degree_family_eq_core hj]
    · push Not at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [hw' i hi, zero_mul, zero_mul]

end IsWinding

variable (F) in
/-- The cores are attaching circles at the base point, transverse to the lower circles. -/
theorem isAttachingFamily_core :
    IsAttachingFamily F.core F.z ∧ IsTransversePair F.lower F.core := by
  have hh0 := F.isSmallTranslate_zero 0
  exact ⟨F.family_univ_zero ▸ F.isAttachingFamily_family _ 0 hh0.contDiff hh0.periodic hh0.abs_lt
      (F.z_notMem_family hh0.abs_lt),
    F.family_univ_zero ▸ isTransversePair_of_crosses (F.crosses_lower_family_zero _)⟩

variable (F) in
/-- The cores are arcs in the outer halves of the dual bands. -/
theorem exists_isWoundArc_core (a : Fin k) :
    ∃ ρ, F.IsWoundArc F.core 0 a (F.windAngle 0 0 a) ρ := by
  have hh0 := F.isSmallTranslate_zero 0
  refine ⟨id, F.family_univ_zero ▸ hh0.isWoundArc (fun j hj => absurd (Finset.mem_univ j) hj)
    (Finset.mem_univ a) fun t ht => ⟨differentiableAt_id, by simp, ?_⟩⟩
  have ht' : |t| < 39 / 40 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [F.translateRadius_zero a (ht'.trans (by norm_num))]
  exact F.band_eq_dual_zero a (ht'.trans (by norm_num))

variable (F) in
/-- **The jumps of the periodic domains of the frame.** -/
theorem exists_frame_jumps [CompactSpace X] : ∃ x y : Fin k → Fin d → ℤ,
    (∀ b, IsNullCombination
      (F.isAttachingFamily_lower F.z_notMem_lower).isCurveFamily.continuous
      (F.isAttachingFamily_core).1.isCurveFamily.continuous (x b) (y b)) ∧
    (∀ b i θ, F.lower i (Circle.exp θ) ∉ circleSet F.core →
      HasJump (F.periodic b) (F.lower i) θ (x b i)) ∧
    (∀ b j θ, F.core j (Circle.exp θ) ∉ circleSet F.lower →
      HasJump (F.periodic b) (F.core j) θ (y b j)) ∧
    ∀ a b, y b (F.idx a) = if a = b then -1 else 0 := by
  have hc := F.isAttachingFamily_core
  choose x y hxy hxj hyj hxy0 using fun b => exists_null_jumps F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) hc.1 hc.2 (F.isPeriodicDomain b)
  refine ⟨x, y, hxy, hxj, hyj, fun a b => ?_⟩
  obtain ⟨ρ, hρ⟩ := F.exists_isWoundArc_core a
  have := hρ.exponent_eq_neg hc.1.isCurveFamily (F.isPeriodicDomain b) (hyj b (F.idx a))
  rw [exponent, turnLeft, turnRight, F.periodic_jump] at this
  split_ifs at this ⊢ <;> omega

/-- **A null combination of a winding without the wound circles of `A` is zero.** -/
theorem IsWinding.eq_zero_of_null [CompactSpace X] (hw : F.IsWinding n h) {a' b' : Fin d → ℤ}
    (hn' : IsNullCombination (F.isAttachingFamily_lower F.z_notMem_lower).isCurveFamily.continuous
      (hw.isAttachingFamily A).isCurveFamily.continuous a' b')
    (hA0 : ∀ i ∈ A, b' (F.idx i) = 0) : (∀ i, a' i = 0) ∧ ∀ j, b' j = 0 := by
  classical
  have ha : IsAttachingFamily F.lower F.z := F.isAttachingFamily_lower F.z_notMem_lower
  obtain ⟨hc, hac⟩ := F.isAttachingFamily_core
  have hbA := hw.isAttachingFamily
  have arc0 := F.exists_isWoundArc_core
  obtain ⟨x, y, hxy, -, -, hyidx⟩ := F.exists_frame_jumps
  choose uc huc using fun j => exists_isDualMap (hc.1 j)
  choose ua hua using fun l => exists_isDualMap (ha.1 l)
  -- the degrees of the two sorts of dual maps are opposite
  have hswap : ∀ l j, Circle.degree ((uc j).comp ⟨F.lower l, ha.isCurveFamily.continuous l⟩) =
      -Circle.degree ((ua l).comp ⟨F.core j, hc.isCurveFamily.continuous j⟩) := fun l j => by
    rw [degree_eq_algebraicIntersection (hc.1 j) (ha.1 l) (isTransversePair_comm hac j l)
        (huc j),
      degree_eq_algebraicIntersection (ha.1 l) (hc.1 j) (hac l j) (hua l),
      algebraicIntersection_swap (F.lower l) (F.core j)]
  have hker : ∀ b l,
      ∑ j, y b j * Circle.degree ((ua l).comp ⟨F.core j, hc.isCurveFamily.continuous j⟩) = 0 :=
    fun b l => by
      have := hxy b (ua l)
      simpa [degree_eq_zero_of_isAttachingFamily ha (hua l)] using this
  have hdual : ∀ i ∉ A, b' (F.idx i) = 0 := fun i hi => by
    -- the degrees along the circles of the winding of the map dual to a core
    have hother : ∀ j l, (l ≠ j ∨ ∀ q ∉ A, F.idx q ≠ l) → Circle.degree
        ((uc j).comp ⟨F.family A n h l, (hbA A).isCurveFamily.continuous l⟩) = 0 := by
      intro j l hl
      by_cases hl' : ∀ q ∉ A, F.idx q ≠ l
      · rw [hw.degree_family_eq_core hl' (uc j) _ (hc.isCurveFamily.continuous l)]
        exact degree_eq_zero_of_isAttachingFamily hc (huc j) l
      · replace hl := hl.resolve_right hl'
        push Not at hl'
        obtain ⟨q, hq, rfl⟩ := hl'
        rw [hw.degree_family A (uc _) _ _ ((F.isCurveFamily_family A 0
            (F.isSmallTranslate_zero 0).contDiff (F.isSmallTranslate_zero 0).periodic
            (F.isSmallTranslate_zero 0).abs_lt).continuous _)]
        refine (huc j).degree_of_disjoint _ (disjoint_left.2 ?_)
        rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
        have ht' : F.windBand A 0 (F.idx q) (Complex.arg (s : ℂ), 0) =
            F.band j (Complex.arg (t : ℂ), 0) := ht.symm
        rw [F.windBand_of_notMem 0 hq] at ht'
        exact hl (F.band_dual q j (Complex.arg (t : ℂ), 0) _ (by simp)
          (abs_subBand_lt (by norm_num) (by norm_num) (by simp)) ht'.symm).1.symm
    have hrel : ∀ j, (∑ l, a' l *
          Circle.degree ((uc j).comp ⟨F.lower l, ha.isCurveFamily.continuous l⟩)) +
        b' j * Circle.degree ((uc j).comp
          ⟨F.family A n h j, (hbA A).isCurveFamily.continuous j⟩) = 0 := fun j => by
      have e := hn' (uc j)
      rwa [Finset.sum_eq_single (s := Finset.univ) (f := fun l => b' l * _) j
        (fun l _ hl => by rw [hother j l (Or.inl hl), mul_zero]) (by simp)] at e
    have hsingle : ∑ j, y i j * (b' j * Circle.degree ((uc j).comp
        ⟨F.family A n h j, (hbA A).isCurveFamily.continuous j⟩)) = 0 := by
      have e : ∑ j, y i j * ((∑ l, a' l *
            Circle.degree ((uc j).comp ⟨F.lower l, ha.isCurveFamily.continuous l⟩)) +
          b' j * Circle.degree ((uc j).comp
            ⟨F.family A n h j, (hbA A).isCurveFamily.continuous j⟩)) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hrel j, mul_zero]
      simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib] at e
      rw [Finset.sum_comm] at e
      have hz : ∀ l, ∑ j, y i j * (a' l *
          Circle.degree ((uc j).comp ⟨F.lower l, ha.isCurveFamily.continuous l⟩)) = 0 :=
        fun l => by
          calc _ = -(a' l * ∑ j, y i j *
                Circle.degree ((ua l).comp ⟨F.core j, hc.isCurveFamily.continuous j⟩)) := by
                rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
                exact Finset.sum_congr rfl fun j _ => by rw [hswap]; ring
            _ = 0 := by rw [hker, mul_zero, neg_zero]
      rwa [Finset.sum_eq_zero fun l _ => hz l, zero_add] at e
    rw [Finset.sum_eq_single (F.idx i)] at hsingle
    · rw [hyidx, if_pos rfl] at hsingle
      have hne : Circle.degree ((uc (F.idx i)).comp
          ⟨F.family A n h (F.idx i), (hbA A).isCurveFamily.continuous _⟩) ≠ 0 := by
        rw [hw.degree_family A (uc _) _ _ ((F.isCurveFamily_family A 0
            (F.isSmallTranslate_zero 0).contDiff (F.isSmallTranslate_zero 0).periodic
            (F.isSmallTranslate_zero 0).abs_lt).continuous _)]
        exact degree_dualCircle_ne_zero hi (huc _) _
      simpa [hne] using hsingle
    · intro j _ hj
      by_cases hj' : ∀ q ∉ A, F.idx q ≠ j
      · rw [hother j j (Or.inr hj'), mul_zero, mul_zero]
      · push Not at hj'
        obtain ⟨q, -, rfl⟩ := hj'
        rw [hyidx, if_neg fun (e : q = i) => hj (e ▸ rfl), zero_mul]
    · simp
  have hidx : ∀ i, b' (F.idx i) = 0 := fun i =>
    if hi : i ∈ A then hA0 i hi else hdual i hi
  -- then it is a domain of the frame without exponents
  obtain ⟨f', hf', hja, hjb⟩ := exists_periodic_of_null F.isOfType ha hc (x := a') (y := b')
    fun u => by rw [← hw.sum_degree_family hc b' (fun i _ => hidx i)]; exact hn' u
  obtain ⟨c, hfc⟩ := F.periodic_span f' hf'
  have hcz : ∀ q, c q = 0 := fun q => by
    obtain ⟨ρ, hρ⟩ := arc0 q
    have hoff : ∀ x : ℝ, |x| = F.gap →
        F.dual q (x, -17 / 20) ∉ circleSet F.lower ∪ circleSet F.core := by
      intro x hx
      rintro (hm | hm)
      · exact F.dual_near_notMem_lower ⟨by norm_num, by norm_num⟩
          (fun l hl => by simpa [hx] using F.near_gap q l x hl 0) hm
      · obtain ⟨j, w, hw'⟩ := mem_iUnion.1 hm
        obtain ⟨-, l, hl⟩ := hρ.eq_σ j w (x, -17 / 20)
          (mem_outerHeights ⟨by norm_num, by norm_num⟩) hw'
        simp only [windAngle, turnShift, turns_zero,
          F.translateRadius_zero q (show |(-17 / 20 : ℝ)| < 1 by norm_num), mul_zero, zero_add,
          add_zero] at hl
        have hg := F.gap_lt
        rw [hl, abs_mul, abs_of_pos Real.two_pi_pos] at hx
        rcases eq_or_ne l 0 with h0 | h0
        · simp [h0] at hx
          exact F.gap_pos.ne hx
        · have : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast Int.one_le_abs h0
          nlinarith [Real.pi_pos]
    have hex : F.exponent f' q = 0 := by
      rw [hρ.exponent_eq_neg hc.isCurveFamily hf' (hjb (F.idx q)), hidx q, neg_zero]
    rw [exponent, turnLeft, turnRight, hfc _ (hoff _ (abs_of_pos F.gap_pos)),
      hfc _ (hoff _ ((abs_neg _).trans (abs_of_pos F.gap_pos))), ← Finset.sum_sub_distrib] at hex
    simpa [← mul_sub, F.periodic_jump] using hex
  have hf0 : ∀ p ∉ circleSet F.lower ∪ circleSet F.core, f' p = 0 := fun p hp => by
    rw [hfc p hp]; simp [hcz]
  have hjump0 : ∀ {e : Fin d → Circle → X} {o : Fin d → Circle → X}, IsCurveFamily e →
      IsCurveFamily o → Crosses e o → (circleSet e ∪ circleSet o =
        circleSet F.lower ∪ circleSet F.core) → ∀ {m : Fin d → ℤ},
      (∀ j θ, e j (Circle.exp θ) ∉ circleSet o → HasJump f' (e j) θ (m j)) → ∀ j, m j = 0 := by
    intro e o fe fo heo hun m hm j
    obtain ⟨θ, hθ⟩ : ∃ θ, e j (Circle.exp θ) ∉ circleSet o := by
      by_contra! hall
      have hfin := finite_iUnion fun l : Fin d =>
        (finite_crossings fe fo heo j l).image Prod.fst
      refine ((Set.Ioc_infinite Real.two_pi_pos).image
        (Circle.exp_injOn_Ioc (a := (0 : ℝ)) (sub_zero (2 * π)).le))
          (hfin.subset fun s hs => ?_)
      obtain ⟨r, -, rfl⟩ := hs
      obtain ⟨l, w, hw'⟩ := mem_iUnion.1 (hall r)
      exact mem_iUnion.2 ⟨l, ⟨(Circle.exp r, w), hw'.symm, rfl⟩⟩
    refine (hm j θ hθ).unique ?_
    filter_upwards [Stab.eventually_sidePoint_mem_offCurves fe fo
      fun l h => hθ (mem_iUnion.2 ⟨l, h⟩)] with ε hε
    rw [hf0 _ (hun ▸ (hε.1 : _ ∉ circleSet e ∪ circleSet o)),
      hf0 _ (hun ▸ (hε.2 : _ ∉ circleSet e ∪ circleSet o)), sub_zero]
  exact ⟨hjump0 ha.isCurveFamily hc.isCurveFamily hac.crosses rfl hja,
    hjump0 hc.isCurveFamily ha.isCurveFamily (isTransversePair_comm hac).crosses
      (union_comm _ _) hjb⟩

/-- **Exponents are coordinates on the periodic domains of a winding.**  For each direction `b`
of `A` there is one with exponent one in it and zero in the other directions of `A`, with the
jumps `x b`, `y b` of the periodic domain of the frame in this direction; every other is the
combination of these by its exponents in `A`. -/
theorem IsWinding.exists_periodicBasis (hw : F.IsWinding n h) (A : Finset (Fin k)) :
    ∃ (P : Fin k → X → ℤ) (x y : Fin k → Fin d → ℤ),
      (∀ b ∈ A, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z}
        (P b)) ∧
      (∀ a ∈ A, ∀ b ∈ A, F.exponent (P b) a = if a = b then 1 else 0) ∧
      (∀ f, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f →
        ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h),
          f p = ∑ b ∈ A, F.exponent f b * P b p) ∧
      (∀ b ∈ A, ∀ i θ,
        (F.lower i (Circle.exp θ) ∉ circleSet (F.family A n h) →
          HasJump (P b) (F.lower i) θ (x b i)) ∧
        (F.family A n h i (Circle.exp θ) ∉ circleSet F.lower →
          HasJump (P b) (F.family A n h i) θ (y b i))) ∧
      ∀ b, (∀ a, y b (F.idx a) = if a = b then -1 else 0) ∧ ∀ i θ,
        (F.lower i (Circle.exp θ) ∉ circleSet F.core →
          HasJump (F.periodic b) (F.lower i) θ (x b i)) ∧
        (F.core i (Circle.exp θ) ∉ circleSet F.lower →
          HasJump (F.periodic b) (F.core i) θ (y b i)) := by
  classical
  have := F.isOfType.compactSpace
  have ha : IsAttachingFamily F.lower F.z := F.isAttachingFamily_lower F.z_notMem_lower
  obtain ⟨hc, -⟩ := F.isAttachingFamily_core
  have hbA := hw.isAttachingFamily
  have habA : IsTransversePair F.lower (F.family A n h) :=
    isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family A)
  obtain ⟨x, y, hxy, hxj, hyj, hyidx⟩ := F.exists_frame_jumps
  have hP : ∀ b ∈ A, ∃ f : X → ℤ,
      IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f ∧
      (∀ a ∈ A, F.exponent f a = if a = b then 1 else 0) ∧
      ∀ i θ, (F.lower i (Circle.exp θ) ∉ circleSet (F.family A n h) →
          HasJump f (F.lower i) θ (x b i)) ∧
        (F.family A n h i (Circle.exp θ) ∉ circleSet F.lower →
          HasJump f (F.family A n h i) θ (y b i)) := fun b hb => by
    obtain ⟨f, hf, hi, hj⟩ := exists_periodic_of_null F.isOfType ha (hbA A) (x := x b) (y := y b)
      fun u => by
        rw [hw.sum_degree_family hc (y b) fun i hi => by
          rw [hyidx, if_neg fun (e : i = b) => hi (e ▸ hb)]]
        exact hxy b u
    refine ⟨f, hf, fun a hai => ?_, fun i θ => ⟨hi i θ, hj i θ⟩⟩
    obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A a hai
    rw [hρ.exponent_eq_neg (hbA A).isCurveFamily hf (hj (F.idx a)), hyidx]
    split_ifs <;> rfl
  have hzero : ∀ f, IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z} f →
      (∀ a ∈ A, F.exponent f a = 0) →
      ∀ p ∉ circleSet F.lower ∪ circleSet (F.family A n h), f p = 0 := by
    intro f hf he
    obtain ⟨a', b', hn', -, hbj, hfin⟩ := exists_null_jumps F.isOfType ha (hbA A) habA hf
    obtain ⟨h₁, h₂⟩ := hw.eq_zero_of_null hn' fun i hi => by
      obtain ⟨ρ, hρ⟩ := hw.exists_isWoundArc A i hi
      have := hρ.exponent_eq_neg (hbA A).isCurveFamily hf (hbj (F.idx i))
      rw [he i hi] at this
      omega
    exact hfin h₁ h₂
  choose P hPp hPe hPj using hP
  refine ⟨fun b => if hb : b ∈ A then P b hb else 0, x, y,
    fun b hb => by simpa [hb] using hPp b hb,
    fun a hai b hb => by simpa [hb] using hPe b hb a hai, fun f hf p hp => ?_,
    fun b hb i θ => by simpa [hb] using hPj b hb i θ,
    fun b => ⟨fun a => hyidx a b, fun i θ => ⟨hxj b i θ, hyj b i θ⟩⟩⟩
  set P' : Fin k → X → ℤ := fun b => if hb : b ∈ A then P b hb else 0
  have hdif : IsPeriodicDomain univ (circleSet F.lower) (circleSet (F.family A n h)) {F.z}
      (fun q => f q - ∑ b ∈ A, F.exponent f b * P' b q) := by
    refine ⟨fun u hu v hv => ?_, fun u hu => ?_, fun u hu c hcc q hq => ?_⟩
    · simp only [hf.1 u hu v hv]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      simp only [P', dif_pos hb, (hPp b hb).1 u hu v hv]
    · simp only [hf.2.1 u hu, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun b hb => by simp [P', hb, (hPp b hb).2.1 u hu]
    · simp only [mul_sub, Finset.sum_sub_distrib, hf.2.2 u hu c hcc q hq, zero_sub, neg_eq_zero,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun b hb => by
        simp only [P', dif_pos hb]
        rw [Finset.sum_congr rfl fun j _ => mul_left_comm ((-1) ^ j.val) (F.exponent f b)
            (P b hb (q j)), ← Finset.mul_sum, (hPp b hb).2.2 u hu c hcc q hq, mul_zero]
  have := hzero _ hdif (fun a hai => by
    simp only [exponent, sub_sub_sub_comm, ← Finset.sum_sub_distrib, ← mul_sub]
    rw [Finset.sum_eq_single a]
    · have := hPe a hai a hai
      simp only [exponent, if_true] at this
      simp [P', hai, this]
    · intro b hb hba
      have := hPe b hb a hai
      simp only [exponent, if_neg (Ne.symm hba)] at this
      simp [P', hb, this]
    · exact fun h => absurd hai h) p hp
  exact sub_eq_zero.1 this

end WindFrame

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing
