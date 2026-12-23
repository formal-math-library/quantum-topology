/-
Crossing sums of a chain of paths with a cycle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.Chain
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.PathClass

/-!
# Crossing sums with cycles

A cycle is a chain of continuous paths whose boundary vanishes.  The crossing count of a path with
a cycle does not change when the path is replaced by one with the same ends in a coordinate disc,
although each count changes by the windings about the ends of the paths of the cycle; it is
additive under composition of paths and unchanged by homotopies off the ends of the cycle.

## Main definitions

* `FloerTheory.AbsoluteGrading.IsCycle`: chains of continuous paths with no boundary.
* `FloerTheory.AbsoluteGrading.crossSum`: the sum of the crossing counts of two chains.

## Main results

* `FloerTheory.AbsoluteGrading.crossSum_eq_of_disc`: replacement in a disc.
* `FloerTheory.AbsoluteGrading.pairIncrement_trans`: composition.
* `FloerTheory.AbsoluteGrading.pairIncrement_eq_of_homotopic`: homotopy.
* `FloerTheory.AbsoluteGrading.crossSum_swap`: it is alternating on apart chains.
-/

noncomputable section

open Set Metric FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment HeegaardFloer
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real unitInterval

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S]

/-- A chain of continuous paths with boundary zero. -/
structure IsCycle (P : Chain S) : Prop where
  /-- The paths are continuous. -/
  continuous : ∀ γ ∈ P.support, Continuous γ
  /-- The boundary vanishes. -/
  boundary : ∀ f : S → ℚ, chainBoundary f P = 0

omit [TopologicalSpace S] in
/-- Differences over the ends of a chain without boundary sum to zero in every module. -/
theorem sum_ends_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M] {R : Chain S}
    (hR : ∀ f : S → ℚ, chainBoundary f R = 0) (g : S → M) :
    ∑ δ ∈ R.support, R δ • (g (δ 1) - g (δ 0)) = 0 := by
  classical
  set B : S →₀ ℚ :=
    ∑ δ ∈ R.support, R δ • (Finsupp.single (δ 1) (1 : ℚ) - Finsupp.single (δ 0) 1) with hB
  have h0 : B = 0 := Finsupp.ext fun p => by
    have h := hR fun q => if q = p then 1 else 0
    rw [chainBoundary, Finsupp.linearCombination_apply, Finsupp.sum] at h
    rw [hB, Finsupp.finsetSum_apply, Finsupp.zero_apply, ← h]
    refine Finset.sum_congr rfl fun δ _ => ?_
    simp [Finsupp.single_apply]
  have h1 := congrArg (Finsupp.linearCombination ℚ g) h0
  simpa [hB, map_sum] using h1

variable [ChartedSpace ℂ S]

/-- The sum of the crossing counts of two chains. -/
def crossSum : Chain S →ₗ[ℚ] Chain S →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ fun γ =>
    Finsupp.linearCombination ℚ fun δ => (crossCount id γ δ : ℚ)

/-- All paths of one chain are apart at the ends from those of the other. -/
def AreApart (P R : Chain S) : Prop :=
  ∀ γ ∈ P.support, ∀ δ ∈ R.support, EndsApart γ δ 0 1 0 1

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Apartness at the ends, read on the interval. -/
theorem endsApart_iff {γ δ : ℝ → S} :
    EndsApart γ δ 0 1 0 1 ↔ (∀ x ∈ Icc (0 : ℝ) 1, γ x ≠ δ 0 ∧ γ x ≠ δ 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ 0 ≠ δ t ∧ γ 1 ≠ δ t := by
  simp only [EndsApart, rectEdges, uIcc_of_le zero_le_one, mem_union, mem_prod, mem_insert_iff,
    mem_singleton_iff, Prod.forall]
  constructor
  · exact fun h => ⟨fun x hx => ⟨h x 0 (Or.inl ⟨hx, Or.inl rfl⟩), h x 1 (Or.inl ⟨hx, Or.inr rfl⟩)⟩,
      fun t ht => ⟨h 0 t (Or.inr ⟨Or.inl rfl, ht⟩), h 1 t (Or.inr ⟨Or.inr rfl, ht⟩)⟩⟩
  · rintro ⟨h₁, h₂⟩ x t (⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, ht⟩)
    exacts [(h₁ x hx).1, (h₁ x hx).2, (h₂ t ht).1, (h₂ t ht).2]

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- Exchanging the paths keeps them apart. -/
theorem endsApart_swap {γ δ : ℝ → S} (h : EndsApart γ δ 0 1 0 1) : EndsApart δ γ 0 1 0 1 := by
  rw [endsApart_iff] at h ⊢
  exact ⟨fun x hx => ⟨((h.2 x hx).1).symm, ((h.2 x hx).2).symm⟩,
    fun t ht => ⟨((h.1 t ht).1).symm, ((h.1 t ht).2).symm⟩⟩

variable [RiemannSurface S] [Nonempty S]

omit [RiemannSurface S] [Nonempty S] in
/-- Gluing reads only the values on the set. -/
theorem isGlued_congr {E : Type*} [TopologicalSpace E] {K : Set E}
    {f f' g g' : E → SymmetricProductSpace S 1}
    {loc loc' : IsManifold.maximalAtlas 𝓘(ℂ) ω S → E → ℂ} {F : E → ℂ}
    (hF : IsGlued K f g loc F) (hf : EqOn f f' K) (hg : EqOn g g' K)
    (hloc : ∀ φ, EqOn (loc φ) (loc' φ) K) : IsGlued K f' g' loc' F := by
  obtain ⟨s, hs, hsg, hFs⟩ := hF
  have hd : ∀ φ, ∀ a ∈ K, a ∈ chartDomain f' g' φ → a ∈ chartDomain f g φ := fun φ a ha h => by
    show (∀ x ∈ points (f a), x ∈ φ.1.source) ∧ ∀ x ∈ points (g a), x ∈ φ.1.source
    rw [hf ha, hg ha]
    exact h
  refine ⟨s, fun φ a ha h => hs φ a ha (hd φ a ha h), fun φ ψ a ha hφ hψ => ?_,
    fun φ a ha h => by rw [hFs φ a ha (hd φ a ha h), hloc φ ha]⟩
  rw [hsg φ ψ a ha (hd φ a ha hφ) (hd ψ a ha hψ), pairSlope, pairSlope, hf ha, hg ha]

/-- The increment reads the paths only on the intervals. -/
theorem pairIncrement_congr {γ γ' δ δ' : ℝ → S} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hδ : Continuous δ) (hδ' : Continuous δ') {a b c d : ℝ} (eγ : EqOn γ γ' (uIcc a b))
    (eδ : EqOn δ δ' (uIcc c d)) (h : EndsApart γ' δ' a b c d) :
    pairIncrement γ δ a b c d = pairIncrement γ' δ' a b c d := by
  obtain ⟨-, hg⟩ := pairFunction_spec hγ hδ (cornerBound a b c d)
  have hR := rect_subset_paramSquare (a := a) (b := b) (c := c) (d := d) le_rfl
  exact pairIncrement_eq hγ' hδ' h Subset.rfl (isGlued_congr
    (hg.comp (h := id) continuousOn_id hR)
    (fun p hp => congrArg single (eγ hp.1)) (fun p hp => congrArg single (eδ hp.2))
    fun φ p hp => by simp only [Function.comp_apply, id, pairLoc, eγ hp.1, eδ hp.2])

/-- The sum of counts is the sum of the increments. -/
theorem crossSum_mul {P R : Chain S} (hP : ∀ γ ∈ P.support, Continuous γ)
    (hR : ∀ δ ∈ R.support, Continuous δ) (h : AreApart P R) :
    (crossSum P R : ℂ) * (2 * π * Complex.I) =
      ∑ γ ∈ P.support, ∑ δ ∈ R.support, (P γ : ℂ) * R δ * pairIncrement γ δ 0 1 0 1 := by
  simp only [crossSum, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, Rat.cast_sum,
    Rat.cast_mul, Rat.cast_intCast, Finset.sum_mul]
  refine Finset.sum_congr rfl fun γ hγ => Finset.sum_congr rfl fun δ hδ => ?_
  have e := crossCount_mul (f := id) continuous_id (hP γ hγ) (hR δ hδ) (h γ hγ δ hδ)
  simp only [Function.id_comp] at e
  linear_combination (P γ : ℂ) * (R δ : ℂ) * e

/-- The sum of counts of one path. -/
theorem crossSum_single_mul {γ : ℝ → S} (hγ : Continuous γ) {R : Chain S}
    (hR : ∀ δ ∈ R.support, Continuous δ) (h : ∀ δ ∈ R.support, EndsApart γ δ 0 1 0 1) :
    (crossSum (Finsupp.single γ 1) R : ℂ) * (2 * π * Complex.I) =
      ∑ δ ∈ R.support, (R δ : ℂ) * pairIncrement γ δ 0 1 0 1 := by
  have hs : (Finsupp.single γ (1 : ℚ)).support = {γ} := Finsupp.support_single _ one_ne_zero
  rw [crossSum_mul (fun γ' hγ' => by rw [hs, Finset.mem_singleton] at hγ'; rwa [hγ'])
    hR fun γ' hγ' => by rw [hs, Finset.mem_singleton] at hγ'; rwa [hγ'], hs, Finset.sum_singleton]
  simp

/-- **Two paths in one disc** with the same ends differ against a path by a function of its
ends. -/
theorem exists_pairIncrement_sub_eq (D : Disc S) {γ γ' : ℝ → S} (hγ : Continuous γ)
    (hγ' : Continuous γ') (hD : ∀ x, γ x ∈ D.set) (hD' : ∀ x, γ' x ∈ D.set) (h₀ : γ 0 = γ' 0)
    (h₁ : γ 1 = γ' 1) :
    ∃ w : S → ℂ, ∀ δ : ℝ → S, Continuous δ → EndsApart γ δ 0 1 0 1 →
      EndsApart γ' δ 0 1 0 1 →
        pairIncrement γ δ 0 1 0 1 - pairIncrement γ' δ 0 1 0 1 = w (δ 0) - w (δ 1) := by
  classical
  let φ : IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
    ⟨chartAt ℂ D.base, IsManifold.chart_mem_maximalAtlas D.base⟩
  refine ⟨fun p => if p ∈ φ.1.source ∧ φ.1 p ∈ closedBall D.centre D.radius then
    increment (fun x => φ.1 p - φ.1 (γ x)) 0 1 - increment (fun x => φ.1 p - φ.1 (γ' x)) 0 1
    else 0, fun δ hδ ha ha' => ?_⟩
  -- one glued function on the disc times the interval
  set B := closedBall (0 : ℂ) D.radius
  set K : Set (ℂ × ℝ) := B ×ˢ Icc (-1) 1
  let P : ℂ × ℝ → S := fun z => φ.1.symm (D.centre + z.1)
  let Q : ℂ × ℝ → S := fun z => δ z.2
  have hB : ∀ w ∈ B, D.centre + w ∈ φ.1.target := fun w hw => D.closedBall_subset (by
    simpa [B, dist_eq_norm] using hw)
  have hP : ContinuousOn P K :=
    φ.1.continuousOn_symm.comp (by fun_prop) fun z hz => hB _ hz.1
  obtain ⟨F, hFc, hF⟩ := exists_isGlued_resultant (K := K)
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    (fun z hz t ht => (((convex_closedBall _ _).prod (convex_Icc _ _)).smul_mem_of_zero_mem
      (mk_mem_prod (mem_closedBall_self D.radius_pos.le) (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1))
      hz ht))
    (f := fun z => single (P z)) (g := fun z => single (Q z))
    ((IND.continuous_single continuous_id).comp_continuousOn hP)
    (IND.continuous_single (hδ.comp continuous_snd)).continuousOn
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  -- its pullback along a path of the disc
  have hpull : ∀ {α : ℝ → S}, Continuous α → (∀ x, α x ∈ D.set) → EndsApart α δ 0 1 0 1 →
      rectIncrement (fun z => F (φ.1 (α z.1) - D.centre, z.2)) 0 1 0 1 =
        pairIncrement α δ 0 1 0 1 := by
    intro α hα hαD hαa
    have hm : ∀ x, φ.1 (α x) - D.centre ∈ B := fun x => by
      simpa [B, dist_eq_norm] using ball_subset_closedBall (D.mem_set_iff.1 (hαD x)).2
    have hcomp : ContinuousOn (fun z : ℝ × ℝ => (φ.1 (α z.1) - D.centre, z.2))
        (uIcc (0 : ℝ) 1 ×ˢ uIcc (0 : ℝ) 1) :=
      ((((φ.1.continuousOn.comp_continuous hα fun x => (D.mem_set_iff.1 (hαD x)).1).comp
        continuous_fst).sub continuous_const).prodMk continuous_snd).continuousOn
    refine pairIncrement_eq hα hδ hαa Subset.rfl (isGlued_congr
      (hF.comp hcomp fun z hz => ⟨hm _, by
        have := hz.2; rw [hI] at this; exact ⟨le_trans (by norm_num) this.1, this.2⟩⟩) ?_ ?_ fun ψ
            => ?_)
    · exact fun z _ => congrArg single (by
        simp [P, φ.1.left_inv (D.mem_set_iff.1 (hαD z.1)).1])
    · exact fun z _ => rfl
    · intro z _
      simp [pairLoc, P, Q, φ.1.left_inv (D.mem_set_iff.1 (hαD z.1)).1]
  rw [← hpull hγ hD ha, ← hpull hγ' hD' ha']
  -- the horizontal edges
  have key : ∀ t₀ ∈ Icc (0 : ℝ) 1, (∀ x ∈ Icc (0 : ℝ) 1, γ x ≠ δ t₀ ∧ γ' x ≠ δ t₀) →
      increment (fun x => F (φ.1 (γ x) - D.centre, t₀)) 0 1 -
        increment (fun x => F (φ.1 (γ' x) - D.centre, t₀)) 0 1 =
      if δ t₀ ∈ φ.1.source ∧ φ.1 (δ t₀) ∈ closedBall D.centre D.radius then
        increment (fun x => φ.1 (δ t₀) - φ.1 (γ x)) 0 1 -
          increment (fun x => φ.1 (δ t₀) - φ.1 (γ' x)) 0 1
      else 0 := by
    intro t₀ ht₀ hne
    have hmK : ∀ w ∈ B, (w, t₀) ∈ K := fun w hw => ⟨hw, le_trans (by norm_num) ht₀.1, ht₀.2⟩
    have hsmall : ∀ {α : ℝ → S}, (∀ x, α x ∈ D.set) → ∀ x, φ.1 (α x) - D.centre ∈ B := fun hα x => by
      simpa [B, dist_eq_norm] using ball_subset_closedBall (D.mem_set_iff.1 (hα x)).2
    have hcα : ∀ {α : ℝ → S}, Continuous α → (∀ x, α x ∈ D.set) →
        Continuous fun x => φ.1 (α x) - D.centre := fun hα hαD =>
      (φ.1.continuousOn.comp_continuous hα fun x => (D.mem_set_iff.1 (hαD x)).1).sub
        continuous_const
    have hlog : ∀ {h : ℂ → ℂ}, ContinuousOn h B → (∀ w ∈ B, h w ≠ 0) →
        increment (fun x => h (φ.1 (γ x) - D.centre)) 0 1 =
          increment (fun x => h (φ.1 (γ' x) - D.centre)) 0 1 := by
      intro h hh h0
      obtain ⟨L, hL, he⟩ := Complex.exists_continuousOn_log_of_starConvex
        ((convex_closedBall (0 : ℂ) D.radius).starConvex (mem_closedBall_self D.radius_pos.le))
        (mem_closedBall_self D.radius_pos.le) hh h0
      have e : ∀ {α : ℝ → S}, Continuous α → (∀ x, α x ∈ D.set) →
          increment (fun x => h (φ.1 (α x) - D.centre)) 0 1 =
            L (φ.1 (α 1) - D.centre) - L (φ.1 (α 0) - D.centre) := fun {α} hα hαD =>
        increment_eq (L := fun x => L (φ.1 (α x) - D.centre))
          (hL.comp_continuous (hcα hα hαD) (hsmall hαD)).continuousOn
          fun x _ => he _ (hsmall hαD x)
      rw [e hγ hD, e hγ' hD', h₀, h₁]
    split_ifs with hin
    · -- the end lies in the disc
      obtain ⟨s, hs, -, hFs⟩ := hF
      have hdom : ∀ w ∈ B, (w, t₀) ∈ chartDomain (fun z => single (P z)) (fun z => single (Q z)) φ :=
        fun w hw => ⟨fun p hp => by
          rw [mem_points_single.1 hp]; exact φ.1.map_target (hB w hw),
          fun p hp => by rw [mem_points_single.1 hp]; exact hin.1⟩
      have hval : ∀ w ∈ B, F (w, t₀) = s φ (w, t₀) * (φ.1 (δ t₀) - (D.centre + w)) := fun w hw => by
        rw [hFs φ _ (hmK w hw) (hdom w hw)]
        simp [resultant, single, pairProd_mk, P, Q, φ.1.right_inv (hB w hw)]
      have hsc : ContinuousOn (fun w => s φ (w, t₀)) B := fun w hw =>
        ContinuousWithinAt.comp (f := fun w => (w, t₀)) (hs φ _ (hmK w hw) (hdom w hw)).1
          (by fun_prop) fun w hw => hmK w hw
      have hs0 : ∀ w ∈ B, s φ (w, t₀) ≠ 0 := fun w hw => (hs φ _ (hmK w hw) (hdom w hw)).2
      have hsplit : ∀ {α : ℝ → S}, Continuous α → (∀ x, α x ∈ D.set) →
          (∀ x ∈ Icc (0 : ℝ) 1, α x ≠ δ t₀) →
          increment (fun x => F (φ.1 (α x) - D.centre, t₀)) 0 1 =
            increment (fun x => s φ (φ.1 (α x) - D.centre, t₀)) 0 1 +
              increment (fun x => φ.1 (δ t₀) - φ.1 (α x)) 0 1 := by
        intro α hα hαD hαne
        rw [← increment_mul (f := fun x => s φ (φ.1 (α x) - D.centre, t₀))
          (hsc.comp_continuous (hcα hα hαD) (hsmall hαD)).continuousOn
          (fun x _ => hs0 _ (hsmall hαD x))
          (g := fun x => φ.1 (δ t₀) - φ.1 (α x))
          (continuous_const.sub (φ.1.continuousOn.comp_continuous hα fun x =>
            (D.mem_set_iff.1 (hαD x)).1)).continuousOn]
        · exact increment_congr fun x _ => by simp [hval _ (hsmall hαD x)]
        · intro x hx h0
          rw [hI] at hx
          exact hαne x hx (φ.1.injOn (D.mem_set_iff.1 (hαD x)).1 hin.1 (sub_eq_zero.1 h0).symm)
      rw [hsplit hγ hD fun x hx => (hne x hx).1, hsplit hγ' hD' fun x hx => (hne x hx).2,
        hlog (h := fun w => s φ (w, t₀)) hsc hs0]
      exact add_sub_add_left_eq_sub _ _ _
    · -- the end lies outside
      refine sub_eq_zero.2 (hlog (h := fun w => F (w, t₀))
        (hFc.comp (by fun_prop) hmK) fun w hw => glued_pair_ne_zero hF (hmK w hw) fun h => hin ?_)
      simp only [P, Q] at h
      rw [← h]
      exact ⟨φ.1.map_target (hB w hw), by
        rw [φ.1.right_inv (hB w hw)]; simpa [B, dist_eq_norm] using hw⟩
  obtain ⟨a₁, a₂⟩ := endsApart_iff.1 ha
  obtain ⟨b₁, b₂⟩ := endsApart_iff.1 ha'
  have k₀ := key 0 (left_mem_Icc.2 zero_le_one) fun x hx => ⟨(a₁ x hx).1, (b₁ x hx).1⟩
  have k₁ := key 1 (right_mem_Icc.2 zero_le_one) fun x hx => ⟨(a₁ x hx).2, (b₁ x hx).2⟩
  simp only [rectIncrement, h₀, h₁]
  linear_combination k₀ - k₁

/-- **Replacement in a disc**: paths with the same ends in one disc have one crossing sum with a
cycle. -/
theorem crossSum_eq_of_disc (D : Disc S) {γ γ' : ℝ → S} (hγ : Continuous γ) (hγ' : Continuous γ')
    (hD : ∀ x, γ x ∈ D.set) (hD' : ∀ x, γ' x ∈ D.set) (h₀ : γ 0 = γ' 0) (h₁ : γ 1 = γ' 1)
    {R : Chain S} (hR : IsCycle R) (ha : ∀ δ ∈ R.support, EndsApart γ δ 0 1 0 1)
    (ha' : ∀ δ ∈ R.support, EndsApart γ' δ 0 1 0 1) :
    crossSum (Finsupp.single γ 1) R = crossSum (Finsupp.single γ' 1) R := by
  obtain ⟨w, hw⟩ := exists_pairIncrement_sub_eq D hγ hγ' hD hD' h₀ h₁
  have e : (crossSum (Finsupp.single γ 1) R : ℂ) * (2 * π * Complex.I) =
      crossSum (Finsupp.single γ' 1) R * (2 * π * Complex.I) := by
    rw [crossSum_single_mul hγ hR.continuous ha, crossSum_single_mul hγ' hR.continuous ha',
      ← sub_eq_zero, ← Finset.sum_sub_distrib]
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib, ← sum_ends_eq_zero hR.boundary w]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [Rat.smul_def]
    linear_combination -(R δ : ℂ) * hw δ (hR.continuous δ hδ) (ha δ hδ) (ha' δ hδ)
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero e

/-- **Composition** of paths adds their increments. -/
theorem pairIncrement_trans {a b c : S} (γ : Path a b) (γ' : Path b c) {δ : ℝ → S}
    (hδ : Continuous δ) (h : EndsApart γ.extend δ 0 1 0 1) (h' : EndsApart γ'.extend δ 0 1 0 1) :
    pairIncrement (γ.trans γ').extend δ 0 1 0 1 =
      pairIncrement γ.extend δ 0 1 0 1 + pairIncrement γ'.extend δ 0 1 0 1 := by
  set T := (γ.trans γ').extend
  let clamp : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  set δ' := δ ∘ clamp
  have hδ' : Continuous δ' := hδ.comp (continuous_subtype_val.comp continuous_projIcc)
  have eδ : EqOn δ δ' (uIcc 0 1) := fun t ht => by
    rw [uIcc_of_le zero_le_one] at ht
    simp [δ', clamp, projIcc_of_mem _ ht]
  obtain ⟨a₁, a₂⟩ := endsApart_iff.1 h
  obtain ⟨b₁, b₂⟩ := endsApart_iff.1 h'
  have hcl : ∀ t, clamp t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc 0 1 zero_le_one t).2
  have e0 : δ' 0 = δ 0 := (eδ left_mem_uIcc).symm
  have e1 : δ' 1 = δ 1 := (eδ right_mem_uIcc).symm
  have hext : ∀ {p q : S} (η : Path p q) (x : ℝ), η.extend x = η.extend (clamp x) := fun η x => by
    simp [clamp, Path.extend, IccExtend]
  have hTc : ∀ x, T x ≠ δ' 0 ∧ T x ≠ δ' 1 := fun x => by
    rw [e0, e1]
    rcases le_total x (1 / 2) with hx | hx
    · rw [Path.extend_trans_of_le_half _ _ hx, hext]
      exact a₁ _ (hcl _)
    · rw [Path.extend_trans_of_half_le _ _ hx, hext]
      exact b₁ _ (hcl _)
  have hT : ∀ x ∈ ({0, 1 / 2, 1} : Set ℝ), ∀ t, T x ≠ δ' t := fun x hx t => by
    rcases hx with rfl | rfl | rfl
    · simpa [T, δ'] using (a₂ _ (hcl t)).1
    · rw [Path.extend_trans_of_le_half _ _ le_rfl]
      simpa [δ'] using (a₂ _ (hcl t)).2
    · simpa [T, δ'] using (b₂ _ (hcl t)).2
  have hapart : ∀ {p q : S} (η : Path p q), EndsApart η.extend δ 0 1 0 1 →
      EndsApart η.extend δ' 0 1 0 1 := fun η hη => by
    rw [endsApart_iff] at hη ⊢
    rw [e0, e1]
    exact ⟨hη.1, fun t _ => hη.2 _ (hcl t)⟩
  have hTδ : EndsApart T δ' 0 1 0 1 := endsApart_iff.2 ⟨fun x _ => hTc x,
    fun t _ => ⟨hT 0 (by simp) t, hT 1 (by simp) t⟩⟩
  have half : ∀ {p q : S} (η : Path p q) (x₀ x₁ : ℝ) (α : ℝ → ℝ), Continuous α → α x₀ = 0 →
      α x₁ = 1 → EqOn T (η.extend ∘ α) (uIcc x₀ x₁) → EndsApart η.extend δ 0 1 0 1 →
      pairIncrement T δ' x₀ x₁ 0 1 = pairIncrement η.extend δ 0 1 0 1 := by
    intro p q η x₀ x₁ α hα h₀ h₁ heq hη
    obtain ⟨u₁, u₂⟩ := endsApart_iff.1 hη
    have hc : ∀ x, η.extend x ≠ δ' 0 ∧ η.extend x ≠ δ' 1 := fun x => by
      rw [e0, e1, hext]; exact u₁ _ (hcl x)
    have hA : EndsApart (η.extend ∘ α) δ' x₀ x₁ 0 1 := by
      rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
      · exact (hc _).1
      · exact (hc _).2
      · simpa [h₀, δ'] using (u₂ _ (hcl t)).1
      · simpa [h₁, δ'] using (u₂ _ (hcl t)).2
    rw [pairIncrement_congr (γ.trans γ').continuous_extend (η.continuous_extend.comp hα) hδ' hδ'
        heq (eqOn_refl _ _) hA,
      pairIncrement_congr η.continuous_extend η.continuous_extend hδ hδ' (eqOn_refl _ _) eδ
        (hapart η hη)]
    have := pairIncrement_comp (a := x₀) (b := x₁) (c := (0 : ℝ)) (d' := 1) (β := id)
      η.continuous_extend hδ' hα continuous_id (fun x => hc x) fun t => by
        rw [h₀, h₁]; simpa [δ'] using u₂ _ (hcl t)
    simpa [h₀, h₁] using this
  rw [pairIncrement_congr (γ.trans γ').continuous_extend (γ.trans γ').continuous_extend hδ hδ'
      (eqOn_refl _ _) eδ hTδ,
    ← pairIncrement_split_fst (m := 1 / 2) (γ.trans γ').continuous_extend hδ' hTc hT,
    half γ 0 (1 / 2) (fun x => 2 * x) (by fun_prop) (by simp) (by norm_num)
      (fun x hx => by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hx
        exact Path.extend_trans_of_le_half _ _ hx.2) h,
    half γ' (1 / 2) 1 (fun x => 2 * x - 1) (by fun_prop) (by norm_num) (by norm_num)
      (fun x hx => by
        rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hx
        exact Path.extend_trans_of_half_le _ _ hx.1) h']

/-- **Homotopy**: a homotopy of paths off the two ends of a fixed path keeps the increment. -/
theorem pairIncrement_eq_of_homotopic {E : Set S} {a b : ↥E} {γ γ' : Path a b}
    (h : γ.Homotopic γ') {δ : ℝ → S} (hδ : Continuous δ) (h₀ : δ 0 ∉ E) (h₁ : δ 1 ∉ E)
    (ha : ∀ t ∈ Icc (0 : ℝ) 1, (a : S) ≠ δ t) (hb : ∀ t ∈ Icc (0 : ℝ) 1, (b : S) ≠ δ t) :
    pairIncrement (fun x => (γ.extend x : S)) δ 0 1 0 1 =
      pairIncrement (fun x => (γ'.extend x : S)) δ 0 1 0 1 := by
  obtain ⟨H⟩ := h
  let G : ℝ → ℝ → S := fun r x => (H (projIcc 0 1 zero_le_one r, projIcc 0 1 zero_le_one x) : S)
  have hG : Continuous fun z : ℝ × ℝ => G z.1 z.2 :=
    continuous_subtype_val.comp (H.continuous.comp
      ((continuous_projIcc.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd)))
  have he : ∀ r ∈ Icc (0 : ℝ) 1, EndsApart (G r) δ 0 1 0 1 := fun r _ => endsApart_iff.2
    ⟨fun x _ => ⟨fun e => h₀ (e ▸ Subtype.prop _), fun e => h₁ (e ▸ Subtype.prop _)⟩,
      fun t ht => by
        simp only [G, projIcc_left, projIcc_right]
        exact ⟨by simpa using ha t ht, by simpa using hb t ht⟩⟩
  have e0 : G 0 = fun x => (γ.extend x : S) := funext fun x => by
    simp [G, Path.extend, IccExtend]
  have e1 : G 1 = fun x => (γ'.extend x : S) := funext fun x => by
    simp [G, Path.extend, IccExtend]
  have := pairIncrement_eq_of_homotopy hG (Δ := fun _ => δ) (hδ.comp continuous_snd) he
  rwa [e0, e1] at this

/-- **The crossing sum is alternating** on apart chains. -/
theorem crossSum_swap {P R : Chain S} (hP : ∀ γ ∈ P.support, Continuous γ)
    (hR : ∀ δ ∈ R.support, Continuous δ) (h : AreApart P R) : crossSum P R = -crossSum R P := by
  have h' : AreApart R P := fun δ hδ γ hγ => endsApart_swap (h γ hγ δ hδ)
  have e : (crossSum P R : ℂ) * (2 * π * Complex.I) =
      ((-crossSum R P : ℚ) : ℂ) * (2 * π * Complex.I) := by
    rw [Rat.cast_neg, neg_mul, crossSum_mul hP hR h, crossSum_mul hR hP h', Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun δ hδ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [pairIncrement_swap (hR δ hδ) (hP γ hγ) (h' δ hδ γ hγ)]
    ring
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero e

end FloerTheory.AbsoluteGrading
