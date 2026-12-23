/-
The values of a periodic domain change along a path by its crossings with the boundary.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.PathLemma
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.PathClass
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.QuadraticIndex
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Index.PathPairing
import Canon.Lemmas.FurtherNotions.TriangleChern.CrossingNumber

/-!
# Periodic domains along paths

The value of a triply periodic domain at the end of a path less that at its start is the number of
times that the path crosses the circles from their right to their left, each weighted by its
coefficient in the boundary of the domain.

## Main results

* `FurtherNotions.TriangleChern.sum_passNumber_eq_sub`: the identity.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
  SymmetricProductSpace FloerAnalysis FloerAnalysis.IND FloerAnalysis.Increment
  FloerTheory.NegativeDefinite
open scoped Manifold ContDiff Topology Real

namespace FurtherNotions.TriangleChern

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {z : S}

omit [Nonempty S] in
/-- The families of a pointed triple are families of curves. -/
private theorem curveFamilies_of_triple (h : IsPointedTriple a b c z) :
    IsCurveFamily a ∧ IsCurveFamily b ∧ IsCurveFamily c :=
  ⟨Diag.isCurveFamily_of_isSmoothEmbedding h.2.1.1 h.2.1.2.1,
    Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.1.1 h.2.2.1.2.1,
    Diag.isCurveFamily_of_isSmoothEmbedding h.2.2.2.1.1 h.2.2.2.1.2.1⟩

/-- A full turn of a closed curve against a path off the base point of the turn. -/
theorem pairIncrement_turn_eq {g γ : Circle → S} (hg : Continuous g) (hγ : Continuous γ) {θ : ℝ}
    (hbase : AvoidsAt γ g θ) (h₀ : AvoidsAt g γ 0) (h₁ : AvoidsAt g γ 1) :
    pairIncrement (γ ∘ Circle.exp) (g ∘ Circle.exp) θ (θ + 2 * π) 0 1 =
      -(passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt γ θ) : ℂ) *
        (2 * π * Complex.I) := by
  rw [neg_mul, passNumber_single_mul (p := fun x => g (Circle.exp x))
    (hg.comp Circle.exp.continuous) hγ (fun x => (hbase _).symm) h₀ h₁]
  refine pairIncrement_swap (hg.comp Circle.exp.continuous) (hγ.comp Circle.exp.continuous) ?_
  rintro ⟨x, t⟩ (⟨-, rfl | rfl⟩ | ⟨rfl | rfl, -⟩)
  · exact (hbase _).symm
  · exact ((by simpa using hbase.add_turns 1 : AvoidsAt γ g (θ + 2 * π)) _).symm
  exacts [h₀ _, h₁ _]

/-- The windings of a triangle about the points off the circles are the multiplicities of its
class. -/
theorem exists_windings {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u) :
    ∃ n : S → ℤ, (∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (n w)) ∧
      ∀ p ∈ offTriple a b c, ∀ m, IsTriangleMultiplicity p
        (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
          (torus (range ∘ c)) x y v) m → m = n p := by
  have hex : ∀ w, ∃ m, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u m := fun w => by
    by_cases hw : (∀ k t, a k t ≠ w) ∧ (∀ k t, b k t ≠ w) ∧ ∀ k t, c k t ≠ w
    · have h₁ : ∀ k, w ∉ range (a k) := fun k ⟨t, e⟩ => hw.1 k t e
      have h₂ : ∀ k, w ∉ range (b k) := fun k ⟨t, e⟩ => hw.2.1 k t e
      have h₃ : ∀ k, w ∉ range (c k) := fun k ⟨t, e⟩ => hw.2.2 k t e
      obtain ⟨m, hm⟩ := exists_isTriangleMultiplicity (a := range ∘ a) (b := range ∘ b)
        (c := range ∘ c) h₁ h₂ h₃ (Quot.mk _ ⟨u, hu⟩)
      exact ⟨m, fun _ _ _ => (isTriangleMultiplicity_mk_iff h₁ h₂ h₃ hu).1 hm⟩
    · exact ⟨0, fun h₁ h₂ h₃ => absurd ⟨h₁, h₂, h₃⟩ hw⟩
  choose n hn using hex
  refine ⟨n, hn, fun p hp m hm => ?_⟩
  simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
    not_exists] at hp
  exact ((isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ b) (c := range ∘ c)
    hp.1.1 hp.1.2 hp.2 hu).1 hm).unique SymmetricProductSpace.isQuotientMap_mk.surjective
      (hn p (fun k t e => hp.1.1 k ⟨t, e⟩) (fun k t e => hp.1.2 k ⟨t, e⟩)
        fun k t e => hp.2 k ⟨t, e⟩)

/-- The identity for a path that is read from a closed curve and avoids the vertices. -/
theorem sum_passNumber_eq_sub_of_avoids (h : IsPointedTriple a b c z) (hd : 0 < d)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    {g : Circle → S} (hg : Continuous g) (h₀ : g (Circle.exp 0) ∈ offTriple a b c)
    (h₁ : g (Circle.exp 1) ∈ offTriple a b c)
    (hvert : ∀ p, p ∈ points x ∨ p ∈ points y ∨ p ∈ points v → ∀ t, p ≠ g t) :
    ∑ k, ja k * passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt (a k) 0) +
      ∑ k, jb k * passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt (b k) 0) +
      ∑ k, jc k * passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt (c k) 0) =
      P (g (Circle.exp 1)) - P (g (Circle.exp 0)) := by
  obtain ⟨ha, hb, hc⟩ := curveFamilies_of_triple h
  have hab : Crosses a b := fun i j s t e h0 =>
    h.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hac : Crosses a c := fun i j s t e h0 =>
    h.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  have hbc : Crosses b c := fun i j s t e h0 =>
    h.2.2.2.2.2.2.1 i j s t e (by simp [crossingSign, h0])
  obtain ⟨n, hn, hnm⟩ := exists_windings hu
  obtain ⟨ψ', k₀, hk⟩ := FloerTheory.AbsoluteGrading.exists_isTranslatedBy_of_pos h hd
    (Quot.mk _ ⟨u, hu⟩ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b))
      (torus (range ∘ c)) x y v) ⟨ja, jb, jc, hP⟩
  obtain ⟨⟨u', hu'⟩, rfl⟩ := Quot.exists_rep ψ'
  obtain ⟨n', hn', hnm'⟩ := exists_windings hu'
  have hff : ∀ p ∈ offTriple a b c, n' p = n p + P p + k₀ := fun p hp => by
    obtain ⟨m, hm, hm'⟩ := hk p hp
    rw [← hnm p hp m hm]
    exact (hnm' p hp _ hm').symm
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨va, hva⟩ := exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨vc, hvc⟩ := exists_isBoundaryLift hc (hedge 1 (by omega))
  obtain ⟨vb, hvb⟩ := exists_isBoundaryLift hb (hedge 2 (by omega))
  obtain ⟨va', vc', vb', ma, mb, mc, H⟩ := exists_hasTurnedLifts ha hb hc hu hu' hva hvc hvb
  obtain ⟨rfl, rfl, rfl⟩ := H.eq_jumps ha hb hc hab hbc hac hn hn' hP hff
  -- the ends of the edges
  set W : Set S := {p | p ∈ points x ∨ p ∈ points y ∨ p ∈ points v} with hW
  obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
  have hx₀ : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_neg_pi_div_two_mul_I, hfx]
  have hv₁ : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v := by
    rw [ModelDisk.exp_pi_div_two_mul_I', hfv]
  have hy₂ : diskExtension u (Complex.exp ((π : ℝ) * Complex.I)) = y := by
    rw [Complex.exp_pi_mul_I, hfy]
  have hx₃ : diskExtension u (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x := by
    rw [ModelDisk.exp_three_pi_div_two_mul_I, hfx]
  have hxW : ∀ p ∈ points x, p ∈ W := fun p hp => Or.inl hp
  have hyW : ∀ p ∈ points y, p ∈ W := fun p hp => Or.inr (Or.inl hp)
  have hvW : ∀ p ∈ points v, p ∈ W := fun p hp => Or.inr (Or.inr hp)
  have ea := ends_mem_of_isBoundaryLift neg_pi_div_two_le_pi_div_two H.first hx₀ hv₁ hxW hvW
  have ec := ends_mem_of_isBoundaryLift (by linarith [Real.pi_pos]) H.third hv₁ hy₂ hvW hyW
  have eb := ends_mem_of_isBoundaryLift (by linarith [Real.pi_pos]) H.second hy₂ hx₃ hyW hxW
  -- the two triangles against the path
  have hgc : Continuous (g ∘ Circle.exp) := hg.comp Circle.exp.continuous
  have hoff : ∀ {p}, p ∈ offTriple a b c → (∀ k t, a k t ≠ p) ∧ (∀ k t, b k t ≠ p) ∧
      (∀ k t, c k t ≠ p) ∧ p ∉ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) :=
    fun {p} hp => by
      simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
        not_exists, mem_range] at hp ⊢
      exact ⟨hp.1.1, hp.1.2, hp.2, hp.1.1, hp.1.2, hp.2⟩
  obtain ⟨a₀, b₀, c₀, U₀⟩ := hoff h₀
  obtain ⟨a₁, b₁, c₁, U₁⟩ := hoff h₁
  have e₀ := FloerTheory.AbsoluteGrading.boundary_pairIncrement_eq ha hb hc hu H.first H.third
    H.second hgc U₀ U₁ (fun p hp t => hvert p hp _) (hn _ a₀ b₀ c₀) (hn _ a₁ b₁ c₁)
  have e₁ := FloerTheory.AbsoluteGrading.boundary_pairIncrement_eq ha hb hc hu' H.first' H.third'
    H.second' hgc U₀ U₁ (fun p hp t => hvert p hp _) (hn' _ a₀ b₀ c₀) (hn' _ a₁ b₁ c₁)
  simp only [H.first_start, H.third_start, H.second_start, H.first_end, H.third_end,
    H.second_end] at e₁
  have hturn : ∀ {e : Fin d → Circle → S} {x₀ x₁ : Fin d → ℝ}, (∀ k, Continuous (e k)) →
      (∀ k, e k (Circle.exp (x₀ k)) ∈ W ∧ e k (Circle.exp (x₁ k)) ∈ W) →
      (∀ k t, e k t ≠ g (Circle.exp 0)) → (∀ k t, e k t ≠ g (Circle.exp 1)) → ∀ m : Fin d → ℤ,
      ∑ k, pairIncrement (e k ∘ Circle.exp) (g ∘ Circle.exp) (x₀ k) (x₁ k + m k * (2 * π)) 0 1 =
        ∑ k, pairIncrement (e k ∘ Circle.exp) (g ∘ Circle.exp) (x₀ k) (x₁ k) 0 1 -
          ((∑ k, m k * passNumber (fun x => single (g (Circle.exp x)))
            (fun _ => loopAt (e k) 0) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    intro e x₀ x₁ he hx g₀ g₁ m
    have hW' : ∀ {k : Fin d} {θ : ℝ}, e k (Circle.exp θ) ∈ W → AvoidsAt (e k) g θ :=
      fun hk t => hvert _ hk t
    have g₀' : ∀ k, AvoidsAt g (e k) 0 := fun k t => (g₀ k t).symm
    have g₁' : ∀ k, AvoidsAt g (e k) 1 := fun k t => (g₁ k t).symm
    rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pairIncrement_add_turns_fst (he k) hg (hW' (hx k).1) (hW' (hx k).2) (g₀' k) (g₁' k),
      pairIncrement_turn_eq hg (he k) (hW' (hx k).1) (g₀' k) (g₁' k),
      passNumber_loopAt (he k) (T := fun x => single (g (Circle.exp x)))
        (IND.continuous_single hgc).continuousOn (fun t ht => g₀ k t (mem_points_single.1 ht))
        (fun t ht => g₁ k t (mem_points_single.1 ht)) 0 (x₀ k)]
    push_cast
    ring
  simp only [Function.comp_apply] at e₀ e₁
  rw [hturn ha.continuous ea a₀ a₁, hturn hb.continuous eb b₀ b₁, hturn hc.continuous ec c₀ c₁]
    at e₁
  rw [hff _ h₀, hff _ h₁] at e₁
  have key : ((∑ k, ma k * passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt (a k) 0)
      + ∑ k, mb k * passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt (b k) 0) +
      ∑ k, mc k * passNumber (fun x => single (g (Circle.exp x))) (fun _ => loopAt (c k) 0) : ℤ) :
        ℂ) * (2 * π * Complex.I) =
      ((P (g (Circle.exp 1)) - P (g (Circle.exp 0)) : ℤ) : ℂ) * (2 * π * Complex.I) := by
    push_cast at e₀ e₁ ⊢
    linear_combination e₀ - e₁
  exact_mod_cast mul_right_cancel₀ Complex.two_pi_I_ne_zero key

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Every path is read from a closed curve. -/
theorem exists_closed_curve {p q : S} (T : Path p q) : ∃ g : Circle → S, Continuous g ∧
    range g ⊆ range T ∧ ∀ x ∈ Icc (0 : ℝ) 1, g (Circle.exp x) = T.extend x := by
  refine ⟨fun w => T.extend (Real.arccos (w : ℂ).re), by fun_prop, ?_, fun x hx => ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact T.extend_range ▸ mem_range_self _
  · have e : (Circle.exp x : ℂ).re = Real.cos x := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    exact congrArg T.extend ((congrArg Real.arccos e).trans
      (Real.arccos_cos hx.1 (by linarith [hx.2, Real.pi_gt_three])))

/-- **A periodic domain along a path**: its values change by the crossings of the path with the
circles, weighted by the boundary of the domain. -/
theorem sum_passNumber_eq_sub (h : IsPointedTriple a b c z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) {p q : S}
    (T : Path p q) (hp : p ∈ offTriple a b c) (hq : q ∈ offTriple a b c) :
    ∑ k, ja k * passNumber (fun x => single (T.extend x)) (fun _ => loopAt (a k) 0) +
      ∑ k, jb k * passNumber (fun x => single (T.extend x)) (fun _ => loopAt (b k) 0) +
      ∑ k, jc k * passNumber (fun x => single (T.extend x)) (fun _ => loopAt (c k) 0) =
      P q - P p := by
  have := h.1.connectedSpace
  obtain rfl | hd := Nat.eq_zero_or_pos d
  · have hoff : offTriple a b c = univ := by simp [offTriple, Manifold3.circleSet]
    have hpq : q ∈ connectedComponentIn (offTriple a b c) p := by
      rw [hoff, connectedComponentIn_univ]
      exact mem_of_mem_of_subset (mem_univ q) (by rw [PreconnectedSpace.connectedComponent_eq_univ])
    simp [hP.1 p hp q hpq]
  have hc : ∀ {p}, p ∈ offTriple a b c → (∀ k t, a k t ≠ p) ∧ (∀ k t, b k t ≠ p) ∧
      (∀ k t, c k t ≠ p) := fun {p} hp => by
    simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_range] at hp
    exact ⟨hp.1.1, hp.1.2, hp.2⟩
  -- a path off the vertices
  set W : Set S := {p | p ∈ points x ∨ p ∈ points y ∨ p ∈ points v} with hW
  have hWf : W.Finite := (points x).finite_toSet.union
    ((points y).finite_toSet.union (points v).finite_toSet)
  have hWU : ∀ {p}, p ∈ offTriple a b c → p ∉ W := fun {p} hp hpW => by
    obtain ⟨hfx, hfy, hfv⟩ := diskExtension_vertices hu
    have hU : p ∈ (⋃ k, range (a k)) ∪ ((⋃ k, range (b k)) ∪ ⋃ k, range (c k)) := by
      rcases hpW with h' | h' | h'
      exacts [mem_circles_of_triangle hu (z := -Complex.I) (by simp) (hfx ▸ h'),
        mem_circles_of_triangle hu (z := -1) (by simp) (hfy ▸ h'),
        mem_circles_of_triangle hu (z := Complex.I) (by simp) (hfv ▸ h')]
    exact hp (hU.elim (fun h' => Or.inl (Or.inl h')) fun h' =>
      h'.elim (fun h'' => Or.inl (Or.inr h'')) Or.inr)
  obtain ⟨T', hT, hd'⟩ :=
    FloerTheory.AbsoluteGrading.exists_homotopic_avoiding hWf T (hWU hp) (hWU hq)
  obtain ⟨g, hg, hgr, hgT⟩ := exists_closed_curve T'
  have g₀ : g (Circle.exp 0) = p := by rw [hgT 0 (by simp), T'.extend_zero]
  have g₁ : g (Circle.exp 1) = q := by rw [hgT 1 (by simp), T'.extend_one]
  have key := sum_passNumber_eq_sub_of_avoids h hd hu hP hg (g₀ ▸ hp) (g₁ ▸ hq)
    fun o ho t e => disjoint_left.1 hd' (hgr (mem_range_self t)) (e ▸ ho)
  have hpass : ∀ {e : Circle → S}, Continuous e → (∀ t, e t ≠ p) → (∀ t, e t ≠ q) →
      passNumber (fun x => single (T.extend x)) (fun _ => loopAt e 0) =
        passNumber (fun x => single (g (Circle.exp x))) fun _ => loopAt e 0 := by
    intro e he hep heq
    have hp' : ∀ t, e t ∉ points (single p) := fun t ht => hep t (mem_points_single.1 ht)
    have hq' : ∀ t, e t ∉ points (single q) := fun t ht => heq t (mem_points_single.1 ht)
    refine (passNumber_eq_of_homotopic (hT.map ⟨single, IND.continuous_single continuous_id⟩) he
      hp' hq' 0).trans (passNumber_congr (T := fun x => single (T'.extend x))
        ⟨(IND.continuous_single T'.continuous_extend).continuousOn,
          ((continuous_loopAt he 0).comp continuous_snd).continuousOn,
          fun _ _ => loopAt_zero_eq e 0⟩ (fun t _ => ?_) (fun t _ => ?_)
        (fun x hx => by rw [hgT x hx]) fun _ _ _ _ => rfl).symm
    · rw [T'.extend_zero]
      exact hp' _
    · rw [T'.extend_one]
      exact hq' _
  obtain ⟨a₀, b₀, c₀⟩ := hc hp
  obtain ⟨a₁, b₁, c₁⟩ := hc hq
  obtain ⟨fa, fb, fc⟩ := curveFamilies_of_triple h
  rw [g₀, g₁] at key
  rw [← key]
  simp only [fun k => hpass (fa.continuous k) (a₀ k) (a₁ k),
    fun k => hpass (fb.continuous k) (b₀ k) (b₁ k),
    fun k => hpass (fc.continuous k) (c₀ k) (c₁ k)]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The sum of the values at the entries of a tuple. -/
theorem tupleSum_mk (P : S → ℤ) (p : Fin d → S) : tupleSum P (mk p) = ∑ i, P (p i) := by
  rw [tupleSum, points_mk, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  rfl

/-- **A periodic domain along a path of tuples.** -/
theorem sum_passNumber_eq_tupleSum_sub (h : IsPointedTriple a b c z)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    {A B : SymmetricProductSpace S d} (T : Path A B) (hA : ∀ p ∈ points A, p ∈ offTriple a b c)
    (hB : ∀ p ∈ points B, p ∈ offTriple a b c) :
    ∑ k, ja k * passNumber T.extend (fun _ => loopAt (a k) 0) +
      ∑ k, jb k * passNumber T.extend (fun _ => loopAt (b k) 0) +
      ∑ k, jc k * passNumber T.extend (fun _ => loopAt (c k) 0) = tupleSum P B - tupleSum P A := by
  obtain ⟨p₀, rfl⟩ := mk_surjective A
  obtain ⟨p₁, L, _, rfl, hL⟩ := LoopLift.exists_lift T p₀ rfl
  set l : ∀ i, Path (p₀ i) (p₁ i) := fun i => L.map (continuous_apply i)
  have h₀ : ∀ i, p₀ i ∈ offTriple a b c := fun i => hA _ (mem_points_mk.2 ⟨i, rfl⟩)
  have h₁ : ∀ i, p₁ i ∈ offTriple a b c := fun i => hB _ (mem_points_mk.2 ⟨i, rfl⟩)
  have hpass : ∀ {e : Circle → S}, Continuous e → (∀ p ∈ offTriple a b c, ∀ t, e t ≠ p) →
      passNumber T.extend (fun _ => loopAt e 0) =
        ∑ i, passNumber (fun x => single ((l i).extend x)) fun _ => loopAt e 0 := by
    intro e he hoff
    rw [passNumber_eq_of_homotopic hL he (fun t ht => ?_) (fun t ht => ?_) 0]
    · exact passNumber_mk (fun i => (l i).continuous_extend.continuousOn)
        ((continuous_loopAt he 0).comp continuous_snd).continuousOn (fun _ _ => loopAt_zero_eq e 0)
        (fun i t _ e' => hoff _ (h₀ i) _ (e'.trans (l i).extend_zero))
        fun i t _ e' => hoff _ (h₁ i) _ (e'.trans (l i).extend_one)
    · exact hoff _ (hA _ ht) t rfl
    · exact hoff _ (hB _ ht) t rfl
  have hc : (∀ p ∈ offTriple a b c, ∀ k t, a k t ≠ p) ∧ (∀ p ∈ offTriple a b c, ∀ k t, b k t ≠ p) ∧
      ∀ p ∈ offTriple a b c, ∀ k t, c k t ≠ p := by
    simp only [offTriple, Manifold3.circleSet, mem_compl_iff, mem_union, mem_iUnion, not_or,
      not_exists, mem_range]
    exact ⟨fun p hp => hp.1.1, fun p hp => hp.1.2, fun p hp => hp.2⟩
  obtain ⟨fa, fb, fc⟩ := curveFamilies_of_triple h
  rw [tupleSum_mk, tupleSum_mk, ← Finset.sum_sub_distrib,
    ← Finset.sum_congr rfl fun i _ => sum_passNumber_eq_sub h hu hP (l i) (h₀ i) (h₁ i)]
  simp only [fun k => hpass (fa.continuous k) fun p hp => hc.1 p hp k,
    fun k => hpass (fb.continuous k) fun p hp => hc.2.1 p hp k,
    fun k => hpass (fc.continuous k) fun p hp => hc.2.2 p hp k,
    Finset.mul_sum, Finset.sum_add_distrib]
  exact congrArg₂ _ (congrArg₂ _ Finset.sum_comm Finset.sum_comm) Finset.sum_comm

end FurtherNotions.TriangleChern

end
