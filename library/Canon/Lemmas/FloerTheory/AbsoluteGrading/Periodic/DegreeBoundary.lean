/-
Periodic domains of a triple from their boundaries.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DegreeRelation
import Canon.Lemmas.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.Translates
import Canon.Lemmas.Topology.Bruschlinsky

/-!
# The boundaries of triply periodic domains

A combination of whole circles of a pointed triple is the boundary of a triply periodic domain
exactly when it is null in homology, that is, when every map of the surface to the circle has
total degree zero along it.  One direction is the degree relation.  For the other, a class of
triangles with its edges continued by the whole circles still bounds a triangle, and the
difference of the two domains, made zero at the basepoint, is the periodic domain; so the new
class is the translate of the old one.

## Main results

* `FloerTheory.AbsoluteGrading.circleSum_add_add_eq_zero`,
  `FloerTheory.AbsoluteGrading.sum_smul_degree_eq_zero`: a boundary is null in homology.
* `FloerTheory.AbsoluteGrading.exists_periodicBoundary_translate`: a null combination is the
  boundary of a periodic domain, by which some class of triangles is translated.
-/

open scoped Manifold Topology Real
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Surgery

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {a b c : Fin d → Circle → S} {z : S}

/-- A family of attaching circles is a family of curves. -/
private theorem attaching_isCurveFamily {g : Fin d → Circle → S} {z : S}
    (h : IsAttachingFamily g z) : IsCurveFamily g :=
  Diag.isCurveFamily_of_isSmoothEmbedding h.1 h.2.1

omit [RiemannSurface S] in
/-- Transverse families cross. -/
private theorem transverse_crosses {g g' : Fin d → Circle → S}
    (h : IsTransversePair g g') : Crosses g g' :=
  fun i j s t e h0 => h i j s t e (by simp [crossingSign, h0])

/-- The whole circles of a combination, as a functional on the classes of maps to the circle. -/
def circleSum (g : Fin d → Circle → S) (hg : ∀ k, Continuous (g k)) (j : Fin d → ℤ) :
    Bruschlinsky.H1 S →ₗ[ℤ] ℤ :=
  ∑ k, j k • Bruschlinsky.degree ⟨g k, hg k⟩

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The functional of a combination on the class of a map. -/
theorem circleSum_cls (g : Fin d → Circle → S) (hg : ∀ k, Continuous (g k)) (j : Fin d → ℤ)
    (u : C(S, Circle)) : circleSum g hg j (Bruschlinsky.cls u) =
      ∑ k, j k * Circle.degree (u.comp ⟨g k, hg k⟩) := by
  simp [circleSum, LinearMap.sum_apply]

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- Whole turns at the end of an edge add to its passages. -/
theorem crossCount_add_int_mul (θ s t : ℝ) (j : ℤ) :
    crossCount θ s (t + j * (2 * π)) = crossCount θ s t + j := by
  rw [crossCount, crossCount, show (t + j * (2 * π) - θ) / (2 * π) = (t - θ) / (2 * π) + j by
    field_simp; exact add_sub_right_comm _ _ _, Int.floor_add_intCast]
  exact add_sub_right_comm _ _ _

omit [RiemannSurface S] in
/-- A jump read at every angle off a set is a jump across the circle. -/
theorem hasCircleJump_of_forall_hasJump {P : S → ℤ} {others : Set S} {γ : Circle → S} {k : ℤ}
    (h : ∀ θ, γ (Circle.exp θ) ∉ others → HasJump P γ θ k) : HasCircleJump P others γ k := by
  intro s hs
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  filter_upwards [h θ hs] with ε hε
  simpa only [sidePoint, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg] using hε

/-- **The boundary of a triply periodic domain** of crossing families is null in homology. -/
theorem circleSum_add_add_eq_zero [CompactSpace S] (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    circleSum a ha.continuous ja + circleSum b hb.continuous jb + circleSum c hc.continuous jc =
      0 := by
  obtain ⟨hcon, -, hja, hjb, hjc⟩ := hP
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, rfl⟩ := Bruschlinsky.cls_surjective x
  set C : Fin 3 → Fin d → Circle → S := ![a, b, c] with hC
  set J : Fin 3 → Fin d → ℤ := ![ja, jb, jc] with hJ
  have hCf : ∀ i, IsCurveFamily (C i) := fun i => by fin_cases i <;> assumption
  choose H hH using fun i k => exists_isCircleLift u ((hCf i).continuous k)
  have hfin' : ∀ {g g' : Fin d → Circle → S}, IsCurveFamily g → IsCurveFamily g' → Crosses g g' →
      ∀ k l, (range (g k) ∩ range (g' l)).Finite := by
    intro g g' hg hg' hx k l
    refine ((finite_crossings hg hg' hx k l).image fun p => g k p.1).subset ?_
    rintro _ ⟨⟨s, rfl⟩, t, ht⟩
    exact ⟨(s, t), ht.symm, rfl⟩
  have hset : (⋃ i, ⋃ k, range (C i k)) = circleSet a ∪ circleSet b ∪ circleSet c := by
    ext p
    simp [hC, Fin.exists_fin_succ, circleSet, or_assoc]
  have hcl : IsClosed (circleSet a ∪ circleSet b ∪ circleSet c) :=
    have hclosed : ∀ {g : Fin d → Circle → S}, IsCurveFamily g → IsClosed (circleSet g) :=
      fun hg => isClosed_iUnion_of_finite fun i => (isCompact_range (hg.continuous i)).isClosed
    ((hclosed ha).union (hclosed hb)).union (hclosed hc)
  have key := sum_jump_mul_degree_eq_zero hCf (f := P) (A := J) (u := u) (H := H) ?_ ?_ ?_ hH
    (n := fun i k => Circle.degree (u.comp ⟨C i k, (hCf i).continuous k⟩))
    (fun i k θ => Circle.lift_add_two_pi (f := u.comp ⟨C i k, (hCf i).continuous k⟩) (hH i k).1
      (hH i k).2 θ)
  · rw [Fin.sum_univ_three] at key
    simpa [circleSum_cls, hC, hJ] using key
  · intro i j hij k l
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact hfin' ha hb hab k l
      | exact hfin' ha hc hac k l
      | exact hfin' hb hc hbc k l
      | (rw [inter_comm]; exact hfin' ha hb hab l k)
      | (rw [inter_comm]; exact hfin' ha hc hac l k)
      | (rw [inter_comm]; exact hfin' hb hc hbc l k)
  · intro p hp
    rw [hset] at hp
    exact HS.eventually_eq_of_components hcl hcon hp
  · intro i k θ h
    have hown : ∀ {g : Fin d → Circle → S} {T : Set S}, IsCurveFamily g → g k (Circle.exp θ) ∉ T →
        g k (Circle.exp θ) ∉ otherCircles g T k := by
      rintro g T hg hT (hm | hm)
      · exact hT hm
      · obtain ⟨j, hj, hm⟩ := mem_iUnion₂.1 hm
        exact disjoint_left.1 (hg.disjoint (Ne.symm hj)) (mem_range_self _) hm
    fin_cases i
    · refine Translates.hasJump_of_hasCircleJump (hja k) (hown ha ?_)
      rintro (hm | hm)
      exacts [h (mem_iUnion₂.2 ⟨1, by decide, hm⟩), h (mem_iUnion₂.2 ⟨2, by decide, hm⟩)]
    · refine Translates.hasJump_of_hasCircleJump (hjb k) (hown hb ?_)
      rintro (hm | hm)
      exacts [h (mem_iUnion₂.2 ⟨0, by decide, hm⟩), h (mem_iUnion₂.2 ⟨2, by decide, hm⟩)]
    · refine Translates.hasJump_of_hasCircleJump (hjc k) (hown hc ?_)
      rintro (hm | hm)
      exacts [h (mem_iUnion₂.2 ⟨0, by decide, hm⟩), h (mem_iUnion₂.2 ⟨1, by decide, hm⟩)]

/-- **The boundary of a triply periodic domain** of a pointed triple is null in homology. -/
theorem sum_smul_degree_eq_zero (hT : IsPointedTriple a b c z) {P : S → ℤ}
    {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    circleSum a (attaching_isCurveFamily hT.2.1).continuous ja +
      circleSum b (attaching_isCurveFamily hT.2.2.1).continuous jb +
      circleSum c (attaching_isCurveFamily hT.2.2.2.1).continuous jc = 0 := by
  have := hT.1.compactSpace
  obtain ⟨-, ha, hb, hc, hab, hac, hbc, -⟩ := hT
  exact circleSum_add_add_eq_zero (attaching_isCurveFamily ha) (attaching_isCurveFamily hb)
    (attaching_isCurveFamily hc) (transverse_crosses hab) (transverse_crosses hac)
    (transverse_crosses hbc) hP

variable [Nonempty S] {x y v : SymmetricProductSpace S d}

/-- **A combination of whole circles that is null in homology is the boundary of a triply
periodic domain**, and every class of triangles has a translate by this domain. -/
theorem exists_periodicBoundary_translate (hT : IsPointedTriple a b c z) (hd : 0 < d)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    {ja jb jc : Fin d → ℤ}
    (hj : circleSum a (attaching_isCurveFamily hT.2.1).continuous ja +
      circleSum b (attaching_isCurveFamily hT.2.2.1).continuous jb +
      circleSum c (attaching_isCurveFamily hT.2.2.2.1).continuous jc = 0) :
    ∃ P ψ', HasPeriodicBoundary a b c z P ja jb jc ∧ IsTranslatedBy ψ ψ' P := by
  have ha := attaching_isCurveFamily hT.2.1
  have hb := attaching_isCurveFamily hT.2.2.1
  have hc := attaching_isCurveFamily hT.2.2.2.1
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, hA, hC, hB, hsum⟩ :=
    exists_triangle_edges ha hb hc ψ
  have hexp : ∀ (r : ℝ) (j : ℤ), Circle.exp (r + j * (2 * π)) = Circle.exp r := fun r j => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  obtain ⟨ψ', f', hconst', hmult', hA', hC', hB'⟩ := exists_triangleClass_of_arcs hT.1
    (show 2 ≤ d ∨ (d = 1 ∧ d ≤ 1) by omega) ha hb hc (sa := sa)
    (ea := fun k => ea k + ja k * (2 * π)) (sb := sb) (eb := fun k => eb k + jb k * (2 * π))
    (sc := sc) (ec := fun k => ec k + jc k * (2 * π)) (x := x) (y := y) (v := v) hA.start
    (by simpa only [hexp] using hA.finish) hC.start (by simpa only [hexp] using hC.finish)
    hB.start (by simpa only [hexp] using hB.finish) fun u Ha Hb Hc la lb lc => by
      have hu := LinearMap.congr_fun hj (Bruschlinsky.cls u)
      simp only [LinearMap.add_apply, circleSum_cls, LinearMap.zero_apply] at hu
      have hshift : ∀ {g : Fin d → Circle → S} (hg : ∀ k, Continuous (g k)) {H : Fin d → ℝ → ℝ},
          (∀ k, IsCircleLift u (g k) (H k)) → ∀ (s e : Fin d → ℝ) (j : Fin d → ℤ),
          ∑ k, (H k (e k + j k * (2 * π)) - H k (s k)) = ∑ k, (H k (e k) - H k (s k)) +
            ((∑ k, j k * Circle.degree (u.comp ⟨g k, hg k⟩) : ℤ) : ℝ) * (2 * π) := by
        intro g hg H hH s e j
        rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Circle.lift_add_int_mul (f := u.comp ⟨g k, hg k⟩) (hH k).1 (hH k).2]
        push_cast
        exact add_sub_right_comm _ _ _
      rw [hshift ha.continuous la, hshift hb.continuous lb, hshift hc.continuous lc]
      have h0 := hsum u Ha Hb Hc la lb lc
      have hR := congrArg (fun n : ℤ => (n : ℝ) * (2 * π)) hu
      simp only [Int.cast_add, Int.cast_zero, zero_mul, add_mul] at hR
      linarith
  set K := f' z - f z with hK
  refine ⟨fun p => f' p - f p - K, ψ',
    ⟨fun p hp q hq => by simp only [hconst p hp q hq, hconst' p hp q hq], sub_self K, ?_, ?_, ?_⟩,
    K, fun p hp => ⟨f p, ?_, ?_⟩⟩
  · refine fun k => hasCircleJump_of_forall_hasJump fun θ hθ => ?_
    have h' : a k (Circle.exp θ) ∉ circleSet b ∪ circleSet c := fun h => hθ (Or.inl h)
    have := (((hA'.jump k θ h').sub (hA.jump k θ h')).sub (hasJump_const (c := a k) (θ := θ) K))
    rw [crossCount_add_int_mul, sub_zero, add_sub_cancel_left] at this
    exact this
  · refine fun k => hasCircleJump_of_forall_hasJump fun θ hθ => ?_
    have h' : b k (Circle.exp θ) ∉ circleSet a ∪ circleSet c := fun h => hθ (Or.inl h)
    have := (((hB'.jump k θ h').sub (hB.jump k θ h')).sub (hasJump_const (c := b k) (θ := θ) K))
    rw [crossCount_add_int_mul, sub_zero, add_sub_cancel_left] at this
    exact this
  · refine fun k => hasCircleJump_of_forall_hasJump fun θ hθ => ?_
    have h' : c k (Circle.exp θ) ∉ circleSet a ∪ circleSet b := fun h => hθ (Or.inl h)
    have := (((hC'.jump k θ h').sub (hC.jump k θ h')).sub (hasJump_const (c := c k) (θ := θ) K))
    rw [crossCount_add_int_mul, sub_zero, add_sub_cancel_left] at this
    exact this
  · simp only [offTriple, mem_compl_iff, mem_union, not_or] at hp
    exact (hmult p hp.1.1 hp.1.2 hp.2 _).2 rfl
  · simp only [offTriple, mem_compl_iff, mem_union, not_or] at hp
    exact (hmult' p hp.1.1 hp.1.2 hp.2 _).2 (by ring)

end FloerTheory.AbsoluteGrading
