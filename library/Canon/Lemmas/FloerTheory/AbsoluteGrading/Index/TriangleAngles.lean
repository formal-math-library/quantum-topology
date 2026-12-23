/-
The angles of the vertices of a class of triangles on its three edges.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleIdentity
import Canon.Lemmas.FloerTheory.GradingAgreement.DualTriangle
import Canon.Lemmas.FloerAnalysis.CLS.DomainDetermines.BoundaryConstant
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges

/-!
# The angles of a triangle

A class of triangles has a domain, and on each of its three edges the angles of the two vertices
between whose passages the domain jumps.  Any such angles are the ends of boundary lifts of a
representative, as the jumps determine the whole turns.  Angles of one more circle on each family
are appended last, as the circles of a sum with a handle are.

## Main definitions

* `FloerTheory.AbsoluteGrading.TriangleAngles d`: the angles.
* `FloerTheory.AbsoluteGrading.TriangleAngles.snoc`: angles of one more circle.
* `FloerTheory.AbsoluteGrading.IsTriangleDomain ψ f O`: a domain and angles of a class.

## Main results

* `FloerTheory.AbsoluteGrading.exists_isTriangleDomain`: every class has them.
* `FloerTheory.AbsoluteGrading.IsTriangleDomain.exists_lifts`: they are the ends of boundary lifts.
-/

open Set Metric Manifold3 FloerAnalysis FloerAnalysis.Surgery HeegaardFloer
  HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

/-- The angles of the vertices on the edges of a triangle: from the first to the last vertex on the
first family, from the last to the middle one on the third, from the middle to the first on the
second. -/
structure TriangleAngles (d : ℕ) where
  /-- The first vertex on the first family. -/
  startA : Fin d → ℝ
  /-- The last vertex on the first family. -/
  endA : Fin d → ℝ
  /-- The last vertex on the third family. -/
  startC : Fin d → ℝ
  /-- The middle vertex on the third family. -/
  endC : Fin d → ℝ
  /-- The middle vertex on the second family. -/
  startB : Fin d → ℝ
  /-- The first vertex on the second family. -/
  endB : Fin d → ℝ

/-- The angles with those of one more circle on each family. -/
def TriangleAngles.snoc {d : ℕ} (O : TriangleAngles d) (H : TriangleAngles 1) :
    TriangleAngles (d + 1) where
  startA := Fin.snoc O.startA (H.startA 0)
  endA := Fin.snoc O.endA (H.endA 0)
  startC := Fin.snoc O.startC (H.startC 0)
  endC := Fin.snoc O.endC (H.endC 0)
  startB := Fin.snoc O.startB (H.startB 0)
  endB := Fin.snoc O.endB (H.endB 0)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- The function gives the multiplicities of the class off the three families and jumps across each
edge between the angles of its vertices. -/
structure IsTriangleDomain
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
    (f : S → ℤ) (O : TriangleAngles d) : Prop where
  /-- The multiplicities. -/
  multiplicity : ∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
    ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p
  /-- The first edge. -/
  edgeA : HasEdgeEnds f a (circleSet b ∪ circleSet c) x v O.startA O.endA
  /-- The third edge. -/
  edgeC : HasEdgeEnds f c (circleSet a ∪ circleSet b) v y O.startC O.endC
  /-- The second edge. -/
  edgeB : HasEdgeEnds f b (circleSet a ∪ circleSet c) y x O.startB O.endB

variable [RiemannSurface S] [Nonempty S]

/-- Every class of triangles has a domain and angles. -/
theorem exists_isTriangleDomain (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v) :
    ∃ f O, IsTriangleDomain ψ f O ∧
      ∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
        ∀ w' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ w, f w' = f w := by
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hconst, hmult, hA, hC, hB, -⟩ :=
    exists_triangle_edges ha hb hc ψ
  exact ⟨f, ⟨sa, ea, sc, ec, sb, eb⟩, ⟨hmult, hA, hC, hB⟩, hconst⟩

omit [RiemannSurface S] [Nonempty S] in
/-- Angles of one circle system at one tuple agree up to whole turns. -/
theorem exists_int_of_mk_eq {e : Fin d → Circle → S} (he : IsCurveFamily e) {r r' : Fin d → ℝ}
    (h : mk (fun k => e k (Circle.exp (r k))) = mk fun k => e k (Circle.exp (r' k))) :
    ∀ k, ∃ m : ℤ, r' k = r k + m * (2 * π) := by
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 h
  intro k
  have hk : σ k = k := by
    by_contra hne
    exact disjoint_left.1 (he.disjoint hne) (mem_range_self (Circle.exp (r (σ k))))
      ⟨Circle.exp (r' k), congrFun hσ k⟩
  have h' := congrFun hσ k
  simp only [Function.comp_apply, hk] at h'
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (he.injective k h')
  exact ⟨m, hm⟩

/-- **The angles are the ends of boundary lifts** of a representative, with windings the domain. -/
theorem IsTriangleDomain.exists_lifts (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    [CompactSpace S]
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : S → ℤ} {O : TriangleAngles d} (h : IsTriangleDomain ψ f O) :
    ∃ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (hu : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v u)
      (va vc vb : Fin d → ℝ → ℝ),
      Quot.mk _ ⟨u, hu⟩ = ψ ∧
      IsBoundaryLift a u (-(π / 2)) (π / 2) va ∧ IsBoundaryLift c u (π / 2) π vc ∧
      IsBoundaryLift b u π (3 * π / 2) vb ∧
      (∀ w, w ∉ circleSet a → w ∉ circleSet b → w ∉ circleSet c → HasWindingAt w u (f w)) ∧
      (fun k => va k (-(π / 2))) = O.startA ∧ (fun k => va k (π / 2)) = O.endA ∧
      (fun k => vc k (π / 2)) = O.startC ∧ (fun k => vc k π) = O.endC ∧
      (fun k => vb k π) = O.startB ∧ (fun k => vb k (3 * π / 2)) = O.endB := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep ψ
  have hπ := Real.pi_pos
  obtain ⟨hfx, hfy, hfv⟩ := IND.diskExtension_vertices hu
  have hwind : ∀ w, w ∉ circleSet a → w ∉ circleSet b → w ∉ circleSet c →
      HasWindingAt w u (f w) := fun w h₁ h₂ h₃ =>
    (isTriangleMultiplicity_mk_iff (fun k hk => h₁ (mem_iUnion.2 ⟨k, hk⟩))
      (fun k hk => h₂ (mem_iUnion.2 ⟨k, hk⟩)) (fun k hk => h₃ (mem_iUnion.2 ⟨k, hk⟩)) hu).1
      ((h.multiplicity w h₁ h₂ h₃ _).2 rfl)
  obtain ⟨-, hedge⟩ := Polygon.isPolygonMap_of_isWhitneyTriangle
    (q := SymmetricProductSpace.mk) (a := a) (b := b) (c := c) hu
  obtain ⟨wa, hwa⟩ : ∃ w, IsBoundaryLift a u (-(π / 2)) (π / 2) w :=
    exists_isBoundaryLift ha (hedge 0 (by omega))
  obtain ⟨wc, hwc⟩ : ∃ w, IsBoundaryLift c u (π / 2) π w :=
    exists_isBoundaryLift hc (hedge 1 (by omega))
  obtain ⟨wb, hwb⟩ : ∃ w, IsBoundaryLift b u π (3 * π / 2) w :=
    exists_isBoundaryLift hb (hedge 2 (by omega))
  have ea₀ : diskExtension u (Complex.exp ((-(π / 2) : ℝ) * Complex.I)) = x :=
    (congrArg (diskExtension u) exp_neg_pi_div_two_mul_I).trans hfx
  have ea₁ : diskExtension u (Complex.exp ((π / 2 : ℝ) * Complex.I)) = v :=
    (congrArg (diskExtension u) exp_pi_div_two_mul_I').trans hfv
  have ec₁ : diskExtension u (Complex.exp ((π : ℝ) * Complex.I)) = y :=
    (congrArg (diskExtension u) Complex.exp_pi_mul_I).trans hfy
  have eb₁ : diskExtension u (Complex.exp ((3 * π / 2 : ℝ) * Complex.I)) = x :=
    (congrArg (diskExtension u) exp_three_pi_div_two_mul_I).trans hfx
  obtain ⟨va, hva, hva₀⟩ := exists_lift_through ha hwa (left_mem_Icc.2
      (neg_le_self (div_nonneg hπ.le zero_le_two)))
    (h.edgeA.start.trans ea₀.symm)
  obtain ⟨vc, hvc, hvc₀⟩ := exists_lift_through hc hwc (left_mem_Icc.2 (half_le_self hπ.le))
    (h.edgeC.start.trans ea₁.symm)
  obtain ⟨vb, hvb, hvb₀⟩ := exists_lift_through hb hwb (left_mem_Icc.2 (by linarith))
    (h.edgeB.start.trans ec₁.symm)
  -- the jumps determine the other ends
  let V : ℕ → Fin d → ℝ → ℝ := fun i => match i with
    | 0 => va
    | 1 => vc
    | _ => vb
  have hlift : ∀ i < 3, IsBoundaryLift (Polygon.triangleFamilies a b c i) u
      (Polygon.triangleTimes i) (Polygon.triangleTimes (i + 1)) (V i) := fun i hi => by
    match i, hi with
    | 0, _ => exact hva
    | 1, _ => exact hvc
    | 2, _ => exact hvb
  have hjump : ∀ i₀ < 3, ∀ k θ, (∀ i < 3, i ≠ i₀ → ∀ j,
      Polygon.triangleFamilies a b c i₀ k (Circle.exp θ) ∉
        range (Polygon.triangleFamilies a b c i j)) →
      HasJump f (Polygon.triangleFamilies a b c i₀ k) θ
        (FloerAnalysis.crossCount θ (V i₀ k (Polygon.triangleTimes i₀))
          (V i₀ k (Polygon.triangleTimes (i₀ + 1)))) :=
    fun i₀ hi₀ k θ hθ =>
    hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le Polygon.triangleTimes_three
      (fun i hi => match i, hi with
        | 0, _ => ha
        | 1, _ => hc
        | 2, _ => hb) hlift
      (fun w hw => hwind w (fun hm => (mem_iUnion.1 hm).elim (hw 0 (by omega)))
        (fun hm => (mem_iUnion.1 hm).elim (hw 2 (by omega)))
        (fun hm => (mem_iUnion.1 hm).elim (hw 1 (by omega))))
      hi₀ k θ hθ
  have hend : ∀ {e : Fin d → Circle → S} {C : Set S} {p q : SymmetricProductSpace S d}
      {s t w₀ w₁ : Fin d → ℝ}, IsCurveFamily e →
      (∀ k, ∃ θ, e k (Circle.exp θ) ∉ C) →
      HasEdgeEnds f e C p q s t → w₀ = s → SymmetricProductSpace.mk (fun k => e k (Circle.exp (w₁ k))) = q →
      (∀ k θ, e k (Circle.exp θ) ∉ C → HasJump f (e k) θ (FloerAnalysis.crossCount θ (w₀ k) (w₁ k))) →
      w₁ = t := by
    intro e C p q s t w₀ w₁ he hex hE hw₀ hw₁ hj
    subst hw₀
    funext k
    obtain ⟨θ, hθ⟩ := hex k
    obtain ⟨m, hm⟩ := exists_int_of_mk_eq he (hE.finish.trans hw₁.symm) k
    have h1 := (hj k θ hθ).unique (hE.jump k θ hθ)
    rw [← crossCount_add θ (w₀ k) (t k), hm, DomainDetermines.crossCount_add_int_mul,
      add_eq_left] at h1
    rw [hm, h1]
    simp
  have hfree : ∀ {e g g' : Fin d → Circle → S}, IsCurveFamily e → IsCurveFamily g →
      IsCurveFamily g' → Crosses e g → Crosses e g' →
      ∀ k, ∃ θ, e k (Circle.exp θ) ∉ circleSet g ∪ circleSet g' :=
    fun he hg hg' h₁ h₂ k => by
      obtain ⟨s, hs⟩ := GradingAgreement.exists_not_mem_union he hg hg' h₁ h₂ k
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
      exact ⟨θ, hs⟩
  refine ⟨u, hu, va, vc, vb, rfl, hva, hvc, hvb, hwind, hva₀, ?_, hvc₀, ?_, hvb₀, ?_⟩
  · exact hend ha (hfree ha hb hc hab hac) h.edgeA hva₀
      ((hva.2 _ (right_mem_Icc.2 (neg_le_self (div_nonneg hπ.le zero_le_two)))).trans ea₁) fun k θ
          hθ =>
      hjump 0 (by omega) k θ fun i hi hne j hj => match i, hi, hne with
        | 1, _, _ => hθ (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
        | 2, _, _ => hθ (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
  · exact hend hc (hfree hc ha hb (MOV.crosses_symm hac) (MOV.crosses_symm hbc)) h.edgeC hvc₀
      ((hvc.2 _ (right_mem_Icc.2 (half_le_self hπ.le))).trans ec₁) fun k θ hθ =>
      hjump 1 (by omega) k θ fun i hi hne j hj => match i, hi, hne with
        | 0, _, _ => hθ (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
        | 2, _, _ => hθ (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  · exact hend hb (hfree hb ha hc (MOV.crosses_symm hab) hbc) h.edgeB hvb₀
      ((hvb.2 _ (right_mem_Icc.2 (by linarith))).trans eb₁) fun k θ hθ =>
      hjump 2 (by omega) k θ fun i hi hne j hj => match i, hi, hne with
        | 0, _, _ => hθ (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
        | 1, _, _ => hθ (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
        | 2, _, hne => hne rfl

end FloerTheory.AbsoluteGrading

end
