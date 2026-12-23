/-
Lemmas only: classes of triangles and rectangles differ by loops when the spans of windings allow.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Edges.Proofs.BlockGuard
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.DegreeBoundary
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.TurnRelation

/-!
# Differences of polygons for families with different spans

Two triangles, or two rectangles, with the same corners differ by a relation between the windings
along the circles of their edges.  Such a relation is a sum of relations between two neighbouring
families when the spans of the windings meet in a suitable way, and relations of this kind come from
loops at a torsion corner.  So the two classes differ by loops at their last corner and periodic
domains of the torsion corners, also when the families there span different windings.

## Main definitions

* `FurtherProofs.FloerNaturality.familySpan`: the span of the windings along a family.
* `FurtherProofs.FloerNaturality.HasSplice`: changing a rectangle by given jumps.

## Main results

* `FurtherProofs.FloerNaturality.exists_triangle_relation`,
  `FurtherProofs.FloerNaturality.exists_rectangle_relation`: the relations.
* `FurtherProofs.FloerNaturality.differByLoops_of_span_upper`,
  `FurtherProofs.FloerNaturality.differByLoops_of_span_lower`,
  `FurtherProofs.FloerNaturality.differByLoops_of_span_outer`: rectangles with two torsion corners
  differ by loops.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis Bruschlinsky
open FurtherTheory.FloerNaturality
open FloerTheory (mem_offCurves_of_notMem)
open FloerTheory.AbsoluteGrading (circleSum circleSum_cls)
open FloerTheory.TriangleEdges (exists_loop_of_combination)
open scoped Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The windings in the span of embedded circles are their integral combinations. -/
theorem mem_windingSpan_iff {S : Type} [TopologicalSpace S] {n : ℕ} {c : Fin n → Circle → S}
    (hc : ∀ k, Topology.IsEmbedding (c k)) {L : H1 S →ₗ[ℤ] ℤ} :
    L ∈ windingSpan (range (range ∘ c)) ↔
      ∃ p : Fin n → ℤ, circleSum c (fun k => (hc k).continuous) p = L := by
  constructor
  · intro h
    have hle : windingSpan (range (range ∘ c)) ≤ Submodule.span ℤ (range fun k =>
        degree (⟨c k, (hc k).continuous⟩ : C(Circle, S))) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨γ, hγ, ⟨k, hk⟩, rfl⟩
      obtain ⟨ε, hε⟩ := exists_degree_eq_smul hγ (γ' := ⟨c k, (hc k).continuous⟩) (hc k) hk.symm
      exact hε ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hle h)
  · rintro ⟨p, rfl⟩
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (degree_mem_windingSpan (γ := ⟨c k, (hc k).continuous⟩) (hc k) ⟨k, rfl⟩)

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}

/-- The winding along the circles of a family, taken as often as given. -/
abbrev familyWinding (D : MultiDiagram N) (i : Fin N) (p : Fin D.d → ℤ) :
    H1 D.Surface →ₗ[ℤ] ℤ :=
  circleSum (D.curve i) (D.isCurveFamily_curve i).continuous p

/-- The span of the windings along the circles of a family. -/
abbrev familySpan (D : MultiDiagram N) (i : Fin N) : Submodule ℤ (H1 D.Surface →ₗ[ℤ] ℤ) :=
  windingSpan (range (range ∘ D.curve i))

/-- The windings in the span are those along the circles. -/
theorem mem_familySpan_iff {L : H1 D.Surface →ₗ[ℤ] ℤ} :
    L ∈ familySpan D i ↔ ∃ p, familyWinding D i p = L :=
  mem_windingSpan_iff fun k => (D.curve_isSmoothEmbedding i k).isEmbedding

/-- The windings along the circles lie in their span. -/
theorem familyWinding_mem (i : Fin N) (p : Fin D.d → ℤ) : familyWinding D i p ∈ familySpan D i :=
  mem_familySpan_iff.2 ⟨p, rfl⟩

/-- The winding of a difference. -/
theorem familyWinding_sub (p q : Fin D.d → ℤ) :
    familyWinding D i (p - q) = familyWinding D i p - familyWinding D i q := by
  simp [circleSum, sub_smul, Finset.sum_sub_distrib]

section Triangles

variable {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

/-- **The relation of two triangles** with the same corners. -/
theorem exists_triangle_relation {ψ₀ ψ : D.TriClass x y v} {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f₀)
    (hf : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f) :
    ∃ p : Fin D.d → ℤ, familyWinding D j p ∈ familySpan D i ⊔ familySpan D l ∧
      ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve i m)) →
        (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
          HasJump (f - f₀) (D.curve j k) t (p k) := by
  induction ψ₀ using Quot.ind with
  | mk u₀ =>
  induction ψ using Quot.ind with
  | mk u =>
  obtain ⟨u₀, hu₀⟩ := u₀
  obtain ⟨u, hu⟩ := u
  have hc : ∀ a, IsCurveFamily
      (Polygon.triangleFamilies (D.curve i) (D.curve j) (D.curve l) a) := fun a => by
    match a with
    | 0 => exact D.isCurveFamily_curve i
    | 1 => exact D.isCurveFamily_curve l
    | 2 => exact D.isCurveFamily_curve j
    | n + 3 => exact D.isCurveFamily_curve i
  obtain ⟨n, hn, hU⟩ := exists_turn_relation (m := 3) (by omega) Polygon.triangleTimes_le
    Polygon.triangleTimes_three hc (Polygon.isPolygonMap_of_isWhitneyTriangle hu)
    (Polygon.isPolygonMap_of_isWhitneyTriangle hu₀)
    (fun q hq => hf.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    (fun q hq => hf₀.hasWindingAt q (hq 0 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
  refine ⟨n 2, ?_, fun k t h₁ h₂ => hn 2 (by omega) k t fun a ha hne => ?_⟩
  · have e : familyWinding D j (n 2) = familyWinding D i (-n 0) + familyWinding D l (-n 1) := by
      refine LinearMap.ext fun h => ?_
      obtain ⟨U, rfl⟩ := cls_surjective h
      have := hU U
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Polygon.triangleFamilies] at this
      simp only [LinearMap.add_apply, circleSum_cls, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith
    rw [e]
    exact Submodule.add_mem_sup (familyWinding_mem _ _) (familyWinding_mem _ _)
  · match a, ha with
    | 0, _ => exact h₁
    | 1, _ => exact h₂
    | 2, _ => exact absurd rfl hne

end Triangles

section Rectangles

variable {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}

/-- **The relation of two rectangles** with the same corners. -/
theorem exists_rectangle_relation {R₀ R : D.RectClass x y z v} {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ f₀)
    (hf : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f) :
    ∃ p q : Fin D.d → ℤ,
      familyWinding D j p + familyWinding D l q ∈ familySpan D i ⊔ familySpan D o ∧
      (∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve i m)) →
        (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
        (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve o m)) →
          HasJump (f - f₀) (D.curve j k) t (p k)) ∧
      ∀ k t, (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve i m)) →
        (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve j m)) →
        (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve o m)) →
          HasJump (f - f₀) (D.curve l k) t (q k) := by
  have h : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 := by norm_num
  obtain ⟨u₀, hu₀, rfl⟩ := exists_rectangleClassAt_eq h R₀
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq h R
  have hc : ∀ a, IsCurveFamily
      (Polygon.rectangleFamilies (D.curve i) (D.curve j) (D.curve l) (D.curve o) a) := fun a => by
    match a with
    | 0 => exact D.isCurveFamily_curve i
    | 1 => exact D.isCurveFamily_curve o
    | 2 => exact D.isCurveFamily_curve l
    | 3 => exact D.isCurveFamily_curve j
    | n + 4 => exact D.isCurveFamily_curve i
  have hw : ∀ {u f} {hu : BoundaryIn (rectangleBoundary (-1 / 2) 0 (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
      x.1 y.1 z.1 v.1) u}, HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l)
        (D.curve o) (rectangleClassAt h u hu) f → ∀ q, (∀ a < 4, ∀ k, q ∉ range
        (Polygon.rectangleFamilies (D.curve i) (D.curve j) (D.curve l) (D.curve o) a k)) →
          HasWindingAt q u (f q) := fun {u f hu} hf q hq =>
    (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) (hq 0 (by omega)) (hq 3 (by omega))
      (hq 2 (by omega)) (hq 1 (by omega)) h hu).1
      (hf q (hq 0 (by omega)) (hq 3 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
  obtain ⟨n, hn, hU⟩ := exists_turn_relation (m := 4) (by omega)
    (Polygon.rectangleTimes_le h.2.1.le) (Polygon.rectangleTimes_four _ _) hc
    (Polygon.isPolygonMap_of_boundaryIn h hu) (Polygon.isPolygonMap_of_boundaryIn h hu₀) (hw hf)
    (hw hf₀)
  refine ⟨n 3, n 2, ?_, fun k t h₁ h₂ h₃ => hn 3 (by omega) k t fun a ha hne => ?_,
    fun k t h₁ h₂ h₃ => hn 2 (by omega) k t fun a ha hne => ?_⟩
  · have e : familyWinding D j (n 3) + familyWinding D l (n 2) =
        familyWinding D i (-n 0) + familyWinding D o (-n 1) := by
      refine LinearMap.ext fun h => ?_
      obtain ⟨U, rfl⟩ := cls_surjective h
      have := hU U
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
        Polygon.rectangleFamilies] at this
      simp only [LinearMap.add_apply, circleSum_cls, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      linarith
    rw [e]
    exact Submodule.add_mem_sup (familyWinding_mem _ _) (familyWinding_mem _ _)
  · match a, ha with
    | 0, _ => exact h₁
    | 1, _ => exact h₃
    | 2, _ => exact h₂
    | 3, _ => exact absurd rfl hne
  · match a, ha with
    | 0, _ => exact h₁
    | 1, _ => exact h₃
    | 2, _ => exact absurd rfl hne
    | 3, _ => exact h₂

end Rectangles

section Loops

variable (hk : D.k = 1) (m₀ : Fin D.k) {y : D.Generator j l}

include hk in
/-- **Torsion loops with given jumps**: going along one of the families that often is undone along
the other one. -/
theorem exists_exchangedLoop (hjl : j ≠ l)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    {p q : Fin D.d → ℤ} (h : familyWinding D j p + familyWinding D l q = 0) :
    ∃ (π : D.DiscClass y y) (e : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) π (2 * e (D.w m₀)) ∧
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π e ∧
      (∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
        HasJump e (D.curve j k) t (p k)) ∧
      ∀ k t, (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve j m)) →
        HasJump e (D.curve l k) t (q k) := by
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    omega
  obtain ⟨π, hπ⟩ := exists_loop_of_combination D.isOfType hd (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) y.2 (p := p) (q := q) fun u => by
      simpa [circleSum_cls] using LinearMap.congr_fun h (cls u)
  obtain ⟨e, he⟩ := exists_isDomain π
  exact ⟨π, e, isMaslovIndex_torsionLoop m₀ hjl hy he, he, (hπ e he).1, (hπ e he).2⟩

end Loops

section Splices

variable {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
  {B : AddSubgroup (D.Surface → ℤ)} {p p' q q' : Fin D.d → ℤ}

/-- Every class of rectangles has another one with the same corners whose domain has the jumps `p`
and `q` more across the second and the third family and is larger by a member of `B` and a constant,
by twice which its index is larger. -/
def HasSplice (B : AddSubgroup (D.Surface → ℤ)) (x : D.Generator i j) (y : D.Generator j l)
    (z : D.Generator l o) (v : D.Generator i o) (p q : Fin D.d → ℤ) : Prop :=
  ∀ R : D.RectClass x y z v, ∃ (R' : D.RectClass x y z v) (n : ℤ) (e : D.Surface → ℤ),
    (fun w => e w - n) ∈ B ∧
    (∀ μ, Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ →
      Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R'
        (2 * n + μ)) ∧
    (∀ f, HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f →
      HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R' (e + f)) ∧
    (∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve i m)) →
      (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
      (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve o m)) → HasJump e (D.curve j k) t (p k)) ∧
    ∀ k t, (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve i m)) →
      (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve j m)) →
      (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve o m)) → HasJump e (D.curve l k) t (q k)

/-- Two splices after each other. -/
theorem HasSplice.add (h : HasSplice B x y z v p q) (h' : HasSplice B x y z v p' q') :
    HasSplice B x y z v (p + p') (q + q') := by
  intro R
  obtain ⟨R', n, e, he, hμ, hf, hp, hq⟩ := h' R
  obtain ⟨R'', n', e', he', hμ', hf', hp', hq'⟩ := h R'
  refine ⟨R'', n' + n, e' + e, ?_, fun μ h => ?_, fun f h => add_assoc e' e f ▸ hf' _ (hf f h),
    fun k t h₁ h₂ h₃ => (hp' k t h₁ h₂ h₃).add (hp k t h₁ h₂ h₃),
    fun k t h₁ h₂ h₃ => (hq' k t h₁ h₂ h₃).add (hq k t h₁ h₂ h₃)⟩
  · convert add_mem he' he using 1
    funext w
    simp only [Pi.add_apply]
    ring
  · convert hμ' _ (hμ μ h) using 1
    ring

variable (hk : D.k = 1) (m₀ : Fin D.k)

include hk m₀

/-- **A splice at the first corner**, a torsion generator. -/
theorem hasSplice_first (hij : i ≠ j) (hB : blockDomains D {i, j} ≤ B)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (h : familyWinding D j p ∈ familySpan D i) : HasSplice B x y z v p 0 := by
  intro R
  obtain ⟨r, hr⟩ := mem_familySpan_iff.1 (neg_mem h)
  obtain ⟨π, e, hν, he, -, hπ⟩ := exists_exchangedLoop hk m₀ hij hx (p := r) (q := p)
    (by rw [hr, neg_add_cancel])
  exact ⟨spliceRectangleFirst π R, _, e,
    hB (sub_const_mem_blockDomains hk m₀ hij (Or.inl rfl) (Or.inr rfl) he),
    fun μ hμ => Polygon.isRectangleClassIndex_spliceRectangleFirst (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve j) (D.pair i j hij).crosses hν hμ,
    fun f hf w h₁ h₂ h₃ h₄ => hasRectangleWinding_spliceRectangleFirst (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf w h₁ h₂ h₃ h₄),
    fun k t h₁ _ _ => hπ k t h₁, fun k t h₁ h₂ _ => hasJump_zero_of_isDomain he h₁ h₂⟩

/-- **A splice at the second corner**, a torsion generator. -/
theorem hasSplice_second (hjl : j ≠ l) (hB : blockDomains D {j, l} ≤ B)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (h : familyWinding D j p + familyWinding D l q = 0) : HasSplice B x y z v p q := by
  intro R
  obtain ⟨π, e, hν, he, hπ, hπ'⟩ := exists_exchangedLoop hk m₀ hjl hy h
  exact ⟨spliceRectangleSecond π R, _, e,
    hB (sub_const_mem_blockDomains hk m₀ hjl (Or.inl rfl) (Or.inr rfl) he),
    fun μ hμ => Polygon.isRectangleClassIndex_spliceRectangleSecond (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.pair j l hjl).crosses hν hμ,
    fun f hf w h₁ h₂ h₃ h₄ => hasRectangleWinding_spliceRectangleSecond (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf w h₁ h₂ h₃ h₄),
    fun k t _ h₂ _ => hπ k t h₂, fun k t _ h₂ _ => hπ' k t h₂⟩

/-- **A splice at the third corner**, a torsion generator. -/
theorem hasSplice_third (hlo : l ≠ o) (hB : blockDomains D {l, o} ≤ B)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z)
    (h : familyWinding D l q ∈ familySpan D o) : HasSplice B x y z v 0 q := by
  intro R
  obtain ⟨r, hr⟩ := mem_familySpan_iff.1 (neg_mem h)
  obtain ⟨π, e, hν, he, hπ, -⟩ := exists_exchangedLoop hk m₀ hlo hz (p := q) (q := r)
    (by rw [hr, add_neg_cancel])
  exact ⟨spliceRectangleThird π R, _, e,
    hB (sub_const_mem_blockDomains hk m₀ hlo (Or.inl rfl) (Or.inr rfl) he),
    fun μ hμ => Polygon.isRectangleClassIndex_spliceRectangleThird (D.isCurveFamily_curve l)
      (D.isCurveFamily_curve o) (D.pair l o hlo).crosses hν hμ,
    fun f hf w h₁ h₂ h₃ h₄ => hasRectangleWinding_spliceRectangleThird (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he w (mem_offCurves_of_notMem h₃ h₄) _).2 rfl) (hf w h₁ h₂ h₃ h₄),
    fun k t _ h₂ h₃ => hasJump_zero_of_isDomain he h₂ h₃, fun k t _ _ h₃ => hπ k t h₃⟩

omit hk m₀

/-- **Rectangles differ by loops** when the relations of the circles have splices. -/
theorem differByLoops_of_hasSplice (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) (h : ∀ p q,
      familyWinding D j p + familyWinding D l q ∈ familySpan D i ⊔ familySpan D o →
        HasSplice B x y z v p q) : DifferByLoops B x y z v := by
  intro R₀ R μ f₀ f hμ₀ hμ hf₀ hf
  obtain ⟨p, q, hpq, hp, hq⟩ := exists_rectangle_relation hf₀ hf
  obtain ⟨R', n, e, he, hμ', hf', hp', hq'⟩ := h p q hpq R₀
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have he' := D.isCurveFamily_curve o
  choose t hti htl hto using fun k => exists_angle_notMem_three ha hb hc he'
    (D.pair j i hij.symm).crosses (D.pair j l hjl).crosses (D.pair j o hjo).crosses k
  choose s hsi hsj hso using fun k => exists_angle_notMem_three ha hc hb he'
    (D.pair l i hil.symm).crosses (D.pair l j hjl.symm).crosses (D.pair l o hlo).crosses k
  have key : ∀ {c : Circle → D.Surface} {t : ℝ} {r m : ℤ}, HasJump f c t r →
      HasJump (f - f₀) c t m → HasJump e c t m → HasJump (e + f₀) c t r := fun h h₁ h₂ => by
    convert (h.sub h₁).add h₂ using 1 <;> abel
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_rectangle_difference ha hb hc he' (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair l o hlo).crosses (D.pair i o hio).crosses (hμ' μ hμ₀) hμ
    (hf' f₀ hf₀) hf
    (fun k => by
      obtain ⟨r, hr⟩ := (exists_hasJump_of_rectangle hf).1 k (t k) (hti k) (htl k) (hto k)
      exact ⟨t k, r, hti k, htl k, hto k, hr, key hr (hp k _ (hti k) (htl k) (hto k))
        (hp' k _ (hti k) (htl k) (hto k))⟩)
    fun k => by
      obtain ⟨r, hr⟩ := (exists_hasJump_of_rectangle hf).2 k (s k) (hsi k) (hsj k) (hso k)
      exact ⟨s k, r, hsi k, hsj k, hso k, hr, key hr (hq k _ (hsi k) (hsj k) (hso k))
        (hq' k _ (hsi k) (hsj k) (hso k))⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -n, g, _, he, ?_, hg, fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff o)) _).1
      (hφm r (hoff i) (hoff j) (hoff l) (hoff o))
    simp only [Pi.add_apply] at this
    omega

variable (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o) (hil : i ≠ l) (hjo : j ≠ o)

include hk m₀ hij hjl hlo hio hil hjo

/-- **Rectangles with torsion corners between the last three families** differ by loops when the
windings along the second family that come from the others are windings along the third one, and
those along the third family that come from the outer ones are windings along the last one. -/
theorem differByLoops_of_span_upper (hB : blockDomains D {j, l} ≤ B)
    (hB' : blockDomains D {l, o} ≤ B)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z)
    (h₁ : familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D l)
    (h₂ : familySpan D l ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D o) :
    DifferByLoops B x y z v := by
  refine differByLoops_of_hasSplice hij hjl hlo hio hil hjo fun p q hpq => ?_
  have hq := familyWinding_mem l q
  obtain ⟨q', hq'⟩ := mem_familySpan_iff.1 (neg_mem (h₁ ⟨familyWinding_mem j p, by
    simpa using Submodule.add_mem_sup (neg_mem hq) hpq⟩))
  have e : familyWinding D l (q - q') = familyWinding D j p + familyWinding D l q := by
    rw [familyWinding_sub, hq']
    abel
  simpa using (hasSplice_second hk m₀ hjl hB hy (p := p) (q := q')
    (by rw [hq', add_neg_cancel])).add (hasSplice_third hk m₀ hlo hB' hz (q := q - q')
      (h₂ ⟨familyWinding_mem _ _, e ▸ hpq⟩))

/-- **Rectangles with torsion corners between the first three families** differ by loops when the
windings along the third family that come from the others are windings along the second one, and
those along the second family that come from the outer ones are windings along the first one. -/
theorem differByLoops_of_span_lower (hB : blockDomains D {i, j} ≤ B)
    (hB' : blockDomains D {j, l} ≤ B)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (h₁ : familySpan D l ⊓ (familySpan D j ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D j)
    (h₂ : familySpan D j ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D i) :
    DifferByLoops B x y z v := by
  refine differByLoops_of_hasSplice hij hjl hlo hio hil hjo fun p q hpq => ?_
  have hp := familyWinding_mem j p
  obtain ⟨p', hp'⟩ := mem_familySpan_iff.1 (neg_mem (h₁ ⟨familyWinding_mem l q, by
    simpa using Submodule.add_mem_sup (neg_mem hp) hpq⟩))
  have e : familyWinding D j (p - p') = familyWinding D j p + familyWinding D l q := by
    rw [familyWinding_sub, hp']
    abel
  simpa using (hasSplice_second hk m₀ hjl hB' hy (p := p') (q := q)
    (by rw [hp', neg_add_cancel])).add (hasSplice_first hk m₀ hij hB hx (p := p - p')
      (h₂ ⟨familyWinding_mem _ _, e ▸ hpq⟩))

/-- **Rectangles with torsion corners between the first two and between the last two families**
differ by loops when the windings along the second family that come from the others are windings
along the first one, and those along the third family that come from the outer ones are windings
along the last one. -/
theorem differByLoops_of_span_outer (hB : blockDomains D {i, j} ≤ B)
    (hB' : blockDomains D {l, o} ≤ B)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z)
    (h₁ : familySpan D j ⊓ (familySpan D l ⊔ (familySpan D i ⊔ familySpan D o)) ≤ familySpan D i)
    (h₂ : familySpan D l ⊓ (familySpan D i ⊔ familySpan D o) ≤ familySpan D o) :
    DifferByLoops B x y z v := by
  refine differByLoops_of_hasSplice hij hjl hlo hio hil hjo fun p q hpq => ?_
  have hq := familyWinding_mem l q
  have hp := h₁ ⟨familyWinding_mem j p, by
    simpa using Submodule.add_mem_sup (neg_mem hq) hpq⟩
  simpa using (hasSplice_first hk m₀ hij hB hx hp).add (hasSplice_third hk m₀ hlo hB' hz
    (h₂ ⟨hq, by simpa using add_mem (Submodule.mem_sup_left (neg_mem hp)) hpq⟩))

end Splices

end FurtherProofs.FloerNaturality

end
