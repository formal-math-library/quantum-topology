/-
Degrees of classes of discs and triangles read from the lengths of their edges.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.ISO.DualDisk
import Canon.Lemmas.KnotFloer.SurgeryFormula.RectangleDegrees
import Canon.Lemmas.KnotFloer.SurgeryFormula.TranslateDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.TriangleFromArcs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Bubble.EdgeTurns

/-!
# Degrees from arcs

The degree of a class at a point off the curves is its index less twice its multiplicity there.
On the middle edges only the lengths of the arcs matter: as two arcs with the same ends and the
same length pass every point equally often, classes whose lengths agree on the middle families
have degrees that differ as the grading of their last corners.

## Main definitions

* `KnotFloer.SurgeryFormula.HasArcs`: a class of triangles with given lengths and degree.
* `KnotFloer.SurgeryFormula.HasDiscArcs`: a class of discs with given lengths and degree.

## Main results

* `KnotFloer.SurgeryFormula.exists_hasArcs`, `exists_arcs_of_class`: classes and arcs.
* `KnotFloer.SurgeryFormula.HasArcs.sum_eq_zero`: no map to the circle turns along the arcs.
* `KnotFloer.SurgeryFormula.HasArcs.rectangle`: two pairs around a rectangle.
* `KnotFloer.SurgeryFormula.HasArcs.spliced`: a class spliced with two classes of discs.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery Manifold3
open scoped Manifold Real

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Two systems of angles of one tuple on disjoint closed curves differ by whole turns. -/
theorem exp_eq_of_mk_eq [T2Space S] {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {x : SymmetricProductSpace S d} {s s' : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s k))) = x)
    (hs' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (s' k))) = x) (k : Fin d) :
    Circle.exp (s k) = Circle.exp (s' k) :=
  congrFun ((isClosedEmbedding_mk_curves hc).injective (hs.trans hs'.symm)) k

/-- Arcs from one point of equal lengths pass equally often. -/
theorem crossCount_eq_of_length {s e s' e' : ℝ} (hs : Circle.exp s' = Circle.exp s)
    (h : e' - s' = e - s) (θ : ℝ) : crossCount θ s' e' = crossCount θ s e := by
  obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 hs
  obtain rfl : e' = e + n * (2 * π) := by linarith
  exact Bubble.crossCount_add_two_pi_both θ s e n

/-- Each curve has a point off finitely many families crossing it. -/
theorem exists_free_point [RiemannSurface S] [Nonempty S] {c : Fin d → Circle → S}
    (hc : IsCurveFamily c) {n : ℕ}
    {b : Fin n → Fin d → Circle → S} (hb : ∀ i, IsCurveFamily (b i))
    (hcb : ∀ i, Crosses (b i) c) (k : Fin d) :
    ∃ θ : ℝ, ∀ i l, c k (Circle.exp θ) ∉ range (b i l) := by
  have hfin : (⋃ i, ⋃ l, c k ⁻¹' range (b i l)).Finite :=
    finite_iUnion fun i => finite_iUnion fun l =>
      ((finite_crossings (hb i) hc (hcb i) l k).image Prod.snd).subset fun u hu => by
        obtain ⟨v, hv⟩ := hu
        exact ⟨(v, u), hv, rfl⟩
  have : Nontrivial Circle := ⟨1, Circle.exp π, fun h => by
    have h' := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'⟩
  have : Infinite Circle := PreconnectedSpace.infinite
  obtain ⟨u, hu⟩ := hfin.infinite_compl.nonempty
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  exact ⟨θ, fun i l h => hu (mem_iUnion₂.2 ⟨i, l, h⟩)⟩

end Curves

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c e : Fin d → Circle → S} {p : S} {x x' y v v' : SymmetricProductSpace S d}
  {θ θ' θ'' : SymmetricProductSpace S d} {Δa Δb Δc : Fin d → ℝ} {m : ℤ}

/-- *A class of triangles with arcs of lengths* `Δa` from `x` to `v`, `Δb` from `θ` to `x` and
`Δc` from `v` to `θ`, whose index less twice the multiplicity at `p` is `m`. -/
def HasArcs (a b c : Fin d → Circle → S) (p : S) (x θ v : SymmetricProductSpace S d)
    (Δa Δb Δc : Fin d → ℝ) (m : ℤ) : Prop :=
  ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v)
    (μ : ℤ) (f : S → ℤ) (sa ea sb eb sc ec : Fin d → ℝ),
    IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ∧
    HS.IsTriangleMultiplicities a b c ψ f ∧
    (∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
      ∀ w' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ w, f w' = f w) ∧
    HasEdgeEnds f a (circleSet b ∪ circleSet c) x v sa ea ∧
    HasEdgeEnds f b (circleSet a ∪ circleSet c) θ x sb eb ∧
    HasEdgeEnds f c (circleSet a ∪ circleSet b) v θ sc ec ∧
    (∀ (g : C(S, Circle)) (Ha Hb Hc : Fin d → ℝ → ℝ), (∀ k, IsCircleLift g (a k) (Ha k)) →
      (∀ k, IsCircleLift g (b k) (Hb k)) → (∀ k, IsCircleLift g (c k) (Hc k)) →
      ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) +
        ∑ k, (Hc k (ec k) - Hc k (sc k)) = 0) ∧
    Δa = ea - sa ∧ Δb = eb - sb ∧ Δc = ec - sc ∧ m = μ - 2 * f p

/-- *A class of discs with arcs of lengths* `Δa` from `x` to `y` and `Δb` back, whose index less
twice the multiplicity at `p` is `m`. -/
def HasDiscArcs (a b : Fin d → Circle → S) (p : S) (x y : SymmetricProductSpace S d)
    (Δa Δb : Fin d → ℝ) (m : ℤ) : Prop :=
  ∃ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y) (μ : ℤ) (f : S → ℤ)
    (sa ea sb eb : Fin d → ℝ),
    IsMaslovIndex (range ∘ a) (range ∘ b) φ μ ∧
    (∀ w, (∀ k, w ∉ range (a k)) → (∀ k, w ∉ range (b k)) →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) w φ (f w)) ∧
    HasEdgeEnds f a (circleSet b) x y sa ea ∧ HasEdgeEnds f b (circleSet a) y x sb eb ∧
    (∀ (g : C(S, Circle)) (Ha Hb : Fin d → ℝ → ℝ), (∀ k, IsCircleLift g (a k) (Ha k)) →
      (∀ k, IsCircleLift g (b k) (Hb k)) →
      ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) = 0) ∧
    Δa = ea - sa ∧ Δb = eb - sb ∧ m = μ - 2 * f p

variable (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
  (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)

include ha hb hc

/-- **Every class has arcs.** -/
theorem exists_arcs_of_class
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) {μ : ℤ}
    (hμ : IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ) {f : S → ℤ}
    (hf : HS.IsTriangleMultiplicities a b c ψ f) (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b)
    (hpc : p ∉ circleSet c) :
    ∃ Δa Δb Δc, HasArcs a b c p x θ v Δa Δb Δc (μ - 2 * f p) := by
  obtain ⟨g, sa, ea, sb, eb, sc, ec, hconst, hmult, he₁, he₂, he₃, hsum⟩ :=
    exists_triangle_edges ha hb hc ψ
  have hgp : g p = f p := ((hmult p hpa hpb hpc _).1 (hf p (fun k h => hpa (mem_iUnion.2 ⟨k, h⟩))
    (fun k h => hpb (mem_iUnion.2 ⟨k, h⟩)) fun k h => hpc (mem_iUnion.2 ⟨k, h⟩))).symm
  exact ⟨_, _, _, ψ, μ, g, sa, ea, sb, eb, sc, ec, hμ,
    fun w h₁ h₂ h₃ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁)
      (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl,
    hconst, he₁, he₃, he₂, hsum, rfl, rfl, rfl, by rw [hgp]⟩

include hab hbc hac in
/-- **Arcs give a class.** -/
theorem exists_hasArcs {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1))
    {sa ea sb eb sc ec : Fin d → ℝ}
    (hsa : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = x)
    (hea : SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = v)
    (hsb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = θ)
    (heb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (eb k))) = x)
    (hsc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v)
    (hec : SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) = θ)
    (hsum : ∀ (g : C(S, Circle)) (Ha Hb Hc : Fin d → ℝ → ℝ),
      (∀ k, IsCircleLift g (a k) (Ha k)) → (∀ k, IsCircleLift g (b k) (Hb k)) →
      (∀ k, IsCircleLift g (c k) (Hc k)) →
      ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) +
        ∑ k, (Hc k (ec k) - Hc k (sc k)) = 0) :
    ∃ m, HasArcs a b c p x θ v (ea - sa) (eb - sb) (ec - sc) m := by
  obtain ⟨ψ, f, hconst, hmult, he₁, he₂, he₃⟩ :=
    exists_triangleClass_of_arcs hS hd ha hb hc hsa hea hsc hec hsb heb hsum
  obtain ⟨μ, hμ, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  exact ⟨_, ψ, μ, f, sa, ea, sb, eb, sc, ec, hμ,
    fun w h₁ h₂ h₃ => (hmult w (fun h => (mem_iUnion.1 h).elim h₁)
      (fun h => (mem_iUnion.1 h).elim h₂) (fun h => (mem_iUnion.1 h).elim h₃) _).2 rfl,
    hconst, he₁, he₃, he₂, hsum, rfl, rfl, rfl, rfl⟩

/-- **No map to the circle turns along the arcs**, whatever angles of the lengths are taken. -/
theorem HasArcs.sum_eq_zero (h : HasArcs a b c p x θ v Δa Δb Δc m) {sa sb sc : Fin d → ℝ}
    (hsa : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = x)
    (hsb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = θ)
    (hsc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v)
    (g : C(S, Circle)) {Ha Hb Hc : Fin d → ℝ → ℝ} (hA : ∀ k, IsCircleLift g (a k) (Ha k))
    (hB : ∀ k, IsCircleLift g (b k) (Hb k)) (hC : ∀ k, IsCircleLift g (c k) (Hc k)) :
    ∑ k, (Ha k (sa k + Δa k) - Ha k (sa k)) + ∑ k, (Hb k (sb k + Δb k) - Hb k (sb k)) +
      ∑ k, (Hc k (sc k + Δc k) - Hc k (sc k)) = 0 := by
  obtain ⟨ψ, μ, f, sa', ea', sb', eb', sc', ec', -, -, -, k₁, k₂, k₃, hsum, rfl, rfl, rfl, -⟩ := h
  have hshift : ∀ {q : Fin d → Circle → S}, IsCurveFamily q → ∀ {H : Fin d → ℝ → ℝ},
      (∀ k, IsCircleLift g (q k) (H k)) → ∀ {z : SymmetricProductSpace S d} {s s' e' : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (s k))) = z →
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (s' k))) = z →
      ∀ k, H k (s k + (e' k - s' k)) - H k (s k) = H k (e' k) - H k (s' k) := by
    intro q hq H hH z s s' e' hs hs' k
    obtain ⟨N, hN⟩ := (hH k).exists_degree
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hq hs hs' k)
    have h1 := IsCircleLift.add_int_mul hN (e' k) l
    have h2 := IsCircleLift.add_int_mul hN (s' k) l
    rw [hl, show s' k + (l : ℝ) * (2 * π) + (e' k - s' k) = e' k + (l : ℝ) * (2 * π) by ring, h1,
      h2]
    ring
  simp only [Pi.sub_apply, hshift ha hA hsa k₁.start, hshift hb hB hsb k₂.start,
    hshift hc hC hsc k₃.start]
  exact hsum g Ha Hb Hc hA hB hC

omit [Nonempty S] ha hc in
/-- The passages of two consecutive arcs are those of one arc of the sum of their lengths. -/
theorem crossCount_add_lengths {q z : SymmetricProductSpace S d} {s₁ e₁ s₂ e₂ s e : Fin d → ℝ}
    (h₁ : SymmetricProductSpace.mk (fun k => b k (Circle.exp (e₁ k))) = q)
    (h₂ : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s₂ k))) = q)
    (hs₁ : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s₁ k))) = z)
    (hs : SymmetricProductSpace.mk (fun k => b k (Circle.exp (s k))) = z) {k : Fin d}
    (h : e k - s k = (e₁ k - s₁ k) + (e₂ k - s₂ k)) (r : ℝ) :
    crossCount r (s k) (e k) = crossCount r (s₁ k) (e₁ k) + crossCount r (s₂ k) (e₂ k) := by
  rw [crossCount_eq_of_length (exp_eq_of_mk_eq hb h₁ h₂ k)
      (show (e₁ k + (e₂ k - s₂ k)) - e₁ k = e₂ k - s₂ k by ring) r |>.symm, crossCount_add]
  exact crossCount_eq_of_length (exp_eq_of_mk_eq hb hs hs₁ k) (by linarith) r

variable {Δa₁ Δb₁ Δc₁ Δa₂ Δb₂ Δc₂ Δa₃ Δb₃ Δc₃ Δa₄ Δb₄ Δc₄ : Fin d → ℝ} {m₁ m₂ m₃ m₄ g g' : ℤ}

include hab hbc hac in
/-- **Two pairs around a rectangle.**  When the lengths on the two middle families add up, the
degrees of the pairs differ as the grading of their last corners. -/
theorem HasArcs.rectangle (he : IsCurveFamily e) (hbe : Crosses b e) (hce : Crosses c e)
    (hae : Crosses a e) (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b) (hpc : p ∉ circleSet c)
    (hpe : p ∉ circleSet e)
    (hgr : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ e)) v v') (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ e) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ e) p φ n → g - g' = μ - 2 * n)
    (h₁ : HasArcs a b c p x θ y Δa₁ Δb₁ Δc₁ m₁) (h₂ : HasArcs a c e p y θ' v Δa₂ Δb₂ Δc₂ m₂)
    (h₃ : HasArcs b c e p θ θ' θ'' Δa₃ Δb₃ Δc₃ m₃) (h₄ : HasArcs a b e p x θ'' v' Δa₄ Δb₄ Δc₄ m₄)
    (hB : ∀ k, Δb₁ k = Δa₃ k + Δb₄ k) (hC : ∀ k, Δb₂ k + Δc₁ k = Δb₃ k) :
    g + (m₁ + m₂) = g' + (m₃ + m₄) := by
  obtain ⟨ψ₁, μ₁, f₁, sa₁, ea₁, sb₁, eb₁, sc₁, ec₁,
    i₁, d₁, -, -, B₁, C₁, -, rfl, rfl, rfl, rfl⟩ := h₁
  obtain ⟨ψ₂, μ₂, f₂, sa₂, ea₂, sb₂, eb₂, sc₂, ec₂,
    i₂, d₂, c₂, -, B₂, -, -, rfl, rfl, rfl, rfl⟩ := h₂
  obtain ⟨ψ₃, μ₃, f₃, sa₃, ea₃, sb₃, eb₃, sc₃, ec₃,
    i₃, d₃, -, A₃, B₃, -, -, rfl, rfl, rfl, rfl⟩ := h₃
  obtain ⟨ψ₄, μ₄, f₄, sa₄, ea₄, sb₄, eb₄, sc₄, ec₄,
    i₄, d₄, c₄, -, B₄, -, -, rfl, rfl, rfl, rfl⟩ := h₄
  have off : ∀ {q : Fin d → Circle → S}, p ∉ circleSet q → ∀ k, p ∉ range (q k) :=
    fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  have free : ∀ {q a₁ a₂ a₃ : Fin d → Circle → S}, IsCurveFamily q → IsCurveFamily a₁ →
      IsCurveFamily a₂ → IsCurveFamily a₃ → Crosses a₁ q → Crosses a₂ q → Crosses a₃ q → ∀ k,
      ∃ r, (∀ i, q k (Circle.exp r) ∉ range (a₁ i)) ∧ (∀ i, q k (Circle.exp r) ∉ range (a₂ i)) ∧
        ∀ i, q k (Circle.exp r) ∉ range (a₃ i) := by
    intro q a₁ a₂ a₃ hq h₁ h₂ h₃ c₁ c₂ c₃ k
    obtain ⟨r, hr⟩ := exists_free_point hq (n := 3) (b := ![a₁, a₂, a₃])
      (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption) k
    exact ⟨r, hr 0, hr 1, hr 2⟩
  have hcl : ∀ {q : Fin d → Circle → S}, IsCurveFamily q → IsClosed (circleSet q) :=
    fun hq => isClosed_iUnion_of_finite fun k => (isCompact_range (hq.continuous k)).isClosed
  have key := degree_eq_of_rectangle ha hb hc he hab hbc hac hce hbe hae (off hpa) (off hpb)
    (off hpc) (off hpe) hgr i₁ i₂ i₃ i₄ d₁ d₂ d₃ d₄ (fun k => ?_) fun k => ?_
  · linarith
  · obtain ⟨r, ra, rc, re⟩ := free hb ha hc he hab (Duality.crosses_symm hbc)
      (Duality.crosses_symm hbe) k
    refine ⟨r, crossCount r (sb₁ k) (eb₁ k), ra, rc, re, ?_, ?_⟩
    · simpa [Pi.add_def] using (B₁.jump k r (by simp [circleSet, mem_iUnion, ra, rc])).add
        (hasJump_zero (((hcl ha).union (hcl hc)).union
          (hcl he)) c₂ (c := b k) (θ := r)
          (by simp [circleSet, mem_iUnion, ra, rc, re]))
    · rw [crossCount_add_lengths hb A₃.finish B₄.start A₃.start B₁.start (hB k) r]
      exact (A₃.jump k r (by simp [circleSet, mem_iUnion, rc, re])).add
        (B₄.jump k r (by simp [circleSet, mem_iUnion, ra, re]))
  · obtain ⟨r, ra, rb, re⟩ := free hc ha hb he hac hbc (Duality.crosses_symm hce) k
    refine ⟨r, crossCount r (sb₃ k) (eb₃ k), ra, rb, re, ?_, ?_⟩
    · rw [crossCount_add_lengths hc (e₂ := ec₁) (e := eb₃) B₂.finish C₁.start B₂.start B₃.start
        (by have := hC k; simp only [Pi.sub_apply] at this; linarith) r, add_comm]
      exact (C₁.jump k r (by simp [circleSet, mem_iUnion, ra, rb])).add
        (B₂.jump k r (by simp [circleSet, mem_iUnion, ra, re]))
    · simpa [Pi.add_def] using (B₃.jump k r (by simp [circleSet, mem_iUnion, rb, re])).add
        (hasJump_zero (((hcl ha).union (hcl hb)).union
          (hcl he)) c₄ (c := c k) (θ := r)
          (by simp [circleSet, mem_iUnion, ra, rb, re]))

include hab hbc hac in
/-- **A spliced class.**  When the lengths on the middle family add up, the degrees differ by
those of the two classes of discs and as the grading of the third corners. -/
theorem HasArcs.spliced {x₂ θ₂ : SymmetricProductSpace S d} {mφ mπ : ℤ}
    (hpa : p ∉ circleSet a) (hpb : p ∉ circleSet b) (hpc : p ∉ circleSet c)
    (hgr : ∀ (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v') (μ n : ℤ),
      IsMaslovIndex (range ∘ a) (range ∘ c) φ μ →
        IsClassMultiplicity (range ∘ a) (range ∘ c) p φ n → g - g' = μ - 2 * n)
    (h₁ : HasArcs a b c p x θ v Δa₁ Δb₁ Δc₁ m₁) (h₂ : HasArcs a b c p x₂ θ₂ v' Δa₂ Δb₂ Δc₂ m₂)
    (hφ : HasDiscArcs a b p x x₂ Δa₃ Δb₃ mφ) (hπ : HasDiscArcs b c p θ θ₂ Δb₄ Δc₄ mπ)
    (hB : ∀ k, Δb₁ k = Δb₄ k + Δb₂ k + Δb₃ k) :
    g + m₁ = g' + m₂ + mφ + mπ := by
  obtain ⟨ψ, μ, f, sa, ea, sb, eb, sc, ec, i₁, d₁, -, A₁, B₁, C₁, -, rfl, rfl, rfl, rfl⟩ := h₁
  obtain ⟨ψ', μ', f', sa', ea', sb', eb', sc', ec', i₂, d₂, -, A₂, B₂, C₂, -, rfl, rfl, rfl, rfl⟩ :=
    h₂
  obtain ⟨φ, α, u, sau, eau, sbu, ebu, i₃, d₃, -, B₃, -, rfl, rfl, rfl⟩ := hφ
  obtain ⟨π₀, β, w, sbw, ebw, scw, ecw, i₄, d₄, B₄, -, -, rfl, rfl, rfl⟩ := hπ
  have off : ∀ {q : Fin d → Circle → S}, p ∉ circleSet q → ∀ k, p ∉ range (q k) :=
    fun h k hk => h (mem_iUnion.2 ⟨k, hk⟩)
  have hmem : ∀ {q : Fin d → Circle → S} {z : SymmetricProductSpace S d} {t : Fin d → ℝ},
      SymmetricProductSpace.mk (fun k => q k (Circle.exp (t k))) = z → z ∈ torus (range ∘ q) :=
    fun h => ⟨_, fun k => mem_range_self _, h⟩
  have key := degree_eq_of_spliced ha hb hc hab hbc hac (hmem A₁.start) (hmem B₁.finish)
    (hmem B₁.start) (hmem C₁.finish) (hmem A₁.finish) (hmem C₁.start) (hmem A₂.finish)
    (hmem C₂.start) (off hpa) (off hpb) (off hpc) hgr i₁ i₂ i₃ i₄ d₁ d₂ d₃ d₄ fun k => ?_
  · linarith
  · obtain ⟨r, hr⟩ := exists_free_point hb (n := 2) (b := ![a, c]) (Fin.forall_fin_two.2 ⟨ha, hc⟩)
      (Fin.forall_fin_two.2 ⟨hab, Duality.crosses_symm hbc⟩) k
    have h0 : ∀ i, b k (Circle.exp r) ∉ range (a i) := hr 0
    have h1 : ∀ i, b k (Circle.exp r) ∉ range (c i) := hr 1
    refine ⟨r, _, h0, h1, ?_, B₁.jump k r (by simp [circleSet, mem_iUnion, h0, h1])⟩
    set E : Fin d → ℝ := fun k => eb' k + (ebu k - sbu k)
    have hE : SymmetricProductSpace.mk (fun k => b k (Circle.exp (E k))) = x := by
      rw [← B₃.finish]
      refine congrArg _ (funext fun k => congrArg (b k) ?_)
      rw [show E k = ebu k + (eb' k - sbu k) by simp only [E]; ring, Circle.exp_add,
        Circle.exp_sub, exp_eq_of_mk_eq hb B₂.finish B₃.start k, div_self', mul_one]
    rw [crossCount_add_lengths hb (s₂ := sb') (e₂ := E) B₄.finish B₂.start B₄.start B₁.start
        (by have := hB k; simp only [Pi.sub_apply, E] at this ⊢; linarith) r,
      crossCount_add_lengths hb (s₂ := sbu) (e₂ := ebu) B₂.finish B₃.start B₂.start B₂.start
        (by simp only [E]; ring) r]
    have h := (B₃.jump k r (by simp [circleSet, mem_iUnion, h0])).add
      ((B₄.jump k r (by simp [circleSet, mem_iUnion, h1])).add
        (B₂.jump k r (by simp [circleSet, mem_iUnion, h0, h1])))
    convert h using 1
    · exact funext fun v => by simp only [Pi.add_apply]
    · ring

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
