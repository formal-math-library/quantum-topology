/-
Lemmas only: a plumbed family has levels up to its truncation.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Loops.ExponentLevels
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedAssociativity

/-!
# Levels and sums of a plumbed family

The rigid rectangles of a family plumbed for the truncation `β` that wind at most `β` times about
the basepoint are finitely many and are not negative at points off the circles, so they have
levels at any such points.  A configuration of a disc and a rectangle or of two triangles glues to
a class of index zero, so the class sums of a plumbed family vanish over every class up to the
truncation (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 8.16).

## Main results

* `FloerTheory.SignedRectangles.IsRegularPlumbing.rectangleLevelled`: the levels.
* `FloerTheory.SignedRectangles.HasClassSumsAt.finsum_eq_zero`: the sums.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration (Disc)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

variable {n : ℕ} {D : MultiDiagram n} {i j l o : Fin n} {J : Fin n → Fin n → D.PathOn}
  {K₁ K₂ K₃ K₄ : D.FamilyOn} {Jr : RectangleFields D.Surface D.d} {β : ℕ}
  (hij : i < j) (hjl : j < l) (hlo : l < o) [Subsingleton (Fin D.k)] {m : Fin D.k}

include hij hjl hlo

/-- **The rectangles up to the truncation have levels** at points off the circles. -/
theorem IsRegularPlumbing.rectangleLevelled {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {σ : ℝ → ℝ} {T a b : ℝ} (h : IsRegularPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ β σ T a b Jr)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
    (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
    (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
    (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄) {k : ℕ}
    (w : Fin k → D.Surface) (i₀ : Fin k) (hw₀ : w i₀ = D.w m)
    (hw : ∀ c e f, w c ∉ range (D.curve e f)) :
    RectangleLevelled (D.curve i) (D.curve j) (D.curve l) (D.curve o) w i₀ Jr β := by
  intro x y z v
  refine ⟨fun c t => existsUnique_hasRectangleWinding (hw c i) (hw c j) (hw c l) (hw c o) _,
    fun c t r hr => Δ.winding_nonneg_of_rectangle_member h.family hij.ne hjl.ne hlo.ne
      ((hij.trans hjl).trans hlo).ne t.1.2.2 ?_ hr, fun r => ?_⟩
  · simp only [familySet, mem_iUnion, not_exists]
    exact hw c
  · rw [hw₀]
    have := (h.finite_rectangles hp hp' hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ m
      x y z v).to_subtype
    exact @Subtype.finite _ this _

omit [Subsingleton (Fin D.k)] in
/-- **The sums vanish over every class up to the truncation**, as classes that have configurations
have index zero. -/
theorem HasClassSumsAt.finsum_eq_zero
    {a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
    {b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
    {c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
    {d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
    {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
    {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
    {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
    {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
    {r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ}
    {κ : D.Generator i j → ℤ} {κ' : D.Generator i j → D.Generator j l → ℤ}
    {μ : D.Generator i j → ℤ}
    {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}
    (h : HasClassSumsAt J K₁ K₂ K₃ K₄ Jr m β a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v)
    (k : D.RectClass x y z v) (hk : ∀ e, HasRectangleWinding (D.w m) k e → e ≤ (β : ℤ))
    (hfin : Finite {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k}) :
    ∑ᶠ t : {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k},
      configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t.1 = 0 := by
  rcases isEmpty_or_nonempty {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l)
      (D.curve o) (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z)
      (v := v) t = k} with he | ⟨⟨t, rfl⟩⟩
  · exact finsum_of_isEmpty _
  refine h _ ?_ hk hfin
  have hc := fun e => D.isCurveFamily_curve e
  have hx := fun e f (hef : e < f) => D.transverse e f hef.ne
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  rcases t with ((((t | t) | t) | t) | t) | t
  · exact Polygon.isRectangleClassIndex_spliceFirstPair (hc i) (hc j) (hc l) (hc o) (hx i j hij)
      (hx j l hjl) (hx i l hil) (hx l o hlo) (hx i o hio) t.2.1.1.2 t.2.2.1.2
  · exact Polygon.isRectangleClassIndex_spliceSecondPair (hc i) (hc j) (hc l) (hc o) (hx i j hij)
      (hx j l hjl) (hx j o hjo) (hx l o hlo) (hx i o hio) t.2.1.1.2 t.2.2.1.2
  · exact (add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleFirst (hc i)
      (hc j) (hx i j hij) t.2.1.1.2 t.2.2.1.2
  · exact (add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleSecond (hc j)
      (hc l) (hx j l hjl) t.2.1.1.2 t.2.2.1.2
  · exact (add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleThird (hc l)
      (hc o) (hx l o hlo) t.2.1.1.2 t.2.2.1.2
  · exact (neg_add_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleLast (hc i)
      (hc o) (hx i o hio) t.2.1.1.2 t.2.2.1.2

end FloerTheory.SignedRectangles

end
