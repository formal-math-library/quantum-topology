/-
Lemmas only: associativity of the weighted counts up to the truncation of a plumbed family.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerTheory.SignedRectangles.JumpWeight
import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.Plumbing
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelCounts

/-!
# Associativity of weighted counts up to a truncation

In a family plumbed for the truncation `β` let values of the discs, triangles and rectangles add
up to zero over every class of index zero that winds at most `β` times about the basepoint, as
signs do at the ends of an oriented space of rectangles.  Weight each piece by powers of units,
the exponents being differences of its multiplicities at pairs of points off the circles.  The
weights multiply under splicing, so in each multiplicity up to `β` the weighted counts satisfy the
equation of associativity (Ozsváth and Szabó, *Holomorphic disks and topological invariants for
closed three-manifolds*, Theorem 8.16, with signs).

## Main definitions

* `FloerTheory.SignedRectangles.weightedRectangles`: the weighted count of rigid rectangles.
* `FloerTheory.SignedRectangles.HasClassSumsOver`: the values add up to zero over each class of a
  set of classes at four corners.
* `FloerTheory.SignedRectangles.HasClassSumsAt`: they do over the classes up to `β`.
* `FloerTheory.SignedRectangles.HasClassSums`: they do at all corners.

## Main results

* `FloerTheory.SignedRectangles.HasClassSumsOver.weighted`: weights keep the sums zero.
* `FloerTheory.SignedRectangles.convolve_weighted_assoc`: the equation.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FloerAnalysis.Degeneration (Disc)
open FloerAnalysis.FlavourLevels (convolve)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.SignedRectangles

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} {R : Type*} [CommRing R]
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}
  {Jr : RectangleFields D.Surface D.d}
  {ι : Type*} [Fintype ι] (u : ι → Rˣ) (P Q : ι → D.Surface)

/-- The weighted count of the rigid rectangles of winding `n` about `q`, with the values `r`. -/
def weightedRectangles
    (r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ)
    (q : D.Surface) (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) (n : ℤ) : R :=
  levelCount (fun t => multiWeight u (fun g => HasRectangleWinding (P g) t.1.1) (fun g =>
      HasRectangleWinding (Q g) t.1.1) *
    (r x y z v t : R)) (fun t => HasRectangleWinding q t.1.1) n

variable (J K₁ K₂ K₃ K₄ Jr) in
/-- Over every class of index zero in `S` with finitely many configurations their values add up to
zero. -/
def HasClassSumsOver (a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → R)
    (b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → R)
    (c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → R)
    (d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → R)
    (s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → R)
    (s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → R)
    (s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → R)
    (s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → R)
    (r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → R)
    (κ : D.Generator i j → R) (κ' : D.Generator i j → D.Generator j l → R)
    (μ : D.Generator i j → R) {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o}
    {v : D.Generator i o} (S : D.RectClass x y z v → Prop) : Prop :=
  ∀ k : D.RectClass x y z v,
    Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k 0 → S k →
    Finite {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k} →
    ∑ᶠ t : {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k},
      configurationSign a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v t.1 = 0

variable (J K₁ K₂ K₃ K₄ Jr) in
/-- At the corners `x`, `y`, `z`, `v` the values add up to zero over the classes that wind at most
`β` times about the basepoint. -/
def HasClassSumsAt (m : Fin D.k) (β : ℕ)
    (a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ)
    (b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ)
    (c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ)
    (d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ)
    (s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ)
    (s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ)
    (s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ)
    (s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ)
    (r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ)
    (κ : D.Generator i j → ℤ) (κ' : D.Generator i j → D.Generator j l → ℤ)
    (μ : D.Generator i j → ℤ) (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
    (v : D.Generator i o) : Prop :=
  HasClassSumsOver J K₁ K₂ K₃ K₄ Jr a b c d s₁ s₂ s₃ s₄ r κ κ' μ fun k : D.RectClass x y z v =>
    ∀ r', HasRectangleWinding (D.w m) k r' → r' ≤ (β : ℤ)

variable (J K₁ K₂ K₃ K₄ Jr) in
/-- The values add up to zero at all corners. -/
def HasClassSums (m : Fin D.k) (β : ℕ)
    (a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ)
    (b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ)
    (c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ)
    (d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ)
    (s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ)
    (s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ)
    (s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ)
    (s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ)
    (r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
      Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ)
    (κ : D.Generator i j → ℤ) (κ' : D.Generator i j → D.Generator j l → ℤ)
    (μ : D.Generator i j → ℤ) : Prop :=
  ∀ x y z v, HasClassSumsAt J K₁ K₂ K₃ K₄ Jr m β a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v

variable {P Q}
  {a : ∀ x x', Disc (D.curve i) (D.curve j) (J i j) x x' → ℤ}
  {b : ∀ y y', Disc (D.curve j) (D.curve l) (J j l) y y' → ℤ}
  {c : ∀ z z', Disc (D.curve l) (D.curve o) (J l o) z z' → ℤ}
  {d : ∀ v v', Disc (D.curve i) (D.curve o) (J i o) v v' → ℤ}
  {s₁ : ∀ x y p, Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁ x y p → ℤ}
  {s₂ : ∀ p z v, Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂ p z v → ℤ}
  {s₃ : ∀ y z q, Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃ y z q → ℤ}
  {s₄ : ∀ x q v, Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄ x q v → ℤ}
  {r : ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o),
    Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v → ℤ}
  {κ : D.Generator i j → ℤ} {κ' : D.Generator i j → D.Generator j l → ℤ}
  {μ : D.Generator i j → ℤ}
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}

/-- **Weights keep the class sums zero**, as they multiply under splicing. -/
theorem HasClassSumsOver.weighted {S : D.RectClass x y z v → Prop}
    (h : HasClassSumsOver J K₁ K₂ K₃ K₄ Jr a b c d s₁ s₂ s₃ s₄ r κ κ' μ S)
    (hP : ∀ a e f, P a ∉ range (D.curve e f)) (hQ : ∀ a e f, Q a ∉ range (D.curve e f)) :
    HasClassSumsOver J K₁ K₂ K₃ K₄ Jr
      (fun x x' e => multiWeight u
        (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (P g) e.1.1)
        (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (Q g) e.1.1) *
          (a x x' e : R))
      (fun y y' e => multiWeight u
        (fun g => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (P g) e.1.1)
        (fun g => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (Q g) e.1.1) *
          (b y y' e : R))
      (fun z z' e => multiWeight u
        (fun g => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (P g) e.1.1)
        (fun g => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (Q g) e.1.1) *
          (c z z' e : R))
      (fun v v' e => multiWeight u
        (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (P g) e.1.1)
        (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (Q g) e.1.1) *
          (d v v' e : R))
      (fun x y p e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
        (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₁ x y p e : R))
      (fun p z v e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
        (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₂ p z v e : R))
      (fun y z q e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
        (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₃ y z q e : R))
      (fun x q v e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
        (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₄ x q v e : R))
      (fun x y z v e => multiWeight u (fun g => HasRectangleWinding (P g) e.1.1)
        (fun g => HasRectangleWinding (Q g) e.1.1) * (r x y z v e : R))
      (fun x => (κ x : R)) (fun x y => (κ' x y : R)) (fun x => (μ x : R)) S := by
  have huR : ∀ {p : D.Surface}, (∀ e f, p ∉ range (D.curve e f)) → ∀ {x : D.Generator i j}
      {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} (k : D.RectClass x y z v),
      ∃! r', HasRectangleWinding p k r' := fun h _ _ _ _ k =>
    existsUnique_hasRectangleWinding (h i) (h j) (h l) (h o) k
  have huT : ∀ {p : D.Surface}, (∀ e f, p ∉ range (D.curve e f)) → ∀ {e f g : Fin N}
      {x : D.Generator e f} {y : D.Generator f g} {v : D.Generator e g} (ψ : D.TriClass x y v),
      ∃! r', IsTriangleMultiplicity p ψ r' := fun h e f g _ _ _ ψ =>
    existsUnique_isTriangleMultiplicity (h e) (h f) (h g) ψ
  have huC : ∀ {p : D.Surface}, (∀ e f, p ∉ range (D.curve e f)) → ∀ {e f : Fin N}
      {x y : D.Generator e f} (φ : D.DiscClass x y),
      ∃! r', IsClassMultiplicity (range ∘ D.curve e) (range ∘ D.curve f) p φ r' :=
    fun h e f _ _ φ => CLS.existsUnique_hasClassMultiplicity (h e) (h f) φ
  intro k hk hS hfin
  have hzero : ∑ᶠ t : {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k},
      configurationSign (fun x x' e => (a x x' e : R))
        (fun y y' e => (b y y' e : R)) (fun z z' e => (c z z' e : R)) (fun v v' e => (d v v' e : R))
        (fun x y p e => (s₁ x y p e : R)) (fun p z v e => (s₂ p z v e : R))
        (fun y z q e => (s₃ y z q e : R)) (fun x q v e => (s₄ x q v e : R))
        (fun x y z v e => (r x y z v e : R)) (fun x => (κ x : R)) (fun x y => (κ' x y : R))
        (fun x => (μ x : R)) x y z v t.1 = 0 := by
    have h' := congrArg ((↑) : ℤ → R) (h k hk hS hfin)
    rw [Int.cast_zero] at h'
    refine Eq.trans (finsum_congr fun t => ?_)
      (((Int.castRingHom R).toAddMonoidHom.map_finsum (Set.toFinite _)).symm.trans h')
    obtain ⟨(((((t | t) | t) | t) | t) | t), ht⟩ := t <;> simp [configurationSign]
  refine finsum_fibre_weighted_eq_zero
    (W := fun k => multiWeight u (fun g => HasRectangleWinding (P g) k)
      fun g => HasRectangleWinding (Q g) k) (fun t => ?_) k hzero
  refine configurationSign_weighted
    (glue := fun t => Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t)
    (W := fun k => multiWeight u (fun g => HasRectangleWinding (P g) k)
      fun g => HasRectangleWinding (Q g) k)
    (fun x x' e => (a x x' e : R))
    (fun y y' e => (b y y' e : R)) (fun z z' e => (c z z' e : R)) (fun v v' e => (d v v' e : R))
    (fun x y p e => (s₁ x y p e : R)) (fun p z v e => (s₂ p z v e : R))
    (fun y z q e => (s₃ y z q e : R)) (fun x q v e => (s₄ x q v e : R))
    (fun x y z v e => (r x y z v e : R)) (fun x => (κ x : R))
    (fun x y => (κ' x y : R)) (fun x => (μ x : R)) ?_ ?_ ?_ ?_ ?_ ?_ t
  · exact fun t => multiWeight_mul u (fun g => huT (hP g) _) (fun g => huT (hQ g) _)
      (fun g => huT (hP g) _) (fun g => huT (hQ g) _) (fun g => huR (hP g) _)
      (fun g => huR (hQ g) _)
      (fun g _ _ => hasRectangleWinding_spliceFirstPair (hP g i) (hP g j) (hP g l) (hP g o))
      fun g _ _ => hasRectangleWinding_spliceFirstPair (hQ g i) (hQ g j) (hQ g l) (hQ g o)
  · exact fun t => multiWeight_mul u (fun g => huT (hP g) _) (fun g => huT (hQ g) _)
      (fun g => huT (hP g) _) (fun g => huT (hQ g) _) (fun g => huR (hP g) _)
      (fun g => huR (hQ g) _)
      (fun g _ _ => hasRectangleWinding_spliceSecondPair (hP g i) (hP g j) (hP g l) (hP g o))
      fun g _ _ => hasRectangleWinding_spliceSecondPair (hQ g i) (hQ g j) (hQ g l) (hQ g o)
  · exact fun t => multiWeight_mul u (fun g => huC (hP g) _) (fun g => huC (hQ g) _)
      (fun g => huR (hP g) _) (fun g => huR (hQ g) _) (fun g => huR (hP g) _)
      (fun g => huR (hQ g) _)
      (fun g _ _ => hasRectangleWinding_spliceRectangleFirst (hP g i) (hP g j) (hP g l) (hP g o))
      fun g _ _ => hasRectangleWinding_spliceRectangleFirst (hQ g i) (hQ g j) (hQ g l) (hQ g o)
  · exact fun t => multiWeight_mul u (fun g => huC (hP g) _) (fun g => huC (hQ g) _)
      (fun g => huR (hP g) _) (fun g => huR (hQ g) _) (fun g => huR (hP g) _)
      (fun g => huR (hQ g) _)
      (fun g _ _ => hasRectangleWinding_spliceRectangleSecond (hP g i) (hP g j) (hP g l) (hP g o))
      fun g _ _ => hasRectangleWinding_spliceRectangleSecond (hQ g i) (hQ g j) (hQ g l) (hQ g o)
  · exact fun t => multiWeight_mul u (fun g => huC (hP g) _) (fun g => huC (hQ g) _)
      (fun g => huR (hP g) _) (fun g => huR (hQ g) _) (fun g => huR (hP g) _)
      (fun g => huR (hQ g) _)
      (fun g _ _ => hasRectangleWinding_spliceRectangleThird (hP g i) (hP g j) (hP g l) (hP g o))
      fun g _ _ => hasRectangleWinding_spliceRectangleThird (hQ g i) (hQ g j) (hQ g l) (hQ g o)
  · exact fun t => multiWeight_mul u (fun g => huR (hP g) _) (fun g => huR (hQ g) _)
      (fun g => huC (hP g) _) (fun g => huC (hQ g) _) (fun g => huR (hP g) _)
      (fun g => huR (hQ g) _)
      (fun g _ _ => hasRectangleWinding_spliceRectangleLast (hP g i) (hP g j) (hP g l) (hP g o))
      fun g _ _ => hasRectangleWinding_spliceRectangleLast (hQ g i) (hQ g j) (hQ g l) (hQ g o)

variable {Δ : MultiAnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {β : ℕ} {σ : ℝ → ℝ} {T a₀ b₀ : ℝ}
  (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
  (hJ : ∀ a b, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J a b))
  (hgood : ∀ a b (h : a < b), Δ.IsGoodPath p a b h.ne (J a b))
  (hij : i < j) (hjl : j < l) (hlo : l < o)
  (hK₁ : Δ.IsRegularFamily p J i j l K₁) (hK₂ : Δ.IsRegularFamily p J i l o K₂)
  (hK₃ : Δ.IsRegularFamily p J j l o K₃) (hK₄ : Δ.IsRegularFamily p J i j o K₄)
  [Subsingleton (Fin D.k)] (m : Fin D.k)
  (hPl : IsRegularPlumbing Δ p i j l o J K₁ K₂ K₃ K₄ β σ T a₀ b₀ Jr)
  (hL₁ : MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l)
    (J i l) K₁)
  (hL₂ : MinusTriangle.LevelEnds (D.curve i) (D.curve l) (D.curve o) (D.w m) (J i l) (J l o)
    (J i o) K₂)
  (hL₃ : MinusTriangle.LevelEnds (D.curve j) (D.curve l) (D.curve o) (D.w m) (J j l) (J l o)
    (J j o) K₃)
  (hL₄ : MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve o) (D.w m) (J i j) (J j o)
    (J i o) K₄)
  (hP : ∀ a e f, P a ∉ range (D.curve e f)) (hQ : ∀ a e f, Q a ∉ range (D.curve e f))
  (hsum : HasClassSumsAt J K₁ K₂ K₃ K₄ Jr m β a b c d s₁ s₂ s₃ s₄ r κ κ' μ x y z v)
include hp hp' hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ hPl hL₁ hL₂ hL₃ hL₄ hP hQ hsum

/-- **The equation of associativity for weighted counts**, in each multiplicity up to `β`. -/
theorem convolve_weighted_assoc {n : ℤ} (hn : n ≤ (β : ℤ)) :
    convolve
        (fun x p => levelCount (fun t => multiWeight u (fun g => IsTriangleMultiplicity (P g) t.1.1)
          (fun g => IsTriangleMultiplicity (Q g) t.1.1) * (s₁ x y p t : R))
          (fun t => IsTriangleMultiplicity (D.w m) t.1.1))
        (fun p v => levelCount (fun t => multiWeight u (fun g => IsTriangleMultiplicity (P g) t.1.1)
          (fun g => IsTriangleMultiplicity (Q g) t.1.1) * (s₂ p z v t : R))
          (fun t => IsTriangleMultiplicity (D.w m) t.1.1)) x v n +
      (μ x : R) * convolve
        (fun y q => levelCount (fun t => multiWeight u (fun g => IsTriangleMultiplicity (P g) t.1.1)
          (fun g => IsTriangleMultiplicity (Q g) t.1.1) * (s₃ y z q t : R))
          (fun t => IsTriangleMultiplicity (D.w m) t.1.1))
        (fun q v => levelCount (fun t => multiWeight u (fun g => IsTriangleMultiplicity (P g) t.1.1)
          (fun g => IsTriangleMultiplicity (Q g) t.1.1) * (s₄ x q v t : R))
          (fun t => IsTriangleMultiplicity (D.w m) t.1.1)) y v n +
      convolve
        (fun x x' => levelCount (fun t => multiWeight u
          (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (P g) t.1.1)
          (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (Q g) t.1.1) * (a x
              x' t : R))
          (fun t => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1))
        (fun x' v => weightedRectangles u P Q r (D.w m) x' y z v) x v n +
      (κ x : R) * convolve
        (fun y y' => levelCount (fun t => multiWeight u
          (fun g => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (P g) t.1.1)
          (fun g => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (Q g) t.1.1) * (b y
              y' t : R))
          (fun t => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) t.1.1))
        (fun y' v => weightedRectangles u P Q r (D.w m) x y' z v) y v n +
      (κ' x y : R) * convolve
        (fun z z' => levelCount (fun t => multiWeight u
          (fun g => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (P g) t.1.1)
          (fun g => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (Q g) t.1.1) * (c z
              z' t : R))
          (fun t => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) t.1.1))
        (fun z' v => weightedRectangles u P Q r (D.w m) x y z' v) z v n +
      convolve (fun x v' => weightedRectangles u P Q r (D.w m) x y z v')
        (fun v' v => levelCount (fun t => multiWeight u
          (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (P g) t.1.1)
          (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (Q g) t.1.1) * (d
              v' v t : R))
          (fun t => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (D.w m) t.1.1))
        x v n = 0 := by
  classical
  have hil := hij.trans hjl
  have hjo := hjl.trans hlo
  have hio := hil.trans hlo
  have hfm := fun e => D.isCurveFamily_curve e
  have hcr := fun e f (h : e < f) => D.transverse e f h.ne
  have := (D.pair i j hij.ne).finite_generator
  have := (D.pair j l hjl.ne).finite_generator
  have := (D.pair l o hlo.ne).finite_generator
  have := (D.pair i o hio.ne).finite_generator
  have := (D.pair i l hil.ne).finite_generator
  have := (D.pair j o hjo.ne).finite_generator
  have hw : ∀ e f, D.w m ∉ range (D.curve e f) := fun e => D.w_notMem_circle' m e
  have hwall : D.w m ∉ ⋃ e, familySet D.curve e := by
    simp only [familySet, mem_iUnion, not_exists]
    exact hw
  have huR : ∀ {p : D.Surface}, (∀ e f, p ∉ range (D.curve e f)) → ∀ {x : D.Generator i j}
      {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o} (k : D.RectClass x y z v),
      ∃! r', HasRectangleWinding p k r' := fun h _ _ _ _ k =>
    existsUnique_hasRectangleWinding (h i) (h j) (h l) (h o) k
  have huT : ∀ {p : D.Surface}, (∀ e f, p ∉ range (D.curve e f)) → ∀ {e f g : Fin N}
      {x : D.Generator e f} {y : D.Generator f g} {v : D.Generator e g} (ψ : D.TriClass x y v),
      ∃! r', IsTriangleMultiplicity p ψ r' := fun h e f g _ _ _ ψ =>
    existsUnique_isTriangleMultiplicity (h e) (h f) (h g) ψ
  have huC : ∀ {p : D.Surface}, (∀ e f, p ∉ range (D.curve e f)) → ∀ {e f : Fin N}
      {x y : D.Generator e f} (φ : D.DiscClass x y),
      ∃! r', IsClassMultiplicity (range ∘ D.curve e) (range ∘ D.curve f) p φ r' :=
    fun h e f _ _ φ => CLS.existsUnique_hasClassMultiplicity (h e) (h f) φ
  -- the rectangles up to the truncation
  let Rc := fun (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o)
      (v : D.Generator i o) =>
    {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v //
      ∀ r', HasRectangleWinding (D.w m) t.1.1 r' → r' ≤ (β : ℤ)}
  have hfinR : ∀ x y z v, Finite (Rc x y z v) := fun x y z v =>
    (hPl.finite_rectangles hp hp' hadm hJ hgood hij hjl hlo hK₁ hK₂ hK₃ hK₄ m x y z v).to_subtype
  have hnnR : ∀ {x y z v} (t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      Jr x y z v) k, HasRectangleWinding (D.w m) t.1.1 k → 0 ≤ k := fun t k hk =>
    Δ.winding_nonneg_of_rectangle_member hPl.family hij.ne hjl.ne hlo.ne hio.ne t.2.2 hwall hk
  let φ : Configurations (Disc (D.curve i) (D.curve j) (J i j))
        (Disc (D.curve j) (D.curve l) (J j l)) (Disc (D.curve l) (D.curve o) (J l o))
        (Disc (D.curve i) (D.curve o) (J i o))
        (Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₁)
        (Weighted.Triangle (D.curve i) (D.curve l) (D.curve o) K₂)
        (Weighted.Triangle (D.curve j) (D.curve l) (D.curve o) K₃)
        (Weighted.Triangle (D.curve i) (D.curve j) (D.curve o) K₄) Rc x y z v →
      Weighted.RectangleConfigurations (D.curve i) (D.curve j) (D.curve l) (D.curve o)
        (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr x y z v := fun t => match t with
    | .inl (.inl (.inl (.inl t))) => .inl (.inl (.inl (.inl t)))
    | .inl (.inl (.inl (.inr t))) => .inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)))
    | .inl (.inl (.inr t)) => .inl (.inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩))
    | .inl (.inr t) => .inl (.inr ⟨t.1, t.2.1, t.2.2.1⟩)
    | .inr t => .inr ⟨t.1, t.2.1.1, t.2.2⟩
  have hφ : Function.Injective φ := by
    rintro (((((t | t) | t) | t) | t) | t) (((((t' | t') | t') | t') | t') | t') h <;>
      simp only [φ, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h <;>
      (obtain ⟨e, g₁, g₂⟩ := t; obtain ⟨e', g₁', g₂'⟩ := t'
       simp only [Sigma.mk.injEq] at h
       obtain ⟨rfl, h⟩ := h
       simp only [heq_eq_eq, Prod.mk.injEq, Subtype.val_inj] at h
       obtain ⟨rfl, rfl⟩ := h
       rfl)
  let glue := fun t => Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
    (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) (φ t)
  have hu : ∀ k : D.RectClass x y z v, ∃! r', HasRectangleWinding (D.w m) k r' := fun k =>
    huR hw k
  have hadd : ∀ {k : D.RectClass x y z v} {k₁ k₂ n : ℤ},
      HasRectangleWinding (D.w m) k (k₁ + k₂) →
      (HasRectangleWinding (D.w m) k n ↔ k₁ + k₂ = n) := fun {k k₁ k₂ n} h =>
    ⟨fun h' => (hu k).unique h h', fun e => e ▸ h⟩
  let H : ∀ x y z v, ℤ → R := fun x y z v => levelCount
    (fun t : Rc x y z v => multiWeight u (fun g => HasRectangleWinding (P g) t.1.1.1)
      (fun g => HasRectangleWinding (Q g) t.1.1.1) * (r x y z v t.1 : R))
    fun t => HasRectangleWinding (D.w m) t.1.1.1
  have hR : ∀ x y z v, ∀ k ≤ (β : ℤ),
      weightedRectangles u P Q r (D.w m) x y z v k = H x y z v k := fun x y z v k hk => by
    let e : {t : Rc x y z v // HasRectangleWinding (D.w m) t.1.1.1 k} ≃
        {t : Weighted.Rectangle (D.curve i) (D.curve j) (D.curve l) (D.curve o) Jr x y z v //
          HasRectangleWinding (D.w m) t.1.1 k} :=
      { toFun := fun t => ⟨t.1.1, t.2⟩
        invFun := fun t => ⟨⟨t.1, fun r' h => ((huR hw _).unique h t.2).trans_le hk⟩, t.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (finsum_comp_equiv e).symm
  refine Eq.trans ?_ (levelEntries_of_configurations (K := D.RectClass x y z v) (glue := glue)
    (M := fun k => HasRectangleWinding (D.w m) k)
    (MA := fun _ _ e => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) e.1.1)
    (MB := fun _ _ e => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) e.1.1)
    (MC := fun _ _ e => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (D.w m) e.1.1)
    (MV := fun _ _ e => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (D.w m) e.1.1)
    (M₁ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₂ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₃ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (M₄ := fun _ _ _ e => IsTriangleMultiplicity (D.w m) e.1.1)
    (MR := fun x y z v (t : Rc x y z v) => HasRectangleWinding (D.w m) t.1.1.1)
    (a := fun x x' e => multiWeight u
      (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (P g) e.1.1)
      (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (Q g) e.1.1) * (a x x'
          e : R))
    (b := fun y y' e => multiWeight u
      (fun g => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (P g) e.1.1)
      (fun g => IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (Q g) e.1.1) * (b y y'
          e : R))
    (c := fun z z' e => multiWeight u
      (fun g => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (P g) e.1.1)
      (fun g => IsClassMultiplicity (range ∘ D.curve l) (range ∘ D.curve o) (Q g) e.1.1) * (c z z'
          e : R))
    (d := fun v v' e => multiWeight u
      (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (P g) e.1.1)
      (fun g => IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve o) (Q g) e.1.1) * (d v v'
          e : R))
    (s₁ := fun x y p e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
      (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₁ x y p e : R))
    (s₂ := fun p z v e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
      (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₂ p z v e : R))
    (s₃ := fun y z q e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
      (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₃ y z q e : R))
    (s₄ := fun x q v e => multiWeight u (fun g => IsTriangleMultiplicity (P g) e.1.1)
      (fun g => IsTriangleMultiplicity (Q g) e.1.1) * (s₄ x q v e : R))
    (r := fun x y z v (t : Rc x y z v) => multiWeight u (fun g => HasRectangleWinding (P g) t.1.1.1)
      (fun g => HasRectangleWinding (Q g) t.1.1.1) * (r x y z v t.1 : R))
    (κ := fun x => (κ x : R)) (κ' := fun x y => (κ' x y : R)) (μ := fun x => (μ x : R))
    n (fun p => ?_) (fun q => ?_) (fun x' => ?_) (fun y' => ?_) (fun z' => ?_) (fun v' => ?_)
    fun k hk hex hfin => ?_)
  · simp only [convolve]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_)
      ?_) ?_
    · exact finsum_congr fun x' => Finset.sum_congr rfl fun k hk => congrArg _
        (hR x' y z v _ (by rw [Finset.mem_Icc] at hk; omega))
    · exact congrArg _ (finsum_congr fun y' => Finset.sum_congr rfl fun k hk => congrArg _
        (hR x y' z v _ (by rw [Finset.mem_Icc] at hk; omega)))
    · exact congrArg _ (finsum_congr fun z' => Finset.sum_congr rfl fun k hk => congrArg _
        (hR x y z' v _ (by rw [Finset.mem_Icc] at hk; omega)))
    · exact finsum_congr fun v' => Finset.sum_congr rfl fun k hk => congrArg (· * _)
        (hR x y z v' _ (by rw [Finset.mem_Icc] at hk; omega))
  · exact ⟨fun t => huT hw _, fun t => huT hw _, fun t => hL₁.nonneg _ _ _ t,
      fun t => hL₂.nonneg _ _ _ t, fun _ => hL₁.finite _ _ _, fun _ => hL₂.finite _ _ _,
      fun t t' k k' _ h h' => hadd (hasRectangleWinding_spliceFirstPair (hw i) (hw j) (hw l) (hw o)
        h h')⟩
  · exact ⟨fun t => huT hw _, fun t => huT hw _, fun t => hL₃.nonneg _ _ _ t,
      fun t => hL₄.nonneg _ _ _ t, fun _ => hL₃.finite _ _ _, fun _ => hL₄.finite _ _ _,
      fun t t' k k' _ h h' => hadd (hasRectangleWinding_spliceSecondPair (hw i) (hw j) (hw l)
        (hw o) h h')⟩
  · exact ⟨fun t => huC hw _, fun t => huR hw _, fun t => hL₁.nonneg_ab _ _ t,
      fun t => hnnR t.1, fun _ => hL₁.finite_ab _ _, fun _ k => Subtype.finite,
      fun t t' k k' _ h h' => hadd (hasRectangleWinding_spliceRectangleFirst (hw i) (hw j) (hw l)
        (hw o) h h')⟩
  · exact ⟨fun t => huC hw _, fun t => huR hw _, fun t => hL₁.nonneg_bc _ _ t,
      fun t => hnnR t.1, fun _ => hL₁.finite_bc _ _, fun _ k => Subtype.finite,
      fun t t' k k' _ h h' => hadd (hasRectangleWinding_spliceRectangleSecond (hw i) (hw j) (hw l)
        (hw o) h h')⟩
  · exact ⟨fun t => huC hw _, fun t => huR hw _, fun t => hL₂.nonneg_bc _ _ t,
      fun t => hnnR t.1, fun _ => hL₂.finite_bc _ _, fun _ k => Subtype.finite,
      fun t t' k k' _ h h' => hadd (hasRectangleWinding_spliceRectangleThird (hw i) (hw j) (hw l)
        (hw o) h h')⟩
  · exact ⟨fun t => huR hw _, fun t => huC hw _, fun t => hnnR t.1,
      fun t => hL₂.nonneg_ac _ _ t, fun _ k => Subtype.finite, fun _ => hL₂.finite_ac _ _,
      fun t t' k k' _ h h' => hadd (hasRectangleWinding_spliceRectangleLast (hw i) (hw j) (hw l)
        (hw o) h h')⟩
  -- one class
  have hkβ : ∀ r', HasRectangleWinding (D.w m) k r' → r' ≤ (β : ℤ) := fun r' h =>
    ((hu k).unique h hk).trans_le hn
  have hlift : ∀ t, Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z) (v := v) t = k →
      ∃ t', φ t' = t := by
    intro t ht
    have ht' : ∀ r', HasRectangleWinding (D.w m) (Weighted.rectangleGlue (D.curve i) (D.curve j)
        (D.curve l) (D.curve o) (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr t) r' →
        HasRectangleWinding (D.w m) k r' := fun r' h => ht ▸ h
    clear ht
    rcases t with ((((t | t) | t) | t) | t) | t
    · exact ⟨.inl (.inl (.inl (.inl (.inl t)))), rfl⟩
    · exact ⟨.inl (.inl (.inl (.inl (.inr t)))), rfl⟩
    · obtain ⟨k₁, h₁, -⟩ := huC hw t.2.1.1.1
      refine ⟨.inl (.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, fun r' h => ?_⟩))), rfl⟩
      have := hkβ _ (ht' _ (hasRectangleWinding_spliceRectangleFirst (hw i) (hw j) (hw l) (hw o) h₁
          h))
      have := hL₁.nonneg_ab _ _ _ _ h₁
      omega
    · obtain ⟨k₁, h₁, -⟩ := huC hw t.2.1.1.1
      refine ⟨.inl (.inl (.inr ⟨t.1, t.2.1, t.2.2, fun r' h => ?_⟩)), rfl⟩
      have := hkβ _ (ht' _ (hasRectangleWinding_spliceRectangleSecond (hw i) (hw j) (hw l) (hw o)
          h₁ h))
      have := hL₁.nonneg_bc _ _ _ _ h₁
      omega
    · obtain ⟨k₁, h₁, -⟩ := huC hw t.2.1.1.1
      refine ⟨.inl (.inr ⟨t.1, t.2.1, t.2.2, fun r' h => ?_⟩), rfl⟩
      have := hkβ _ (ht' _ (hasRectangleWinding_spliceRectangleThird (hw i) (hw j) (hw l) (hw o) h₁
          h))
      have := hL₂.nonneg_bc _ _ _ _ h₁
      omega
    · obtain ⟨k₁, h₁, -⟩ := huC hw t.2.2.1.1
      refine ⟨.inr ⟨t.1, ⟨t.2.1, fun r' h => ?_⟩, t.2.2⟩, rfl⟩
      have := hkβ _ (ht' _ (hasRectangleWinding_spliceRectangleLast (hw i) (hw j) (hw l) (hw o) h
          h₁))
      have := hL₂.nonneg_ac _ _ _ _ h₁
      omega
  let f : {t // glue t = k} → {t // Weighted.rectangleGlue (D.curve i) (D.curve j) (D.curve l)
      (D.curve o) (J i j) (J j l) (J l o) (J i o) K₁ K₂ K₃ K₄ Jr (x := x) (y := y) (z := z)
      (v := v) t = k} := fun t => ⟨φ t.1, t.2⟩
  have hf : Function.Bijective f := by
    refine ⟨fun t t' h => Subtype.ext (hφ (congrArg Subtype.val h)), fun t => ?_⟩
    obtain ⟨t', e⟩ := hlift t.1 t.2
    exact ⟨⟨t', (congrArg _ e).trans t.2⟩, Subtype.ext e⟩
  have hfin' := Finite.of_equiv _ (Equiv.ofBijective f hf)
  have hidx : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) k
      0 := by
    obtain ⟨t, rfl⟩ := hex
    rcases t with ((((t | t) | t) | t) | t) | t
    · exact Polygon.isRectangleClassIndex_spliceFirstPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr i l hil) (hcr l o hlo) (hcr i o hio) t.2.1.1.2 t.2.2.1.2
    · exact Polygon.isRectangleClassIndex_spliceSecondPair (hfm i) (hfm j) (hfm l) (hfm o)
        (hcr i j hij) (hcr j l hjl) (hcr j o hjo) (hcr l o hlo) (hcr i o hio) t.2.1.1.2 t.2.2.1.2
    · exact (add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleFirst (hfm i)
        (hfm j) (hcr i j hij) t.2.1.1.2 t.2.2.1.1.2
    · exact (add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleSecond (hfm j)
        (hfm l) (hcr j l hjl) t.2.1.1.2 t.2.2.1.1.2
    · exact (add_neg_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleThird (hfm l)
        (hfm o) (hcr l o hlo) t.2.1.1.2 t.2.2.1.1.2
    · exact (neg_add_cancel (1 : ℤ)) ▸ Polygon.isRectangleClassIndex_spliceRectangleLast (hfm i)
        (hfm o) (hcr i o hio) t.2.1.1.1.2 t.2.2.1.2
  have h := HasClassSumsOver.weighted u hsum hP hQ k hidx hkβ hfin'
  rw [← finsum_comp_equiv (Equiv.ofBijective f hf)] at h
  refine Eq.trans (finsum_congr fun t => ?_) h
  obtain ⟨(((((t | t) | t) | t) | t) | t), ht⟩ := t <;> rfl

end FloerTheory.SignedRectangles

end
