/-
The inputs of the twisted surgery triangle of a twisted system from its weighted ends.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.EndsReduction
import Canon.Lemmas.FloerAnalysis.HS.ClassTransfer
import Canon.Lemmas.FloerAnalysis.HS.SmallTranslateIso
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FloerAnalysis.SURG.Plus.LevelBridge
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedPoints
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedCounts

/-!
# The inputs of the twisted triangle of a twisted system

The ends of the spaces of discs, triangles and rectangles at the basepoint alone are ends for the
twisted values, as holomorphic curves are non-negative at every point off the circles.  The two
points beside the meridian are joined by a segment that meets only the cores, so discs and
triangles without an edge there have label zero.  With corners that are cycles with product zero
this gives the inputs of the twisted counts.  The first differential of a twisted triangle below
`N` may be replaced by one with the same counts there.

## Main results

* `KnotFloer.SurgeryFormula.TwistedInputs.of_quadruple`: the inputs in a quadruple.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.twistedInputs`: those of a twisted system.
* `KnotFloer.SurgeryFormula.IsTwistedTriangle.congr_first`: another first differential with the
  same counts below the bound.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3
  Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
open FloerAnalysis.Degeneration (Gen Disc Cls exponent exponentOf exponentOf_eq exponent_apply)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

section Labels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d l : ℕ} {a b c : Fin d → Circle → S} {w : Fin l → S} {i j : Fin l} {T : Set S}

/-- Classes of discs have one exponent at two points joined off their circles. -/
theorem exponent_eq_of_isPreconnected (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hT : IsPreconnected T) (hi : w i ∈ T) (hj : w j ∈ T)
    (hTa : Disjoint T (circleSet a)) (hTb : Disjoint T (circleSet b))
    (hoff : ∀ k, w k ∈ offCurves (range ∘ a) (range ∘ b)) {x y : Gen a b} (φ : Cls a b x y) :
    exponent a b w φ i = exponent a b w φ j := by
  obtain ⟨f, hconst, -, -, hmult⟩ := Plus.exists_discDomain ha hb φ
  have hn : ∀ k, w k ∉ circleSet a ∧ w k ∉ circleSet b := fun k =>
    ⟨fun h => hoff k (Or.inl h), fun h => hoff k (Or.inr h)⟩
  rw [exponent_apply hoff ((hmult _ (hn i).1 (hn i).2 _).2 rfl),
    exponent_apply hoff ((hmult _ (hn j).1 (hn j).2 _).2 rfl),
    Plus.eq_of_isPreconnected hconst hT
      (fun p hp h => h.elim (disjoint_left.1 hTa hp) (disjoint_left.1 hTb hp)) hi hj]

/-- Classes of triangles have one exponent at two points joined off their circles. -/
theorem triangleExponent_eq_of_isPreconnected (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hT : IsPreconnected T) (hi : w i ∈ T) (hj : w j ∈ T)
    (hTa : Disjoint T (circleSet a)) (hTb : Disjoint T (circleSet b))
    (hTc : Disjoint T (circleSet c))
    (hoff : ∀ k, w k ∉ circleSet a ∧ w k ∉ circleSet b ∧ w k ∉ circleSet c)
    {x : Gen a b} {y : Gen b c} {v : Gen a c}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 y.1 v.1) :
    triangleExponent a b c w ψ i = triangleExponent a b c w ψ j := by
  obtain ⟨f, hdom, hmult⟩ := Plus.exists_triangleDomain ha hb hc ψ
  have he : ∀ k, triangleExponent a b c w ψ k = (f (w k)).toNat := fun k =>
    exponentOf_eq (n := fun r => f (w r))
      (fun r n => hmult _ (hoff r).1 (hoff r).2.1 (hoff r).2.2 n) k
  rw [he, he, Plus.eq_of_isPreconnected (Plus.constant_of_isTriangleDomain hdom) hT
    (fun p hp h => h.elim (fun h => h.elim (disjoint_left.1 hTa hp) (disjoint_left.1 hTb hp))
      (disjoint_left.1 hTc hp)) hi hj]

end Labels

/-- The twisted values at the three points are those at the basepoint. -/
theorem weight_baseValue (N : ℕ) (e : Fin 3 →₀ ℕ) :
    weight (baseValue N) e = AdjoinRoot.root _ ^ e 0 := by
  simp [weight, Fin.prod_univ_three, baseValue]

/-- A weight at the basepoint alone that vanishes vanishes at the three points. -/
theorem weight_baseValue_eq_zero {N : ℕ} (e : Fin 3 →₀ ℕ) (e₀ : Fin 1 →₀ ℕ)
    (he : ∀ i, e ((fun _ => 0 : Fin 1 → Fin 3) i) = e₀ i)
    (h : weight (truncValue N) e₀ = 0) : weight (baseValue N) e = 0 := by
  rw [weight, Fin.prod_univ_one, truncValue, ← AdjoinRoot.mk_X, ← map_pow,
    AdjoinRoot.mk_eq_zero, pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X,
    ← he 0] at h
  rw [weight_baseValue, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_eq_zero]
  exact pow_dvd_pow _ ((Nat.le_succ N).trans h)

section Quadruple

variable {M : MultiDiagram 4} (Δ : MultiAnalyticData M) (m₀ : Fin M.k) {N m : ℕ}
  {J : Fin 4 → Fin 4 → M.PathOn} {L : Fin 4 → Fin 4 → Fin 4 → M.FamilyOn}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace M.Surface M.d,
    TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}

variable {w z : M.Surface} (hw : ∀ i, w ∉ circleSet (M.curve i))
  (hz : ∀ i, z ∉ circleSet (M.curve i))

include hw hz

/-- The three points are off the curves. -/
theorem threePoints_notMem (a : Fin 3) (i : Fin 4) :
    ![M.w m₀, w, z] a ∉ circleSet (M.curve i) := by
  fin_cases a
  exacts [M.w_notMem m₀ i, hw i, hz i]

/-- So they are off the circles of each pair. -/
theorem threePoints_offCurves (i j : Fin 4) (a : Fin 3) :
    ![M.w m₀, w, z] a ∈ offCurves (range ∘ M.curve i) (range ∘ M.curve j) := fun h =>
  h.elim (threePoints_notMem m₀ hw hz a i) (threePoints_notMem m₀ hw hz a j)

/-- Discs of nearly symmetric paths are non-negative at the three points. -/
theorem threePoints_disc_nonneg {i j : Fin 4} (h : i < j)
    (hJ : (Δ.pairData i j h.ne).IsPath (J i j)) {x y : Gen (M.curve i) (M.curve j)}
    (t : Disc (M.curve i) (M.curve j) (J i j) x y) (a : Fin 3) {k : ℤ}
    (hk : IsClassMultiplicity (range ∘ M.curve i) (range ∘ M.curve j) (![M.w m₀, w, z] a) t.1.1 k) :
    0 ≤ k := by
  obtain ⟨v, hv, -⟩ := t.2.2
  exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j h.ne).toNearlySymmetricData hJ hv
    (threePoints_offCurves m₀ hw hz i j a) hk

/-- So are triangles of families over such paths. -/
theorem threePoints_triangle_nonneg {i j o : Fin 4}
    (hL : ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) τ (L i j o))
    {x : Gen (M.curve i) (M.curve j)} {y : Gen (M.curve j) (M.curve o)}
    {v : Gen (M.curve i) (M.curve o)}
    (t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve o) (L i j o) x y v) (a : Fin 3) {k : ℤ}
    (hk : IsTriangleMultiplicity (![M.w m₀, w, z] a) t.1.1 k) : 0 ≤ k := by
  obtain ⟨τ, hτ⟩ := hL
  have hW := threePoints_notMem m₀ hw hz a
  obtain ⟨f, -, hnneg, hmult⟩ := HS.exists_nonneg_domain_of_mem_triangleModuli Δ hτ t.2.2
  rw [(hmult _ (hW i) (hW j) (hW o) k).1 hk]
  exact hnneg _ ⟨⟨trivial, fun h => h.elim (hW i) (hW j)⟩, hW o⟩

/-- **The ends of triangles at the basepoint are ends at the three points.** -/
theorem threePoints_triangleEnds {i j o : Fin 4} (hij : i < j) (hjo : j < o)
    (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
    (hL : ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve o)
      Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j o) (J i o) τ (L i j o))
    (ht : TriangleEnds (truncValue N) (M.curve i) (M.curve j) (M.curve o) (fun _ => M.w m₀)
      (J i j) (J j o) (J i o) (L i j o)) :
    TriangleEnds (baseValue N) (M.curve i) (M.curve j) (M.curve o) ![M.w m₀, w, z]
      (J i j) (J j o) (J i o) (L i j o) := by
  have hW := threePoints_notMem m₀ hw hz
  exact ht.add_points (f := fun _ => 0) (fun _ => rfl) (weight_baseValue_eq_zero (N := N))
    (fun a k => ⟨fun h => hW a i (mem_iUnion.2 ⟨k, h⟩), fun h => hW a j (mem_iUnion.2 ⟨k, h⟩),
      fun h => hW a o (mem_iUnion.2 ⟨k, h⟩)⟩)
    (fun _ _ t a _ => threePoints_disc_nonneg Δ m₀ hw hz hij (hJ _ _ hij) t a)
    (fun _ _ t a _ => threePoints_disc_nonneg Δ m₀ hw hz hjo (hJ _ _ hjo) t a)
    (fun _ _ t a _ => threePoints_disc_nonneg Δ m₀ hw hz (hij.trans hjo)
      (hJ _ _ (hij.trans hjo)) t a)
    (fun _ _ _ t a _ => threePoints_triangle_nonneg Δ m₀ hw hz hL t a)

/-- **The ends of rectangles at the basepoint are ends at the three points.** -/
theorem threePoints_rectangleEnds
    (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
    (hL : ∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l))
    (hrec : RectangleEnds (truncValue N) (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
      (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr)
    (hnn : ∀ x y u v
      (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y u v),
      ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding p t.1.1 k → 0 ≤ k) :
    RectangleEnds (baseValue N) (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, w, z]
      (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr := by
  have hW := threePoints_notMem m₀ hw hz
  have hdisc := fun {i j : Fin 4} (h : i < j) =>
    fun (x y : Gen (M.curve i) (M.curve j)) (t : Disc (M.curve i) (M.curve j) (J i j) x y) a k =>
      threePoints_disc_nonneg Δ m₀ hw hz h (hJ i j h) t a (k := k)
  have htri := fun {i j o : Fin 4} (hij : i < j) (hjo : j < o) =>
    fun (x : Gen (M.curve i) (M.curve j)) (y : Gen (M.curve j) (M.curve o))
      (v : Gen (M.curve i) (M.curve o))
      (t : Weighted.Triangle (M.curve i) (M.curve j) (M.curve o) (L i j o) x y v) a k =>
      threePoints_triangle_nonneg Δ m₀ hw hz (hL i j o hij hjo) t a (k := k)
  exact hrec.add_points (f := fun _ => 0) (fun _ => rfl) (weight_baseValue_eq_zero (N := N))
    (fun a k => ⟨fun h => hW a 0 (mem_iUnion.2 ⟨k, h⟩), fun h => hW a 1 (mem_iUnion.2 ⟨k, h⟩),
      fun h => hW a 2 (mem_iUnion.2 ⟨k, h⟩), fun h => hW a 3 (mem_iUnion.2 ⟨k, h⟩)⟩)
    (hdisc (by decide)) (hdisc (by decide)) (hdisc (by decide)) (hdisc (by decide))
    (htri (by decide) (by decide)) (htri (by decide) (by decide)) (htri (by decide) (by decide))
    (htri (by decide) (by decide))
    fun x y u v t a k hk => hnn x y u v t (![M.w m₀, w, z] a) (fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hW a i hi) k hk

/-- **The inputs of the twisted counts in a quadruple**: from the ends at the basepoint alone,
positivity, two points joined off the first three families, and cycles with product zero. -/
theorem TwistedInputs.of_quadruple
    {T : Set M.Surface} (hT : IsPreconnected T) (hwT : w ∈ T) (hzT : z ∈ T)
    (hTd : ∀ i, i ≠ 3 → Disjoint T (circleSet (M.curve i)))
    (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
    (hL : ∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l))
    (hd : ∀ j, 0 < j →
      DiscEnds (truncValue N) (M.curve 0) (M.curve j) (fun _ => M.w m₀) (J 0 j))
    (ht₁ : TriangleEnds (truncValue N) (M.curve 0) (M.curve 1) (M.curve 2) (fun _ => M.w m₀)
      (J 0 1) (J 1 2) (J 0 2) (L 0 1 2))
    (ht₂ : TriangleEnds (truncValue N) (M.curve 0) (M.curve 2) (M.curve 3) (fun _ => M.w m₀)
      (J 0 2) (J 2 3) (J 0 3) (L 0 2 3))
    (hrec : RectangleEnds (truncValue N) (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3)
      (fun _ => M.w m₀) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr)
    (hnn : ∀ x y u v
      (t : Weighted.Rectangle (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) Jr x y u v),
      ∀ p ∉ ⋃ i, ⋃ c, range (M.curve i c), ∀ k, HasRectangleWinding p t.1.1 k → 0 ≤ k)
    {κ ι : Type*} [Fintype κ] [DecidableEq ι] (θ : κ → Gen (M.curve 1) (M.curve 2))
    (θ' : ι → Gen (M.curve 2) (M.curve 3))
    (hθ : ∀ k y, discSum (twistedValue N m) (M.curve 1) (M.curve 2) ![M.w m₀, w, z] (J 1 2)
      (θ k) y = 0)
    (hθ' : ∀ k y, discSum (twistedValue N m) (M.curve 2) (M.curve 3) ![M.w m₀, w, z] (J 2 3)
      (θ' k) y = 0)
    (hprod : ∀ k v, ∑ i, triangleSum (twistedValue N m) (M.curve 1) (M.curve 2) (M.curve 3)
      ![M.w m₀, w, z] (L 1 2 3) (θ i) (θ' k) v = 0) :
    TwistedInputs N m (M.curve 0) (M.curve 1) (M.curve 2) (M.curve 3) ![M.w m₀, w, z]
      (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr θ θ' := by
  have hoff := threePoints_offCurves m₀ hw hz
  have hw0 : ∀ i : Fin 1, ![M.w m₀, w, z] ((fun _ => 0 : Fin 1 → Fin 3) i) = (fun _ => M.w m₀) i :=
    fun _ => rfl
  have hu := weight_baseValue_eq_zero (N := N)
  have hdisc := fun {i j : Fin 4} (h : i < j) =>
    fun (x y : Gen (M.curve i) (M.curve j)) (t : Disc (M.curve i) (M.curve j) (J i j) x y) a k =>
      threePoints_disc_nonneg Δ m₀ hw hz h (hJ i j h) t a (k := k)
  have hT' : ∀ {i j : Fin 4}, i ≠ 3 → j ≠ 3 → ∀ {x y : Gen (M.curve i) (M.curve j)}
      (φ : Cls (M.curve i) (M.curve j) x y),
      exponent (M.curve i) (M.curve j) ![M.w m₀, w, z] φ 1 =
        exponent (M.curve i) (M.curve j) ![M.w m₀, w, z] φ 2 :=
    fun {i j} hi hj {x y} φ => exponent_eq_of_isPreconnected (i := 1) (j := 2)
      (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) hT hwT hzT (hTd i hi) (hTd j hj)
      (hoff i j) φ
  exact {
    family₀ := M.isCurveFamily_curve 0
    family₁ := M.isCurveFamily_curve 1
    family₂ := M.isCurveFamily_curve 2
    family₃ := M.isCurveFamily_curve 3
    crosses₀₁ := HS.crosses_curve (by decide)
    crosses₀₂ := HS.crosses_curve (by decide)
    crosses₀₃ := HS.crosses_curve (by decide)
    crosses₁₂ := HS.crosses_curve (by decide)
    crosses₁₃ := HS.crosses_curve (by decide)
    crosses₂₃ := HS.crosses_curve (by decide)
    discs₁ := (hd 1 (by decide)).add_points hw0 hu (hoff 0 1) (hdisc (by decide))
    discs₂ := (hd 2 (by decide)).add_points hw0 hu (hoff 0 2) (hdisc (by decide))
    discsQ := (hd 3 (by decide)).add_points hw0 hu (hoff 0 3) (hdisc (by decide))
    triangles₁ := threePoints_triangleEnds Δ m₀ hw hz (by decide) (by decide) hJ
      (hL 0 1 2 (by decide) (by decide)) ht₁
    triangles₂ := threePoints_triangleEnds Δ m₀ hw hz (by decide) (by decide) hJ
      (hL 0 2 3 (by decide) (by decide)) ht₂
    rectangles := threePoints_rectangleEnds Δ m₀ hw hz hJ hL hrec hnn
    label₁ := fun _ _ t => hT' (by decide) (by decide) t.1.1
    label₂ := fun _ _ t => hT' (by decide) (by decide) t.1.1
    label_first := fun _ _ _ t => triangleExponent_eq_of_isPreconnected (i := 1) (j := 2)
      (M.isCurveFamily_curve 0) (M.isCurveFamily_curve 1) (M.isCurveFamily_curve 2) hT hwT hzT
      (hTd 0 (by decide)) (hTd 1 (by decide)) (hTd 2 (by decide))
      (fun a => ⟨threePoints_notMem m₀ hw hz a 0, threePoints_notMem m₀ hw hz a 1,
        threePoints_notMem m₀ hw hz a 2⟩) t.1.1
    cycle₁ := hθ
    cycle₂ := hθ'
    product := hprod }

end Quadruple

section SystemPart

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- The three points of the twisted counts: the basepoint and the two beside the meridian. -/
def twistedPoints (F : WindingFrame S (t + 1)) (p : S) : Fin 3 → S :=
  ![p, F.band F.μ (F.s₀, -(1 / 4)), F.band F.μ (F.s₀, 1 / 4)]

omit [RiemannSurface S] [Nonempty S] in
/-- The points beside the meridian are off the cores. -/
theorem band_radius_notMem_core {θ : ℝ} (hθ : θ ≠ 0) (hθ1 : |θ| < 1) :
    F.band F.μ (F.s₀, θ) ∉ circleSet F.core := by
  intro h
  obtain ⟨j, u, hu⟩ := mem_iUnion.1 h
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [F.core_exp] at hu
  obtain rfl := F.band_disjoint j F.μ _ _ (by simp) hθ1 hu
  exact hθ ((F.isBand F.μ).injective (s, 0) (F.s₀, θ) (by simp) hθ1 hu).1.symm

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {p : S}
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i))
  (Δ : MultiAnalyticData (D.quadruple p hp))
  {J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : Fin 4 → Fin 4 → Fin 4 → ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {N : ℕ}
  (hJ : ∀ i j (h : i < j), (Δ.pairData i j h.ne).IsPath (J i j))
  (hL : ∀ i j l, i < j → j < l → ∃ τ, IsTriangleFamily (range ∘ (D.quadruple p hp).curve i)
    (range ∘ (D.quadruple p hp).curve j) (range ∘ (D.quadruple p hp).curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) τ (L i j l))
  (hd : ∀ j, 0 < j → DiscEnds (truncValue N) F.lower (families F φ γ δ j) (fun _ => p) (J 0 j))
  (ht₁ : TriangleEnds (truncValue N) F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
    (fun _ => p) (J 0 1) (J 1 2) (J 0 2) (L 0 1 2))
  (ht₂ : TriangleEnds (truncValue N) F.lower (fractionalFamily F δ) F.core
    (fun _ => p) (J 0 2) (J 2 3) (J 0 3) (L 0 2 3))
  (hrec : RectangleEnds (truncValue N) F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
    (fun _ => p) (J 0 1) (J 1 2) (J 2 3) (J 0 3) (L 0 1 2) (L 0 2 3) (L 1 2 3) (L 0 1 3) Jr)
  (hnn : ∀ x y u v
    (r : Weighted.Rectangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core Jr x y u v),
    ∀ p' : S, p' ∉ ⋃ i, ⋃ k, range (families F φ γ δ i k) →
      ∀ k, HasRectangleWinding p' r.1.1 k → 0 ≤ k)
  (θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ))
  (θ' : Fin q → Gen (fractionalFamily F δ) F.core)
  (hθ : ∀ k y, discSum (twistedValue N m) (shiftedFamily F φ γ) (fractionalFamily F δ)
    (twistedPoints F p) (J 1 2) (θ k) y = 0)
  (hθ' : ∀ k y, discSum (twistedValue N m) (fractionalFamily F δ) F.core
    (twistedPoints F p) (J 2 3) (θ' k) y = 0)
  (hprod : ∀ k v, ∑ i, triangleSum (twistedValue N m) (shiftedFamily F φ γ)
    (fractionalFamily F δ) F.core (twistedPoints F p) (L 1 2 3) (θ i) (θ' k) v = 0)

include hJ hL hd ht₁ ht₂ hrec hnn hθ hθ' hprod

/-- **The inputs of the twisted counts of a twisted system.** -/
theorem twistedInputs : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
    F.core (twistedPoints F p) (J 0 1) (J 0 2) (J 0 3) (J 1 2) (J 2 3) (L 0 1 2) (L 0 2 3)
    (L 1 2 3) (L 0 1 3) Jr θ θ' := by
  have hseg : ∀ x : ℝ, |x| ≤ 1 / 4 → ∀ i : Fin 4, i ≠ 3 →
      F.band F.μ (F.s₀, x) ∉ circleSet (families F φ γ δ i) := by
    intro x hx i hi h
    refine D.segment_notMem hx ?_
    fin_cases i
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h, absurd rfl hi]
  have hpt : ∀ x : ℝ, |x| = 1 / 4 → ∀ i, F.band F.μ (F.s₀, x) ∉ circleSet (families F φ γ δ i) := by
    intro x hx i
    rcases eq_or_ne i 3 with rfl | hi
    · exact band_radius_notMem_core (fun e => by norm_num [e] at hx)
        (hx.trans_lt (by norm_num))
    · exact hseg x hx.le i hi
  exact TwistedInputs.of_quadruple (M := D.quadruple p hp) Δ (0 : Fin 1)
    (hpt _ (by norm_num)) (hpt _ (by norm_num))
    (T := (fun x => F.band F.μ (F.s₀, x)) '' Icc (-(1 / 4)) (1 / 4))
    (isPreconnected_Icc.image _
      (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn))
    ⟨_, ⟨le_rfl, by norm_num⟩, rfl⟩ ⟨_, ⟨by norm_num, le_rfl⟩, rfl⟩
    (fun i hi => disjoint_left.2 fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact hseg x (abs_le.2 hx) i hi)
    hJ hL hd ht₁ ht₂ hrec hnn θ θ' hθ hθ' hprod

end IsTwistedSystem

end SystemPart

section Congr

variable {G₁ G₂ Q : Type*} {R : Type*} [LinearOrder R] {D : Set ℤ} {g : G₁ ⊕ Q ≃ G₂}
  {c₁ c₁' : G₁ → G₁ → ℤ → ZMod 2} {c₂ : G₂ → G₂ → ℤ → ZMod 2} {cQ : Q → Q → ℤ → ZMod 2}
  {f₁ : G₁ → G₂ → ℤ → ZMod 2} {f₂ : G₂ → Q → ℤ → ZMod 2} {H : G₁ → Q → ℤ → ZMod 2}
  {A : G₂ → R}

/-- The first differential of a twisted triangle below a bound may be replaced by one with the
same counts there. -/
theorem IsTwistedTriangle.congr_first (h : IsTwistedTriangle D g c₁ c₂ cQ f₁ f₂ H A)
    (hD : ∀ n ∈ D, ∀ k ≤ n, k ∈ D) (hneg : ∀ x y n, n < 0 → c₁' x y n = 0)
    (he : ∀ x y n, n ∈ D → c₁' x y n = c₁ x y n) :
    IsTwistedTriangle D g c₁' c₂ cQ f₁ f₂ H A := by
  have hc : ∀ n ∈ D, ∀ x y k, k ≤ n → c₁' x y k = c₁ x y k := fun n hn x y k hk =>
    he x y k (hD n hn k hk)
  refine { h with
    neg₁ := hneg
    sq₁ := fun x y n hn => ?_
    comm_first := fun x y n hn => ?_
    null := fun x k n hn => ?_ }
  · rw [FlavourLevels.convolve_congr (hc n hn) (hc n hn), h.sq₁ x y n hn]
  · rw [FlavourLevels.convolve_congr (hc n hn) (fun _ _ _ _ => rfl), h.comm_first x y n hn]
  · rw [FlavourLevels.convolve_congr (hc n hn) (fun _ _ _ _ => rfl), h.null x k n hn]

end Congr

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
