/-
Lemmas only: classes of rectangles and triangles with torsion corners differ by loops at one corner.
-/
import Canon.Lemmas.FloerTheory.Invariance.Proofs.CollapseClasses
import Canon.Lemmas.FloerTheory.TriangleEdges.FreeLoops
import Canon.Lemmas.FloerAnalysis.SURG.ClassEdges
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleTurnIndex
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleClassIndex

/-!
# Differences of polygons with torsion corners

In a multi-diagram with one basepoint let some families span the same windings.  Two classes of
rectangles or triangles with the same corners and the same index differ by a loop at one corner and
periodic domains of pairs of these families, when the corners between them are torsion generators.
The index of the loop is then twice the number by which the sum of the domains exceeds the
difference (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Section 8.2).

## Main definitions

* `FurtherTheory.FloerNaturality.blockDomains`: sums of periodic domains of pairs of families.
* `FurtherTheory.FloerNaturality.IsBlock`: families that span the same windings.

## Main results

* `FurtherTheory.FloerNaturality.exists_loop_of_rectangles`,
  `FurtherTheory.FloerNaturality.exists_loop_of_rectangles_lower`,
  `FurtherTheory.FloerNaturality.exists_loop_of_rectangles_outer`: loops at the last corner of
  rectangles.
* `FurtherTheory.FloerNaturality.exists_loop_of_triangles`: loops at the last corner of triangles.
* `FurtherTheory.FloerNaturality.exists_loop_of_triangles_first`: loops at their first corner.
-/

open Set Function Filter Topology HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerTheory (mem_offCurves_of_notMem)
open FloerTheory.TriangleEdges (exists_loop_jumps_first exists_loop_jumps_second)
open scoped Manifold

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N} {T T' : Set (Fin N)}

/-- The functions spanned by the periodic domains of pairs of families in `T`. -/
def blockDomains (D : MultiDiagram N) (T : Set (Fin N)) : AddSubgroup (D.Surface → ℤ) :=
  AddSubgroup.closure {P | ∃ a ∈ T, ∃ b ∈ T, a ≠ b ∧
    IsPeriodicDomain univ (circleSet (D.curve a)) (circleSet (D.curve b)) (range D.w) P}

/-- The families in `T` span the same windings. -/
def IsBlock (D : MultiDiagram N) (T : Set (Fin N)) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T,
    windingSpan (range (range ∘ D.curve a)) = windingSpan (range (range ∘ D.curve b))

/-- The domain of a loop is constant on the regions of its two families. -/
theorem hasJump_zero_of_isDomain {x y : D.Generator j l} {π : D.DiscClass x y} {e : D.Surface → ℤ}
    (he : IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π e) {c : Circle → D.Surface} {t : ℝ}
    (hj : ∀ m, c (Circle.exp t) ∉ range (D.curve j m))
    (hl : ∀ m, c (Circle.exp t) ∉ range (D.curve l m)) : HasJump e c t 0 := by
  have hcl : IsClosed (offCurves (range ∘ D.curve j) (range ∘ D.curve l))ᶜ := by
    rw [isClosed_compl_iff]
    exact isOpen_offCurves (D.isCurveFamily_curve j).isClosed_range
      (D.isCurveFamily_curve l).isClosed_range
  refine Surgery.hasJump_zero hcl (fun u hu v hv => ?_) (not_not_intro ?_)
  · rw [compl_compl] at hu hv
    exact he.eq_of_mem_connectedComponentIn (D.isCurveFamily_curve j).isClosed_range
      (D.isCurveFamily_curve l).isClosed_range hu hv
  · exact mem_offCurves_of_notMem hj hl

variable (hk : D.k = 1) (m₀ : Fin D.k)

include hk in
/-- With one basepoint the domain of a loop less its value there is a periodic domain. -/
theorem sub_const_mem_blockDomains (hjl : j ≠ l) (hj : j ∈ T) (hl : l ∈ T) {y : D.Generator j l}
    {π : D.DiscClass y y} {e : D.Surface → ℤ}
    (he : IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π e) :
    (fun p => e p - e (D.w m₀)) ∈ blockDomains D T := by
  refine AddSubgroup.subset_closure ⟨j, hj, l, hl, hjl,
    he.isPeriodicDomain_sub_const (D.isCurveFamily_curve j).isClosed_range
      (D.isCurveFamily_curve l).isClosed_range ?_⟩
  rintro _ ⟨m, rfl⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rw [Subsingleton.elim m m₀]

/-- A loop at a torsion generator has twice its value at the basepoint as index. -/
theorem isMaslovIndex_torsionLoop (hjl : j ≠ l) {y : D.Generator j l}
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    {π : D.DiscClass y y} {e : D.Surface → ℤ}
    (he : IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π e) :
    IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) π (2 * e (D.w m₀)) := by
  obtain ⟨ν, hν, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (D.pair j l hjl).crosses π
  rwa [← hy π ν _ hν ((he _ (mem_offCurves_of_notMem (fun k => D.w_notMem_circle' m₀ j k)
    fun k => D.w_notMem_circle' m₀ l k) _).2 rfl)]

include hk in
/-- **Torsion loops with given jumps** across one of the two families. -/
theorem exists_torsionLoop (hjl : j ≠ l)
    (hspan : windingSpan (range (range ∘ D.curve j)) = windingSpan (range (range ∘ D.curve l)))
    {y : D.Generator j l}
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (p : Fin D.d → ℤ) :
    (∃ (π : D.DiscClass y y) (e : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) π (2 * e (D.w m₀)) ∧
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π e ∧
      ∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
        HasJump e (D.curve j k) t (p k)) ∧
    ∃ (π : D.DiscClass y y) (e : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) π (2 * e (D.w m₀)) ∧
      IsDomain (range ∘ D.curve j) (range ∘ D.curve l) π e ∧
      ∀ k t, (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve j m)) →
        HasJump e (D.curve l k) t (p k) := by
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    omega
  obtain ⟨π, hπ⟩ := exists_loop_jumps_first D.isOfType hd (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) y.2 hspan p
  obtain ⟨π', hπ'⟩ := exists_loop_jumps_second D.isOfType hd (D.isCurveFamily_curve j)
    (D.isCurveFamily_curve l) (fun k => (D.curve_isSmoothEmbedding j k).isEmbedding)
    (fun k => (D.curve_isSmoothEmbedding l k).isEmbedding) y.2 hspan p
  obtain ⟨e, he⟩ := exists_isDomain π
  obtain ⟨e', he'⟩ := exists_isDomain π'
  exact ⟨⟨π, e, isMaslovIndex_torsionLoop m₀ hjl hy he, he, hπ e he⟩,
    π', e', isMaslovIndex_torsionLoop m₀ hjl hy he', he', hπ' e' he'⟩

variable {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v v' : D.Generator i o}

/-- The windings of a rectangle jump across the curves of its second and third family. -/
theorem exists_hasJump_of_rectangle {R : D.RectClass x y z v} {f : D.Surface → ℤ}
    (hf : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f) :
    (∀ k t, (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve i m)) →
      (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve l m)) →
      (∀ m, D.curve j k (Circle.exp t) ∉ range (D.curve o m)) → ∃ n, HasJump f (D.curve j k) t n) ∧
    ∀ k t, (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve i m)) →
      (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve j m)) →
      (∀ m, D.curve l k (Circle.exp t) ∉ range (D.curve o m)) →
        ∃ n, HasJump f (D.curve l k) t n := by
  have hl : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 := by norm_num
  obtain ⟨u, hu, rfl⟩ := exists_rectangleClassAt_eq hl R
  obtain ⟨Vb, Vc, -, -, jb, jc⟩ := HS.exists_middle_lifts (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.isCurveFamily_curve o) ⟨hl.1, hl.2.1⟩ hu
    fun w h₁ h₂ h₃ h₄ => (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄ hl
      hu).1 (hf w h₁ h₂ h₃ h₄)
  exact ⟨fun k t h₁ h₂ h₃ => ⟨_, jb k t h₁ h₂ h₃⟩, fun k t h₁ h₂ h₃ => ⟨_, jc k t h₁ h₂ h₃⟩⟩

include hk in
/-- **Rectangles with torsion corners.**  Classes of one index with the same corners, the second and
third of which are torsion generators of families with one span, differ by a loop at the last
corner and periodic domains of these families. -/
theorem exists_loop_of_rectangles (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) (hT : IsBlock D T) (hj : j ∈ T) (hl : l ∈ T) (ho : o ∈ T)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z)
    {R₀ : D.RectClass x y z v} {R : D.RectClass x y z v'} {μ : ℤ}
    (hμ₀ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ μ)
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
    {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ f₀)
    (hf : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f) :
    ∃ (φ : D.DiscClass v v') (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ blockDomains D T,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ (2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve o) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have he := D.isCurveFamily_curve o
  choose t hti htl hto using fun k => exists_angle_notMem_three ha hb hc he
    (D.pair j i hij.symm).crosses (D.pair j l hjl).crosses (D.pair j o hjo).crosses k
  choose s hsi hsj hso using fun k => exists_angle_notMem_three ha hc hb he
    (D.pair l i hil.symm).crosses (D.pair l j hjl.symm).crosses (D.pair l o hlo).crosses k
  choose p hp using fun k => (exists_hasJump_of_rectangle hf).1 k (t k) (hti k) (htl k) (hto k)
  choose p₀ hp₀ using fun k => (exists_hasJump_of_rectangle hf₀).1 k (t k) (hti k) (htl k) (hto k)
  -- equal jumps across the second family
  obtain ⟨π₁, e₁, hν₁, he₁, hπ₁⟩ := (exists_torsionLoop hk m₀ hjl (hT j hj l hl) hy
    fun k => p k - p₀ k).1
  have hf₁ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (spliceRectangleSecond π₁ R₀) (e₁ + f₀) := fun w h₁ h₂ h₃ h₄ =>
    hasRectangleWinding_spliceRectangleSecond (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he₁ w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf₀ w h₁ h₂ h₃ h₄)
  have hμ₁ := Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc (D.pair j l hjl).crosses
    hν₁ hμ₀
  choose q hq using fun k => (exists_hasJump_of_rectangle hf).2 k (s k) (hsi k) (hsj k) (hso k)
  choose q₁ hq₁ using fun k => (exists_hasJump_of_rectangle hf₁).2 k (s k) (hsi k) (hsj k) (hso k)
  -- equal jumps across the third family
  obtain ⟨π₂, e₂, hν₂, he₂, hπ₂⟩ := (exists_torsionLoop hk m₀ hlo (hT l hl o ho) hz
    fun k => q k - q₁ k).1
  have hf₂ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (spliceRectangleThird π₂ (spliceRectangleSecond π₁ R₀)) (e₂ + (e₁ + f₀)) :=
    fun w h₁ h₂ h₃ h₄ => hasRectangleWinding_spliceRectangleThird (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he₂ w (mem_offCurves_of_notMem h₃ h₄) _).2 rfl) (hf₁ w h₁ h₂ h₃ h₄)
  have hμ₂ := Polygon.isRectangleClassIndex_spliceRectangleThird hc he (D.pair l o hlo).crosses
    hν₂ hμ₁
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_rectangle_difference ha hb hc he (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair l o hlo).crosses (D.pair i o hio).crosses hμ₂ hμ hf₂ hf
    (fun k => ⟨t k, p k, hti k, htl k, hto k, hp k, by
      simpa using (hasJump_zero_of_isDomain he₂ (htl k) (hto k)).add
        ((hπ₁ k (t k) (htl k)).add (hp₀ k))⟩)
    fun k => ⟨s k, q k, hsi k, hsj k, hso k, hq k, by
      simpa using (hπ₂ k (s k) (hso k)).add (hq₁ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -(e₁ (D.w m₀) + e₂ (D.w m₀)), g, _,
    add_mem (sub_const_mem_blockDomains hk m₀ hjl hj hl he₁)
      (sub_const_mem_blockDomains hk m₀ hlo hl ho he₂), ?_, hg, fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff o)) _).1
      (hφm r (hoff i) (hoff j) (hoff l) (hoff o))
    simp only [Pi.add_apply] at this ⊢
    omega

include hk in
/-- **Rectangles with torsion corners, the last family apart.**  Classes of one index with the same
corners, the first and second of which are torsion generators of families with one span, differ by a
loop at the last corner and periodic domains of these families. -/
theorem exists_loop_of_rectangles_lower (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) (hT : IsBlock D T) (hi : i ∈ T) (hj : j ∈ T) (hl : l ∈ T)
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    {R₀ : D.RectClass x y z v} {R : D.RectClass x y z v'} {μ : ℤ}
    (hμ₀ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ μ)
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
    {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ f₀)
    (hf : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f) :
    ∃ (φ : D.DiscClass v v') (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ blockDomains D T,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ (2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve o) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have he := D.isCurveFamily_curve o
  choose t hti htl hto using fun k => exists_angle_notMem_three ha hb hc he
    (D.pair j i hij.symm).crosses (D.pair j l hjl).crosses (D.pair j o hjo).crosses k
  choose s hsi hsj hso using fun k => exists_angle_notMem_three ha hc hb he
    (D.pair l i hil.symm).crosses (D.pair l j hjl.symm).crosses (D.pair l o hlo).crosses k
  choose q hq using fun k => (exists_hasJump_of_rectangle hf).2 k (s k) (hsi k) (hsj k) (hso k)
  choose q₀ hq₀ using fun k => (exists_hasJump_of_rectangle hf₀).2 k (s k) (hsi k) (hsj k) (hso k)
  -- equal jumps across the third family
  obtain ⟨π₁, e₁, hν₁, he₁, hπ₁⟩ := (exists_torsionLoop hk m₀ hjl (hT j hj l hl) hy
    fun k => q k - q₀ k).2
  have hf₁ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (spliceRectangleSecond π₁ R₀) (e₁ + f₀) := fun w h₁ h₂ h₃ h₄ =>
    hasRectangleWinding_spliceRectangleSecond (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he₁ w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf₀ w h₁ h₂ h₃ h₄)
  have hμ₁ := Polygon.isRectangleClassIndex_spliceRectangleSecond hb hc (D.pair j l hjl).crosses
    hν₁ hμ₀
  choose p hp using fun k => (exists_hasJump_of_rectangle hf).1 k (t k) (hti k) (htl k) (hto k)
  choose p₁ hp₁ using fun k => (exists_hasJump_of_rectangle hf₁).1 k (t k) (hti k) (htl k) (hto k)
  -- equal jumps across the second family
  obtain ⟨π₂, e₂, hν₂, he₂, hπ₂⟩ := (exists_torsionLoop hk m₀ hij (hT i hi j hj) hx
    fun k => p k - p₁ k).2
  have hf₂ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (spliceRectangleFirst π₂ (spliceRectangleSecond π₁ R₀)) (e₂ + (e₁ + f₀)) :=
    fun w h₁ h₂ h₃ h₄ => hasRectangleWinding_spliceRectangleFirst (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he₂ w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf₁ w h₁ h₂ h₃ h₄)
  have hμ₂ := Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb (D.pair i j hij).crosses
    hν₂ hμ₁
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_rectangle_difference ha hb hc he (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair l o hlo).crosses (D.pair i o hio).crosses hμ₂ hμ hf₂ hf
    (fun k => ⟨t k, p k, hti k, htl k, hto k, hp k, by
      simpa using (hπ₂ k (t k) (hti k)).add (hp₁ k)⟩)
    fun k => ⟨s k, q k, hsi k, hsj k, hso k, hq k, by
      simpa using (hasJump_zero_of_isDomain he₂ (hsi k) (hsj k)).add
        ((hπ₁ k (s k) (hsj k)).add (hq₀ k))⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -(e₁ (D.w m₀) + e₂ (D.w m₀)), g, _,
    add_mem (sub_const_mem_blockDomains hk m₀ hjl hj hl he₁)
      (sub_const_mem_blockDomains hk m₀ hij hi hj he₂), ?_, hg, fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff o)) _).1
      (hφm r (hoff i) (hoff j) (hoff l) (hoff o))
    simp only [Pi.add_apply] at this ⊢
    omega

include hk in
/-- **Rectangles with torsion corners, two blocks.**  Classes of one index with the same corners,
the first and third of which are torsion generators of two pairs of families with one span each,
differ by a loop at the last corner and periodic domains of these pairs. -/
theorem exists_loop_of_rectangles_outer (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) (hT : IsBlock D T) (hi : i ∈ T) (hj : j ∈ T) (hT' : IsBlock D T')
    (hl : l ∈ T') (ho : o ∈ T')
    (hx : IsTorsionGenerator (range ∘ D.curve i) (range ∘ D.curve j) (D.w m₀) x)
    (hz : IsTorsionGenerator (range ∘ D.curve l) (range ∘ D.curve o) (D.w m₀) z)
    {R₀ : D.RectClass x y z v} {R : D.RectClass x y z v'} {μ : ℤ}
    (hμ₀ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ μ)
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
    {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ f₀)
    (hf : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R f) :
    ∃ (φ : D.DiscClass v v') (m : ℤ) (g : D.Surface → ℤ),
      ∃ P ∈ blockDomains D T ⊔ blockDomains D T',
        IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve o) φ (2 * m) ∧
        IsDomain (range ∘ D.curve i) (range ∘ D.curve o) φ g ∧
        ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have he := D.isCurveFamily_curve o
  choose t hti htl hto using fun k => exists_angle_notMem_three ha hb hc he
    (D.pair j i hij.symm).crosses (D.pair j l hjl).crosses (D.pair j o hjo).crosses k
  choose s hsi hsj hso using fun k => exists_angle_notMem_three ha hc hb he
    (D.pair l i hil.symm).crosses (D.pair l j hjl.symm).crosses (D.pair l o hlo).crosses k
  choose p hp using fun k => (exists_hasJump_of_rectangle hf).1 k (t k) (hti k) (htl k) (hto k)
  choose p₀ hp₀ using fun k => (exists_hasJump_of_rectangle hf₀).1 k (t k) (hti k) (htl k) (hto k)
  choose q hq using fun k => (exists_hasJump_of_rectangle hf).2 k (s k) (hsi k) (hsj k) (hso k)
  choose q₀ hq₀ using fun k => (exists_hasJump_of_rectangle hf₀).2 k (s k) (hsi k) (hsj k) (hso k)
  -- equal jumps across the second family
  obtain ⟨π₁, e₁, hν₁, he₁, hπ₁⟩ := (exists_torsionLoop hk m₀ hij (hT i hi j hj) hx
    fun k => p k - p₀ k).2
  have hf₁ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (spliceRectangleFirst π₁ R₀) (e₁ + f₀) := fun w h₁ h₂ h₃ h₄ =>
    hasRectangleWinding_spliceRectangleFirst (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he₁ w (mem_offCurves_of_notMem h₁ h₂) _).2 rfl) (hf₀ w h₁ h₂ h₃ h₄)
  have hμ₁ := Polygon.isRectangleClassIndex_spliceRectangleFirst ha hb (D.pair i j hij).crosses
    hν₁ hμ₀
  -- equal jumps across the third family
  obtain ⟨π₂, e₂, hν₂, he₂, hπ₂⟩ := (exists_torsionLoop hk m₀ hlo (hT' l hl o ho) hz
    fun k => q k - q₀ k).1
  have hf₂ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      (spliceRectangleThird π₂ (spliceRectangleFirst π₁ R₀)) (e₂ + (e₁ + f₀)) :=
    fun w h₁ h₂ h₃ h₄ => hasRectangleWinding_spliceRectangleThird (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      ((he₂ w (mem_offCurves_of_notMem h₃ h₄) _).2 rfl) (hf₁ w h₁ h₂ h₃ h₄)
  have hμ₂ := Polygon.isRectangleClassIndex_spliceRectangleThird hc he (D.pair l o hlo).crosses
    hν₂ hμ₁
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_rectangle_difference ha hb hc he (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair l o hlo).crosses (D.pair i o hio).crosses hμ₂ hμ hf₂ hf
    (fun k => ⟨t k, p k, hti k, htl k, hto k, hp k, by
      simpa using (hasJump_zero_of_isDomain he₂ (htl k) (hto k)).add
        ((hπ₁ k (t k) (hti k)).add (hp₀ k))⟩)
    fun k => ⟨s k, q k, hsi k, hsj k, hso k, hq k, by
      simpa using (hπ₂ k (s k) (hso k)).add
        ((hasJump_zero_of_isDomain he₁ (hsi k) (hsj k)).add (hq₀ k))⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -(e₁ (D.w m₀) + e₂ (D.w m₀)), g, _,
    add_mem (AddSubgroup.mem_sup_left (sub_const_mem_blockDomains hk m₀ hij hi hj he₁))
      (AddSubgroup.mem_sup_right (sub_const_mem_blockDomains hk m₀ hlo hl ho he₂)), ?_, hg,
    fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff o)) _).1
      (hφm r (hoff i) (hoff j) (hoff l) (hoff o))
    simp only [Pi.add_apply] at this ⊢
    omega

section Triangles

variable {x x' : D.Generator i j} {y : D.Generator j l} {v v' : D.Generator i l}

include hk in
/-- **Triangles with a torsion corner, at the last corner.**  Classes of one index with the same
first and second corner, the second a torsion generator of families with one span, differ by a class
of discs between the last corners and periodic domains of these families. -/
theorem exists_loop_of_triangles (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hT : IsBlock D T)
    (hj : j ∈ T) (hl : l ∈ T)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    {ψ₀ : D.TriClass x y v} {ψ : D.TriClass x y v'} {μ : ℤ}
    (hμ₀ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ μ)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f₀)
    (hf : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f) :
    ∃ (φ : D.DiscClass v v') (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ blockDomains D T,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ (2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve l) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := (D.pair i j hij).crosses
  have hbc := (D.pair j l hjl).crosses
  have hac := (D.pair i l hil).crosses
  choose t hti htl using fun k => HS.exists_angle_notMem_two ha hb hc (D.pair j i hij.symm).crosses
    hbc k
  choose p hp using fun k => HS.exists_hasJump_second ha hb hc hf (hti k) (htl k)
  choose p₀ hp₀ using fun k => HS.exists_hasJump_second ha hb hc hf₀ (hti k) (htl k)
  obtain ⟨π, e, hν, he, hπ⟩ := (exists_torsionLoop hk m₀ hjl (hT j hj l hl) hy
    fun k => p k - p₀ k).1
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_class_difference_second ha hb hc hab hbc hac x.2.1 x.2.2 y.2.1
    y.2.2 v.2.1 v.2.2 v'.2.1 v'.2.2
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hμ₀) hμ (f₀ := e + f₀)
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
      ((he w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf₀ w h₁ h₂ h₃)) hf
    fun k => ⟨t k, p k, hti k, htl k, hp k, by simpa using (hπ k (t k) (htl k)).add (hp₀ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -e (D.w m₀), g, _, sub_const_mem_blockDomains hk m₀ hjl hj hl he, ?_, hg,
    fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff l)) _).1
      (hφm r (hoff i) (hoff j) (hoff l))
    simp only [Pi.add_apply] at this ⊢
    omega

include hk in
/-- **Triangles with a torsion corner, at the first corner.**  Classes of one index with the same
second and last corner, the second a torsion generator of families with one span, differ by a class
of discs between the first corners and periodic domains of these families. -/
theorem exists_loop_of_triangles_first (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hT : IsBlock D T)
    (hj : j ∈ T) (hl : l ∈ T)
    (hy : IsTorsionGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m₀) y)
    {ψ₀ : D.TriClass x y v} {ψ : D.TriClass x' y v} {μ₀ μ : ℤ}
    (hμ₀ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ₀ μ₀)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ)
    {f₀ f : D.Surface → ℤ}
    (hf₀ : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ₀ f₀)
    (hf : HS.IsTriangleMultiplicities (D.curve i) (D.curve j) (D.curve l) ψ f) :
    ∃ (φ : D.DiscClass x' x) (m : ℤ) (g : D.Surface → ℤ), ∃ P ∈ blockDomains D T,
      IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ (μ - μ₀ + 2 * m) ∧
      IsDomain (range ∘ D.curve i) (range ∘ D.curve j) φ g ∧
      ∀ q ∉ ⋃ a, familySet D.curve a, g q + P q = f q - f₀ q + m := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have hab := (D.pair i j hij).crosses
  have hbc := (D.pair j l hjl).crosses
  have hac := (D.pair i l hil).crosses
  choose t hti htj using fun k => HS.exists_angle_notMem_two ha hc hb (D.pair l i hil.symm).crosses
    (D.pair l j hjl.symm).crosses k
  choose p hp using fun k => HS.exists_hasJump_third ha hb hc hf (hti k) (htj k)
  choose p₀ hp₀ using fun k => HS.exists_hasJump_third ha hb hc hf₀ (hti k) (htj k)
  obtain ⟨π, e, hν, he, hπ⟩ := (exists_torsionLoop hk m₀ hjl (hT j hj l hl) hy
    fun k => p k - p₀ k).2
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_class_difference_third ha hb hc hab hbc hac x'.2.1 x'.2.2 x.2.1
    x.2.2 y.2.1 y.2.2 v.2.1 v.2.2
    (Polygon.isTriangleIndex_spliceSecond ha hb hc hab hbc hac hν hμ₀) hμ (f₀ := e + f₀)
    (fun w h₁ h₂ h₃ => isTriangleMultiplicity_spliceSecond (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) h₁ h₂ h₃
      ((he w (mem_offCurves_of_notMem h₂ h₃) _).2 rfl) (hf₀ w h₁ h₂ h₃)) hf
    fun k => ⟨t k, p k, hti k, htj k, hp k, by simpa using (hπ k (t k) (htj k)).add (hp₀ k)⟩
  obtain ⟨g, hg⟩ := exists_isDomain φ
  refine ⟨φ, -e (D.w m₀), g, _, sub_const_mem_blockDomains hk m₀ hjl hj hl he, ?_, hg,
    fun r hr => ?_⟩
  · convert hφ using 1
    ring
  · have hoff : ∀ a k, r ∉ range (D.curve a k) := fun a k h =>
      hr (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, h⟩⟩)
    have := (hg r (mem_offCurves_of_notMem (hoff i) (hoff j)) _).1
      (hφm r (hoff i) (hoff j) (hoff l))
    simp only [Pi.add_apply] at this ⊢
    omega

end Triangles

end FurtherTheory.FloerNaturality

end
