/-
Rectangles with equal turns of maps to the circle have indices that differ by twice the
multiplicity at the basepoint.
-/
import Canon.Lemmas.FloerAnalysis.HS.RectangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Proofs.DualMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.EndTurns
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.TurnDomain

/-!
# The index of a rectangle from the turns

When the windings of two classes of rectangles with the same corners differ off the curves by one
integer, they differ by a class of discs at the last corner with constant domain, so their indices
differ by twice that integer for each basepoint.  With one basepoint the circles have dual maps,
so this holds of rectangles, of any moduli, with equal turns of the products of these maps.

## Main results

* `FloerAnalysis.IsRectangleMap.apply_vertex`: rectangle maps keep the vertices.
* `FloerAnalysis.MultiDiagram.rectangleIndex_eq_add_of_windings`: constants and indices.
* `FloerAnalysis.MultiDiagram.exists_rectangle_turn_maps`: maps whose turns fix the index up to
  the winding at the basepoint.
-/

open Set Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- The point of the left half circle at the height `l`. -/
theorem eq_exp_of_left_height {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re ≤ 0) {l : ℝ} (hl : z.im = l) :
    z = Complex.exp ((π - Real.arcsin l : ℝ) * Complex.I) := by
  subst hl
  have hsq : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub, Real.cos_arcsin,
      show 1 - z.im ^ 2 = z.re ^ 2 by nlinarith, Real.sqrt_sq_eq_abs, abs_of_nonpos hr, neg_neg]
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
      Real.sin_arcsin (by nlinarith) (by nlinarith)]

/-- A rectangle map carries the vertices to the vertices. -/
theorem IsRectangleMap.apply_vertex {l m l' m' : ℝ}
    {p : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1)} (hp : IsRectangleMap l m l' m' p)
    (h : -1 < l ∧ l < m ∧ m < 1) {k : ℕ} (hk : k ≤ 4) {z : closedBall (0 : ℂ) 1}
    (hz : (z : ℂ) = Complex.exp (Polygon.rectangleTimes l m k * Complex.I)) :
    (p z : ℂ) = Complex.exp (Polygon.rectangleTimes l' m' k * Complex.I) := by
  have hn : ‖(z : ℂ)‖ = 1 := by rw [hz, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨g1, -, g3, g4, g5⟩ := hp.keepsSides z hn
  match k, hk with
  | 0, _ =>
    simp only [Polygon.rectangleTimes, ModelDisk.exp_neg_pi_div_two_mul_I] at hz ⊢
    exact g5 hz
  | 1, _ =>
    simp only [Polygon.rectangleTimes, ModelDisk.exp_pi_div_two_mul_I'] at hz ⊢
    exact g4 hz
  | 2, _ =>
    simp only [Polygon.rectangleTimes] at hz ⊢
    have him : (z : ℂ).im = m := by
      rw [hz, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
        Real.sin_arcsin (by linarith [h.1, h.2.1]) h.2.2.le]
    have hre : (z : ℂ).re ≤ 0 := by
      rw [hz, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith [Real.cos_arcsin_nonneg m]
    exact eq_exp_of_left_height g1 (g3 hre) (le_antisymm
      (hp.middle z hn hre (hp.le.trans him.ge) him.le).2 (hp.upper z hn hre him.ge))
  | 3, _ =>
    simp only [Polygon.rectangleTimes] at hz ⊢
    have him : (z : ℂ).im = l := by
      rw [hz, Complex.exp_ofReal_mul_I_im, Real.sin_pi_sub,
        Real.sin_arcsin h.1.le (by linarith [h.2.1, h.2.2])]
    have hre : (z : ℂ).re ≤ 0 := by
      rw [hz, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub]
      linarith [Real.cos_arcsin_nonneg l]
    exact eq_exp_of_left_height g1 (g3 hre) (le_antisymm (hp.lower z hn hre him.le)
      (hp.middle z hn hre him.ge (him.trans_le hp.le)).1)
  | 4, _ =>
    simp only [Polygon.rectangleTimes, ModelDisk.exp_three_pi_div_two_mul_I] at hz ⊢
    exact g5 hz

/-- Every curve of a family has an angle at which it is off three families crossing it. -/
theorem exists_angle_notMem_three {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b c e : Fin d → Circle → S}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c) (he : IsCurveFamily e)
    (hba : Crosses b a) (hbc : Crosses b c) (hbe : Crosses b e) (k : Fin d) :
    ∃ θ : ℝ, (∀ j, b k (Circle.exp θ) ∉ range (a j)) ∧
      (∀ j, b k (Circle.exp θ) ∉ range (c j)) ∧ ∀ j, b k (Circle.exp θ) ∉ range (e j) := by
  have hF := (((finite_iUnion fun j : Fin d => finite_crossings hb ha hba k j).union
    (finite_iUnion fun j : Fin d => finite_crossings hb hc hbc k j)).union
    (finite_iUnion fun j : Fin d => finite_crossings hb he hbe k j)).image Prod.fst
  obtain ⟨z, ⟨θ, -, rfl⟩, hz⟩ := (((Ioo_infinite (zero_lt_one' ℝ)).image
    ((Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])).mono
      Ioo_subset_Icc_self))).exists_notMem_finite hF
  exact ⟨θ, fun j ⟨t, ht⟩ => hz ⟨(Circle.exp θ, t), Or.inl (Or.inl (mem_iUnion.2 ⟨j, ht.symm⟩)),
      rfl⟩,
    fun j ⟨t, ht⟩ => hz ⟨(Circle.exp θ, t), Or.inl (Or.inr (mem_iUnion.2 ⟨j, ht.symm⟩)), rfl⟩,
    fun j ⟨t, ht⟩ => hz ⟨(Circle.exp θ, t), Or.inr (mem_iUnion.2 ⟨j, ht.symm⟩), rfl⟩⟩

namespace MultiDiagram

variable {N : ℕ} {D : MultiDiagram N} {i j l o : Fin N}
  {x : D.Generator i j} {y : D.Generator j l} {z : D.Generator l o} {v : D.Generator i o}

/-- **Indices and constants, for rectangles.**  Classes with the same corners whose windings
differ by `K` off the four families have indices that differ by `2 K` for each basepoint. -/
theorem rectangleIndex_eq_add_of_windings (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o)
    {R₀ R : RectangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o)) x.1 y.1 z.1 v.1} {μ₀ μ : ℤ}
    (hμ₀ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ μ₀)
    (hμ : Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o) R μ)
    {f : D.Surface → ℤ} {K : ℤ}
    (hf₀ : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R₀ f)
    (hf : HS.IsRectangleMultiplicities (D.curve i) (D.curve j) (D.curve l) (D.curve o) R
      fun q => f q + K) :
    μ = μ₀ + 2 * K * D.k := by
  have ha := D.isCurveFamily_curve i
  have hb := D.isCurveFamily_curve j
  have hc := D.isCurveFamily_curve l
  have he := D.isCurveFamily_curve o
  have hl : (-1 : ℝ) < -1 / 2 ∧ (-1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 := by norm_num
  obtain ⟨u₀, hu₀, hR₀⟩ := exists_rectangleClassAt_eq hl R₀
  obtain ⟨Vb, Vc, -, -, jb, jc⟩ := HS.exists_middle_lifts ha hb hc he ⟨hl.1, hl.2.1⟩ hu₀
    fun w h₁ h₂ h₃ h₄ => (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄ hl
      hu₀).1 (by rw [hR₀]; exact hf₀ w h₁ h₂ h₃ h₄)
  have hadd : ∀ {χ : Circle → D.Surface} {θ : ℝ} {n : ℤ}, HasJump f χ θ n →
      HasJump (fun q => f q + K) χ θ n := fun h => by
    simpa only [add_zero, Pi.add_def] using h.add (hasJump_const (S := D.Surface) K)
  obtain ⟨φ, hφ, hφm⟩ := HS.exists_rectangle_difference ha hb hc he (D.pair i j hij).crosses
    (D.pair j l hjl).crosses (D.pair l o hlo).crosses (D.pair i o hio).crosses hμ₀ hμ hf₀ hf
    (fun k => by
      obtain ⟨t, h₁, h₂, h₃⟩ := exists_angle_notMem_three ha hb hc he
        (D.pair j i hij.symm).crosses (D.pair j l hjl).crosses (D.pair j o hjo).crosses k
      exact ⟨t, _, h₁, h₂, h₃, hadd (jb k t h₁ h₂ h₃), jb k t h₁ h₂ h₃⟩)
    fun k => by
      obtain ⟨t, h₁, h₂, h₃⟩ := exists_angle_notMem_three ha hc hb he
        (D.pair l i hil.symm).crosses (D.pair l j hjl.symm).crosses (D.pair l o hlo).crosses k
      exact ⟨t, _, h₁, h₂, h₃, hadd (jc k t h₁ h₂ h₃), jc k t h₁ h₂ h₃⟩
  -- off the two families the domain of the difference is the constant
  obtain ⟨g, hg⟩ := exists_isDomain φ
  have hcl : ∀ {χ : Fin D.d → Circle → D.Surface}, IsCurveFamily χ →
      ∀ k, IsClosed ((range ∘ χ) k) := fun hχ k => (isCompact_range (hχ.continuous k)).isClosed
  have hopen : IsOpen (offCurves (range ∘ D.curve i) (range ∘ D.curve o)) :=
    ((isClosed_iUnion_of_finite (hcl ha)).union
      (isClosed_iUnion_of_finite (hcl he))).isOpen_compl
  have hK : ∀ q ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve o), g q = K := by
    intro q hq
    obtain ⟨hqa, hqe⟩ := notMem_of_mem_offCurves hq
    have hev : ∀ᶠ w in 𝓝 q,
        g w = g q ∧ w ∈ offCurves (range ∘ D.curve i) (range ∘ D.curve o) := by
      filter_upwards [CLS.eventually_hasClassMultiplicity (hcl ha) (hcl he) hqa hqe
        ((hg q hq _).2 rfl), hopen.mem_nhds hq] with w hw hwo
      exact ⟨((hg w hwo _).1 hw).symm, hwo⟩
    obtain ⟨w, ⟨hw, hwo⟩, hwn⟩ := mem_closure_iff_nhds.1 (D.dense_compl_curves q) _ hev
    have hoff : ∀ a k, w ∉ range (D.curve a k) := fun a k hk =>
      hwn (mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨k, hk⟩⟩)
    rw [← hw, ← (hg w hwo _).1 (hφm w (hoff i) (hoff j) (hoff l) (hoff o))]
    ring
  have h := PointedDiagram.index_eq_sum_add_of_chain (D.pair i o hio) (x := v) (y := v) (φ := φ)
    hφ (l := 0) (p := fun _ => v) rfl rfl (ψ := fun a => a.elim0) (ν := fun a => a.elim0)
    (fun a => a.elim0) (K := K) fun q hq =>
      ⟨fun a => a.elim0, fun a => a.elim0, (hg q hq _).2 (by simpa using (hK q hq).symm)⟩
  simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
  linarith [h]

/-- **Maps that see the index of a rectangle.**  With one basepoint there are maps of the
symmetric product to the circle such that two rectangles with the same corners, of any moduli,
along which their angles increase equally between corresponding vertices have indices that differ
by twice the difference of their windings at the basepoint. -/
theorem exists_rectangle_turn_maps (hij : i ≠ j) (hjl : j ≠ l) (hlo : l ≠ o) (hio : i ≠ o)
    (hil : i ≠ l) (hjo : j ≠ o) [Subsingleton (Fin D.k)] (m₀ : Fin D.k) :
    ∃ h : Fin 4 × Fin D.d → C(SymmetricProductSpace D.Surface D.d, Circle),
      ∀ (x : D.Generator i j) (y : D.Generator j l) (z : D.Generator l o) (v : D.Generator i o)
        (lc mc lψ mψ : ℝ) (hlc : -1 < lc ∧ lc < mc ∧ mc < 1) (hlψ : -1 < lψ ∧ lψ < mψ ∧ mψ < 1)
        (uc uψ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hc : BoundaryIn (rectangleBoundary lc mc (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
          x.1 y.1 z.1 v.1) uc)
        (hψ : BoundaryIn (rectangleBoundary lψ mψ (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) (torus (range ∘ D.curve o))
          x.1 y.1 z.1 v.1) uψ) (μc μ nc n : ℤ),
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (rectangleClassAt hlc uc hc) μc →
        Polygon.IsRectangleClassIndex (D.curve i) (D.curve j) (D.curve l) (D.curve o)
          (rectangleClassAt hlψ uψ hψ) μ →
        HasRectangleWinding (D.w m₀) (rectangleClassAt hlc uc hc) nc →
        HasRectangleWinding (D.w m₀) (rectangleClassAt hlψ uψ hψ) n →
        (∀ a, ∀ Θc Θψ : C(closedBall (0 : ℂ) 1, ℝ),
          (∀ s, Circle.exp (Θc s) = h a (uc s)) → (∀ s, Circle.exp (Θψ s) = h a (uψ s)) →
          ∀ e < 4, ∀ cs cs' ψs ψs' : closedBall (0 : ℂ) 1,
            (cs : ℂ) = Complex.exp (Polygon.rectangleTimes lc mc e * Complex.I) →
            (cs' : ℂ) = Complex.exp (Polygon.rectangleTimes lc mc (e + 1) * Complex.I) →
            (ψs : ℂ) = Complex.exp (Polygon.rectangleTimes lψ mψ e * Complex.I) →
            (ψs' : ℂ) = Complex.exp (Polygon.rectangleTimes lψ mψ (e + 1) * Complex.I) →
            Θψ ψs' - Θψ ψs = Θc cs' - Θc cs) →
        μ = μc + 2 * (n - nc) := by
  have : Subsingleton (Fin (D.pair i j hij).k) := inferInstanceAs (Subsingleton (Fin D.k))
  have : Subsingleton (Fin (D.pair l o hlo).k) := inferInstanceAs (Subsingleton (Fin D.k))
  obtain ⟨A, B, hA, hB⟩ := (D.pair i j hij).exists_dual_circleMaps m₀
  obtain ⟨C, E, hC, hE⟩ := (D.pair l o hlo).exists_dual_circleMaps m₀
  refine ⟨fun a => ClassExistence.productMap (![A, B, C, E] a.1 a.2),
    fun x y z v lc mc lψ mψ hlc hlψ uc uψ hc hψ μc μ nc n hμc hμ hnc hn hturn => ?_⟩
  obtain ⟨pc, hpc⟩ := exists_isRectangleMap standardHeights hlc
  obtain ⟨pψ, hpψ⟩ := exists_isRectangleMap standardHeights hlψ
  have hvc := hpc.boundaryIn_comp hc
  have hvψ := hpψ.boundaryIn_comp hψ
  have hwc : ∀ q, (∀ k, q ∉ range (D.curve i k)) → (∀ k, q ∉ range (D.curve j k)) →
      (∀ k, q ∉ range (D.curve l k)) → (∀ k, q ∉ range (D.curve o k)) →
      ∃ N, HasRectangleWinding q (rectangleClassAt hlc uc hc) N ∧
        HasWindingAt q (uc.comp pc) N := fun q h₁ h₂ h₃ h₄ => by
    obtain ⟨N, hN, -⟩ := existsUnique_hasRectangleWinding (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      (rectangleClassAt hlc uc hc)
    refine ⟨N, hN, ?_⟩
    rw [rectangleClassAt_eq hlc hc hpc, ← rectangleClassAt_standard hvc] at hN
    exact (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      standardHeights hvc).1 hN
  have hwψ : ∀ q, (∀ k, q ∉ range (D.curve i k)) → (∀ k, q ∉ range (D.curve j k)) →
      (∀ k, q ∉ range (D.curve l k)) → (∀ k, q ∉ range (D.curve o k)) →
      ∃ N, HasRectangleWinding q (rectangleClassAt hlψ uψ hψ) N ∧
        HasWindingAt q (uψ.comp pψ) N := fun q h₁ h₂ h₃ h₄ => by
    obtain ⟨N, hN, -⟩ := existsUnique_hasRectangleWinding (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      (rectangleClassAt hlψ uψ hψ)
    refine ⟨N, hN, ?_⟩
    rw [rectangleClassAt_eq hlψ hψ hpψ, ← rectangleClassAt_standard hvψ] at hN
    exact (hasRectangleWinding_rectangleClassAt_iff (a := range ∘ D.curve i)
      (b := range ∘ D.curve j) (c := range ∘ D.curve l) (e := range ∘ D.curve o) h₁ h₂ h₃ h₄
      standardHeights hvψ).1 hN
  choose! f₀ hf₀ hg₀ using hwc
  choose! f hf hg using hwψ
  let fam := Polygon.rectangleFamilies i j l o
  have hfamilies : ∀ e, Polygon.rectangleFamilies (D.curve i) (D.curve j) (D.curve l) (D.curve o)
      e = D.curve (fam e) := fun e => by rcases e with _ | _ | _ | _ | e <;> rfl
  have hne : ∀ e < 4, ∀ e' < 4, e ≠ e' → fam e ≠ fam e' := fun e he e' he' h =>
    match e, he, e', he', h with
    | 0, _, 0, _, h | 1, _, 1, _, h | 2, _, 2, _, h | 3, _, 3, _, h => absurd rfl h
    | 0, _, 1, _, _ => hio
    | 0, _, 2, _, _ => hil
    | 0, _, 3, _, _ => hij
    | 1, _, 0, _, _ => hio.symm
    | 1, _, 2, _, _ => hlo.symm
    | 1, _, 3, _, _ => hjo.symm
    | 2, _, 0, _, _ => hil.symm
    | 2, _, 1, _, _ => hlo
    | 2, _, 3, _, _ => hjl.symm
    | 3, _, 0, _, _ => hij.symm
    | 3, _, 1, _, _ => hjo
    | 3, _, 2, _, _ => hjl
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  obtain ⟨K, hK⟩ := Bubble.exists_eq_add_const_of_polygon_turns (m := 4) (by norm_num)
    (Polygon.rectangleTimes_le standardHeights.2.1.le)
    (Polygon.rectangleTimes_four (-1 / 2) (1 / 2))
    (c := Polygon.rectangleFamilies (D.curve i) (D.curve j) (D.curve l) (D.curve o))
    (fun e _ => by rw [hfamilies]; exact D.isCurveFamily_curve _)
    (fun e he e' he' h => by
      rw [hfamilies, hfamilies]
      exact finite_curves_inter (D.isCurveFamily_curve _) (D.isCurveFamily_curve _)
        (D.pair _ _ (hne e he e' he' h)).crosses)
    (U := Polygon.rectangleFamilies A B C E)
    (fun e he => match e, he with
      | 0, _ => hA
      | 1, _ => hE
      | 2, _ => hC
      | 3, _ => hB)
    (Polygon.isPolygonMap_of_boundaryIn standardHeights hvψ)
    (Polygon.isPolygonMap_of_boundaryIn standardHeights hvc)
    (fun q hq => hg q (hq 0 (by omega)) (hq 3 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    (fun q hq => hg₀ q (hq 0 (by omega)) (hq 3 (by omega)) (hq 2 (by omega)) (hq 1 (by omega)))
    fun e he k Θ Θ₀ hΘ hΘ₀ ζ ζ' hζ hζ' => by
      -- angles are read through the rectangle maps
      obtain ⟨a, ha⟩ : ∃ a : Fin 4 × Fin D.d,
          ![A, B, C, E] a.1 a.2 = Polygon.rectangleFamilies A B C E e k :=
        match e, he with
        | 0, _ => ⟨(0, k), rfl⟩
        | 1, _ => ⟨(3, k), rfl⟩
        | 2, _ => ⟨(2, k), rfl⟩
        | 3, _ => ⟨(1, k), rfl⟩
      obtain ⟨Φψ, hΦψ⟩ := Bubble.exists_angle_closedBall
        ((ClassExistence.productMap (d := D.d) (![A, B, C, E] a.1 a.2)).comp uψ)
      obtain ⟨Φc, hΦc⟩ := Bubble.exists_angle_closedBall
        ((ClassExistence.productMap (d := D.d) (![A, B, C, E] a.1 a.2)).comp uc)
      have hpre : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
      have e₁ := Bubble.sub_eq_sub_of_exp_eq Θ.continuous (Φψ.comp pψ).continuous
        (fun s => (hΘ s).trans (by rw [← ha]; exact (hΦψ (pψ s)).symm)) ζ' ζ
      have e₂ := Bubble.sub_eq_sub_of_exp_eq Θ₀.continuous (Φc.comp pc).continuous
        (fun s => (hΘ₀ s).trans (by rw [← ha]; exact (hΦc (pc s)).symm)) ζ' ζ
      have e₃ := hturn a Φc Φψ hΦc hΦψ e he (pc ζ) (pc ζ') (pψ ζ) (pψ ζ')
        (hpc.apply_vertex standardHeights he.le hζ) (hpc.apply_vertex standardHeights he hζ')
        (hpψ.apply_vertex standardHeights he.le hζ) (hpψ.apply_vertex standardHeights he hζ')
      simp only [ContinuousMap.comp_apply] at e₁ e₂
      linarith
  have hK' : ∀ q, (∀ k, q ∉ range (D.curve i k)) → (∀ k, q ∉ range (D.curve j k)) →
      (∀ k, q ∉ range (D.curve l k)) → (∀ k, q ∉ range (D.curve o k)) → f q = f₀ q + K :=
    fun q h₁ h₂ h₃ h₄ => hK q fun e he =>
      match e, he with
      | 0, _ => h₁
      | 1, _ => h₄
      | 2, _ => h₃
      | 3, _ => h₂
  have hμK := rectangleIndex_eq_add_of_windings hij hjl hlo hio hil hjo hμc hμ (f := f₀) (K := K)
    hf₀ fun q h₁ h₂ h₃ h₄ => by
      beta_reduce
      rw [← hK' q h₁ h₂ h₃ h₄]
      exact hf q h₁ h₂ h₃ h₄
  have hw : ∀ a k, D.w m₀ ∉ range (D.curve a k) := fun a k => D.w_notMem_circle' m₀ a k
  obtain rfl : n = f (D.w m₀) :=
    (existsUnique_hasRectangleWinding (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) (hw i) (hw j) (hw l) (hw o) _).unique hn
      (hf _ (hw i) (hw j) (hw l) (hw o))
  obtain rfl : nc = f₀ (D.w m₀) :=
    (existsUnique_hasRectangleWinding (a := range ∘ D.curve i) (b := range ∘ D.curve j)
      (c := range ∘ D.curve l) (e := range ∘ D.curve o) (hw i) (hw j) (hw l) (hw o) _).unique hnc
      (hf₀ _ (hw i) (hw j) (hw l) (hw o))
  have hk : D.k = 1 :=
    le_antisymm (Fin.subsingleton_iff_le_one.1 ‹_›) (Fin.pos m₀)
  rw [hK' _ (hw i) (hw j) (hw l) (hw o), hμK, hk]
  push_cast
  ring

end MultiDiagram

end FurtherProofs.RationalSurgery.FloerAnalysis
