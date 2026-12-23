/-
The orientation of the triangles of a path of families over the triangle of a multi-diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Path.PositivePairs
import Canon.Lemmas.FloerAnalysis.TRI.HomotopyPathPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularityOpen

/-!
# The triangles of a path are oriented

Let a path of families over the triangle of a multi-diagram have fixed paths at the vertices and be
regular: at each pair of a time and a triangle of a class of index zero the linearised equation in
the time and the section is onto.  Then the signs of a system for triangles orient the curve of
these pairs.

## Main results

* `FurtherNotions.UnbrokenTriangles.isTrianglePath`: the path.
* `FurtherNotions.UnbrokenTriangles.isTrianglePathSpace`: the pairs.
* `FurtherNotions.UnbrokenTriangles.isOrientingFamily_path`: the orientation.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis HeegaardFloer.PathCoefficients
open FarFloer.ContactIndependence (TriangleDeterminantOrientation TriangleOrientation
  cornerPoint)
open FarFloer.Signs
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

/-- Structures that agree on the three ends of the disc agree near the vertices in the coordinates
of the strip and of the middle corner. -/
theorem isStillAtVertices_of_ends {d : ℕ} {X : Type*} [MetricSpace X] [ChartedSpace (Fin d → ℂ) X]
    {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    (h : ∀ s t, ∀ z ∈ puncturedTriangle,
      z ∈ incomingEnd T ∨ I * z ∈ incomingEnd T ∨ z ∈ outgoingEnd T → H s z = H t z) :
    IsStillAtVertices H := by
  have hsp : ∀ q : ℝ × ℝ, HeegaardFloer.stripPoint q = trianglePoint q := fun q => by
    rw [Orientation.stripPoint_eq_stripMap]
    rfl
  have hre : ∀ {q : ℝ × ℝ}, q ∈ HeegaardFloer.strip →
      ((q.1 : ℂ) + q.2 * Complex.I).re ∈ Icc (0 : ℝ) 1 := fun hq => by simpa using hq.1
  refine ⟨|T| + 1, fun s t q hq => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · have hq0 : q.2 ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at ht
      linarith [abs_nonneg T]
    have hmem := trianglePoint_mem (x := q) ⟨hq, fun e => hq0 (by rw [mem_singleton_iff.1 e]; rfl)⟩
    rw [hsp]
    rcases le_total 0 q.2 with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      exact h s t _ hmem (.inr (.inr (stripMap_mem_outgoingEnd (hre hq)
        (by simp; linarith [le_abs_self T]))))
    · rw [abs_of_nonpos h0] at ht
      exact h s t _ hmem (.inl (stripMap_mem_incomingEnd (hre hq)
        (by simp; linarith [le_abs_self T])))
  · have hq0 : q.2 < 0 := by linarith [abs_nonneg T]
    have hmem : HeegaardFloer.stripPoint (cornerPoint q) ∈ puncturedTriangle :=
      hsp (cornerPoint q) ▸ trianglePoint_mem (cornerPoint_mem_triangleStrip hq0 hq.1)
    have he : Complex.I * HeegaardFloer.stripPoint (cornerPoint q) = trianglePoint q := by
      rw [stripPoint_eq_of_halfPlanePoint (FarFloer.ContactIndependence.add_one_ne_zero hq0)
        (FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq0), ← hsp]
      linear_combination -HeegaardFloer.stripPoint q * Complex.I_mul_I
    exact h s t _ hmem (.inr (.inl (he ▸ stripMap_mem_incomingEnd (hre hq)
      (by simp; linarith [le_abs_self T]))))

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
  {T : ℝ} {H : ℝ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hH : ∀ τ, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T (H τ))
  (hHs : ∀ x₀, ContDiffOn ℝ ∞
    (fun q : ℝ × (ℂ × (Fin D.d → ℂ)) => coefficients (fun _ => H q.1 q.2.1) x₀ (0, q.2.2))
    (univ ×ˢ (puncturedTriangle ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
  (hHc : Continuous H)
  {m : ℕ} {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin m)}
  (he : ∀ i j : Fin N, i ≠ j → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve i)) e)
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  (h𝒦 : ∀ τ, H τ ∈ 𝒦) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}

include hij hjl hJ hH hHs hHc h𝒦 in
/-- **The path of structures** of a smooth path of families. -/
theorem isTrianglePath :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsTrianglePath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 𝒦 H := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  refine ⟨h𝒦, hHc, fun t => ⟨J 0, J 1, J 2, ?_⟩, isStillAtVertices_of_ends fun s t =>
    IsTriangleFamily.eq_on_ends (hH s) (hH t), fun Φ Ψ V W ρ R hc =>
      Δ.exists_isPuncturedCoeff_path hij hjl hH hHs hc⟩
  exact isTriangleSetting_of_ends x.2 y.2 v.2 (hJ 0).1 (hJ 1).1 (hJ 2).1 (hH t).1
    (fun z hz => ((hH t).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) (hH t).2.2.1 (hH t).2.2.2.1
    (hH t).2.2.2.2 fun _ _ _ _ _ _ hc =>
      (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc ⟨H t, hH t⟩ 0

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (k : D.TriClass x y v)

include hij hjl hil hJ hH hHs hHc hp hp' in
/-- **The pairs of a time and a triangle.** -/
theorem isTrianglePathSpace :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    IsTrianglePathSpace p H k (fun a : pathModuli H k => a.1.1) fun a => a.1.2 := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  refine ⟨continuous_fst.comp continuous_subtype_val, continuous_snd.comp continuous_subtype_val,
    Subtype.val_injective, fun a => ⟨a.2.choose, a.2.choose_spec.1⟩,
    fun Φ Ψ V W ρ R hc a ξ hξ => ⟨rep_mem_triangleSections_of_moduli Δ hij hjl hil (hJ 0) (hJ 1)
      (hJ 2) (hH a.1.1) a.2 hc hξ, triangleEquation_eq_zero_of_solution hc
        (fun z hz => ((hH a.1.1).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
        (Δ.isSmoothTriangle_of_mem hij hjl hil (hJ 0) (hJ 1) (hJ 2) (J := ⟨H a.1.1, hH a.1.1⟩) a.2)
        hξ⟩, fun Φ Ψ V W ρ R hc a ξ hξ O hO => ?_⟩
  exact Δ.eventually_exists_section_path hij hjl hil (hJ 0) (hJ 1) (hJ 2) (he i l hil) hH hHs
    hHc hp hp' (Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T) hc a hξ hO

variable (o : TriangleDeterminantOrientation (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) 𝒦)
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  (hreg : ∀ a : pathModuli H k, ∀ Φ Ψ V₀ W₀ ρ R,
    IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V₀ W₀ ρ R →
    ∀ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
      IsTriangleSection Φ ρ (Punctured.rep ξ) a.1.2 → Function.Surjective
        (fderiv ℝ (Punctured.puncturedMap (triangleLead Φ H) (triangleZero Φ H)) (a.1.1, ξ)))

include hij hjl hil hJ hH hHs hHc h𝒦 hp hp' hμ hreg in
/-- **The pairs of a class of index zero are oriented** by the coordinates of sign one. -/
theorem isOrientingFamily_path :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    GLUB.IsOrientingFamily (positivePairCoordinates o p H k
      (fun a : pathModuli H k => a.1.1) fun a => a.1.2) := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  refine isOrientingFamily_positivePairCoordinates
    (isTrianglePath Δ hij hjl hJ hH hHs hHc he h𝒦)
    (isTrianglePathSpace Δ hij hjl hil hJ hH hHs hHc he hp hp' k) hp hp' fun a => ?_
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ :=
    Δ.exists_sectionChart_path (p := p) hij hjl hil (hJ 0) (hJ 1) (hJ 2) hH hp' a
  have hsurj := hreg a _ _ _ _ _ _ h ξ hξ
  obtain ⟨hF, hI⟩ := Δ.isFredholm_fderiv_path hij hjl hil (hJ 0) (hJ 1) (hJ 2) hH hHs hp hp'
    (Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T)
    (Δ.hasTriangleFredholmIndex hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T) hμ a.2 h hξ
  obtain ⟨-, hker⟩ := finrank_ker_of_surjective _ hsurj hF
  rw [hI, Module.finrank_self, Nat.cast_one] at hker
  have hker' := Int.ofNat_inj.1 (hker.trans (zero_add 1))
  exact ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, hsurj, hker'⟩

end FurtherNotions.UnbrokenTriangles

end
