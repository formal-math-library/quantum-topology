/-
Counts of the triangles of classes avoiding given points are stable at a family regular for them.
-/
import Canon.Lemmas.FloerApplications.Based.HS.Proofs.ProductTriangleCount
import Canon.Lemmas.FloerApplications.Based.TR.DiskSpace
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleFredholm
import Canon.Lemmas.FloerApplications.Based.TRI.TrianglePersistence
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.CONT.OrbitPersistence
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceOrbits
import Canon.Lemmas.FloerAnalysis.TRI.TriangleModuliFinite
import Canon.Lemmas.FloerAnalysis.TRI.VertexPieces

/-!
# Stability of the triangle counts of classes that avoid given points

Let `w` be points off the circles of an admissible multi-diagram, the basepoints among them, and
`F₀` a family over the triangle at which the triangles of classes of index at most zero that avoid
`w` are regular from the starts in a given set, the non-constant discs of such classes at the three
vertices having index at least one and keeping the set.  Nothing is asked of the other classes and
starts, so `F₀` may be a split family.  At the first vertex it is enough that the discs have index
at least zero, and at least one from some generators, the tops, for the starts from these.  Then
along every sequence of families converging to `F₀`,
their paths at the second vertex converging too, eventually each class of index zero avoiding `w`
from such a start has finitely many triangles, as many as at `F₀`.

## Main results

* `FloerTheory.BorderedUniqueness.exists_subseq_tendsto_triangle`: compactness of these triangles.
* `FloerTheory.BorderedUniqueness.eventually_forall_triangle_ncard_eq_of_top`: the stability.
* `FloerTheory.BorderedUniqueness.eventually_forall_triangle_ncard_eq`: the same when all discs at
  the first vertex have index at least one.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.FamilySpace (Family)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {w : Fin m → D.Surface}
  {P₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

include Δ in
/-- A disc of a path of the data has multiplicities at least zero at given points off the circles;
where all vanish its class avoids the points. -/
theorem exists_nonneg_disc_multiplicity {a b : Fin N} (hab : a ≠ b)
    {P : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a) {g g' : D.Generator a b} {φ : D.DiscClass g g'}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) P (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve b)) g.1 g'.1 φ) :
    ∃ k : Fin m → ℤ, (∀ o, 0 ≤ k o) ∧ (∀ o, HasClassMultiplicity SymmetricProductSpace.mk
        (range ∘ D.curve a) (range ∘ D.curve b) (w o) φ (k o)) ∧
      ((∀ o, k o = 0) → IsWFree (range ∘ D.curve a) (range ∘ D.curve b) w φ) := by
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  choose k hk using fun o => CLS.exists_hasClassMultiplicity (D.notMem_circle (hw o) a)
    (D.notMem_circle (hw o) b) φ
  refine ⟨k, fun o => hasClassMultiplicity_nonneg
    (fun c => (isCompact_range ((D.isCurveFamily_curve a).continuous c)).isClosed)
    (fun c => (isCompact_range ((D.isCurveFamily_curve b).continuous c)).isClosed)
    (Δ.pairData a b hab).meetsEveryRegion hV hBV hP.2.1 hu ?_ (hk o), hk,
    fun h o n => ⟨fun hn => ?_, fun hn => hn ▸ h o ▸ hk o⟩⟩
  · simp only [mem_iUnion, mem_union, not_exists, not_or]
    exact fun c => ⟨D.notMem_circle (hw o) a c, D.notMem_circle (hw o) b c⟩
  · exact ((CLS.existsUnique_hasClassMultiplicity (D.notMem_circle (hw o) a)
      (D.notMem_circle (hw o) b) φ).unique hn (hk o)).trans (h o)

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hadm : D.IsAdmissible) (hw : ∀ o, w o ∉ ⋃ a, familySet D.curve a)
  (hbase : range D.w ⊆ range w)
  (hP₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P₀ k))
  (hF₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (P₀ 0) (P₀ 1) (P₀ 2) T F₀)
  (hd₁ : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)
  (hd₂ : ∀ (g g' : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve j) (range ∘ D.curve l) φ ν)
  (hd₃ : ∀ (g g' : D.Generator i l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 2) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve l)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve l) φ ν)
  {Start : D.Generator i j → D.Generator j l → Prop}
  (hstart₁ : ∀ (g g' : D.Generator i j) (h : D.Generator j l) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g' h)
  (hstart₂ : ∀ (g : D.Generator i j) (h h' : D.Generator j l) (φ : D.DiscClass h h'),
    IsWFree (range ∘ D.curve j) (range ∘ D.curve l) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 1) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) h.1 h'.1 φ, (∃ z z', u z ≠ u z') → Start g h → Start g h')
  (hreg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
    (c : D.TriClass x y v) (μ : ℤ), Start x y → μ ≤ 0 → IsWFreeTriangle w c →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c,
      IsRegularTriangle p F₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 u)
  {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
  {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hF : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
    Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
  (hFlim : Tendsto F atTop (𝓝 F₀))
  {Top : D.Generator i j → Prop}
  (hd₁top : ∀ (g g' : D.Generator i j) (φ : D.DiscClass g g'),
    IsWFree (range ∘ D.curve i) (range ∘ D.curve j) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P₀ 0) (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ (Top g → 1 ≤ ν) ∧ IsMaslovIndex (range ∘ D.curve i) (range ∘ D.curve j) φ ν)

include hij hjl hil hp hp' hP₀ hF₀ hreg in
/-- The classes avoiding the points that have triangles of a regular family have index at least
zero. -/
theorem zero_le_triangleIndex {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {c : D.TriClass x y v} {μ : ℤ} (hs : Start x y) (hc : IsWFreeTriangle w c)
    (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c) : 0 ≤ μ := by
  by_contra hneg
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ, -, hsurj⟩ := hreg x y v c μ hs (by omega) hc hμ u hu
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) (J := ⟨F₀, hF₀⟩) hu
  obtain ⟨hW, hq, -⟩ := id hu
  subst hq
  have hindex := Δ.hasTriangleFredholmIndex hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) hp hp' T
    ⟨F₀, hF₀⟩ x.1 y.1 v.1 u hsm hW μ hμ Φ Ψ V W ρ R h ξ hξ
  exact hneg (hindex ▸ index_nonneg_of_surjective hsurj)

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁top hd₂ hd₃ hstart₁ hstart₂
  hreg hJ hF hFlim in
/-- **Compactness.**  Along families converging to the regular one the triangles of classes of
index zero avoiding the points from a start in the set at a top have a subsequence converging to
such a triangle of the limit. -/
theorem exists_subseq_tendsto_triangle {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hs : Start x y) (hx : Top x) {c : ℕ → D.TriClass x y v}
    (hc : ∀ n, IsWFreeTriangle w (c n))
    (hc0 : ∀ n, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      (c n) 0)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) (c n)) :
    ∃ (φ : ℕ → ℕ) (e : D.TriClass x y v)
      (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      StrictMono φ ∧ IsWFreeTriangle w e ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) e 0 ∧
      U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ e ∧
      Tendsto (fun n => u (φ n)) atTop (𝓝 U) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hoff : ∀ (o : Fin m) (a : Fin N), ∀ k, w o ∉ range (D.curve a k) :=
    fun o a => D.notMem_circle (hw o) a
  have hzero : ∀ n, ∀ q ∈ range w, IsTriangleMultiplicity q (c n) 0 := by
    rintro n _ ⟨o, rfl⟩
    exact (hc n o 0).2 rfl
  have hfreeD : ∀ n, IsWFreeTriangle D.w (c n) := fun n =>
    D.isWFreeTriangle_of_zero fun o => hzero n _ (hbase (mem_range_self o))
  obtain ⟨A, hA⟩ := Δ.exists_energy_bound_varying G hij hjl hil (J := fun n k => J n k)
    (J' := fun k => P₀ k) hJ hF hF₀ hFlim
    (Δ.exists_bound_of_isAdmissible hadm hij hjl hil hbase x y v)
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil hF hF₀ hFlim G
    (fun n => hJ n 0) (fun n => hJ n 1) (fun n => hJ n 2) (hP₀ 0) (hP₀ 1) (hP₀ 2) hu hfreeD he
    (fun n => hA n _ (hzero n) _ (hu n))
  obtain ⟨φ, x', y', v', c₀, U, hφ, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil hu
    (fun z hz => (hF₀.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩)
    (hP₀ 0).1 (hP₀ 1).1 (hP₀ 2).1 he h₁ h₂ h₃
  have hex := fun {a b d} (e : D.TriClass (i := i) (j := j) (l := l) a b d) (o : Fin m) =>
    existsUnique_isTriangleMultiplicity (hoff o i) (hoff o j) (hoff o l) e
  obtain ⟨μ₀, hμ₀, -⟩ := Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) c₀
  let R : Bool → ∀ (g : D.Generator i j) (g' : D.Generator j l) (g'' : D.Generator i l),
      D.TriClass g g' g'' → Prop := fun b g g' g'' e =>
    (∀ o a, IsTriangleMultiplicity (w o) e a → 0 ≤ a) ∧
      (IsWFreeTriangle w e → Start g g' → IsWFreeTriangle w c₀ ∧ Start x' y' ∧
        ∃ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) e ν ∧
          μ₀ ≤ ν ∧ (b = true → Top g → μ₀ + 1 ≤ ν)) ∧
      (b = false → U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ e)
  -- a splice adds non-negative multiplicities, and at least one to the index
  have hstep : ∀ {b g g' g''} {e : D.TriClass (i := i) (j := j) (l := l) g g' g''} {h h' h''}
      {e' : D.TriClass (i := i) (j := j) (l := l) h h' h''} (k : Fin m → ℤ), (∀ o, 0 ≤ k o) →
      (∀ o a, IsTriangleMultiplicity (w o) e' a → IsTriangleMultiplicity (w o) e (k o + a)) →
      ((∀ o, k o = 0) → ∀ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j)
          (range ∘ D.curve l) e' ν → ∃ ρ, 0 ≤ ρ ∧ (Top g → 1 ≤ ρ) ∧ IsTriangleIndex (range ∘ D.curve i)
          (range ∘ D.curve j) (range ∘ D.curve l) e (ρ + ν)) →
      ((∀ o, k o = 0) → Start g g' → Start h h') →
      R b h h' h'' e' → R true g g' g'' e := by
    intro b g g' g'' e h h' h'' e' k hk0 hmul hind hst hR'
    refine ⟨fun o a ha => ?_, fun hf hsg => ?_, by simp⟩
    · obtain ⟨a', ha', -⟩ := hex e' o
      rw [(hex e o).unique ha (hmul o a' ha')]
      linarith [hR'.1 o a' ha', hk0 o]
    have hz : ∀ o, k o = 0 ∧ IsTriangleMultiplicity (w o) e' 0 := fun o => by
      obtain ⟨a', ha', -⟩ := hex e' o
      have h0 := (hf o _).1 (hmul o a' ha')
      have h1 := hR'.1 o a' ha'
      have h2 := hk0 o
      exact ⟨by omega, (show a' = 0 by omega) ▸ ha'⟩
    obtain ⟨hfree₀, hs₀, ν, hν, hle, -⟩ := hR'.2.1 (fun o n =>
      ⟨fun hn => (hex e' o).unique hn (hz o).2, fun hn => hn ▸ (hz o).2⟩)
      (hst (fun o => (hz o).1) hsg)
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hind (fun o => (hz o).1) ν hν
    exact ⟨hfree₀, hs₀, ρ + ν, hρ, by omega, fun _ hg => by linarith [hρ1 hg]⟩
  obtain ⟨b, e₁, he₁, hev, huni⟩ := hR R
    ⟨fun o a ha => (Δ.multiplicity_nonneg_of_triangle hF₀ hU (hw o) ha).1,
      fun hf hsg => ⟨hf, hsg, μ₀, hμ₀, le_rfl, by simp⟩, fun _ => hU⟩
    (fun b g g' h h' d e hd hR' => by
      obtain ⟨u', hu', hne⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hij (hP₀ 0) hw hu'
      exact hstep k hk0 (fun o a ha =>
          isTriangleMultiplicity_spliceFirst (hoff o i) (hoff o j) (hoff o l) (hk o) ha)
        (fun hk' ν hν => by
          obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hd₁top _ _ d (hkf hk') u' hu'
            (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne)
          exact ⟨ρ, hρ0, hρ1, Polygon.isTriangleIndex_spliceFirst (D.isCurveFamily_curve i)
            (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
            (D.transverse j l hjl) (D.transverse i l hil) hρ hν⟩)
        (fun hk' hsg => hstart₁ _ _ _ d (hkf hk') u' hu'
          (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne) hsg) hR')
    (fun b g g' g'' h d e hd hR' => by
      obtain ⟨u', hu', hne⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hjl (hP₀ 1) hw hu'
      exact hstep k hk0 (fun o a ha =>
          isTriangleMultiplicity_spliceSecond (hoff o i) (hoff o j) (hoff o l) (hk o) ha)
        (fun hk' ν hν => by
          obtain ⟨ρ, hρ1, hρ⟩ := hd₂ _ _ d (hkf hk') u' hu'
            (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne)
          exact ⟨ρ, by omega, fun _ => hρ1, Polygon.isTriangleIndex_spliceSecond (D.isCurveFamily_curve i)
            (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
            (D.transverse j l hjl) (D.transverse i l hil) hρ hν⟩)
        (fun hk' hsg => hstart₂ _ _ _ d (hkf hk') u' hu'
          (exists_apply_ne_apply (Or.inr hu'.2.choose.2.1) hne) hsg) hR')
    (fun b g g' g'' h d e hd hR' => by
      obtain ⟨u', hu', hne⟩ := hd
      obtain ⟨k, hk0, hk, hkf⟩ := exists_nonneg_disc_multiplicity Δ hil (hP₀ 2) hw hu'
      exact hstep k hk0 (fun o a ha => add_comm a (k o) ▸
          isTriangleMultiplicity_spliceThird (hoff o i) (hoff o j) (hoff o l) ha (hk o))
        (fun hk' ν hν => by
          obtain ⟨ρ, hρ1, hρ⟩ := hd₃ _ _ d (hkf hk') u' hu'
            (exists_apply_ne_apply (Or.inl hu'.2.choose.1) hne)
          exact ⟨ρ, by omega, fun _ => hρ1, add_comm ν ρ ▸
            Polygon.isTriangleIndex_spliceThird (D.isCurveFamily_curve i)
            (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
            (D.transverse j l hjl) (D.transverse i l hil) hν hρ⟩) (fun _ hsg => hsg) hR')
  obtain ⟨n₀, hn₀⟩ := hev.exists
  have hfree₁ : IsWFreeTriangle w e₁ := hn₀ ▸ hc (φ n₀)
  have hind₁ := hn₀ ▸ hc0 (φ n₀)
  obtain ⟨hfree₀, hs₀, ν, hν, hle, htop⟩ := he₁.2.1 hfree₁ hs
  obtain rfl : ν = 0 := (Polygon.existsUnique_isTriangleIndex (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) e₁).unique hν hind₁
  have hμ₀nn := zero_le_triangleIndex Δ hij hjl hil hp hp' hP₀ hF₀ hreg hs₀ hfree₀ hμ₀ hU
  obtain rfl : b = false := eq_false_of_ne_true fun hb => by linarith [htop hb hx]
  exact ⟨φ, e₁, U, hφ, hfree₁, hind₁, he₁.2.2 rfl, huni rfl⟩

include hij hjl hil hp hp' hP₀ hF₀ hreg hJ hF hFlim in
/-- **The chart of a regular triangle of index zero.**  The coefficients of the families converge
in it, and the linearisation at the triangle is bijective. -/
theorem exists_regular_triangle_chart (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1)))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
    (hs : Start x y) (hc : IsWFreeTriangle w c)
    (hc0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c) :
    ∃ Φ Ψ V W ρ R, IsTriangleChart (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) x.1 y.1 v.1 Φ Ψ V W ρ R ∧
      ∃ ξ : Punctured.PuncturedSections D.d isSpaced_zero p,
        IsTriangleSection Φ ρ (Punctured.rep ξ) u₀ ∧ ∃ M,
      Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ M
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) ∧
      (∀ n, Punctured.IsPuncturedCoeff {0} (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ M
        (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n)) ∧
      (∀ r < ρ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ q ∈ Punctured.puncturedStrip ({0} : Finset ℝ),
        ∀ a ∈ closedBall (0 : Fin D.d → ℂ) r,
          ‖triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, a) -
            triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, a)‖ ≤ ε ∧
          ‖fderiv ℝ (fun a => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, a))
              a -
            fderiv ℝ (fun a => triangleLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, a))
              a‖ ≤ ε ∧
          ‖Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F n) q
              (0, a) -
            Punctured.scaledZero {0} (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q
              (0, a)‖ ≤ ε ∧
          ‖Punctured.scale {0} q • fderiv ℝ
              (fun a => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F n) q (0, a)) a -
            Punctured.scale {0} q • fderiv ℝ
              (fun a => triangleZero Φ (fun _ : EuclideanSpace ℝ (Fin 0) => F₀) q (0, a)) a‖
              ≤ ε) ∧
      Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
        (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, ξ) = 0 ∧
      Function.Bijective (fderiv ℝ (fun η =>
        Punctured.puncturedMap (triangleLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀)
          (triangleZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => F₀) (0, η)) ξ) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hzero, hsurj⟩ := hreg x y v c 0 hs le_rfl hc hc0 u₀ hu₀
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) (J := ⟨F₀, hF₀⟩) hu₀
  obtain ⟨h₀, hq, -⟩ := id hu₀
  subst hq
  obtain ⟨M, γ, Z, hE⟩ := hΦ.exists_isEndReduction T
  have hco₀ := Δ.isPuncturedCoeff_family hij hjl hF₀ hΦ hE
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco₀).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hbij := Punctured.bijective_of_surjective_of_index_eq_zero hsurj
    (Δ.hasTriangleFredholm hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) hp hp' T
      ⟨F₀, hF₀⟩ x.1 y.1 v.1 u₀ hsm Φ Ψ V W ρ R hΦ ξ hξ)
    (Δ.hasTriangleFredholmIndex hij hjl hil (hP₀ 0) (hP₀ 1) (hP₀ 2) hp hp' T
      ⟨F₀, hF₀⟩ x.1 y.1 v.1 u₀ hsm h₀ 0 hc0 Φ Ψ V W ρ R hΦ ξ hξ)
  rw [fderiv_comp_inr_eq_slice hd₀] at hbij
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace D.Surface D.d)
      (a : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q), F₀ z q (F₀ z q a) = -a := fun z hz =>
    (hF₀.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  refine ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, M + 1, hco₀,
    fun n => Δ.isPuncturedCoeff_family hij hjl (hF n) hΦ hE,
    (fun r hr ε hε => (hE.eventually_coefficients_close_of_tendsto hΦ (J := F) (J₀ := F₀)
        (fun n x₀ => contDiffOn_coefficients_family (hF n).1 x₀)
        (fun x₀ => contDiffOn_coefficients_family hF₀.1 x₀)
        (fun n z hz => ((hF n).2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩) hsq
        (fun n => (hF n).2.2.1) hF₀.2.2.1 (fun n => (hF n).2.2.2.1) hF₀.2.2.2.1
        (fun n => (hF n).2.2.2.2) hF₀.2.2.2.2 (fun n => (hJ n 1).1) (hP₀ 1).1 hFlim hJlim
        (0 : EuclideanSpace ℝ (Fin 0)) hr hε).mono fun n hn q hq a ha =>
          And.intro (hn q hq a ha).1 (And.intro (hn q hq a ha).2.2.1
            (And.intro (hn q hq a ha).2.1 (hn q hq a ha).2.2.2))), hzero, hbij⟩

include hij hjl hil hp hp' hP₀ hF₀ hreg hJ hF hFlim in
/-- **Persistence.**  Near a triangle of a class of index zero avoiding the points there is
eventually exactly one triangle of its class. -/
theorem exists_nhds_eventually_existsUnique (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1)))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
    (hs : Start x y) (hc : IsWFreeTriangle w c)
    (hc0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c) :
    ∃ U ∈ 𝓝 u₀, ∀ᶠ n in atTop, ∃! u, u ∈ U ∧ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, M, hco₀, hco, hclose, hzero, hbij⟩ :=
    exists_regular_triangle_chart Δ hij hjl hil hp hp' hP₀ hF₀ hreg hJ hF hFlim hJlim hs hc hc0 hu₀
  obtain ⟨h₀, hq, -⟩ := id hu₀
  subst hq
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  exact Δ.exists_nhds_eventually_existsUnique_triangle hij hjl hil he hp hp' hJ hF hΦ hco₀ hco
    hclose h₀ hξ hzero hbij

include hij hjl hil hp hp' hP₀ hF₀ hreg hJ hF hFlim in
/-- **Existence nearby.**  In every neighbourhood of a triangle of a class of index zero avoiding
the points there is eventually a triangle of its class. -/
theorem eventually_exists_triangle_mem (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1)))
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
    (hs : Start x y) (hc : IsWFreeTriangle w c)
    (hc0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
    {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c)
    {U : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ n in atTop, ∃ u ∈ U, u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, M, hco₀, hco, hclose, hzero, hbij⟩ :=
    exists_regular_triangle_chart Δ hij hjl hil hp hp' hP₀ hF₀ hreg hJ hF hFlim hJlim hs hc hc0 hu₀
  obtain ⟨h₀, hq, -⟩ := id hu₀
  subst hq
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  obtain ⟨r₀, hr₀, hle⟩ := hξ.1
  obtain ⟨r, hr, hrρ⟩ := exists_between (max_lt hr₀ hΦ.radius_pos)
  have hξr : ∀ q, ‖Punctured.rep ξ q‖ + (r - max r₀ 0) ≤ r := fun q => by
    have : ‖Punctured.rep ξ q‖ ≤ max r₀ 0 := by
      by_cases hq : q ∈ Punctured.puncturedStrip ({0} : Finset ℝ)
      · exact (hle q (puncturedStrip_zero ▸ hq)).trans (le_max_left _ _)
      · rw [Punctured.rep_of_notMem ξ hq, norm_zero]; exact le_max_right _ _
    linarith
  obtain ⟨δ, -, η, hη, hev⟩ := Punctured.exists_persistent_zero hp hp' hco₀ hco (mem_univ _) hrρ
    (sub_pos.2 hr) hξr hzero (hclose r hrρ) hbij
  obtain ⟨Kp, -, hsup⟩ := Punctured.exists_norm_rep_le (d := D.d) (hC := isSpaced_zero) hp hp'
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hU (eventually_triangleClass_eq hNc hNo hNd h₀))
  obtain ⟨δc, hδc, hdist⟩ := hΦ.exists_dist_chart_le hrρ (half_pos hε)
  have hlim : Tendsto (fun n => Kp * ‖η n - ξ‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hη).const_mul Kp
  filter_upwards [hev, hlim.eventually_le_const (lt_min (sub_pos.2 hr) (half_pos hδc))]
    with n hn hsn
  have hs : ∀ q, ‖Punctured.rep (η n) q - Punctured.rep ξ q‖ ≤ min (r - max r₀ 0) (δc / 2) :=
    fun q => le_trans (by rw [map_sub, Pi.sub_apply]) ((hsup (η n - ξ) q).trans hsn)
  have hηr : ∀ q, ‖Punctured.rep (η n) q‖ ≤ r := fun q => by
    linarith [hξr q, (hs q).trans (min_le_left _ _),
      norm_le_norm_add_norm_sub' (Punctured.rep (η n) q) (Punctured.rep ξ q)]
  obtain ⟨hxT, hyT, hvT⟩ := h₀.vertices_mem
  obtain ⟨u, huW, husm, hueq, hus⟩ := exists_triangle_of_zero hp hp' hΦ (hco n)
    (fun z hz => ((hF n).2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0
      ⟨le_rfl, zero_le_one⟩) hxT hyT hvT ⟨r, hrρ, hηr⟩ hn.1
  have hd : dist u u₀ < ε := by
    refine (hus.dist_le huW h₀ hξ (half_pos hε).le fun q hq => hdist q hq _
      (mem_closedBall_zero_iff.2 (hηr q)) _
      (mem_closedBall_zero_iff.2 (by linarith [hξr q])) ?_).trans_lt (half_lt_self hε)
    rw [dist_eq_norm]
    exact ((hs q).trans (min_le_right _ _)).trans_lt (half_lt_self hδc)
  exact ⟨u, (hball hd).1, huW, ((hball hd).2 huW).symm, husm, hueq⟩

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁top hd₂ hd₃ hstart₁ hstart₂
  hreg hJ hF hFlim in
/-- **Stability.**  Along families converging to the regular one, eventually all classes of index
zero avoiding the points from a start in the set at a top have finitely many triangles, as many as
at the limit. -/
theorem eventually_forall_triangle_ncard_eq_of_top
    (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1))) :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → Top x → IsWFreeTriangle w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Finite ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).ncard =
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c).ncard := by
  classical
  have := secondCountableTopology_diskMaps (D.pair i j hij)
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 fun v => ?_
  rcases em (Start x y ∧ Top x) with ⟨hs, hx⟩ | hs
  swap
  · exact Eventually.of_forall fun _ _ h h' => absurd ⟨h, h'⟩ hs
  obtain ⟨Nc, hNo, hNd, hNc⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  let Ω := {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) //
    IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x.1 y.1 v.1 u}
  have : FirstCountableTopology Ω := Topology.IsInducing.subtypeVal.firstCountableTopology
  let cls : Ω → D.TriClass x y v := fun u => Quot.mk _ u
  let M : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Set Ω :=
    fun K => {u | IsWFreeTriangle w (cls u) ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) (cls u) 0 ∧
      u.1 ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K (cls u)}
  have himage : ∀ K c, IsWFreeTriangle w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K c = Subtype.val '' (M K ∩ cls ⁻¹' {c}) := by
    intro K c hc hc0
    ext u
    constructor
    · intro hu
      obtain ⟨h, hq, -⟩ := id hu
      have hq' : cls ⟨u, h⟩ = c := hq
      exact ⟨⟨u, h⟩, ⟨⟨hq'.symm ▸ hc, hq'.symm ▸ hc0, hq'.symm ▸ hu⟩, hq'⟩, rfl⟩
    · rintro ⟨u', ⟨⟨-, -, hu'⟩, hq⟩, rfl⟩
      exact (mem_singleton_iff.1 hq) ▸ hu'
  have hlab : ∀ u : Ω, ∀ᶠ u' in 𝓝 u, cls u' = cls u := fun u =>
    ((continuous_subtype_val.tendsto u).eventually
      (eventually_triangleClass_eq hNc hNo hNd u.2)).mono fun u' h => (h u'.2).symm
  have hpers : ∀ {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)},
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1)) →
      ∀ {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n)) →
      Tendsto F atTop (𝓝 F₀) → ∀ u ∈ M F₀,
      ∃ U ∈ 𝓝 u, ∀ᶠ n in atTop, ∀ a ∈ M (F n) ∩ U, ∀ a' ∈ M (F n) ∩ U, a.1 = a'.1 := by
    intro J hJ hJlim F hF hFlim u hu
    obtain ⟨U, hU, hev⟩ := exists_nhds_eventually_existsUnique Δ hij hjl hil hp hp' hP₀ hF₀ hreg
      hJ hF hFlim hJlim hs hu.1 hu.2.1 hu.2.2
    refine ⟨Subtype.val ⁻¹' U ∩ {a | cls a = cls u}, inter_mem
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) (hlab u), ?_⟩
    filter_upwards [hev] with n hn a ⟨ha, haU, hac⟩ a' ⟨ha', ha'U, ha'c⟩
    exact hn.unique ⟨haU, (show cls a = cls u from hac) ▸ ha.2.2⟩
      ⟨ha'U, (show cls a' = cls u from ha'c) ▸ ha'.2.2⟩
  have hcompact : ∀ {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)},
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      ∀ {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n)) →
      Tendsto F atTop (𝓝 F₀) → ∀ a : ℕ → Ω, (∀ n, a n ∈ M (F n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M F₀, Tendsto (fun n => a (φ n)) atTop (𝓝 u) := by
    intro J hJ F hF hFlim a ha
    obtain ⟨φ, e, U, hφ, he, he0, hU, hlim⟩ := exists_subseq_tendsto_triangle Δ hij hjl hil hp hp'
      hadm hw hbase hP₀ hF₀ hd₂ hd₃ hstart₁ hstart₂ hreg hJ hF hFlim hd₁top hs hx
      (c := fun n => cls (a n))
      (fun n => (ha n).1) (fun n => (ha n).2.1) (fun n => (ha n).2.2)
    obtain ⟨h, hq, -⟩ := id hU
    have hq' : cls ⟨U, h⟩ = e := hq
    exact ⟨φ, hφ, ⟨U, h⟩, ⟨hq'.symm ▸ he, hq'.symm ▸ he0, hq'.symm ▸ hU⟩,
      tendsto_subtype_rng.2 hlim⟩
  have hfin : (Subtype.val '' M F₀).Finite := FloerAnalysis.Persistence.finite_image_of_seq_compact
    (fun u hu => by
      obtain ⟨U, hU, hev⟩ := hpers (J := fun _ => P₀) (fun _ => hP₀) tendsto_const_nhds
        (F := fun _ => F₀) (fun _ => hF₀) tendsto_const_nhds u hu
      obtain ⟨n, hn⟩ := hev.exists
      exact ⟨U, hU, fun a ha => hn a ha u ⟨hu, mem_of_mem_nhds hU⟩⟩)
    fun a ha => by
      obtain ⟨φ, hφ, u, hu, hlim⟩ := hcompact (J := fun _ => P₀) (fun _ => hP₀)
        (F := fun _ => F₀) (fun _ => hF₀) tendsto_const_nhds a ha
      exact ⟨φ, hφ, u, hu, fun n => a (φ n), fun n => ⟨ha _, rfl⟩, hlim⟩
  have hexists : ∀ u ∈ M F₀, ∀ U ∈ 𝓝 u, ∀ᶠ n in atTop, (M (F n) ∩ U).Nonempty := by
    intro u hu U hU
    obtain ⟨U', hU', hsub⟩ := mem_nhds_subtype _ u U |>.1 hU
    filter_upwards [eventually_exists_triangle_mem Δ hij hjl hil hp hp' hP₀ hF₀ hreg hJ hF hFlim
      hJlim hs hu.1 hu.2.1 hu.2.2 hU'] with n ⟨a, haU, ha⟩
    obtain ⟨h, hq, -⟩ := id ha
    have hq' : cls ⟨a, h⟩ = cls u := hq
    exact ⟨⟨a, h⟩, ⟨hq'.symm ▸ hu.1, hq'.symm ▸ hu.2.1, hq'.symm ▸ ha⟩, hsub haU⟩
  have hlim : ∀ (q : ℕ → ℕ) (a a' : ℕ → Ω), Tendsto q atTop atTop →
      (∀ n, a n ∈ M (F (q n)) ∧ a' n ∈ M (F (q n)) ∧ (a n).1 = (a' n).1) → ∀ u ∈ M F₀,
        ∀ u' ∈ M F₀, Tendsto a atTop (𝓝 u) → Tendsto a' atTop (𝓝 u') → u.1 = u'.1 :=
    fun q a a' _ ha u _ u' _ hl hl' => tendsto_nhds_unique
      ((continuous_subtype_val.tendsto u).comp hl)
      (((continuous_subtype_val.tendsto u').comp hl').congr fun n => (ha n).2.2.symm)
  have hcomp : ∀ (q : ℕ → ℕ) (a : ℕ → Ω), Tendsto q atTop atTop → (∀ n, a n ∈ M (F (q n))) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M F₀, ∃ z : ℕ → Ω,
        (∀ n, z n ∈ M (F (q (φ n))) ∧ (z n).1 = (a (φ n)).1) ∧ Tendsto z atTop (𝓝 u) :=
    fun q a hq ha => by
      obtain ⟨φ, hφ, u, hu, hl⟩ := hcompact (fun n => hJ (q n)) (fun n => hF (q n))
        (hFlim.comp hq) a ha
      exact ⟨φ, hφ, u, hu, fun n => a (φ n), fun n => ⟨ha _, rfl⟩, hl⟩
  have hmove : ∀ u ∈ M F₀, ∀ u' ∈ M F₀, u.1 = u'.1 → ∀ (q : ℕ → ℕ) (z : ℕ → Ω),
      Tendsto q atTop atTop → (∀ n, z n ∈ M (F (q n))) → Tendsto z atTop (𝓝 u) →
        ∃ z' : ℕ → Ω, (∀ n, z' n ∈ M (F (q n)) ∧ (z' n).1 = (z n).1) ∧
          Tendsto z' atTop (𝓝 u') :=
    fun u _ u' _ huu q z _ hz hl => ⟨z, fun n => ⟨hz n, rfl⟩, Subtype.ext huu ▸ hl⟩
  have hunique := hpers hJ hJlim hF hFlim
  have hlabπ : ∀ K, ∀ a ∈ M K, ∀ a' ∈ M K, a.1 = a'.1 → cls a = cls a' :=
    fun K a _ a' _ h => congrArg cls (Subtype.ext h)
  filter_upwards [OrbitPersistence.eventually_bijOn hfin hexists hunique hcomp hmove hlim
      (fun u _ => hlab u),
    OrbitPersistence.eventually_ncard_eq hfin hexists hunique hcomp hmove hlim
      (fun u _ => hlab u) (fun n => hlabπ (F n)) (hlabπ F₀)] with n ⟨f, hf, _⟩ hcard c _ _ hc hc0
  rw [himage (F n) c hc hc0, himage F₀ c hc hc0]
  exact ⟨(hf.image_eq ▸ hfin.image f).subset (image_mono inter_subset_left), hcard c⟩

include hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₁ hd₂ hd₃ hstart₁ hstart₂
  hreg hJ hF hFlim in
/-- **Stability when all discs at the first vertex have index at least one.** -/
theorem eventually_forall_triangle_ncard_eq
    (hJlim : Tendsto (fun n => J n 1) atTop (𝓝 (P₀ 1))) :
    ∀ᶠ n in atTop, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (c : D.TriClass x y v), Start x y → IsWFreeTriangle w c →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0 →
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).Finite ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c).ncard =
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c).ncard :=
  (eventually_forall_triangle_ncard_eq_of_top Δ hij hjl hil hp hp' hadm hw hbase hP₀ hF₀ hd₂ hd₃
    hstart₁ hstart₂ hreg hJ hF hFlim (Top := fun _ => True)
    (fun g g' φ hφ u hu hne => (hd₁ g g' φ hφ u hu hne).imp
      fun _ h => ⟨by linarith [h.1], fun _ => h.1, h.2⟩) hJlim).mono
    fun _ h x y v c hs => h x y v c hs trivial

end FloerTheory.BorderedUniqueness

end
