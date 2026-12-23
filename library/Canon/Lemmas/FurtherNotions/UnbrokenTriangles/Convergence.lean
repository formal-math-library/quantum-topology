/-
Holomorphic triangles from which no disc can split off converge.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PersistenceRegularity
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleMultiplicity
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConvergingEnergy

/-!
# Triangles that do not break

Let `P` be a set of points off three families of circles that meets every region of each two of
them.  A non-constant holomorphic disc of two of the families has no negative multiplicity and a
positive one at a point of `P`, whatever the path of nearly symmetric structures.  So no disc splits
off from triangles in a class whose multiplicities at `P` are zero: along converging families of
structures over the triangle, whose paths at the vertices may vary, such triangles have a convergent
subsequence.

## Main definitions and results

* `FurtherNotions.UnbrokenTriangles.SeesDiscs`: such points.
* `FurtherNotions.UnbrokenTriangles.exists_pos_multiplicity`: discs are seen at `P`.
* `FurtherNotions.UnbrokenTriangles.exists_subseq_tendsto`: the convergence.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

open FamilySpace (Family)

/-- The points of `P` *see the discs* of three families of circles: they lie off the circles,
contain the basepoints and meet every region of each two of the families. -/
structure SeesDiscs {N : ℕ} (D : MultiDiagram N) (i j l : Fin N) (P : Set D.Surface) : Prop where
  /-- The basepoints are among them. -/
  range_subset : range D.w ⊆ P
  /-- They lie off the circles. -/
  notMem : ∀ s ∈ P, s ∉ ⋃ a, familySet D.curve a
  /-- They meet every region of the first two families. -/
  first : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) P
  /-- They meet every region of the last two. -/
  second : MeetsEveryRegion (range ∘ D.curve j) (range ∘ D.curve l) P
  /-- They meet every region of the first and the last. -/
  third : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve l) P

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}

include Δ in
/-- **Discs are seen at points that meet every region.**  A non-constant holomorphic disc of two
families of circles has a positive multiplicity at one of the points. -/
theorem exists_pos_multiplicity (hij : i ≠ j)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    {P : Set D.Surface} (hP : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) P)
    {p p' : D.Generator i j} {e : D.DiscClass p p'}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1 p'.1 e) (hne : ∃ z z', w z ≠ w z') :
    ∃ s ∈ P, ∃ n, 0 < n ∧ HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i)
      (range ∘ D.curve j) s e n := by
  by_contra hno
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have hc : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  obtain ⟨J₁, hJ₁⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨C, hC⟩ := exists_energy_le_mul (a := range ∘ D.curve i) (b := range ∘ D.curve j) G
    (hc i) (hc j)
    (isChartNull_iUnion fun k => (isChartNull_range (D.curve_isSmoothEmbedding i k).contMDiff).union
      (isChartNull_range (D.curve_isSmoothEmbedding j k).contMDiff))
    (Δ.pairData i j hij).meetsEveryRegion (hJ₁ i j).1.2.2 hJ
  obtain ⟨hs, he⟩ := isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath (Δ.pairData i j hij) hJ
    (x := p) (y := p') hw.2.1 hw.2.2.2
  have hle : ∀ z ∈ Δ.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) z e n → n ≤ ((0 : ℕ) : ℤ) := fun z hz n hn =>
    hasClassMultiplicity_le (hc i) (hc j) hP
      (fun q hq m hm => not_lt.1 fun hm0 => hno ⟨q, hq, m, hm0, hm⟩)
      (disjoint_left.1 (hJ₁ i j).1.2.1 hz) hn
  have hconst := eq_of_mem_moduliSpace_of_energy_eq_zero G hw
    (le_antisymm ((hC p.1 p'.1 e w hw (EN.energy_ball_ne_top hs he) 0 hle).trans (by simp)) zero_le)
  obtain ⟨z, z', hz⟩ := hne
  exact hz ((hconst z).trans (hconst z').symm)

include Δ in
/-- The multiplicities of a non-constant holomorphic disc at points that meet every region and lie
off the circles are not negative, and one is positive. -/
theorem exists_multiplicities (hij : i ≠ j)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J)
    {P : Set D.Surface} (hP : MeetsEveryRegion (range ∘ D.curve i) (range ∘ D.curve j) P)
    (hoff : ∀ s ∈ P, s ∉ ⋃ a, familySet D.curve a) {p p' : D.Generator i j} {e : D.DiscClass p p'}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) p.1 p'.1 e) (hne : ∃ z z', w z ≠ w z') :
    ∃ k : D.Surface → ℤ, (∀ s ∈ P, 0 ≤ k s ∧ HasClassMultiplicity SymmetricProductSpace.mk
      (range ∘ D.curve i) (range ∘ D.curve j) s e (k s)) ∧ ∃ s ∈ P, 0 < k s := by
  have hc : ∀ a k, IsClosed ((range ∘ D.curve a) k) := fun a k =>
    (isCompact_range ((D.isCurveFamily_curve a).continuous k)).isClosed
  obtain ⟨J₁, hJ₁⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, hV, -, hBV, -⟩ := (hJ₁ i j).1
  choose! k hk using fun s (hs : s ∈ P) => CLS.exists_hasClassMultiplicity
    (D.notMem_circle (hoff s hs) i) (D.notMem_circle (hoff s hs) j) e
  obtain ⟨s, hs, n, hn, hsn⟩ := exists_pos_multiplicity Δ hij hJ hP hw hne
  refine ⟨k, fun s hs => ⟨hasClassMultiplicity_nonneg (hc i) (hc j)
    (Δ.pairData i j hij).meetsEveryRegion hV hBV hJ.2.1 hw ?_ (hk s hs), hk s hs⟩, s, hs,
    (DiagramClasses.hasClassMultiplicity_unique (D.notMem_circle (hoff s hs) i)
      (D.notMem_circle (hoff s hs) j) (hk s hs) hsn).symm ▸ hn⟩
  simp only [mem_iUnion, mem_union, not_exists, not_or]
  exact fun k => ⟨D.notMem_circle (hoff s hs) i k, D.notMem_circle (hoff s hs) j k⟩

include Δ in
/-- **Triangles from which no disc can split off converge.**  Triangles of a class of multiplicity
zero at `P`, holomorphic for families over the triangle that converge, have a subsequence that
converges to a triangle of the class for the limit.  The paths at the vertices may vary. -/
theorem exists_subseq_tendsto (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface}
    (hP : SeesDiscs D i j l P) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {k : D.TriClass x y v} (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0) {T : ℝ}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ n m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n m))
    (hJ' : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J' m))
    {K : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (K n))
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J' 0) (J' 1) (J' 2) T K')
    (hlim : Tendsto K atTop (𝓝 K'))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k,
      Tendsto (u ∘ φ) atTop (𝓝 U) := by
  obtain ⟨hw, hoff, h₁, h₂, h₃⟩ := hP
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
    (E := Fin D.d → ℂ)
  have huniq : ∀ {p q m} {e : D.TriClass (i := i) (j := j) (l := l) p q m} {s}, s ∈ P →
      ∀ {a b : ℤ}, IsTriangleMultiplicity s e a → IsTriangleMultiplicity s e b → a = b :=
    fun hs _ _ ha hb => (existsUnique_isTriangleMultiplicity (D.notMem_circle (hoff _ hs) i)
      (D.notMem_circle (hoff _ hs) j) (D.notMem_circle (hoff _ hs) l) _).unique ha hb
  have hfree : IsWFreeTriangle D.w k := fun m a =>
    ⟨fun h => huniq (hw ⟨m, rfl⟩) h (hk _ (hw ⟨m, rfl⟩)), fun h => h ▸ hk _ (hw ⟨m, rfl⟩)⟩
  obtain ⟨A, hA⟩ := FurtherProofs.FloerNaturality.exists_energy_bound_class_of_tendsto Δ G hij
    hjl hil (fun n => hJ n 0) (fun n => hJ n 1) (fun n => hJ n 2) (hJ' 0) (hJ' 1) (hJ' 2) hK hK'
    hlim k
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', c₁, c₂, c₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil hK hK' hlim G
    (fun n => hJ n 0) (fun n => hJ n 1) (fun n => hJ n 2) (hJ' 0) (hJ' 1) (hJ' 2) hu
    (fun _ => hfree) he fun n => hA n _ (hu n)
  obtain ⟨φ, x', y', v', c₀, U, hφ, hU, hR⟩ := D.exists_subseq_breaking_of_charts hij hjl hil hu
    (fun z hz => (hK'.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
    (hJ' 0).1 (hJ' 1).1 (hJ' 2).1 he c₁ c₂ c₃
  -- a splice keeps the multiplicities at `P` non-negative and makes one of them positive
  set R : Bool → ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l),
      D.TriClass p q m → Prop := fun b p q m e =>
    (∀ s ∈ P, ∀ a, IsTriangleMultiplicity s e a → 0 ≤ a) ∧
      (b = true → ∃ s ∈ P, ∀ a, IsTriangleMultiplicity s e a → 0 < a) ∧
      (b = false → U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' e)
  have hstep : ∀ {b} {p q m} {e : D.TriClass (i := i) (j := j) (l := l) p q m} {p' q' m'}
      {e' : D.TriClass (i := i) (j := j) (l := l) p' q' m'} {k : D.Surface → ℤ},
      (∀ s ∈ P, 0 ≤ k s) → (∃ s ∈ P, 0 < k s) →
      (∀ s ∈ P, ∀ a, IsTriangleMultiplicity s e' a → IsTriangleMultiplicity s e (k s + a)) →
      R b p' q' m' e' → R true p q m e := by
    intro b p q m e p' q' m' e' k hk0 ⟨s, hs, hks⟩ hsplice hR'
    have hex := fun {s} (hs : s ∈ P) => exists_isTriangleMultiplicity
      (D.notMem_circle (hoff s hs) i) (D.notMem_circle (hoff s hs) j)
      (D.notMem_circle (hoff s hs) l) e'
    refine ⟨fun s hs a ha => ?_, fun _ => ⟨s, hs, fun a ha => ?_⟩, fun h => absurd h (by simp)⟩
    · obtain ⟨a', ha'⟩ := hex hs
      rw [huniq hs ha (hsplice s hs a' ha')]
      linarith [hR'.1 s hs a' ha', hk0 s hs]
    · obtain ⟨a', ha'⟩ := hex hs
      rw [huniq hs ha (hsplice s hs a' ha')]
      linarith [hR'.1 s hs a' ha']
  obtain ⟨b, e₁, he₁, hev, htend⟩ := hR R
    ⟨fun s hs a ha => (Δ.multiplicity_nonneg_of_triangle hK' hU (hoff s hs) ha).1,
      fun h => absurd h (by simp), fun _ => hU⟩
    (fun b p p' q m d e ⟨w, hw', z, hz⟩ hR' => by
      obtain ⟨k, hk0, hk⟩ := exists_multiplicities Δ hij (hJ' 0) h₁ hoff hw'
        ⟨z, ⟨I, by simp⟩, fun h => hz (h.trans (hw'.2.1.2.1 _ rfl))⟩
      exact hstep (fun s hs => (hk0 s hs).1) hk (fun s hs a ha => isTriangleMultiplicity_spliceFirst
        (D.notMem_circle (hoff s hs) i) (D.notMem_circle (hoff s hs) j)
        (D.notMem_circle (hoff s hs) l) (hk0 s hs).2 ha) hR')
    (fun b p q q' m d e ⟨w, hw', z, hz⟩ hR' => by
      obtain ⟨k, hk0, hk⟩ := exists_multiplicities Δ hjl (hJ' 1) h₂ hoff hw'
        ⟨z, ⟨I, by simp⟩, fun h => hz (h.trans (hw'.2.1.2.1 _ rfl))⟩
      exact hstep (fun s hs => (hk0 s hs).1) hk (fun s hs a ha =>
        isTriangleMultiplicity_spliceSecond (D.notMem_circle (hoff s hs) i)
          (D.notMem_circle (hoff s hs) j) (D.notMem_circle (hoff s hs) l) (hk0 s hs).2 ha) hR')
    (fun b p q m m' d e ⟨w, hw', z, hz⟩ hR' => by
      obtain ⟨k, hk0, hk⟩ := exists_multiplicities Δ hil (hJ' 2) h₃ hoff hw'
        ⟨z, ⟨-I, by simp⟩, fun h => hz (h.trans (hw'.2.1.1 _ rfl))⟩
      exact hstep (fun s hs => (hk0 s hs).1) hk (fun s hs a ha =>
        add_comm a (k s) ▸ isTriangleMultiplicity_spliceThird (D.notMem_circle (hoff s hs) i)
          (D.notMem_circle (hoff s hs) j) (D.notMem_circle (hoff s hs) l) ha (hk0 s hs).2) hR')
  obtain ⟨n, hn⟩ := hev.exists
  subst hn
  have hb : b = false := by
    by_contra hb
    obtain ⟨s, hs, hpos⟩ := he₁.2.1 (by simpa using hb)
    exact lt_irrefl 0 (hpos 0 (hk s hs))
  exact ⟨φ, hφ, U, he₁.2.2 hb, htend hb⟩

end FurtherNotions.UnbrokenTriangles

end
