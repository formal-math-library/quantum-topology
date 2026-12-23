/-
The discs of regular paths near the paths of a long neck.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Bubble.Proofs.LowPersistence
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.NearbyCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NearbyCounts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.SplitPaths
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelGenerators
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses

/-!
# The discs of regular paths near a long neck

The path of a long neck for two circles of the torus that cross twice is not known to be regular:
discs against the direction of the torus are not confined.  Still non-constant discs have positive
index, so the discs of index one between the other corners persist.  Paths near that of the neck
thus have as many of them as the path of the triple between generators with one crossing of the
torus, and none, up to even numbers, between different crossings.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.isPositivePath`: the index is positive.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_count_eq`: the counts of nearby paths.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality FloerNaturality

/-- The paths of the data of two families near a given path. -/
def nearPaths {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j : Fin n} (hij : i ≠ j)
    (P₀ : D.PathOn) :
    Filter (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :=
  𝓝[{P | (Δ.pairData i j hij).IsPath P}] P₀

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.HasSimpleDiscs) {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
  (hρ : ρ ≤ 2 * T.radius) {i j : Fin 3} (hij : i < j)

/-- The generators of the model over selected generators of the triple. -/
def generatorsAbove (V : ∀ i j, Set (D.Generator i j)) (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
    {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) (i j : Fin 3) :
    Set ((modelMultiDiagram D c hc hdis hδ).Generator i j) :=
  {x' | ∃ e, x' ∈ generatorsOver V c hc hdis hδ e i j}

include h hs hT hold hk hρ in
/-- **The index is positive** on the generators over selected ones, for the path of the neck. -/
theorem IsNeckTriple.isPositivePath (hpos : ∀ p q, -1 ≤ T.discIndex i j p q)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) :
    IsPositivePath (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne)
      (generatorsAbove V c hc hdis T.isTorusSystem i j) (J' i j) where
  mem := by
    rintro x' ⟨e, x, hx, hxe⟩ y' ⟨φ'⟩
    obtain ⟨y, q, hq, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y'
    exact ⟨q, y, hV x hx y (hold.nonempty_class hk hij hxe rfl φ'), rfl⟩
  one_le := by
    rintro x' ⟨e, x, hx, hxe⟩ y' ⟨e', y, hy, hye⟩ φ' μ' hμ' u' hu' hne
    exact h.one_le_index hs hT hold hk hρ hij hxe hye hx hy (hpos e e') hμ' hu' hne

variable {N : ℕ} {x y : D.Generator i j}
  {p q : AngleTorus} {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
  (hy : y'.1 = gluePoint (oldMap c) (y.1, newMap c q)) (hxV : x ∈ V i j) (hyV : y ∈ V i j)
  (hpq : 0 ≤ T.discIndex i j p q)
include hold hk hx hy hxV hyV hpq

/-- The discs of index at most one between corners of index at least zero have bounded
multiplicities. -/
theorem MarkedCircles.HasOldDiscs.hasLowDiscBound
    (hN : HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)) :
    HasLowDiscBound (Δ'.pairData i j hij.ne) x' y' (N + b N) := by
  intro P hP φ' μ' hμ' hμ1 u hu z hz a ha
  obtain ⟨g, hg⟩ := exists_isDomain φ'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hle⟩ := hold.exists_class hk hij hN hxV hyV hx hy hμ'
    (by omega) hg hP hu
  have hz' := (Δ'.pairData i j hij.ne).mem_offCurves_of_mem_marked hz
  exact ((hg z hz' a).1 ha).trans_le ((hle z hz').trans_eq (Nat.cast_add _ _).symm)

include h hs hT hρ

/-- **The discs of nearby paths**: between generators with one crossing of the torus they are
counted by those of the triple, and between different crossings they cancel. -/
theorem IsNeckTriple.eventually_count_eq
    (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hpos : ∀ p q, -1 ≤ T.discIndex i j p q)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j),
      ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D → ∀ n,
        (p = q → DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) P x' y' n =
          DiscLevels.count (D.curve i) (D.curve j) a (J i j) x y n) ∧
        (p ≠ q → DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) P x' y' n =
          0) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hJ' : (Δ'.pairData i j hij.ne).IsPath (J' i j) := h.path i j hij
  have : (nearPaths Δ' hij.ne (J' i j)).IsCountablyGenerated :=
    (Δ'.pairData i j hij.ne).isCountablyGenerated_nhdsWithin_isPath hJ'
  have hfin : ∀ a n, (orbits (levelDiscs (J i j) a x y n)).Finite := fun a n => by
    obtain ⟨e⟩ := nonempty_levelDisc_equiv (P := J i j) (a := a) (x := x) (y := y) (n := n)
    have := S.finite_disc hk hN hij hxV hyV
    exact (Finite.of_equiv _ e)
  filter_upwards [(h.isPositivePath hs hT hold hk hρ hij hpos hV).eventually_ncard_eq hJ'
    (l := nearPaths Δ' hij.ne (J' i j)) (F := fun P => P)
    (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin hk (p := 3) (by norm_num)
    ENNReal.ofNat_ne_top (x := x') (y := y') ⟨p, x, hxV, hx⟩
    (hold.hasLowDiscBound hk hij hx hy hxV hyV hpq (hN i j hij) Δ') fun φ' hμ' u' hu' =>
      (h.index_eq_one hs hT hold hk hρ hij hx hy hxV hyV hpq hμ' le_rfl hu'
        (exists_ne_of_index_eq_one hij hμ' hu')).1.2] with P hP a ha hac n
  have hn := levelCount_eq_of_classCount (f := id) (f' := id) (fun Q => classCount_congr
    (D := (modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne) id Q hP) (oldMap c a) n
  exact ⟨fun he => hn.trans (h.count_eq hs hT hold hk hρ hij hx hy hxV hyV ha hac he (hfin a n)),
    fun he => hn.trans (h.count_eq_zero hs hT hold hk hρ hij hx hy hxV hyV ha hac he hpq n)⟩

omit hx hy hxV hyV hpq in
/-- **The discs of nearby paths** between all generators over selected ones. -/
theorem IsNeckTriple.eventually_forall_count_eq
    (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hpos : ∀ p q, -1 ≤ T.discIndex i j p q)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ (p q : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
        (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), 0 ≤ T.discIndex i j p q →
      ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D → ∀ n,
        (p = q → DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) P
            (overGenerator hc hdis T.isTorusSystem x hp)
            (overGenerator hc hdis T.isTorusSystem y hq) n =
          DiscLevels.count (D.curve i) (D.curve j) a (J i j) x y n) ∧
        (p ≠ q → DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) P
            (overGenerator hc hdis T.isTorusSystem x hp)
            (overGenerator hc hdis T.isTorusSystem y hq) n = 0) := by
  have : Finite ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j) :=
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair i j hij.ne).finite_generator
  suffices key : ∀ x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j,
      ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), ∀ x ∈ V i j, ∀ y ∈ V i j,
      ∀ (p q : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
        (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), 0 ≤ T.discIndex i j p q →
      x' = overGenerator hc hdis T.isTorusSystem x hp →
      y' = overGenerator hc hdis T.isTorusSystem y hq →
      ∀ a ∉ (S.coord.coord 0).symm '' closedBall 0 2, a ∉ circleUnion D → ∀ n,
        (p = q → DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) P x' y' n =
          DiscLevels.count (D.curve i) (D.curve j) a (J i j) x y n) ∧
        (p ≠ q → DiscLevels.count ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
            ((modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) P x' y' n =
          0) from
    (eventually_all.2 fun x' => eventually_all.2 (key x')).mono fun P hP x hx y hy p q hp hq hpq =>
      hP _ _ x hx y hy p q hp hq hpq rfl rfl
  intro x' y'
  obtain ⟨x₀, p₀, hp₀, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
  obtain ⟨y₀, q₀, hq₀, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem y'
  by_cases hcase : x₀ ∈ V i j ∧ y₀ ∈ V i j ∧ 0 ≤ T.discIndex i j p₀ q₀
  · filter_upwards [h.eventually_count_eq hs hT hold hk hρ hij (x := x₀) (y := y₀)
      (x' := overGenerator hc hdis T.isTorusSystem x₀ hp₀)
      (y' := overGenerator hc hdis T.isTorusSystem y₀ hq₀) rfl rfl hcase.1 hcase.2.1
      hcase.2.2 hN hpos hV] with P hP
    intro x hx y hy p q hp hq hpq hxe hye
    obtain ⟨rfl, rfl⟩ := overGenerator_inj hc hdis T.isTorusSystem hxe
    obtain ⟨rfl, rfl⟩ := overGenerator_inj hc hdis T.isTorusSystem hye
    exact hP
  · refine Eventually.of_forall fun P x hx y hy p q hp hq hpq hxe hye => absurd ?_ hcase
    obtain ⟨rfl, rfl⟩ := overGenerator_inj hc hdis T.isTorusSystem hxe
    obtain ⟨rfl, rfl⟩ := overGenerator_inj hc hdis T.isTorusSystem hye
    exact ⟨hx, hy, hpq⟩

end FurtherProofs.NeckTriangles

end
