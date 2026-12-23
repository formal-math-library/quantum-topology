/-
The triangles of families near the family of a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChosenCorners.Proofs.NearbyFamilies
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.NearbyDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.SplitNecks
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.TriangleRegular

/-!
# The triangles of families near a long neck

The family of a long neck is regular at the corners of index zero of the torus, where its triangles
are pairs, and the non-constant discs of its paths have positive index.  So for all paths near those
of the neck there are regular families with as many triangles at these corners: the product of the
numbers of triangles of the surface and of the torus.

## Main definitions

* `FurtherProofs.NeckTriangles.MarkedCircles.HasRegularTriangles`: regular triangles of the torus.
* `FurtherProofs.NeckTriangles.flatCorners`: the corners of index zero of the torus.

## Main results

* `FurtherProofs.NeckTriangles.isThinTriangle_of_mem_triangles`,
  `FurtherProofs.NeckTriangles.hasRegularTriangles_thinCircles`: the circles of a thin triple.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_exists_triangleLevelCount_eq`: the families
  near that of a long neck.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace FurtherProofs.FloerNaturality

open FloerAnalysis FurtherTheory.FloerNaturality

/-- The generators of a path with discs of positive index, on two families of a multi-diagram. -/
theorem IsPositivePath.hasPositiveIndexOn {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {hab : a ≠ b}
    {A : Set (D.Generator a b)} {P : D.PathOn} (h : IsPositivePath (D := D.pair a b hab) A P) :
    HasPositiveIndexOn D P A where
  mem_iff {p q} φ := ⟨fun hp => h.mem p hp q ⟨φ⟩, fun hq => by
    obtain ⟨ψ, -⟩ := exists_inverse_class (D.isCurveFamily_curve a) (D.isCurveFamily_curve b)
      (D.transverse a b hab) p.2 q.2 φ
    exact h.mem q hq p ⟨ψ⟩⟩
  one_le {p q} hp φ w hw hne μ hμ := h.one_le p hp q (h.mem p hp q ⟨φ⟩) φ μ hμ w hw hne

end FurtherProofs.FloerNaturality

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality FloerNaturality
  FloerTheory.TorusTwist

/-- Holomorphic triangles of the torus on the three circles have index zero, and are regular.  No
corners have other indices than zero and `-1`. -/
structure MarkedCircles.HasRegularTriangles (T : MarkedCircles) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Prop where
  /-- The indices of the corners. -/
  index_mem : ∀ a b r, T.triangleIndex a b r = 0 ∨ T.triangleIndex a b r = -1
  /-- Triangles have index zero. -/
  index_eq_zero : ∀ a b r, (T.triangles a b r).Nonempty → T.triangleIndex a b r = 0
  /-- They are regular. -/
  isRegularTriangle : ∀ a b r, ∀ e ∈ T.triangles a b r,
    ∀ w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1),
      (∀ z, w z = pointDiffeo.symm (e z)) →
      IsRegularTriangle p (fun _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
        (torus fun _ : Fin 1 => range (T.circle 0)) (torus fun _ : Fin 1 => range (T.circle 1))
        (torus fun _ : Fin 1 => range (T.circle 2)) (pointDiffeo.symm a) (pointDiffeo.symm b)
        (pointDiffeo.symm r) w

/-- The indices of the corners on the circles of a thin triple. -/
theorem triangleIndex_thinCircles_eq {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hq : IsThinMarking h q R) (a b r : AngleTorus) :
    (thinCircles h0 h1 hq).triangleIndex a b r = 0 ∨
      (thinCircles h0 h1 hq).triangleIndex a b r = -1 := by
  unfold thinCircles
  dsimp only
  split_ifs <;> simp

/-- The triangles of the circles of a thin triple are thin. -/
theorem isThinTriangle_of_mem_triangles {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hq : IsThinMarking h q R) {a b r : AngleTorus} {e : C(closedBall (0 : ℂ) 1, AngleTorus)}
    (he : e ∈ (thinCircles h0 h1 hq).triangles a b r) :
    IsThinTriangle h e ∧ a = AngleTorus.proj (-(π / 2 : ℝ)) ∧
      b = AngleTorus.proj (h * Complex.I) ∧ r = AngleTorus.proj 0 := by
  have hthin := (isTriangle_thinCircles_iff h0 h1 hq).1 ⟨⟨a, b, r, by
    rcases triangleIndex_thinCircles_eq h0 h1 hq a b r with h' | h' <;> omega, he.1⟩, he.2⟩
  exact ⟨hthin, (he.1.1 ⟨-Complex.I, by simp⟩ rfl).symm.trans (hthin.1.1 _ rfl),
    (he.1.2.1 ⟨-1, by simp⟩ rfl).symm.trans (hthin.1.2.1 _ rfl),
    (he.1.2.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hthin.1.2.2.1 _ rfl)⟩

/-- **The triangles of the circles of a thin triple** are regular. -/
theorem hasRegularTriangles_thinCircles {h R : ℝ} {q : Fin 3 → ℂ} (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hq : IsThinMarking h q R) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) :
    (thinCircles h0 h1 hq).HasRegularTriangles p := by
  refine ⟨triangleIndex_thinCircles_eq h0 h1 hq, fun a b r ⟨e, he⟩ => ?_, fun a b r e he w hw => ?_⟩
  · obtain ⟨-, rfl, rfl, rfl⟩ := isThinTriangle_of_mem_triangles h0 h1 hq he
    exact (ncard_triangles_thinCircles h0 h1 hq).2
  · obtain ⟨hthin, rfl, rfl, rfl⟩ := isThinTriangle_of_mem_triangles h0 h1 hq he
    exact isRegularTriangle_thinTriangle h0 (h1.trans (by norm_num)) hp hp' hthin hw

/-- A neighbourhood of a path holds the paths of the data near it. -/
theorem eventually_mem_nearPaths {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j : Fin n} (hij : i ≠ j)
    {P₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {U : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (hU : U ∈ 𝓝 P₀) : ∀ᶠ P in nearPaths Δ hij P₀, (Δ.pairData i j hij).IsPath P ∧ P ∈ U :=
  inter_mem (self_mem_nhdsWithin (a := P₀)) (mem_nhdsWithin_of_mem_nhds hU)

/-- What holds for all paths in neighbourhoods of three paths holds for the triples of paths near
them. -/
theorem eventually_nearPaths_of_nhds {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
    {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {F : (Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) → Prop}
    (h : ∃ U : Fin 3 → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)), (∀ k, U k ∈ 𝓝 (J₀ k)) ∧
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k)) →
        (∀ k, J k ∈ U k) → F J) :
    ∀ᶠ P in nearPaths Δ hij (J₀ 0) ×ˢ nearPaths Δ hjl (J₀ 1) ×ˢ nearPaths Δ hil (J₀ 2),
      F ![P.1, P.2.1, P.2.2] := by
  obtain ⟨U, hU, h⟩ := h
  filter_upwards [(eventually_mem_nearPaths Δ hij (hU 0)).prod_mk
    ((eventually_mem_nearPaths Δ hjl (hU 1)).prod_mk (eventually_mem_nearPaths Δ hil (hU 2)))]
    with P hP
  exact h _ (fun k => by fin_cases k; exacts [hP.1.1, hP.2.1.1, hP.2.2.1]) fun k => by
    fin_cases k
    exacts [hP.1.2, hP.2.1.2, hP.2.2.2]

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

/-- The generators over selected ones are glued from them and crossings of the torus. -/
theorem exists_eq_overGenerator_of_mem {i j : Fin 3}
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
    (hx : x' ∈ generatorsAbove V c hc hdis T.isTorusSystem i j) :
    ∃ x ∈ V i j, ∃ (p : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j)),
      x' = overGenerator hc hdis T.isTorusSystem x hp := by
  obtain ⟨p, x, hxV, hxp⟩ := hx
  exact ⟨x, hxV, p, ⟨mem_range_of_gluePoint_mem_torus T.isTorusSystem x.2.1 (hxp ▸ x'.2.1),
    mem_range_of_gluePoint_mem_torus T.isTorusSystem x.2.1 (hxp ▸ x'.2.2)⟩, Subtype.ext hxp⟩

/-- The generators over those of a pair are all when the circles of the torus cross once. -/
theorem bijective_overGenerator {i j : Fin 3} {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p) :
    Function.Bijective fun x : D.Generator i j => overGenerator hc hdis T.isTorusSystem x hp := by
  refine ⟨fun x y h => (overGenerator_inj hc hdis T.isTorusSystem h).1, fun x' => ?_⟩
  obtain ⟨x, r, hr, rfl⟩ := exists_eq_overGenerator hc hdis T.isTorusSystem x'
  obtain rfl := hall r hr
  exact ⟨x, rfl⟩

/-- The corners of the model over selected generators, at crossings of the torus of index zero. -/
def flatCorners (V : ∀ i j, Set (D.Generator i j)) (c : BoundaryCoordinates D.Surface 1)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (T : MarkedCircles) :
    Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1 ×
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2 ×
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2) :=
  {g | ∃ x ∈ V 0 1, ∃ y ∈ V 1 2, ∃ v ∈ V 0 2, ∃ (p q r : AngleTorus)
    (hp : p ∈ range (T.circle 0) ∩ range (T.circle 1))
    (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
    (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)), T.triangleIndex p q r = 0 ∧
    g = (overGenerator hc hdis T.isTorusSystem x hp, overGenerator hc hdis T.isTorusSystem y hq,
      overGenerator hc hdis T.isTorusSystem v hr)}

/-- They are over selected generators. -/
theorem flatCorners_subset : flatCorners V c hc hdis T ⊆
    generatorsAbove V c hc hdis T.isTorusSystem 0 1 ×ˢ
      generatorsAbove V c hc hdis T.isTorusSystem 1 2 ×ˢ
      generatorsAbove V c hc hdis T.isTorusSystem 0 2 := by
  rintro _ ⟨x, hx, y, hy, v, hv, p, q, r, hp, hq, hr, -, rfl⟩
  exact ⟨⟨p, x, hx, rfl⟩, ⟨q, y, hy, rfl⟩, r, v, hv, rfl⟩

/-- **Classes of index zero at these corners** have bounded multiplicities when none is negative. -/
theorem MarkedCircles.HasOldTriangles.multiplicity_le {b : ℕ → ℕ} (hold : T.HasOldTriangles b)
    (hk : D.k = 1) (Δ : MultiAnalyticData D) {N : ℕ} (hN : HasLowTriangleBound D V N)
    (Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem))
    {g : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1 ×
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2 ×
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (hg : g ∈ flatCorners V c hc hdis T)
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass g.1 g.2.1 g.2.2}
    (hψ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' 0)
    (h0 : ∀ z ∈ Δ'.marked, ∀ k, IsTriangleMultiplicity z ψ' k → 0 ≤ k)
    {z : (modelMultiDiagram D c hc hdis T.isTorusSystem).Surface} (hz : z ∈ Δ'.marked) {k : ℤ}
    (hk' : IsTriangleMultiplicity z ψ' k) :
    k ≤ ((N + b N : ℕ) : ℤ) := by
  obtain ⟨x, hx, y, hy, v, hv, p, q, r, hp, hq, hr, hpqr, rfl⟩ := hg
  obtain ⟨g, hg⟩ := HS.exists_isTriangleMultiplicities ψ'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hgle⟩ := hold.exists_class_of_nonneg hk hN Δ hx hy hv rfl
    rfl rfl hψ' hpqr.ge hg fun a ha => by
      obtain ⟨w, hw, hwa⟩ := Δ'.meetsEveryRegion a ha
      have hoff := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle
        (Δ'.marked_finite_and_off.2 w hw)
      rw [← eq_of_mem_connectedComponentIn (D := modelMultiDiagram D c hc hdis T.isTorusSystem) hg
        hwa]
      exact h0 w hw _ (hg w (hoff 0) (hoff 1) (hoff 2))
  have hzc := Δ'.marked_finite_and_off.2 z hz
  have hoff := (modelMultiDiagram D c hc hdis T.isTorusSystem).notMem_circle hzc
  rw [isTriangleMultiplicity_unique (fun k => ⟨hoff 0 k, hoff 1 k, hoff 2 k⟩) hk'
    (hg z (hoff 0) (hoff 1) (hoff 2))]
  exact_mod_cast hgle z hzc

variable (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.HasSimpleDiscs) [Fact (1 ≤ (3 : ℝ≥0∞))] (hR : T.HasRegularTriangles 3)
  (hcross : ∀ i, range (T.circle i) ⊆ crossNbhd 1) {b b' : ℕ → ℕ} (hold : T.HasOldTriangles b)
  (hold' : T.HasOldDiscs b') (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : HasLowTriangleBound D V N) (hpos : ∀ i j p q, -1 ≤ T.discIndex i j p q)
  (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)

section Triangles

include h hs hR hcross hold hk hρ

/-- **The triangles of a long neck** have no negative index. -/
theorem IsNeckTriple.zero_le_triangleIndex
    {x' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1}
    (hx' : x' ∈ generatorsAbove V c hc hdis T.isTorusSystem 0 1)
    {y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2}
    (hy' : y' ∈ generatorsAbove V c hc hdis T.isTorusSystem 1 2)
    {v' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (hv' : v' ∈ generatorsAbove V c hc hdis T.isTorusSystem 0 2)
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass x' y' v'}
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu' : u' ∈ triangleModuli 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) K'
      ψ') {μ' : ℤ}
    (hμ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' μ') : 0 ≤ μ' := by
  obtain ⟨x, hx, p, hp, rfl⟩ := exists_eq_overGenerator_of_mem hx'
  obtain ⟨y, hy, q, hq, rfl⟩ := exists_eq_overGenerator_of_mem hy'
  obtain ⟨v, hv, r, hr, rfl⟩ := exists_eq_overGenerator_of_mem hv'
  by_contra! hlt
  have hpqr := hR.index_mem p q r
  obtain ⟨he, u, e, ψ, -, -, -, hue⟩ := h.exists_pair hold hk rfl rfl rfl hs hx hy hv hρ.le
    (hcross 0 hp.1) (hcross 1 hq.1) (hcross 0 hr.1) (by omega) hμ' (by omega) hu'
  have := hR.index_eq_zero p q r ⟨e, hue⟩
  omega

/-- **The triangles of a long neck** of index zero are regular at the corners of index zero of the
torus. -/
theorem IsNeckTriple.isRegularTriangle_of_mem_flatCorners
    {g : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1 ×
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2 ×
      (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2}
    (hg : g ∈ flatCorners V c hc hdis T)
    {ψ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).TriClass g.1 g.2.1 g.2.2}
    (hψ' : IsTriangleIndex (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) ψ' 0)
    {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (hu' : u' ∈ triangleModuli 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ) K'
      ψ') :
    IsRegularTriangle 3 K' (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1))
      (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)) g.1.1 g.2.1.1
      g.2.2.1 u' := by
  obtain ⟨x, hx, y, hy, v, hv, p, q, r, hp, hq, hr, hpqr, rfl⟩ := hg
  obtain ⟨-, u, e, ψ, hue, -, hu, he⟩ := h.exists_pair hold hk rfl rfl rfl hs hx hy hv hρ.le
    (hcross 0 hp.1) (hcross 1 hq.1) (hcross 0 hr.1) hpqr.le hψ' hpqr.ge hu'
  have key := h.isRegularTriangle_pair hue hρ (by norm_num) ENNReal.ofNat_ne_top
    ⟨⟨p, q, r, hpqr.le, he.1⟩, he.2⟩ (S.regular_family.1 _ _ _ ψ u hu)
    (w := ⟨fun z => pointDiffeo.symm (e z), pointDiffeo.symm.continuous.comp e.continuous⟩)
    (fun _ => rfl) (hR.isRegularTriangle p q r e he _ fun _ => rfl)
  rw [(h.apply_of_mem_torus x.2.1 (hcross 0 hp.1)).2, (h.apply_of_mem_torus y.2.1
    (hcross 1 hq.1)).2, (h.apply_of_mem_torus v.2.1 (hcross 0 hr.1)).2] at key
  exact key

end Triangles

include h hs hd hT hR hcross hold hold' hk hρ hN hpos hV

/-- **Families near that of a long neck**: for all paths near those of the neck every generic
property holds for a family whose triangles at the corners of index zero of the torus are counted by
those of the surface and of the torus. -/
theorem IsNeckTriple.eventually_exists_triangleLevelCount_eq :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      ∀ Q, HoldsForGenericTriangleFamily
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2) Δ'.marked
            Δ'.nearDiagonal Δ'.metric P.1 P.2.1 P.2.2 Q →
          ∃ L, Q L ∧ ∀ x ∈ V 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, ∀ (p q r : AngleTorus)
            (hp : p ∈ range (T.circle 0) ∩ range (T.circle 1))
            (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
            (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2)), T.triangleIndex p q r = 0 →
            ∀ (m : Fin D.k) (n : ℤ),
              triangleLevelCount (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
                  (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
                  (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
                  ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) L
                  (overGenerator hc hdis T.isTorusSystem x hp).1
                  (overGenerator hc hdis T.isTorusSystem y hq).1
                  (overGenerator hc hdis T.isTorusSystem v hr).1 n =
                triangleLevelCount (range ∘ D.curve 0) (range ∘ D.curve 1) (range ∘ D.curve 2)
                  (D.w m) K x.1 y.1 v.1 n * (T.triangles p q r).ncard := by
  have : Subsingleton (Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).k) :=
    (congrArg (fun k => Subsingleton (Fin k)) hk).mpr inferInstance
  obtain ⟨τ, hτ, hfam⟩ := h.family
  have hA := fun (i j : Fin 3) (hij : i < j) => IsPositivePath.hasPositiveIndexOn
    (h.isPositivePath hd hT hold' hk hρ.le hij (hpos i j) (hV i j hij))
  filter_upwards [eventually_nearPaths_of_nhds Δ' (by decide) (by decide) (by decide)
    (FloerNaturality.exists_nhds_generic_triangleLevelCount_eq Δ' (i := 0) (j := 1) (l := 2)
      (by decide) (by decide) (by decide) (J₀ := ![J' 0 1, J' 1 2, J' 0 2])
      (fun k => by fin_cases k <;> exact h.path _ _ (by decide)) (Fin.cast hk.symm 0) (p := 3)
      (by norm_num) ENNReal.ofNat_ne_top (hA 0 1 (by decide)) (hA 1 2 (by decide))
      (hA 0 2 (by decide)) hfam
      (fun _ hx _ hy _ hv _ _ hu _ => h.zero_le_triangleIndex hs hR hcross hold hk hρ hx hy hv hu)
      flatCorners_subset
      (fun _ hg _ hψ _ => h.isRegularTriangle_of_mem_flatCorners hs hR hcross hold hk hρ hg hψ)
      (fun _ hg _ hψ ⟨_, _, _, _, _, hL, hne⟩ _ hz _ => hold.multiplicity_le hk Δ hN Δ' hg hψ
        (Δ'.multiplicity_nonneg_of_trianglePoint hL _ hne.to_subtype) hz) hτ)] with P hP Q hQ
  obtain ⟨L, hL, hcount⟩ := hP Q hQ
  refine ⟨L, hL, fun x hx y hy v hv p q r hp hq hr hpqr m n => ?_⟩
  exact (hcount _ ⟨x, hx, y, hy, v, hv, p, q, r, hp, hq, hr, hpqr, rfl⟩ _ n).trans
    (h.triangleLevelCount_eq hold hk rfl rfl rfl hs hx hy hv hρ.le (hcross 0 hp.1) (hcross 1 hq.1)
      (hcross 0 hr.1) hpqr m)

end FurtherProofs.NeckTriangles

end
