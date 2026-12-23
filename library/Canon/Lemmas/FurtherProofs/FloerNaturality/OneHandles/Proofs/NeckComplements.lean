/-
The two-handle that a three-handle cancels, near a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.Complements
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckCancellation
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckProducts
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.TurnedCounts

/-!
# Two-handles that three-handles cancel, near a long neck

Stabilise a triple with the circles of a thin triple, near a long neck, and change the third family
to the first one.  The circles of the second and the first family cross twice on the torus, so the
complex of these families is made of two copies of the old one, and the map of the change is that of
the old triple in the quotient, at the upper crossing.  When the old families are related, it is an
equivalence to the quotient.  The action of a loop across the neck carries the subcomplex to the
quotient, and so it sees what the image of the map leaves out.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_exists_lastFamily`: regular families with
  the triangles of the old triple at the upper crossing.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_exists_isUpperMap`: the map to the
  quotient.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_isComplement`: the image of the map
  complements the action of the loop.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherTheory.RibbonMaps
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FloerTheory.TriangleEdges (cornerSum)
open scoped NNReal ENNReal Real

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- A map has an inverse up to homotopy when its composite with another such map has one. -/
theorem HasHomotopyInverse.of_comp {R M M' N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R M'] [AddCommGroup N] [Module R N] {U δ : Module.End R M}
    {U' δ' : Module.End R M'} {V ε : Module.End R N} {φ : M →ₗ[R] M'} {ω : N →ₗ[R] M}
    (hφ : IsEquivariantChainMap U δ U' δ' φ) (hω : HasHomotopyInverse V ε U δ ω)
    (h : HasHomotopyInverse V ε U' δ' (φ ∘ₗ ω)) : HasHomotopyInverse U δ U' δ' φ := by
  obtain ⟨k, hω, hk, h₁, h₂⟩ := hω
  obtain ⟨χ, -, hχ, h₃, h₄⟩ := h
  refine ⟨ω ∘ₗ χ, hφ, hω.comp hχ, ?_, h₄⟩
  have e₁ := (h₂.symm.comp_left hφ).comp_left (hω.comp hχ)
  have e₂ := (h₃.comp_right hk).comp_left hω
  simp only [LinearMap.comp_assoc, LinearMap.comp_id, LinearMap.id_comp] at e₁ e₂ ⊢
  exact e₁.trans (e₂.trans h₂)

section Levels

variable {R A A' B B' C C' : Type*} [CommRing R] {L : Set ℤ} {ι : A → A'} {ν : C → C'}

/-- Coefficients of a chain in the corner over another one. -/
theorem cornerSum_chainsOn {c : A → B → C → ℤ → R} {c' : A' → B' → C' → ℤ → R} {β : B → B'}
    (h : ∀ x y v n, c' (ι x) (β y) (ν v) n = c x y v n) (u : B × ↥(Iic (0 : ℤ)) →₀ R) (x : A)
    (v : C) (n : ℤ) :
    cornerSum c' (chainsOn R (Iic 0) β u) (ι x) (ν v) n = cornerSum c u x v n :=
  (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
    (Finsupp.sum_congr fun q _ => congrArg (u q * ·) (h x q.1 v _))

/-- The part of a map between some of the generators. -/
theorem partOn_comp_levelMap_comp {c : A → C → ℤ → R} {c' : A' → C' → ℤ → R} [Finite C']
    (hs : IsSummable c' L) (hν : Injective ν) (h : ∀ x v n, c' (ι x) (ν v) n = c x v n) :
    partOn R L hν ∘ₗ (levelMap c' L ∘ₗ chainsOn R L ι) = levelMap c L := by
  have : Finite C := Finite.of_injective ν hν
  have hs' : IsSummable c L := fun x v i hi => by simpa only [h] using hs (ι x) (ν v) i hi
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, j⟩ => ?_
  have e : chainsOn R L ι (Finsupp.single (x, i) r) = Finsupp.single (ι x, i) r :=
    Finsupp.mapDomain_single
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  refine (levelMap_single_apply hs (ι x) i r (ν y) j).trans ?_
  rw [h]
  exact (levelMap_single_apply hs' x i r y j).symm

end Levels

/-- The torsion generators of the model for the families in the other order. -/
theorem areAbove_torsionGenerators_reverse {D : MultiDiagram 3} {T : MarkedCircles}
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {i j : Fin 3} (hij : i ≠ j)
    {m : Fin D.k} (h : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m i j)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j)) :
    AreAbove hc hdis T.isTorusSystem (torsionGenerators D m j i)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m j i) := fun x p hp =>
  (swapGenerator_mem_torsionGenerators_iff (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
    hij (x := overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm)).trans
    ((h (swapGenerator x) p hp.symm).trans (swapGenerator_mem_torsionGenerators_iff m hij.symm))

/-- The part of a product with a chain over one of torsion generators. -/
theorem partOn_comp_levelMap_torsionPart {D : MultiDiagram 3} {T : MarkedCircles}
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {i j : Fin 3} {m : Fin D.k}
    (hS : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m i j)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j)) {p : AngleTorus}
    (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hθ : ofBlock _ _ (torsionPart m θ) = θ)
    {A A' C C' : Type*} [Finite C'] {ι : A → A'} {ν : C → C'} (hν : Injective ν)
    {a : A → torsionGenerators D m i j → C → ℤ → ZMod 2}
    {a' : A' → torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j → C' → ℤ →
      ZMod 2} (h : ∀ y x v n, a' (ι y) (hS.lift hp x) (ν v) n = a y x v n) {f : Flavour}
    (hf : HasProductFlavour f a') :
    partOn (ZMod 2) f.levels hν ∘ₗ (levelMap (cornerSum a'
      (torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
        (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp) θ)))
          f.levels ∘ₗ chainsOn (ZMod 2) f.levels ι) =
      levelMap (cornerSum a (torsionPart m θ)) f.levels := by
  rw [torsionPart_chainsOn hS hp hθ]
  exact partOn_comp_levelMap_comp (hf.cornerSum _).isSummable hν fun x v n =>
    cornerSum_chainsOn h _ x v n

end FloerNaturality

namespace NeckTriangles

open FloerNaturality

section Maps

variable {D : MultiDiagram 3} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {m : Fin D.k}
  {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
  {S : TripleSetup Δ J K (torsionGenerators D m) T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : HasLowTriangleBound D (torsionGenerators D m) N)
  (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m i j) N)
  [Fact (1 ≤ (3 : ℝ≥0∞))] {θ : D.Generator 2 0 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve 2) (range ∘ D.curve 0) (D.w m) (fun s => J 0 2 (1 - s)) θ)
  {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
  (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))

include h hs hd hT hk hρ hN hN' hθ

/-- **Regular families near a long neck**: for regular paths near those of the neck there are a
regular path at the last vertex, with the top generator over a given one, and a family with the
triangles of the triple at the upper crossing. -/
theorem IsNeckTriple.eventually_exists_lastFamily :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 1 2 (by decide) P.2 →
      ∃ Q L, Δ'.IsRegularPath 3 0 2 (by decide) Q ∧
        IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) (fun s => Q (1 - s))
          (chainsOn (ZMod 2) (Iic 0)
            (fun x => overGenerator hc hdis T.isTorusSystem x hr.symm) θ) ∧
        Δ'.IsRegularFamily 3 (trianglePaths 0 2 P.1 P.2 Q) 0 1 2 L ∧
        ∀ x ∈ torsionGenerators D m 0 1, ∀ y ∈ torsionGenerators D m 1 2,
          ∀ v ∈ torsionGenerators D m 0 2, ∀ n,
            triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
              (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
              (overGenerator hc hdis T.isTorusSystem y hq)
              (overGenerator hc hdis T.isTorusSystem v hr) n = triangles m K x y v n := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨τ, hτ⟩ := hT.exists_degree (i := 0) (j := 2) (by decide)
  obtain ⟨hcard, hpqr⟩ := hT.triangles_eq hq hr
  have hV := fun i j (hij : i < j) x (hx : x ∈ torsionGenerators D m i j) y hxy =>
    (isClassClosed_torsionGenerators m hij.ne x y hxy).1 hx
  have h₁ := h.eventually_exists_triangleLevelCount_eq hs hd hT.hasSimpleDiscs
    hT.hasRegularTriangles hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN
    hT.neg_one_le_discIndex hV
  have h₂ := eventually_hasCountsAbove (i := 0) (j := 2) h hd hT.hasSimpleDiscs hT.hasOldDiscs hk
    hρ.le (by decide) hN' (hT.neg_one_le_discIndex 0 2) (hV 0 2 (by decide)) m
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 h₁
  obtain ⟨E₁, hE₁, E₂, hE₂, hEE⟩ := eventually_prod_iff.1 hE
  obtain ⟨Q, hQ, hQE, hQc⟩ := ((frequently_isRegularPath Δ' h02
    (h.path 0 2 (by decide))).and_eventually (hE₂.and h₂)).exists
  filter_upwards [hA.prod_mk hE₁] with P hP hP₁ hP₂
  obtain ⟨L, hL, hcount⟩ := hAE hP.1 (hEE hP.2 hQE) _
    (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
      (J := trianglePaths 0 2 P.1 P.2 Q) (by decide) (by decide) h02 (by norm_num)
      ENNReal.ofNat_ne_top hP₁.path hP₂.path hQ.path)
  refine ⟨Q, L, hQ, hQc.isTopGenerator_reverse hT.hasOldDiscs hk (by decide) hτ hr
      (fun s hs => hT.crossing_eq h02 hs hr) hθ, hL, fun x hx y hy v hv n => ?_⟩
  refine (hcount x hx y hy v hv _ q r hT.crossing_mem hq hr hpqr m n).trans ?_
  rw [hcard, Nat.cast_one, mul_one]

variable {f : Flavour}
include hr

/-- **The part at the upper crossing** of a change of the upper circles near a long neck is a change
of the upper circles of the triple. -/
theorem IsNeckTriple.eventually_exists_isUpperMap
    (H : IsProductSetting D m f .minus f (torsionGenerators D m 1 2) (torsionGenerators D m 2 0)
      (torsionGenerators D m 1 0))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m f .minus f
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 0))
    (h₁ : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m 1 2)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2))
    (h₃ : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m 1 0)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 0))
    (hinj : Injective (h₃.lift hT.crossing_mem.symm)) :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 1 2 (by decide) P.2 →
      ∃ φ, IsUpperMap Δ' m f H.ne.2.1 P.2 (fun s => P.1 (1 - s)) φ ∧
        IsUpperMap Δ m f H.ne.2.1 (J 1 2) (fun s => J 0 1 (1 - s))
          (partOn (ZMod 2) f.levels hinj ∘ₗ (φ ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq))) := by
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hS := areAbove_torsionGenerators_reverse h02 (areAbove_torsionGenerators (hc := hc)
    (hdis := hdis) (m := m) hT.hasOldDiscs hk (by decide)
      (hT.exists_degree (i := 0) (j := 2) (by decide)).choose_spec)
  filter_upwards [h.eventually_exists_lastFamily hs hd hT hk hρ hN hN' hθ hq hr] with P hP hP₁ hP₂
  obtain ⟨Q, L, hQ, hθ', hL, hcount⟩ := hP hP₁ hP₂
  have hm := fun {a b : Fin 3} (hab : a ≠ b) (x : D.Generator a b) =>
    (swapGenerator_mem_torsionGenerators_iff m hab (x := x)).2
  have hφ' := isUpperMap_turned_twice H' (J := trianglePaths 0 2 P.1 P.2 Q) hP₂ hQ hP₁ hL hθ'
  refine ⟨_, hφ', ?_⟩
  have : Finite ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0) :=
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 1 0 (by decide)).finite_generator
  have e := partOn_comp_levelMap_torsionPart hS hr.symm (ofBlock_torsionPart h02.symm hθ) hinj
    (ι := h₁.lift hq) (a := fun (x : torsionGenerators D m 1 2) (y : torsionGenerators D m 2 0)
      (v : torsionGenerators D m 1 0) => triangles m K (swapGenerator v.1) x.1 (swapGenerator y.1))
    (a' := fun (x : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2)
      (y : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0)
      (v : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 0) =>
        triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L (swapGenerator v.1) x.1
          (swapGenerator y.1))
    (fun x y v n => hcount _ (hm (by decide) _ v.2) _ x.2 _ (hm (by decide) _ y.2) n)
    ((isTriangleCount_turned_twice H' (J := trianglePaths 0 2 P.1 P.2 Q) hP₂ hQ hP₁
      hL).hasProductFlavour H')
  exact e ▸ isUpperMap_turned_twice H (S.regular_path 1 2 (by decide))
    (S.regular_path 0 2 (by decide)) (S.regular_path 0 1 (by decide)) S.regular_family hθ

end Maps

section Cancelling

variable {η R : ℝ} {z : Fin 3 → ℂ} {h0 : 0 < η} {h1 : η ≤ 1 / 8} {hz : IsThinMarking η z R}
  {D : MultiDiagram 3} {m : Fin D.k} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {c : BoundaryCoordinates D.Surface 1}
  {S : TripleSetup Δ J K (torsionGenerators D m) (thinCircles h0 h1 hz)} {B : ℝ}
  {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)}
  {J' : Fin 3 → Fin 3 →
    (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : (thinCircles h0 h1 hz).IsThinTriple) (hρ : ρ < 2 * (thinCircles h0 h1 hz).radius) {N : ℕ}
  (hN : HasLowTriangleBound D (torsionGenerators D m) N)
  (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (torsionGenerators D m i j) N)
  [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

include h hs hd hT hρ hN hN'

/-- **The two-handle that a three-handle cancels**, near a long neck: the image of its map
complements the action of the loop across the neck. -/
theorem IsNeckTriple.eventually_isComplement
    (H : IsHalfSetting D m f 1 {0, 2} (torsionGenerators D m 1))
    (hm : ∀ y ∈ torsionGenerators D m 2 0,
      MatchesAlong y (torsionGenerators D m 1 2) (torsionGenerators D m 1 0))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m f
      .minus f (torsionGenerators
        (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m 1 2)
      (torsionGenerators
        (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m 2 0)
      (torsionGenerators
        (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m 1 0))
    (hw : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0)) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 1 2 (by decide) P.2 →
      ∀ φ, IsUpperMap Δ' m f H'.ne.2.1 P.2 (fun s => P.1 (1 - s)) φ →
        IsComplement (lowerLevel (ZMod 2) (torsionGenerators M m 1 2) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 1 2) P.2)
          (lowerLevel (ZMod 2) (torsionGenerators M m 1 0) f.levels)
          (pathDifferential (D := M) m f (torsionGenerators M m 1 0) fun s => P.1 (1 - s))
          (loopMap (D := M) m f (torsionGenerators M m 1 0)
            ![newMap c (AngleTorus.proj (z 1)), oldMap c (D.w m)] fun s => P.1 (1 - s)) φ := by
  intro M
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hk := H.one
  have hV := fun i j (hij : i < j) x (hx : x ∈ torsionGenerators D m i j) y hxy =>
    (isClassClosed_torsionGenerators m hij.ne x y hxy).1 hx
  obtain ⟨q, hq⟩ := hT.nonempty_crossing h12
  obtain ⟨r, hr⟩ := hT.nonempty_crossing h02
  obtain ⟨θ, hθ⟩ := H.side.exists_isTopGenerator hk h02.symm (by simp) (by simp)
    (isRegularPath_reverse (S.regular_path 0 2 (by decide)))
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  have hab := fun {i j : Fin 3} (hij : i < j) => areAbove_torsionGenerators (hc := hc)
    (hdis := hdis) (m := m) hT.hasOldDiscs hk hij (hT.exists_degree hij).choose_spec
  have h₁ := hab (i := 1) (j := 2) (by decide)
  have h₃ := areAbove_torsionGenerators_reverse h01 (hab (by decide))
  have hinj : Injective (h₃.lift hT.crossing_mem.symm) := fun x y e => (h₃.lift_inj _ _ e).1
  filter_upwards [h.eventually_exists_isUpperMap hs hd hT hk hρ hN hN' hθ hq hr
      (H.product_upper Δ (by simp) (by simp) h02.symm) H' h₁ h₃ hinj,
    (hcount 0 1 (by decide)).prod_inl _, (hcount 1 2 (by decide)).prod_inr _,
    (h.eventually_loopDiscs_eq hd hk hρ.le (hN' 0 1 (by decide)) (hV 0 1 (by decide)) m
      hT.crossing_mem hT.lowerCrossing_mem).prod_inl _] with P hP k₁ k₂ hl hP₁ hP₂ φ hφ
  obtain ⟨φ', hφ', hσ⟩ := hP hP₁ hP₂
  have hinv := H.hasInverseAt_upper (by simp) (by simp) hm (S.regular_path 1 2 (by decide))
    (isRegularPath_reverse (S.regular_path 0 1 (by decide))) hσ
  have hP₁' := isRegularPath_reverse hP₁
  have : Finite (M.Generator 1 0) := (M.pair 1 0 h01.symm).finite_generator
  -- the complex of the first pair in the other order
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨hlow, hall⟩ := hlow _ hT.lowerCrossing_mem proj_neg_pi_div_two_ne.symm
  have hE := k₁.isExtensionCount_reverse hT.crossing_mem hT.lowerCrossing_mem h01 (fun x hx =>
    (swapGenerator_mem_torsionGenerators_iff m h01.symm).2 hx) h₃ proj_neg_pi_div_two_ne hall
    (by rw [hτ.discIndex_eq, sub_self]) (by rw [hτ.discIndex_eq, sub_self])
    (by rw [hτ.discIndex_eq]; omega)
  have hsplit := hE.isSplitExtension (IsDiscSetting.hasFlavour_discs (D := M) (m := m) (by norm_num)
    ENNReal.ofNat_ne_top H'.top hk hP₁').isSummable
  obtain ⟨hδ, hU⟩ := IsDiscSetting.pathDifferential_comp (M := M) H'.top hk m hP₁'
  -- the map to the quotient
  have hb := h₁.bijective_lift hq fun s hs => hT.crossing_eq h12 hs hq
  have hκ := HasHomotopyInverse.of_bijective (k₂.isEquivariantChainMap h₁ hq
    (fun s hs => hT.crossing_eq h12 hs hq) (hT.discIndex_self 1 2 q) f)
    ⟨Finsupp.mapDomain_injective (hb.1.prodMap injective_id),
      Finsupp.mapDomain_surjective (hb.2.prodMap surjective_id)⟩
  have hφφ := hφ'.areHomotopicAt H' hP₂ hP₁' hφ
  have hoff := notMem_familySet_thinCircles (hc := hc) (hdis := hdis) h0 h1 hz 1 m
  have hπ := hinv.of_homotopic ((hφφ.comp_right hκ.choose_spec.1).comp_left hsplit.projection)
  rw [← LinearMap.comp_assoc] at hπ
  refine hsplit.isComplement hδ hU hφφ.2.1 (.of_comp (hsplit.projection.comp hφφ.2.1) hκ hπ)
    (H'.top.isEquivariantChainMap_loopMap hk hP₁' hoff) ?_
    (H'.fst.loopMap_null hk hP₂ hoff (by simp) fun g hg =>
      (pairOff_thinCircles h0 h1 hz hw 1 h12).even_sum hg)
    (hφ.comp_loopMap hoff H' hP₂ hP₁' (pairOff_thinCircles h0 h1 hz hw 1 h02).symm)
  classical
  refine partOn_comp_levelMap_comp_chainsOn
    (H'.top.hasFlavour_loopDiscs hk hP₁').isSummable hE.injective_quot fun x y n => ?_
  refine (loopDiscs_reverse (D := M) (ι := Fin 2) h01 P.1
    (overGenerator hc hdis (thinCircles h0 h1 hz).isTorusSystem (swapGenerator y.1) hT.crossing_mem)
    (overGenerator hc hdis (thinCircles h0 h1 hz).isTorusSystem (swapGenerator x.1)
      hT.lowerCrossing_mem) n).trans ((hl _ ((swapGenerator_mem_torsionGenerators_iff m h01.symm).2
        y.2) _ ((swapGenerator_mem_torsionGenerators_iff m h01.symm).2 x.2) n).trans ?_)
  exact if_congr (and_congr_left' ⟨fun e => Subtype.ext (Subtype.ext (Subtype.mk_eq_mk.1 e.symm)),
    fun e => e ▸ rfl⟩) rfl rfl

end Cancelling

end NeckTriangles

end FurtherProofs

end
