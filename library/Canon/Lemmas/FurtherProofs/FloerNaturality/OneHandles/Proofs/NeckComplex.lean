/-
The complex of a stabilised triple near a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.SplitCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Proofs.GuardedProduct
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.NearbyDiscs

/-!
# The complex near a long neck

Let two circles of the torus cross twice.  On a long neck the generators with the upper crossing
span a subcomplex, which is the complex of the triple, and those with the lower crossing give the
quotient, which is the complex of the triple again.

## Main definitions

* `FurtherProofs.FloerNaturality.HasCountsAbove`: the counts of discs near a long neck.
* `FurtherProofs.FloerNaturality.AreAbove`: the generators over those of a set.

## Main results

* `FurtherProofs.FloerNaturality.eventually_hasCountsAbove`: the counts.
* `FurtherProofs.FloerNaturality.HasCountsAbove.isExtensionCount`: the two parts.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherProofs.NeckTriangles
open FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs)
open scoped NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3}

/-- The path `P` of the model has the discs of `J` between generators with one crossing, and none,
up to even numbers, between different crossings, unless the index of the torus is negative. -/
def HasCountsAbove (T : MarkedCircles) (m : Fin D.k) (S : Set (D.Generator i j)) (J : D.PathOn)
    (P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ (p q : AngleTorus) (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle i) ∩ range (T.circle j)), 0 ≤ T.discIndex i j p q → ∀ n,
      let N := discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
        (overGenerator hc hdis T.isTorusSystem x hp) (overGenerator hc hdis T.isTorusSystem y hq) n
      (p = q → N = discs m J x y n) ∧ (p ≠ q → N = 0)

/-- The generators in `S'` are those over the generators in `S`. -/
def AreAbove {δ : Fin 3 → Circle → AngleTorus} (hδ : IsTorusSystem δ) (S : Set (D.Generator i j))
    (S' : Set ((modelMultiDiagram D c hc hdis hδ).Generator i j)) : Prop :=
  ∀ (x : D.Generator i j) (p : AngleTorus) (hp : p ∈ range (δ i) ∩ range (δ j)),
    overGenerator hc hdis hδ x hp ∈ S' ↔ x ∈ S

variable {hc hdis}

section Lift

variable {δ : Fin 3 → Circle → AngleTorus} {hδ : IsTorusSystem δ} {S : Set (D.Generator i j)}
  {S' : Set ((modelMultiDiagram D c hc hdis hδ).Generator i j)} (hS : AreAbove hc hdis hδ S S')
  {p q : AngleTorus} (hp : p ∈ range (δ i) ∩ range (δ j)) (hq : q ∈ range (δ i) ∩ range (δ j))

/-- The generator over a selected one with a given crossing. -/
def AreAbove.lift (x : S) : S' :=
  ⟨overGenerator hc hdis hδ x.1 hp, (hS _ _ _).2 x.2⟩

/-- Generators over different ones, or with different crossings, are different. -/
theorem AreAbove.lift_inj {x y : S} (h : hS.lift hp x = hS.lift hq y) : x = y ∧ p = q :=
  (overGenerator_inj hc hdis hδ (hp := hp) (hq := hq) (congrArg Subtype.val h)).imp_left Subtype.ext

/-- Every generator is over one of the set. -/
theorem AreAbove.exists_eq_lift (x' : S') :
    ∃ (x : S) (p : AngleTorus) (hp : p ∈ range (δ i) ∩ range (δ j)), x' = hS.lift hp x := by
  obtain ⟨x, p, hp, e⟩ := exists_eq_overGenerator _ _ _ x'.1
  exact ⟨⟨x, (hS x p hp).1 (e ▸ x'.2)⟩, p, hp, Subtype.ext e⟩

/-- The generators over others with one of two crossings. -/
theorem AreAbove.bijective_sumElim (hne : p ≠ q)
    (hall : ∀ r ∈ range (δ i) ∩ range (δ j), r = p ∨ r = q) :
    Bijective (Sum.elim (hS.lift hp) (hS.lift hq)) := by
  refine ⟨?_, fun x' => ?_⟩
  · rintro (x | x) (y | y) h
    exacts [congrArg _ (hS.lift_inj _ _ h).1, absurd (hS.lift_inj _ _ h).2 hne,
      absurd (hS.lift_inj _ _ h).2.symm hne, congrArg _ (hS.lift_inj _ _ h).1]
  · obtain ⟨x, r, hr, rfl⟩ := hS.exists_eq_lift x'
    rcases hall r hr with rfl | rfl
    exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]

/-- All generators are over others when the circles of the torus cross once. -/
theorem AreAbove.bijective_lift (hall : ∀ r ∈ range (δ i) ∩ range (δ j), r = p) :
    Bijective (hS.lift hp) := by
  refine ⟨fun x y h => (hS.lift_inj hp hp h).1, fun x' => ?_⟩
  obtain ⟨x, r, hr, rfl⟩ := hS.exists_eq_lift x'
  obtain rfl := hall r hr
  exact ⟨x, rfl⟩

/-- The same when the circles cross once. -/
theorem AreAbove.bijective_sumElim_elim (hall : ∀ r ∈ range (δ i) ∩ range (δ j), r = p) :
    Bijective (Sum.elim (hS.lift hp) (PEmpty.elim : PEmpty.{1} → S')) := by
  obtain ⟨h₁, h₂⟩ := hS.bijective_lift hp hall
  refine ⟨?_, fun x' => ?_⟩
  · rintro (x | ⟨⟨⟩⟩) (y | ⟨⟨⟩⟩) h
    exact congrArg _ (h₁ h)
  · obtain ⟨x, rfl⟩ := h₂ x'
    exact ⟨.inl x, rfl⟩

end Lift

/-- **The counts near a long neck.** -/
theorem eventually_hasCountsAbove {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
    {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
    {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)}
    {ρ t : ℝ} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
    {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
    {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ) (hs : HasSplitDiscs S hc hdis J' Θ)
    (hT : T.HasSimpleDiscs) {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hk : D.k = 1)
    (hρ : ρ ≤ 2 * T.radius) (hij : i < j) {N : ℕ}
    (hN : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    (hpos : ∀ p q, -1 ≤ T.discIndex i j p q)
    (hV : ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j) (m : Fin D.k) :
    ∀ᶠ P in nearPaths Δ' hij.ne (J' i j), HasCountsAbove hc hdis T m (V i j) (J i j) P := by
  have hw := fun h => disjoint_right.1 S.disjoint (mem_union_right _ (mem_range_self m)) h
  filter_upwards [h.eventually_forall_count_eq hs hT hold hk hρ hij hN hpos hV] with P hP x hx y hy
    p q hp hq hpq
  refine hP x hx y hy p q hp hq hpq (D.w m) (fun ⟨v, hv, e⟩ => hw (e ▸ ?_)) fun h => ?_
  · exact (S.coord.coord 0).map_target (S.target ▸ closedBall_subset_ball (by norm_num) hv)
  · obtain ⟨a, ha⟩ := mem_iUnion.1 h
    exact D.w_notMem m a ha

section Parts

variable {T : MarkedCircles} {m : Fin D.k} {S : Set (D.Generator i j)}
  {S' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)}
  (hS : AreAbove hc hdis T.isTorusSystem S S') {J : D.PathOn}
  {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  (H : HasCountsAbove hc hdis T m S J P) {p q : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  (hq : q ∈ range (T.circle i) ∩ range (T.circle j))

include H

/-- **The two parts of the complex** near a long neck for circles that cross twice. -/
theorem HasCountsAbove.isExtensionCount (hne : p ≠ q)
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p ∨ r = q)
    (hpp : 0 ≤ T.discIndex i j p p) (hqq : 0 ≤ T.discIndex i j q q)
    (hpq : 0 ≤ T.discIndex i j p q) :
    IsExtensionCount (restrictCoeff (discs m J) S S)
      (restrictCoeff (discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P) S' S')
      (restrictCoeff (discs m J) S S) (hS.lift hp) (hS.lift hq) where
  bijective := hS.bijective_sumElim hp hq hne hall
  sub x y n := (H x.1 x.2 y.1 y.2 p p hp hp hpp n).1 rfl
  quot x y n := (H x.1 x.2 y.1 y.2 q q hq hq hqq n).1 rfl
  eq_zero x y n := (H x.1 x.2 y.1 y.2 p q hp hq hpq n).2 hne

/-- The complex near a long neck for circles that cross once. -/
theorem HasCountsAbove.isExtensionCount_of_subsingleton
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p)
    (hpp : 0 ≤ T.discIndex i j p p) :
    IsExtensionCount (restrictCoeff (discs m J) S S)
      (restrictCoeff (discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P) S' S')
      (fun (x : PEmpty.{1}) _ _ => x.elim) (hS.lift hp) PEmpty.elim where
  bijective := hS.bijective_sumElim_elim hp hall
  sub x y n := (H x.1 x.2 y.1 y.2 p p hp hp hpp n).1 rfl
  quot x := x.elim
  eq_zero _ y := y.elim

end Parts

end FurtherProofs.FloerNaturality

end
