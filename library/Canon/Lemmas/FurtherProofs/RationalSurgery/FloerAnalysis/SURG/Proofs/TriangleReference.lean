/-
One reference class lists the domains at its vertices.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.FloerAnalysis.HS.Proofs.SmallTriangleLimit
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegions
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TriangleModelsAssembly

/-!
# Small triangles from their regions

Let triangular regions start at the points of a generator and let a multi-periodic domain vanish
as soon as it has no negative value outside them.  Then the class of their product is the only
one at its vertices with a holomorphic triangle, as seen from outside the regions, and it has
multiplicity zero there.  So the three generators span a small triangle as soon as the product is
counted oddly along families that tend to the constant one.

## Main definitions

* `FloerAnalysis.Surgery.HasTranslateRegions`: disjoint regions with given vertices.
* `FloerAnalysis.Surgery.HasTranslateCounts`: their products are counted oddly.

## Main results

* `FloerAnalysis.Surgery.isSmallTriangle_of_regions`: the small triangle.
-/

open Set Filter Function Complex HeegaardFloer Manifold3
open scoped Manifold Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery

variable {N : ℕ}

/-- Disjoint regions of small translates, the `k`-th on the circle `k` of the family `i` and on
one place of the families `j`, `l`, with the vertices `x`, `y`, `v`; the points `D` are dense
outside them and off the three families. -/
def HasTranslateRegions (M : MultiDiagram N) (i j l : Fin N)
    (x y v : SymmetricProductSpace M.Surface M.d) (D : Set M.Surface) : Prop :=
  ∃ (τ : Equiv.Perm (Fin M.d)) (K E : Fin M.d → Set M.Surface) (Φ : Fin M.d → M.Surface → ℂ)
    (Ψ : Fin M.d → ℂ → M.Surface) (φ : Fin M.d → OpenPartialHomeomorph M.Surface ℂ),
    (∀ k, HS.IsTranslateRegion (circleSet (M.curve i)) (M.curve i k) (M.curve j (τ k))
      (M.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (φ k)) ∧
    Pairwise (onFun Disjoint K) ∧
    (∀ k, ∀ p ∈ K k, p ∈ circleSet (M.curve j) ∪ circleSet (M.curve l) →
      p ∈ range (M.curve j (τ k)) ∪ range (M.curve l (τ k))) ∧
    x = SymmetricProductSpace.mk (fun k => Ψ k (-I)) ∧
    y = SymmetricProductSpace.mk (fun k => Ψ k (-1)) ∧
    v = SymmetricProductSpace.mk (fun k => Ψ k I) ∧
    (⋃ k, K k)ᶜ ⊆ closure D ∧
    (∀ p ∈ D, p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l)) ∧
    ∀ p ∈ D, ∀ k, p ∉ K k

/-- In an admissible diagram products of small regions are counted oddly near the complex
structure, at points outside them that hold the basepoints and meet every region of each pair. -/
def HasTranslateCounts (M : MultiDiagram N) (Δ : MultiAnalyticData M) (i j l : Fin N) : Prop :=
  M.IsAdmissible → ∀ (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l)
    (D : Set M.Surface), HasTranslateRegions M i j l x.1 y.1 v.1 D → range M.w ⊆ D →
    MeetsEveryRegion (range ∘ M.curve i) (range ∘ M.curve j) D →
    MeetsEveryRegion (range ∘ M.curve j) (range ∘ M.curve l) D →
    MeetsEveryRegion (range ∘ M.curve i) (range ∘ M.curve l) D →
    HasOddCountAt Δ i j l x.1 y.1 v.1 D

/-- **A small triangle from its regions.**  The regions miss the basepoints and the points `z`,
which are off all circles and hold no region of the first family with one of the others, and a
multi-periodic domain without negative values outside them vanishes. -/
theorem isSmallTriangle_of_regions {M : MultiDiagram N} (Δ : MultiAnalyticData M) {i j l : Fin N}
    (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hadm : M.IsAdmissible)
    (hcount : HasTranslateCounts M Δ i j l)
    {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l} {τ : Equiv.Perm (Fin M.d)}
    {K E : Fin M.d → Set M.Surface} {Φ : Fin M.d → M.Surface → ℂ}
    {Ψ : Fin M.d → ℂ → M.Surface} {φ : Fin M.d → OpenPartialHomeomorph M.Surface ℂ}
    (hreg : ∀ k, HS.IsTranslateRegion (circleSet (M.curve i)) (M.curve i k) (M.curve j (τ k))
      (M.curve l (τ k)) (K k) (E k) (Φ k) (Ψ k) (φ k))
    (hdisj : Pairwise (onFun Disjoint K))
    (hother : ∀ k, ∀ p ∈ K k, p ∈ circleSet (M.curve j) ∪ circleSet (M.curve l) →
      p ∈ range (M.curve j (τ k)) ∪ range (M.curve l (τ k)))
    (hx : x.1 = SymmetricProductSpace.mk fun k => Ψ k (-I))
    (hy : y.1 = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hv : v.1 = SymmetricProductSpace.mk fun k => Ψ k I)
    (hw : ∀ m k, M.w m ∉ K k) {z : Finset M.Surface}
    (hz : ∀ p ∈ z, p ∉ (⋃ a, ⋃ c, range (M.curve a c)) ∧ ∀ k, p ∉ K k)
    (hesc : ∀ a, a = j ∨ a = l → ∀ p ∉ circleSet (M.curve i) ∪ circleSet (M.curve a),
      ¬ connectedComponentIn (circleSet (M.curve i) ∪ circleSet (M.curve a))ᶜ p ⊆ ⋃ k, K k)
    (hzero : ∀ φ, M.IsMultiPeriodicDomain φ →
      (∀ p ∉ ⋃ a, ⋃ c, range (M.curve a c), p ∉ ⋃ k, K k → 0 ≤ φ p) →
      ∀ p ∉ ⋃ a, ⋃ c, range (M.curve a c), φ p = 0) :
    IsSmallTriangle Δ i j l x.1 y.1 v.1 z := by
  set D : Set M.Surface := {p | p ∉ (⋃ a, ⋃ c, range (M.curve a c)) ∧ p ∉ ⋃ k, K k} with hD
  have hall : ∀ {p}, p ∈ D → ∀ a, p ∉ circleSet (M.curve a) := fun hp a h =>
    hp.1 (mem_iUnion.2 ⟨a, h⟩)
  have hKc : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hreg k).region.inv_continuousOn).isClosed
  have hdense : (⋃ k, K k)ᶜ ⊆ closure D := fun p hp =>
    closure_mono (fun q (hq : q ∈ (⋃ k, K k)ᶜ ∩ (⋃ a, ⋃ c, range (M.curve a c))ᶜ) =>
        (show q ∈ D from ⟨hq.2, hq.1⟩))
      (M.dense_compl_curves.open_subset_closure_inter hKc.isOpen_compl hp)
  have hDK : ∀ p ∈ D, ∀ k, p ∉ K k := fun p hp k h => hp.2 (mem_iUnion.2 ⟨k, h⟩)
  have hwD : range M.w ⊆ D := by
    rintro _ ⟨m, rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h
      exact M.w_notMem m a ha
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact hw m k hk
  have hoff : ∀ p ∈ D,
      p ∉ circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l) := fun p hp h => by
    rcases h with (h | h) | h
    exacts [hall hp i h, hall hp j h, hall hp l h]
  obtain ⟨u, h, -, -, hmult, -⟩ := HS.exists_translateTriangle (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) τ hreg hdisj hother hx hy hv hdense hoff hDK
  have hcl : ∀ a c, IsClosed ((range ∘ M.curve a) c) := fun a c =>
    (isCompact_range ((M.isCurveFamily_curve a).continuous c)).isClosed
  have hmeet : ∀ a, a = j ∨ a = l →
      MeetsEveryRegion (range ∘ M.curve i) (range ∘ M.curve a) D := fun a ha => by
    refine meetsEveryRegion_of_dense (hcl i) (hcl a) hKc hdense fun p _ hp hU => ?_
    rw [iUnion_union_distrib] at hp hU
    exact hesc a ha p hp hU
  have hmeetjl : MeetsEveryRegion (range ∘ M.curve j) (range ∘ M.curve l) D := by
    refine meetsEveryRegion_of_triangleRegions (A := ∅)
      (B := circleSet (M.curve j) ∪ circleSet (M.curve l))
      (fun k => { (hreg k).region with
        side_right := fun q _ h => absurd h (notMem_empty q)
        side_left := fun q hq h => (hreg k).region.side_left q hq (hother k q hq h) })
      (fun k => ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
        (hreg k).region.inv_continuousOn).isClosed)
      hdisj (hcl j) (hcl l) (fun c q hq => Or.inr (hq.imp (fun h => mem_iUnion.2 ⟨c, h⟩)
        fun h => mem_iUnion.2 ⟨c, h⟩)) (fun k => ⟨1, norm_one, fun h => ?_⟩) hdense
    have h1 : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    rw [iUnion_union_distrib] at h
    have h' := ((hreg k).region.side_left _ ((hreg k).region.inv_mapsTo h1)
      (hother k _ ((hreg k).region.inv_mapsTo h1) h)).2
    rw [(hreg k).region.right_inv _ h1] at h'
    simp at h'
    linarith
  set ψ₀ : TriangleClass (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
    (torus (range ∘ M.curve l)) x.1 y.1 v.1 := Quot.mk _ ⟨u, h⟩
  have hw₀ : IsWFreeTriangle M.w ψ₀ := fun m n => by
    refine ⟨fun hn => ?_, fun hn => hn ▸ hmult _ (hwD ⟨m, rfl⟩)⟩
    refine (existsUnique_isTriangleMultiplicity (fun c hc => ?_) (fun c hc => ?_)
      (fun c hc => ?_) ψ₀).unique hn (hmult _ (hwD ⟨m, rfl⟩))
    all_goals exact M.w_notMem m _ (mem_iUnion.2 ⟨c, hc⟩)
  refine ⟨D, 0, ⟨fun _ => hwD, fun _ p hp => ⟨hall hp i, hall hp j, hall hp l⟩, ?_,
    fun _ p _ => rfl, fun k k' hne => absurd (Subsingleton.elim k k') hne⟩,
    fun p hp => ⟨(hz p hp).1, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 h
      exact (hz p hp).2 k hk⟩, ⟨ψ₀, hmult⟩,
    hcount hadm x y v D ⟨τ, K, E, Φ, Ψ, φ, hreg, hdisj, hother, hx, hy, hv, hdense, hoff, hDK⟩
      hwD (hmeet j (Or.inl rfl)) hmeetjl (hmeet l (Or.inr rfl))⟩
  intro g hg _ hnn ψ hψ _ hm
  obtain ⟨A, hA, hAm⟩ := M.exists_triangleDomain hij hjl hil ψ hψ
  obtain ⟨A₀, hA₀, hA₀m⟩ := M.exists_triangleDomain hij hjl hil ψ₀ hw₀
  have hval : ∀ q ∉ ⋃ a, ⋃ c, range (M.curve a c), A q = g q := fun q hq => by
    have hq' : ∀ a, q ∉ circleSet (M.curve a) := fun a ha => hq (mem_iUnion.2 ⟨a, ha⟩)
    exact ((hAm q hq _).1 ((hm q (hq' i) (hq' j) (hq' l) _).2 rfl)).symm
  have hval₀ : ∀ q ∈ D, A₀ q = 0 := fun q hq => ((hA₀m q hq.1 0).1 (hmult q hq)).symm
  have hφ := hzero _ (M.isMultiPeriodicDomain_sub hA hA₀) fun q hq hqK => by
    rw [hval q hq, hval₀ q ⟨hq, hqK⟩, sub_zero]
    exact hnn q ⟨⟨trivial, fun h => h.elim (fun h => hq (mem_iUnion.2 ⟨i, h⟩))
      fun h => hq (mem_iUnion.2 ⟨j, h⟩)⟩, fun h => hq (mem_iUnion.2 ⟨l, h⟩)⟩
  refine ⟨(), fun _ p hp => ?_⟩
  have h0 := hφ p hp.1
  rw [hval p hp.1, hval₀ p hp, sub_zero] at h0
  exact h0

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
