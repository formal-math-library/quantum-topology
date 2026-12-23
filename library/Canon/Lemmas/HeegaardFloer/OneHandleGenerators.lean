/-
The generators of a diagram and of its sum with `S¹ × S²`.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.Links2.HeegaardStabilisation.Generators

/-!
# Generators of a one-handle sum

The generators of the sum of a diagram with the diagram of `S¹ × S²` are the generators of the
diagram with one of the two common points of the new circles.

## Main results

* `FloerAnalysis.IsOneHandleSum.card_generator`: the sum has twice as many generators.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

namespace FloerAnalysis.IsOneHandleSum

open Published2.HeegaardStabilisation SymmetricProductSpace

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'} {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
  {f : OpenPartialHomeomorph D.Surface D'.Surface} {a b : Fin (D'.genus + 1 - 1)}

/-- The circles of the diagram lie where the map of the surfaces is defined, and the new circles off
its image. -/
theorem subset_source (h : IsOneHandleSum D D' f a b) :
    (∀ i, range (D.lower i) ⊆ f.source) ∧ (∀ i, range (D.upper i) ⊆ f.source) ∧
      Disjoint (range (D'.lower a) ∪ range (D'.upper b)) f.target := by
  obtain ⟨-, -, -, ⟨p, q, K, -, hp, hq, -, -, hK, hs, ht⟩, -⟩ := h
  have hp' := connectedComponentIn_subset _ _ hp
  have hq' := connectedComponentIn_subset _ _ hq
  refine ⟨fun i u hu => ?_, fun i u hu => ?_, ht ▸ disjoint_compl_right_iff_subset.2 hK⟩
  · rw [hs]
    rintro (rfl | rfl)
    exacts [hp' (.inl (mem_iUnion_of_mem i hu)), hq' (.inl (mem_iUnion_of_mem i hu))]
  · rw [hs]
    rintro (rfl | rfl)
    exacts [hp' (.inr (mem_iUnion_of_mem i hu)), hq' (.inr (mem_iUnion_of_mem i hu))]

/-- A generator of the diagram with a common point of the new circles is one of the sum. -/
theorem exists_cons (h : IsOneHandleSum D D' f a b) (x : D.Generator) {θ : D'.Surface}
    (hθ : θ ∈ range (D'.lower a) ∩ range (D'.upper b)) :
    ∃ x' : D'.Generator, points x'.1 = θ ::ₘ (points x.1).map f := by
  obtain ⟨hl', hu', -⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hg, -, -, -, -, -, -, -, -, hl, hu⟩ := h
  simp only [range_comp f] at hl hu
  refine ⟨⟨⟨θ ::ₘ (points x.1).map f, ?_⟩, mem_torus_of_cons hl'.disjoint hl x.2.1 hθ.1 rfl,
    mem_torus_of_cons hu'.disjoint hu x.2.2 hθ.2 rfl⟩, rfl⟩
  rw [Multiset.card_cons, Multiset.card_map, card_points]
  omega

/-- Every generator of the sum is such a one. -/
theorem exists_eq_cons (h : IsOneHandleSum D D' f a b) (x' : D'.Generator) :
    ∃ θ ∈ range (D'.lower a) ∩ range (D'.upper b), ∃ x : D.Generator,
      points x'.1 = θ ::ₘ (points x.1).map f := by
  obtain ⟨hl', hu', -⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hl₀, hu₀, -⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hls, hus, hd⟩ := h.subset_source
  obtain ⟨hg, -, -, -, -, -, -, -, -, hl, hu⟩ := h
  simp only [range_comp f] at hl hu
  obtain ⟨u, huA, r, hr, hrt⟩ := exists_cons_eq_of_mem_torus hl'.disjoint hls hl x'.2.1
  obtain ⟨v, hvB, r', hr', hrt'⟩ := exists_cons_eq_of_mem_torus hu'.disjoint hus hu x'.2.2
  have hA : u ∉ f.target := disjoint_left.1 hd (.inl huA)
  obtain rfl : u = v := (Multiset.mem_cons.1 (hr' ▸ hr ▸ Multiset.mem_cons_self u r)).resolve_right
    fun h => hA (hrt' u h)
  have hfr : (r.map f.symm).map f = r := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun w hw => f.right_inv (hrt w hw)).trans (Multiset.map_id' r)
  have hcard : Multiset.card (r.map f.symm) = D.genus + 1 - 1 := by
    have h := card_points x'.1
    rw [hr, Multiset.card_cons] at h
    rw [Multiset.card_map]
    omega
  have hold {γ : Fin (D.genus + 1 - 1) → Set D.Surface} (hγ : ∀ i, γ i ⊆ f.source)
      (hd : Pairwise (Disjoint on γ)) {γ' : Fin (D'.genus + 1 - 1) → Set D'.Surface}
      {N : Set D'.Surface} (h : range γ' = insert N (range fun i => f '' γ i))
      (hx : x'.1 ∈ torus γ') :
      (⟨r.map f.symm, hcard⟩ : Sym D.Surface (D.genus + 1 - 1)) ∈ torus γ :=
    (mem_torus_iff hd).2 fun i => by
      obtain ⟨j, hj⟩ : f '' γ i ∈ range γ' := h ▸ .inr ⟨i, rfl⟩
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨w, hwi, hw⟩ : p j ∈ f '' γ i := hj ▸ hp j
      have hw' : f w ∈ r := (Multiset.mem_cons.1 (hr ▸ hpx ▸ hw ▸ mem_points_mk.2 ⟨j, rfl⟩ :
        f w ∈ u ::ₘ r)).resolve_left fun h => hA (h ▸ f.map_source (hγ i hwi))
      exact ⟨w, Multiset.mem_map.2 ⟨f w, hw', f.left_inv (hγ i hwi)⟩, hwi⟩
  exact ⟨u, ⟨huA, hvB⟩, ⟨⟨r.map f.symm, hcard⟩, hold hls hl₀.disjoint hl x'.2.1,
    hold hus hu₀.disjoint hu x'.2.2⟩, hr.trans (congrArg (u ::ₘ ·) hfr.symm)⟩

/-- The sum of a diagram with the diagram of `S¹ × S²` has twice as many generators. -/
theorem card_generator (h : IsOneHandleSum D D' f a b) :
    Nat.card D'.Generator = 2 * Nat.card D.Generator := by
  choose F hF using fun z : ↥(range (D'.lower a) ∩ range (D'.upper b)) × D.Generator =>
    h.exists_cons z.2 z.1.2
  obtain ⟨hls, -, hd⟩ := h.subset_source
  have hsrc (x : D.Generator) : ∀ u ∈ points x.1, u ∈ f.source := fun u hu => by
    obtain ⟨q, hq, hqx⟩ := x.2.1
    obtain ⟨k, rfl⟩ := mem_points_mk.1 (hqx ▸ hu)
    exact hls k (hq k)
  have hinj : Injective F := by
    rintro ⟨θ, x⟩ ⟨θ', y⟩ hxy
    have he : θ.1 ::ₘ (points x.1).map f = θ'.1 ::ₘ (points y.1).map f :=
      (hF (θ, x)).symm.trans ((congrArg (fun z : D'.Generator => points z.1) hxy).trans (hF (θ', y)))
    have hθ : θ = θ' := Subtype.ext ((Multiset.mem_cons.1
      (he ▸ Multiset.mem_cons_self θ.1 _)).resolve_right fun h' => by
        obtain ⟨u, hu, hu'⟩ := Multiset.mem_map.1 h'
        exact disjoint_left.1 hd (.inl θ.2.1) (hu' ▸ f.map_source (hsrc y u hu)))
    subst hθ
    have hsymm (x : D.Generator) : ((points x.1).map f).map f.symm = points x.1 := by
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun u hu => f.left_inv (hsrc x u hu)).trans
        (Multiset.map_id' _)
    refine congrArg _ (Subtype.ext (SymmetricProductSpace.ext ?_))
    rw [← hsymm x, ← hsymm y, (Multiset.cons_inj_right _).1 he]
  have hsurj : Surjective F := fun x' => by
    obtain ⟨θ, hθ, x, hx⟩ := h.exists_eq_cons x'
    exact ⟨(⟨θ, hθ⟩, x), Subtype.ext (SymmetricProductSpace.ext ((hF _).trans hx.symm))⟩
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_prod,
    Nat.card_coe_set_eq, h.2.1]

end FloerAnalysis.IsOneHandleSum
