/-
The form of a graph sees the antisymmetric part of an edge from a vertex to itself.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Extension.LoopSum
import Canon.Lemmas.Gauge.AxelrodSinger.Faces.BracketTensor
import Canon.Lemmas.StatementNotions.AxelrodSinger.SlotNames

/-!
# Edges from a vertex to itself

In the form of a trivalent graph an edge from a vertex to itself carries the value of the kernel at
one point.  The vertex contracts this value with the bracket, so the form depends only on the part
of the value that is antisymmetric in the indices of the Lie algebra.

## Main results

* `FurtherNotions.SelfLoops.graphForm_eq_of_sub_swap`: the form of a graph.
* `FurtherNotions.SelfLoops.isGraphIntegral_of_sub_swap`: its integral.
-/

open Module Jacobi Gauge Gauge.AxelrodSinger StatementNotions.AxelrodSinger
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SelfLoops

set_option maxSynthPendingDepth 3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M} {B : LinearMap.BilinForm ℝ E}
  {L L' : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}
  {m : ℕ} {D : Diagram (Fin m) Empty}

variable (P E) in
/-- The two-forms on the pairs of points of `M` with values in `ad P ⊠ ad P`. -/
private abbrev PairForm : Type _ :=
  P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)

/-- The bracket sees no symmetric part. -/
theorem sum_structureConstant_eq_zero (b : Basis (Fin (finrank ℝ E)) ℝ E) (a : Fin (finrank ℝ E))
    {f : Fin (finrank ℝ E) → Fin (finrank ℝ E) → ℝ} (hf : ∀ c d, f c d = f d c) :
    ∑ c, ∑ d, structureConstant I (G := G) B b a c d * f c d = 0 := by
  refine self_eq_neg.1 (Finset.sum_comm.trans ?_)
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [structureConstant_eq, structureConstant_eq,
    (modelBracket_linear I G (b c) (b c) (b d) 1).2.2.2.2, map_neg, hf, neg_mul, neg_neg]

/-- At one vertex there is at most one edge from the vertex to itself. -/
theorem eq_of_selfLoop {v : Fin m} {i j k l : Fin 3} (hij : D.slotPair (v, i) = (v, j))
    (hkl : D.slotPair (v, k) = (v, l)) (hi : (v, i) ∈ D.tailSlots) (hk : (v, k) ∈ D.tailSlots) :
    k = i := by
  have hji : D.slotPair (v, j) = (v, i) := by rw [← hij, slotPair_slotPair]
  have hlk : D.slotPair (v, l) = (v, k) := by rw [← hkl, slotPair_slotPair]
  have h1 : j ≠ i := fun h => slotPair_ne D (v, i) (by rw [hij, h])
  have h2 : l ≠ k := fun h => slotPair_ne D (v, k) (by rw [hkl, h])
  have h3 : k ≠ j := fun h => by
    have := (slotPair_mem_tailSlots D (v, i)).1 (by rwa [hij, ← h])
    exact this hi
  by_contra hne
  rcases (by decide : ∀ i j k l : Fin 3, j ≠ i → l ≠ k → k ≠ j → k ≠ i → l = i ∨ l = j)
    i j k l h1 h2 h3 hne with rfl | rfl
  · exact h3 (Prod.ext_iff.1 (hlk.symm.trans hij)).2
  · exact hne (Prod.ext_iff.1 (hlk.symm.trans hji)).2

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The form of a graph sees the antisymmetric part of an edge from a vertex to itself**: two
kernels that agree at pairs over distinct points, and whose values at one point have the same part
antisymmetric in the indices, give the same form. -/
theorem graphForm_eq_of_sub_swap {b : Basis (Fin (finrank ℝ E)) ℝ E}
    (hcyc : ∀ i j k, structureConstant I (G := G) B b i j k =
      structureConstant I (G := G) B b j k i)
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    {q : M → P.E} (hq : ∀ y, P.proj (q y) = y)
    (hJ : ∀ p v w ξ ζ, L' p p ![(v, v), (w, w)] ξ ζ - L' p p ![(v, v), (w, w)] ζ ξ =
      L p p ![(v, v), (w, w)] ξ ζ - L p p ![(v, v), (w, w)] ζ ξ)
    {x : Fin m → M} (hx : Function.Injective x) :
    graphForm I D B b L' q x = graphForm I D B b L q x := by
  classical
  have hinj : ∀ {u v}, q (x u) = q (x v) → u = v := fun {u v} h =>
    hx (by rw [← hq (x u), h, hq])
  -- the factor of an edge, at fixed vectors and colours
  have hfactor : ∀ {F F' : PairForm E P} {y y' : M}, F (q y) (q y') = F' (q y) (q y') → ∀ ξ ζ u,
      kernelComponent F q ξ ζ (y, y') u = kernelComponent F' q ξ ζ (y, y') u := fun h ξ ζ u =>
    congrArg (fun A : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) => A u ξ ζ) h
  -- the kernel with the new values at the points of the vertices in `S`
  obtain ⟨K, hK, hK'⟩ : ∃ K : Finset (Fin m) → PairForm E P,
      (∀ S, ∀ v ∈ S, K S (q (x v)) (q (x v)) = L' (q (x v)) (q (x v))) ∧
      ∀ S p p', (¬ ∃ v ∈ S, p = q (x v) ∧ p' = q (x v)) → K S p p' = L p p' :=
    ⟨fun S p p' => if ∃ v ∈ S, p = q (x v) ∧ p' = q (x v) then L' p p' else L p p',
      fun S v hv => if_pos ⟨v, hv, rfl, rfl⟩, fun S p p' h => if_neg h⟩
  have key : ∀ S, graphForm I D B b (K S) q x = graphForm I D B b L q x := by
    intro S
    induction S using Finset.induction_on with
    | empty => rw [show K ∅ = L from funext₂ fun p p' => hK' _ _ _ (by simp)]
    | insert v S hv ih =>
      rw [← ih]
      funext w
      have hne : ∀ p p', ¬ (p = q (x v) ∧ p' = q (x v)) → K (insert v S) p p' = K S p p' := by
        intro p p' h
        by_cases hS : ∃ u ∈ S, p = q (x u) ∧ p' = q (x u)
        · obtain ⟨u, hu, rfl, rfl⟩ := hS
          rw [hK _ _ hu, hK _ _ (Finset.mem_insert_of_mem hu)]
        · rw [hK' _ _ _ hS, hK' _ _ _ (by simpa only [Finset.exists_mem_insert, h, false_or])]
      by_cases hl : ∃ i j, D.slotPair (v, i) = (v, j) ∧ (v, i) ∈ D.tailSlots
      · obtain ⟨i, j, hij, hi⟩ := hl
        have hother : ∀ h ∈ D.tailSlots.erase (v, i),
            ¬ (q (x h.1) = q (x v) ∧ q (x (D.slotPair h).1) = q (x v)) := by
          rintro ⟨u, k⟩ hk ⟨h1, h2⟩
          obtain rfl := hinj h1
          have hkl : D.slotPair (u, k) = (u, (D.slotPair (u, k)).2) := Prod.ext (hinj h2) rfl
          exact Finset.ne_of_mem_erase hk (congrArg _ (eq_of_selfLoop hij hkl hi
            (Finset.mem_of_mem_erase hk)))
        -- the kernel with the difference of the values at the point of `v`
        obtain ⟨Δ, hΔ, hΔ'⟩ : ∃ Δ : PairForm E P,
            Δ (q (x v)) (q (x v)) = L' (q (x v)) (q (x v)) - L (q (x v)) (q (x v)) ∧
            ∀ p p', ¬ (p = q (x v) ∧ p' = q (x v)) → Δ p p' = K S p p' :=
          ⟨fun p p' => if p = q (x v) ∧ p' = q (x v) then L' p p' - L p p' else K S p p',
            if_pos ⟨rfl, rfl⟩, fun p p' h => if_neg h⟩
        have hadd : K (insert v S) (q (x v)) (q (x v)) =
            K S (q (x v)) (q (x v)) + Δ (q (x v)) (q (x v)) := by
          rw [hΔ, hK _ _ (Finset.mem_insert_self v S),
            hK' S _ _ fun ⟨u, hu, h, _⟩ => hv (hinj h ▸ hu), add_sub_cancel]
        have h0 : graphForm I D B b Δ q x w = 0 := by
          refine graphForm_eq_zero_of_selfLoop hcyc hij (fun a u u' =>
            sum_structureConstant_eq_zero b a fun c d => ?_) w
          rw [hΔ]
          exact sub_eq_sub_iff_sub_eq_sub.1 (hJ (q (x v)) u u' (b c) (b d))
        rw [← add_zero (graphForm I D B b (K S) q x w), ← h0]
        simp only [graphForm, Diagram.edgeWedge, ← Finset.sum_add_distrib, ← mul_add]
        refine Finset.sum_congr rfl fun c _ => congrArg _ (congrArg _
          (Finset.sum_congr rfl fun σ _ => congrArg _ ?_))
        rw [← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase _ _ hi,
          ← Finset.mul_prod_erase _ _ hi,
          Finset.prod_congr rfl fun h hh => hfactor (hne _ _ (hother h hh)) _ _ _,
          Finset.prod_congr rfl fun h hh => hfactor (hΔ' _ _ (hother h hh)) _ _ _, ← add_mul]
        refine congrArg (· * _) ?_
        generalize hs : D.slotPair (v, i) = s
        obtain rfl : s = (v, j) := hs.symm.trans hij
        exact congrArg (fun A : (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
          (E →L[ℝ] E →L[ℝ] ℝ) => A _ _ _) hadd
      · simp only [graphForm, Diagram.edgeWedge]
        refine Finset.sum_congr rfl fun c _ => congrArg _ (congrArg _
          (Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun h hh => ?_)))
        refine hfactor (hne _ _ ?_) _ _ _
        rintro ⟨h1, h2⟩
        obtain ⟨u, k⟩ := h
        obtain rfl := hinj h1
        exact hl ⟨k, (D.slotPair (u, k)).2, Prod.ext (hinj h2) rfl, hh⟩
  rw [← key Finset.univ]
  funext w
  simp only [graphForm, Diagram.edgeWedge]
  refine Finset.sum_congr rfl fun c _ => congrArg _ (congrArg _
    (Finset.sum_congr rfl fun σ _ => congrArg _ (Finset.prod_congr rfl fun h _ => ?_)))
  refine hfactor ?_ _ _ _
  by_cases hh : h.1 = (D.slotPair h).1
  · rw [← hh, hK _ _ (Finset.mem_univ _)]
  · have hne : P.proj (q (x h.1)) ≠ P.proj (q (x (D.slotPair h).1)) := by
      rw [hq, hq]
      exact hx.ne hh
    refine (heq _ _ hne).trans (hK' _ _ _ ?_).symm
    rintro ⟨v, -, h1, h2⟩
    exact hh ((hinj h1).trans (hinj h2).symm)

/-- **The integral of a graph sees the antisymmetric part of an edge from a vertex to itself.** -/
theorem isGraphIntegral_of_sub_swap [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} (hB : ∀ x y, B x y = B y x)
    (hinv : IsInvariantUnderAdjointAction I G B)
    (heq : ∀ p p' : P.E, P.proj p ≠ P.proj p' → L' p p' = L p p')
    (hJ : ∀ p v w ξ ζ, L' p p ![(v, v), (w, w)] ξ ζ - L' p p ![(v, v), (w, w)] ζ ξ =
      L p p ![(v, v), (w, w)] ξ ζ - L p p ![(v, v), (w, w)] ζ ξ)
    {r : ℝ} (h : IsGraphIntegral I o D B L r) : IsGraphIntegral I o D B L' r :=
  ⟨h.1, fun b hb q hq => isIntegralOverConfigurations_congr
    (fun x hx => by simp only [graphForm_eq_of_sub_swap
      (isBracketTensor_structureConstant hB hinv hb).cycle heq hq hJ hx])
    (h.2 b hb q hq)⟩

end FurtherNotions.SelfLoops

end
