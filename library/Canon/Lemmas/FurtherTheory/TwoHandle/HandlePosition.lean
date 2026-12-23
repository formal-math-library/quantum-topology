/-
The position of the circles of a triple with a handle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Stabilisation.Triple

/-!
# A component more

Let a triple be subordinate to a framed link.  The three circles of a handle away from the
homotopies of the triple add a component: the second is its meridian and the third its framing.

## Main results

* `FloerTheory.AbsoluteGrading.IsHandleSetting.hasSubordinatePosition`: the position of the circles.
-/

open Set FloerAnalysis FloerAnalysis.Stab HeegaardFloer Manifold3

noncomputable section

namespace FloerTheory.AbsoluteGrading.IsHandleSetting

variable {D : PointedDiagram} {C : BoundaryCoordinates D.Surface 1} {z : D.Surface}
  {a b c : Fin D.d → Circle → D.Surface} {δ : Fin 3 → Circle → AngleTorus}

/-- **The circles of a handle are a component more** of a triple whose homotopies avoid the disc. -/
theorem hasSubordinatePosition (h : IsHandleSetting C z a b c δ) {σ : Equiv.Perm (Fin D.d)}
    {L : Finset (Fin D.d)} (hdisj : ∀ i j, j ≠ σ i → Disjoint (range (b i)) (range (c j)))
    (hL : ∀ i ∈ L, (range (b i) ∩ range (c (σ i))).ncard = 1)
    (hnot : ∀ i ∉ L, (range (b i) ∩ range (c (σ i))).ncard = 2 ∧
      ∃ F : unitInterval × Circle → D.Surface, Continuous F ∧ (∀ u, F (0, u) = b i u) ∧
        Function.Injective (fun u => F (1, u)) ∧ range (fun u => F (1, u)) = range (c (σ i)) ∧
        (∀ p, F p ∉ insert z (otherCircles b ∅ i ∪ otherCircles c ∅ (σ i))) ∧
        ∀ p, F p ∉ (C.coord 0).source) :
    HasSubordinatePosition (modelCircles D C b (δ 1)) (modelCircles D C c (δ 2)) (oldMap C z)
      (L.card + 1) := by
  have hb := fun i t => (h.mem_source i t).2.1
  have hc := fun i t => (h.mem_source i t).2.2
  let e : Equiv.Perm (Fin (D.d + 1)) :=
    finSuccEquivLast.trans (σ.optionCongr.trans finSuccEquivLast.symm)
  have e1 : ∀ i, e i.castSucc = (σ i).castSucc := fun i => by simp [e]
  have e2 : e (Fin.last D.d) = Fin.last D.d := by simp [e]
  have hmix : ∀ i, Disjoint (range (oldMap C ∘ b i)) (range (newMap C ∘ δ 2)) := fun i =>
    disjoint_range_oldMap_newMap h.target (hb i) (h.handle.notMem 2)
  have hmix' : ∀ i, Disjoint (range (oldMap C ∘ c i)) (range (newMap C ∘ δ 1)) := fun i =>
    disjoint_range_oldMap_newMap h.target (hc i) (h.handle.notMem 1)
  have hold : ∀ i j, range (oldMap C ∘ b i) ∩ range (oldMap C ∘ c j) =
      oldMap C '' (range (b i) ∩ range (c j)) := fun i j => by
    rw [range_comp, range_comp, (oldMap C).injOn.image_inter (range_subset_iff.2 (hb i))
      (range_subset_iff.2 (hc j))]
  have hcard : ∀ i j, (range (oldMap C ∘ b i) ∩ range (oldMap C ∘ c j)).ncard =
      (range (b i) ∩ range (c j)).ncard := fun i j => by
    rw [hold, ((oldMap C).injOn.mono
      (inter_subset_left.trans (range_subset_iff.2 (hb i)))).ncard_image]
  have hother : ∀ {g : Fin D.d → Circle → D.Surface} {k i} {q : D.Surface},
      (∀ i t, g i t ∈ (oldMap C).source) → q ∈ (oldMap C).source →
      oldMap C q ∈ otherCircles (modelCircles D C g (δ k)) ∅ i.castSucc →
      q ∈ otherCircles g ∅ i := by
    intro g k i q hg hq hm
    simp only [otherCircles, empty_union, mem_iUnion] at hm ⊢
    obtain ⟨j, hj, t, ht⟩ := hm
    induction j using Fin.lastCases with
    | last =>
      simp only [modelCircles, Fin.snoc_last] at ht
      exact absurd ⟨_, ⟨t, rfl⟩, ht⟩ (oldMap_notMem_newMap_image C hq
        (disjoint_right.2 (forall_mem_range.2 (h.handle.notMem k))) h.target)
    | cast j =>
      simp only [modelCircles, Fin.snoc_castSucc] at ht
      exact ⟨j, fun e => hj (congrArg Fin.castSucc e), t, (oldMap C).injOn (hg j t) hq ht⟩
  refine ⟨e, L.map Fin.castSuccEmb ∪ {Fin.last D.d}, ?_, fun i j hij => ?_, fun i hi => ?_,
    fun i hi => ?_⟩
  · rw [Finset.card_union_of_disjoint (by simp), Finset.card_map, Finset.card_singleton]
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd e2.symm hij
      | cast j => simpa [modelCircles] using (hmix' j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [modelCircles] using hmix i
      | cast j =>
        simp only [modelCircles, Fin.snoc_castSucc]
        rw [disjoint_iff_inter_eq_empty, hold, image_eq_empty, ← disjoint_iff_inter_eq_empty]
        exact hdisj i j fun hj => hij (hj ▸ (e1 i).symm)
  · induction i using Fin.lastCases with
    | last =>
      obtain ⟨p, hp⟩ := h.handle.meet_once 1 2 (by decide)
      rw [e2]
      simp only [modelCircles, Fin.snoc_last, range_comp]
      rw [← (newMap C).injOn.image_inter
        (range_subset_iff.2 fun t => mem_newMap_source h.target (h.handle.notMem 1 t))
        (range_subset_iff.2 fun t => mem_newMap_source h.target (h.handle.notMem 2 t)), hp,
        image_singleton, ncard_singleton]
    | cast i =>
      rw [e1]
      simp only [modelCircles, Fin.snoc_castSucc]
      rw [hcard, hL i (by simpa using hi)]
  · induction i using Fin.lastCases with
    | last => simp at hi
    | cast i =>
      obtain ⟨h2, F, hF, hF0, hinj, hr, hoff, hdisc⟩ := hnot i (by simpa using hi)
      have hFs : ∀ p, F p ∈ (oldMap C).source := fun p => mem_oldMap_source (hdisc p)
      rw [e1]
      simp only [modelCircles, Fin.snoc_castSucc]
      refine ⟨(hcard _ _).trans h2, fun p => oldMap C (F p),
        (oldMap C).continuousOn.comp_continuous hF hFs, fun u => congrArg _ (hF0 u),
        fun u v huv => hinj ((oldMap C).injOn (hFs _) (hFs _) huv), ?_, fun p hp => ?_⟩
      · rw [range_comp (oldMap C) (c (σ i)), ← hr, ← range_comp]
        rfl
      · rcases hp with hp | hp | hp
        · exact hoff p (Or.inl ((oldMap C).injOn (hFs p) (mem_oldMap_source h.basepoint_notMem) hp))
        · exact hoff p (Or.inr (Or.inl (hother hb (hFs p) hp)))
        · exact hoff p (Or.inr (Or.inr (hother hc (hFs p) hp)))

end FloerTheory.AbsoluteGrading.IsHandleSetting

end
