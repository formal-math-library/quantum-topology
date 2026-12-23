/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.NormalCurve.SubSystem
import Canon.Surface.Peripheral

/-!
# Laminations by weighted curves

A rational `A`-lamination on a surface is a finite collection of disjoint simple closed curves
with rational weights, up to homotopy. The weights are positive, except on the curves that surround
a hole. A curve of weight zero may be removed, and two homotopic curves may be replaced by one of
them, with the sum of the weights (Fock and Goncharov, Definition 12.1).

A lamination is determined by the total weights of the homotopy classes of curves. This is the main
statement of the file.

## Main definitions

* `FockGoncharov.UnorientedHomotopic`: two closed curves without direction are homotopic.
* `FockGoncharov.WeightedCurves S`: the collections of disjoint simple closed curves with weights.
* `FockGoncharov.WeightedCurves.Move`: the three changes that do not change the lamination.
* `FockGoncharov.ALamination S`: the rational `A`-laminations on the surface `S`.
* `FockGoncharov.WeightedCurves.total`: the total weight of the curves in a homotopy class.

## Main statements

* `FockGoncharov.ALamination.mk_eq_mk_iff`: two collections are the same lamination exactly when the
  total weights of all homotopy classes agree.
-/

open scoped Manifold ContDiff
open Set

namespace FockGoncharov

section Homotopic

variable {X : Type*} [TopologicalSpace X] {γ γ' γ'' : ℝ → X}

/-- The closed curves `γ` and `γ'` of period `1` are *homotopic as curves without direction*: the
curve `γ` is freely homotopic to `γ'`, run forwards or backwards. -/
def UnorientedHomotopic (γ γ' : ℝ → X) : Prop :=
  ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ Surface.LoopHomotopic γ fun s => γ' (ε * s)

theorem _root_.Surface.LoopHomotopic.unorientedHomotopic (h : Surface.LoopHomotopic γ γ') :
    UnorientedHomotopic γ γ' :=
  ⟨1, Or.inl rfl, by simpa using h⟩

theorem UnorientedHomotopic.refl (hγ : Continuous γ) (hp : Function.Periodic γ 1) :
    UnorientedHomotopic γ γ :=
  (Surface.LoopHomotopic.refl hγ hp).unorientedHomotopic

theorem UnorientedHomotopic.symm (h : UnorientedHomotopic γ γ') : UnorientedHomotopic γ' γ := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  have h' := (h.comp_mul hε).symm
  have e : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simpa only [← mul_assoc, e, one_mul] using h'

theorem UnorientedHomotopic.trans (h : UnorientedHomotopic γ γ')
    (h' : UnorientedHomotopic γ' γ'') : UnorientedHomotopic γ γ'' := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨ε', hε', h'⟩ := h'
  refine ⟨ε' * ε, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  · simpa only [mul_assoc] using h.trans (h'.comp_mul hε)

theorem UnorientedHomotopic.congr_left (h : UnorientedHomotopic γ γ') :
    UnorientedHomotopic γ γ'' ↔ UnorientedHomotopic γ' γ'' :=
  ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

end Homotopic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]
  [IsManifold (𝓡∂ 2) ∞ S]

variable (S) in
/-- A *finite collection of disjoint simple closed curves with rational weights* on the surface `S`.
The curves are smooth, they have no self-intersections and do not meet each other, and none of them
bounds a disc. The weights are positive, except that a curve which surrounds a hole may have any
weight. -/
structure WeightedCurves where
  /-- The number of curves. -/
  size : ℕ
  /-- The curves, with the period `1`. -/
  curve : Fin size → ℝ → S
  /-- The weights of the curves. -/
  weight : Fin size → ℚ
  isCurveSystem : Surface.IsCurveSystem curve
  not_boundsSmoothDisk : ∀ i, ¬ Surface.BoundsSmoothDisk (range (curve i))
  weight_pos : ∀ i, ¬ Surface.IsPeripheralLoop (range (curve i)) → 0 < weight i

namespace WeightedCurves

/-- The changes of a collection of weighted curves that do not change the lamination. The curves may
be moved by homotopies and renumbered, a curve of weight zero may be removed, and one of two
homotopic curves may be removed when its weight is added to that of the other. -/
inductive Move : WeightedCurves S → WeightedCurves S → Prop
  | homotopic {L L' : WeightedCurves S} (σ : Fin L.size ≃ Fin L'.size)
      (hc : ∀ i, UnorientedHomotopic (L.curve i) (L'.curve (σ i)))
      (hw : ∀ i, L'.weight (σ i) = L.weight i) : Move L L'
  | remove {L L' : WeightedCurves S} (j : Fin L.size) (σ : {i // i ≠ j} ≃ Fin L'.size)
      (hj : L.weight j = 0) (hc : ∀ i, L'.curve (σ i) = L.curve i)
      (hw : ∀ i, L'.weight (σ i) = L.weight i) : Move L L'
  | merge {L L' : WeightedCurves S} (j k : Fin L.size) (hkj : k ≠ j)
      (σ : {i // i ≠ j} ≃ Fin L'.size) (hjk : UnorientedHomotopic (L.curve j) (L.curve k))
      (hc : ∀ i, L'.curve (σ i) = L.curve i)
      (hw : ∀ i, i.1 ≠ k → L'.weight (σ i) = L.weight i)
      (hk : L'.weight (σ ⟨k, hkj⟩) = L.weight j + L.weight k) : Move L L'

open Classical in
/-- The total weight of the curves of the collection that are homotopic to the closed curve `γ`. -/
noncomputable def total (L : WeightedCurves S) (γ : ℝ → S) : ℚ :=
  ∑ i, if UnorientedHomotopic (L.curve i) γ then L.weight i else 0

variable {L L' : WeightedCurves S}

/-- A curve of the collection is homotopic to itself. -/
theorem homotopic_self (L : WeightedCurves S) (i : Fin L.size) :
    UnorientedHomotopic (L.curve i) (L.curve i) :=
  .refl (L.isCurveSystem.contMDiff i).continuous (L.isCurveSystem.periodic i)

/-- Let `N` be a number attached to every closed curve that depends only on its homotopy class. The
changes do not change the sum of the numbers of the curves, multiplied by the weights. -/
theorem Move.sum_eq (h : Move L L') {N : (ℝ → S) → ℚ}
    (hN : ∀ γ γ', UnorientedHomotopic γ γ' → N γ = N γ') :
    ∑ i, L.weight i * N (L.curve i) = ∑ i, L'.weight i * N (L'.curve i) := by
  cases h with
  | homotopic σ hc hw =>
    exact Fintype.sum_equiv σ _ _ fun i => by rw [hw, hN _ _ (hc i)]
  | remove j σ hj hc hw =>
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, hj, zero_mul, zero_add]
    exact Fintype.sum_equiv σ _ _ fun i => by rw [hw, hc]
  | merge j k hkj σ hjk hc hw hk =>
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, ← Equiv.sum_comp σ,
      Fintype.sum_eq_add_sum_subtype_ne _ (⟨k, hkj⟩ : {i // i ≠ j}),
      Fintype.sum_eq_add_sum_subtype_ne (fun i => L'.weight (σ i) * _)
        (⟨k, hkj⟩ : {i // i ≠ j}), ← add_assoc]
    congr 1
    · rw [hc, hk, hN _ _ hjk, add_mul]
    · exact Finset.sum_congr rfl fun i _ => by rw [hc, hw _ fun e => i.2 (Subtype.ext e)]

/-- The changes do not change the total weights. -/
theorem Move.total_eq (h : Move L L') (γ : ℝ → S) : L.total γ = L'.total γ := by
  classical
  have := h.sum_eq (N := fun δ => if UnorientedHomotopic δ γ then 1 else 0)
    fun δ δ' hδ => if_congr hδ.congr_left rfl rfl
  simpa only [total, mul_ite, mul_one, mul_zero] using this

/-- Some curves of a collection, with new weights. -/
def restrict (L : WeightedCurves S) {n : ℕ} (f : Fin n → Fin L.size) (hf : Function.Injective f)
    (w : Fin n → ℚ) (hw : ∀ i, ¬ Surface.IsPeripheralLoop (range (L.curve (f i))) → 0 < w i) :
    WeightedCurves S where
  size := n
  curve i := L.curve (f i)
  weight := w
  isCurveSystem := L.isCurveSystem.comp_injective hf
  not_boundsSmoothDisk i := L.not_boundsSmoothDisk (f i)
  weight_pos := hw

/-- A collection of weighted curves whose curves are numbered by a finite type. -/
noncomputable def ofFintype {ι : Type*} [Fintype ι] (c : ι → ℝ → S) (w : ι → ℚ)
    (hc : ∀ i, Surface.IsCurveSystem fun _ : Fin 1 => c i)
    (hd : Pairwise (Function.onFun Disjoint fun i => range (c i)))
    (hb : ∀ i, ¬ Surface.BoundsSmoothDisk (range (c i)))
    (hw : ∀ i, ¬ Surface.IsPeripheralLoop (range (c i)) → 0 < w i) : WeightedCurves S where
  size := Fintype.card ι
  curve j := c ((Fintype.equivFin ι).symm j)
  weight j := w ((Fintype.equivFin ι).symm j)
  isCurveSystem :=
    { contMDiff := fun j => (hc _).contMDiff 0
      periodic := fun j => (hc _).periodic 0
      mfderiv_ne_zero := fun j => (hc _).mfderiv_ne_zero 0
      eq_imp := fun i j t t' h => by
        by_cases hij : i = j
        · subst hij
          exact ⟨rfl, ((hc _).eq_imp 0 0 t t' h).2⟩
        · exact absurd (h ▸ mem_range_self t') (disjoint_left.1
            (hd ((Fintype.equivFin ι).symm.injective.ne hij)) (mem_range_self t))
      isInteriorPoint := fun j => (hc _).isInteriorPoint 0 }
  not_boundsSmoothDisk j := hb _
  weight_pos j := hw _

/-- Multiplication of the weights by a positive number. -/
def scale (L : WeightedCurves S) (q : ℚ) (hq : 0 < q) : WeightedCurves S where
  size := L.size
  curve := L.curve
  weight i := q * L.weight i
  isCurveSystem := L.isCurveSystem
  not_boundsSmoothDisk := L.not_boundsSmoothDisk
  weight_pos i hi := mul_pos hq (L.weight_pos i hi)

/-- A collection is *reduced* when no curve has weight zero and no two curves are homotopic. -/
def IsReduced (L : WeightedCurves S) : Prop :=
  (∀ i, L.weight i ≠ 0) ∧ ∀ i j, UnorientedHomotopic (L.curve i) (L.curve j) → i = j

/-- The weight of a curve of a reduced collection is the total weight of its homotopy class. -/
theorem IsReduced.total_curve (h : L.IsReduced) (i : Fin L.size) :
    L.total (L.curve i) = L.weight i := by
  classical
  rw [total, Finset.sum_eq_single i, if_pos (L.homotopic_self i)]
  · exact fun j _ hji => if_neg fun hj => hji (h.2 j i hj)
  · exact fun hi => absurd (Finset.mem_univ i) hi

/-- A homotopy class of total weight not zero contains a curve of the collection. -/
theorem exists_of_total_ne_zero {γ : ℝ → S} (h : L.total γ ≠ 0) :
    ∃ i, UnorientedHomotopic (L.curve i) γ := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨i, by_contra fun hn => hi (if_neg hn)⟩

end WeightedCurves

variable (S) in
/-- The *rational `A`-laminations* on the surface `S`: the finite collections of disjoint simple
closed curves with rational weights, two collections being the same lamination when the changes of
`WeightedCurves.Move` lead from one to the other. -/
def ALamination : Type _ :=
  Quot (WeightedCurves.Move (S := S))

namespace ALamination

open WeightedCurves

/-- The lamination of a collection of weighted curves. -/
def mk (L : WeightedCurves S) : ALamination S :=
  Quot.mk _ L

/-- Every lamination has a reduced collection of curves. -/
theorem exists_isReduced (L : WeightedCurves S) :
    ∃ L' : WeightedCurves S, L'.IsReduced ∧ mk L' = mk L ∧
      ∃ f : Fin L'.size → Fin L.size, ∀ i, L'.curve i = L.curve (f i) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, L.size = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing L with
  | _ n ih =>
  subst hn
  -- the removal of a curve
  have key : ∀ (j : Fin L.size) (w : {i // i ≠ j} → ℚ)
      (hw : ∀ i, ¬ Surface.IsPeripheralLoop (range (L.curve i.1)) → 0 < w i),
      (∀ (L' : WeightedCurves S) (σ : {i // i ≠ j} ≃ Fin L'.size),
        (∀ i, L'.curve (σ i) = L.curve i) → (∀ i, L'.weight (σ i) = w i) → Move L L') →
      ∃ L' : WeightedCurves S, L'.IsReduced ∧ mk L' = mk L ∧
        ∃ f : Fin L'.size → Fin L.size, ∀ i, L'.curve i = L.curve (f i) := by
    intro j w hw hm
    let σ := Fintype.equivFin {i // i ≠ j}
    let L₁ := L.restrict (fun i => (σ.symm i).1)
      (Subtype.val_injective.comp σ.symm.injective) (fun i => w (σ.symm i)) fun i => hw _
    have hlt : L₁.size < L.size := by
      have := Fintype.card_subtype_lt (p := fun i => i ≠ j) (x := j) (not_not.2 rfl)
      rwa [Fintype.card_fin] at this
    obtain ⟨L', hL', he, f, hf⟩ := ih L₁.size hlt L₁ rfl
    refine ⟨L', hL', he.trans (Quot.sound (hm L₁ σ (fun i => ?_) fun i => ?_)).symm,
      fun i => (σ.symm (f i)).1, hf⟩
    · exact congrArg (fun i => L.curve (Subtype.val i)) (σ.symm_apply_apply i)
    · exact congrArg w (σ.symm_apply_apply i)
  by_cases hz : ∃ j, L.weight j = 0
  · obtain ⟨j, hj⟩ := hz
    exact key j (fun i => L.weight i) (fun i => L.weight_pos i) fun L' σ hc hw =>
      .remove j σ hj hc hw
  push Not at hz
  by_cases hm : ∃ j k, k ≠ j ∧ UnorientedHomotopic (L.curve j) (L.curve k)
  · -- the curve that is removed does not surround a hole, unless both curves do
    obtain ⟨j, k, hkj, hjk, hp⟩ : ∃ j k, k ≠ j ∧ UnorientedHomotopic (L.curve j) (L.curve k) ∧
        (¬ Surface.IsPeripheralLoop (range (L.curve k)) →
          ¬ Surface.IsPeripheralLoop (range (L.curve j))) := by
      obtain ⟨j, k, hkj, hjk⟩ := hm
      by_cases hj : Surface.IsPeripheralLoop (range (L.curve j))
      · exact ⟨k, j, hkj.symm, hjk.symm, fun h => absurd hj h⟩
      · exact ⟨j, k, hkj, hjk, fun _ => hj⟩
    refine key j (fun i => if i.1 = k then L.weight j + L.weight k else L.weight i)
      (fun i hi => ?_) fun L' σ hc hw =>
        .merge j k hkj σ hjk hc (fun i hi => (hw i).trans (if_neg hi)) ((hw _).trans (if_pos rfl))
    split_ifs with h
    · rw [h] at hi
      exact add_pos (L.weight_pos j (hp hi)) (L.weight_pos k hi)
    · exact L.weight_pos i hi
  · push Not at hm
    exact ⟨L, ⟨hz, fun i j h => by_contra fun hij => hm i j (Ne.symm hij) h⟩, rfl, id, fun _ => rfl⟩

/-- Let `N` be a number attached to every closed curve that depends only on its homotopy class. The
sum of the numbers of the curves, multiplied by the weights, depends only on the lamination. -/
theorem sum_eq_of_mk_eq {L L' : WeightedCurves S} (h : mk L = mk L') {N : (ℝ → S) → ℚ}
    (hN : ∀ γ γ', UnorientedHomotopic γ γ' → N γ = N γ') :
    ∑ i, L.weight i * N (L.curve i) = ∑ i, L'.weight i * N (L'.curve i) :=
  congrArg (Quot.lift (fun L : WeightedCurves S => ∑ i, L.weight i * N (L.curve i))
    fun _ _ h => h.sum_eq hN) h

/-- The total weights do not depend on the collection of curves. -/
theorem total_eq_of_mk_eq {L L' : WeightedCurves S} (h : mk L = mk L') (γ : ℝ → S) :
    L.total γ = L'.total γ :=
  congrArg (Quot.lift (total · γ) fun _ _ h => h.total_eq γ) h

/-- **The total weights determine the lamination.** Two collections of weighted curves are the same
lamination exactly when every homotopy class of curves has the same total weight in both. -/
theorem mk_eq_mk_iff {L L' : WeightedCurves S} : mk L = mk L' ↔ ∀ γ, L.total γ = L'.total γ := by
  refine ⟨total_eq_of_mk_eq, fun h => ?_⟩
  obtain ⟨K, hK, he, -⟩ := exists_isReduced L
  obtain ⟨K', hK', he', -⟩ := exists_isReduced L'
  have ht (γ : ℝ → S) : K.total γ = K'.total γ := by
    rw [total_eq_of_mk_eq he, total_eq_of_mk_eq he', h]
  have hex (i : Fin K.size) : ∃ i', UnorientedHomotopic (K'.curve i') (K.curve i) :=
    exists_of_total_ne_zero (by rw [← ht, hK.total_curve]; exact hK.1 i)
  have hex' (i' : Fin K'.size) : ∃ i, UnorientedHomotopic (K.curve i) (K'.curve i') :=
    exists_of_total_ne_zero (by rw [ht, hK'.total_curve]; exact hK'.1 i')
  choose f hf using hex
  choose g hg using hex'
  let σ : Fin K.size ≃ Fin K'.size :=
    ⟨f, g, fun i => hK.2 _ _ ((hg _).trans (hf i)), fun i => hK'.2 _ _ ((hf _).trans (hg i))⟩
  rw [← he, ← he']
  refine Quot.sound (.homotopic σ (fun i => (hf i).symm) fun i => ?_)
  rw [← hK'.total_curve, ← hK.total_curve, ht]
  classical
  exact Finset.sum_congr rfl fun j _ => if_congr
    ⟨fun h => h.trans (hf i), fun h => h.trans (hf i).symm⟩ rfl rfl

end ALamination

end FockGoncharov
