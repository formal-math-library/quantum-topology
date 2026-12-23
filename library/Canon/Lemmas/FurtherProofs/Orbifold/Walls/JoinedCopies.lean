/-
Joined families of copies on the parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Copies
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Corners
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Replicas

/-!
# Joined families of copies

Two four-orbifolds correspond to each other, up to a compact set, and so do a wall in the first one
and a wall in the second one.  Families of equations are given on both sides of the first wall, and
copies of them on both sides of the second one.  Both pairs are joined.

## Main results

* `FurtherProofs.Orbifold.WallPart.Neck.halves_eq`: the halves of both necks.
* `FurtherProofs.Orbifold.WallPart.Neck.Joins.isCopyAt`: **joined families of copies** are copies
  of the joined families.
-/

open scoped Manifold
open Set Manifold
open FurtherProofs.InstantonKnot (Slab)
open FurtherProofs.PropertyP (FormSpace toHalf toHalf_eq halfCut_eq_zero)

namespace FurtherProofs.Orbifold

section Half

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {L : Type*} [TopologicalSpace L] [OrbifoldSpace I L] [MeasurableSpace L]
  [BorelSpace L] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I R] {T : MetricFrame I M 4}
  {T₁ : MetricFrame I L 4} {T₂ : MetricFrame I R 4} {F : QuaternionBundle T}
  {F₁ : QuaternionBundle T₁} {s : L → ℝ} {s' : R → ℝ} {r c c' : ℝ} {X : LongNeck T₁ s T₂ s' T r}
  {M' : Type*} [TopologicalSpace M'] [OrbifoldSpace I M'] [MeasurableSpace M'] [BorelSpace M']
  {L' : Type*} [TopologicalSpace L'] [OrbifoldSpace I L'] [MeasurableSpace L'] [BorelSpace L']
  {R' : Type*} [TopologicalSpace R'] [OrbifoldSpace I R'] {T' : MetricFrame I M' 4}
  {T₁' : MetricFrame I L' 4} {T₂' : MetricFrame I R' 4} {F' : QuaternionBundle T'}
  {F₁' : QuaternionBundle T₁'} {σ : L' → ℝ} {σ' : R' → ℝ} {X' : LongNeck T₁' σ T₂' σ' T' r}
  {Λ Λ₁ Λ' Λ₁' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ₁']
  [NormedSpace ℝ Λ₁'] {P : Family F Λ} {l : Λ} {P₁ : Family F₁ Λ₁} {l₁ : Λ₁} {P' : Family F' Λ'}
  {l' : Λ'} {P₁' : Family F₁' Λ₁'} {l₁' : Λ₁'} {C : Set M} {C₁ : Set L}

/-- The joined terms vanish where those of the half do. -/
private theorem eq_zero_of_isHalfAt [T2Space L] (h : X.IsHalfAt c P l P₁ l₁) (hc : c < r)
    (hX : F₁.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hC : ∀ x ∈ X.left.source, x ∈ C₁ → X.left x ∈ C)
    (hP : ∀ {A y}, F₁.IsConnection A → y ∉ C₁ → P₁.term l₁ A y = 0) {y : M} (hy : X.time y ≤ 0)
    (hyC : y ∉ C) {A : M → FormSpace} (hA : F.IsConnection A) : P.term l A y = 0 := by
  obtain ⟨h1, h2⟩ := X.apply_left_symm (hy.trans_lt X.pos)
  obtain ⟨A₁, hA₁, h3⟩ := LongNeck.exists_isConnection hX hA (c := r) (by linarith [X.pos])
  have h4 := X.left.right_inv h1
  rw [← h4, h.term_eq hA hA₁ (by linarith) fun z hz => h3 z ?_]
  · exact hP hA₁ fun h5 => hyC (h4 ▸ hC _ (X.left.map_target h1) h5)
  · exact (le_max_right _ _).trans (hz.trans_le (max_le hc.le (by linarith)))

/-- The joined data on the halves of copies. -/
private theorem eq_of_isHalfAt (h : X.IsHalfAt c P l P₁ l₁) (h' : X'.IsHalfAt c' P' l' P₁' l₁')
    (hr : 2 ≤ r) (hc : c < r) (hc' : c' < r)
    (hX : F₁.toMetricBundle.IsIdentification F.toMetricBundle X.left)
    (hX' : F₁'.toMetricBundle.IsIdentification F'.toMetricBundle X'.left) {j : M' → M}
    {j₁ : L' → L} (hs : ∀ x, s (j₁ x) = σ x)
    (hj : ∀ x ∈ X'.left.source, j (X'.left x) = X.left (j₁ x))
    (hC : ∀ x ∈ X.left.source, x ∈ C₁ → X.left x ∈ C) {D : M' → Matrix (Fin 4) (Fin 4) ℝ}
    {D₁ : L' → Matrix (Fin 4) (Fin 4) ℝ} (hD : ∀ x ∈ X'.left.source, D₁ x = D (X'.left x))
    (hP : P₁'.IsCopyAt l₁' P₁ l₁ j₁ C₁ D₁) {y : M'} (hy : X'.time y ≤ 0) :
    X.time (j y) = X'.time y ∧ (P'.metric l').toFun y = (P.metric l).toFun (j y) * D y ∧
      ∀ A' A, F'.IsConnection A' → F.IsConnection A → (∀ x, j x ∈ C → A' x = A (j x)) →
        P'.term l' A' y = P.term l A (j y) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ X'.left.source, X'.left x = y :=
    have h1 := (X'.apply_left_symm (hy.trans_lt X'.pos)).1
    ⟨_, X'.left.map_target h1, X'.left.right_inv h1⟩
  have h2 := X'.isNeckHalf_left.apply_eq x (X'.isNeckHalf_left.source_eq.subset hx)
  have h3 := hs x
  have hjs {z} (hz : z ∈ X'.left.source) : j₁ z ∈ X.left.source :=
    X.isNeckHalf_left.source_eq.superset
      ((hs z).trans_lt (X'.isNeckHalf_left.source_eq.subset hz))
  refine ⟨?_, ?_, fun A' A hA' hA hAA' => ?_⟩
  · rw [hj x hx, X.isNeckHalf_left.apply_eq _ (X.isNeckHalf_left.source_eq.subset (hjs hx)), h2, h3]
  · rw [h'.metric_eq (by linarith), hP.metric_eq, hj x hx, h.metric_eq (by linarith), hD x hx]
  have h4 {z} (hz : max c (s z) = max c (s (j₁ x))) : s z ≤ r + 1 := by
    linarith [(le_max_right c (s z)).trans (hz.trans_le (max_le hc.le (by linarith)))]
  have h4' {z} (hz : max c' (σ z) = max c' (σ x)) : σ z ≤ r + 1 := by
    linarith [(le_max_right c' (σ z)).trans (hz.trans_le (max_le hc'.le (by linarith)))]
  have h5 := X.isNeckHalf_left.isConnection_toHalf hX X.isNeckTime_left hr hA
  have h5' := X'.isNeckHalf_left.isConnection_toHalf hX' X'.isNeckTime_left hr hA'
  rw [hj x hx, h'.term_eq hA' h5' (by linarith) fun z hz => (toHalf_eq (h4' hz)).symm,
    h.term_eq hA h5 (by linarith) fun z hz => (toHalf_eq (h4 hz)).symm]
  refine hP.term_eq x h5' h5 fun z hz => ?_
  rw [toHalf, toHalf, hs]
  by_cases hz' : z ∈ X'.left.source
  · rw [hAA' _ (hj z hz' ▸ hC _ (hjs hz') hz), hj z hz']
  · have h6 : 2 * r ≤ σ z := not_lt.1 fun h6 => hz' (X'.isNeckHalf_left.source_eq.superset h6)
    rw [halfCut_eq_zero (by linarith), zero_smul, zero_smul]

end Half

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {M' : Type} [TopologicalSpace M'] [T2Space M'] [MeasurableSpace M']
  [BorelSpace M'] [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M']
  {T' : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M' 4} {F' : QuaternionBundle T'} {r : ℝ}
  {i : OpenPartialHomeomorph M' M} {K : Set M'} {κ κ₁ κ₂ κ₃ κ₄ : Type} {N : κ → SliceDatum (𝓡 3)}
  {N₁ : κ₁ → SliceDatum (𝓡 3)} {N₂ : κ₂ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {ε₁ : κ₁ → ℝ} {ε₂ : κ₂ → ℝ}
  {w : ∀ k, Wall F (N k) r} {w₁ : ∀ k, Wall F (N₁ k) r} {w₂ : ∀ k, Wall F (N₂ k) r}
  {w' : ∀ k, Wall F' (N k) r} {w₁' : ∀ k, Wall F' (N₁ k) r} {w₂' : ∀ k, Wall F' (N₂ k) r}
  {X : WallPart w ε} {Y : WallPart w₁ ε₁} {Z : WallPart w₂ ε₂} {X' : WallPart w' ε}
  {Y' : WallPart w₁' ε₁} {Z' : WallPart w₂' ε₂} {L : SliceDatum (𝓡 3)} {u : Wall F L r}
  {u' : Wall F' L r} {N₃ : κ₃ → SliceDatum (𝓡 3)} {N₄ : κ₄ → SliceDatum (𝓡 3)} {ε₃ : κ₃ → ℝ}
  {ε₄ : κ₄ → ℝ} {a b c} {n : X.Neck Y Z u N₃ N₄ ε₃ ε₄ a b c}
  {n' : X'.Neck Y' Z' u' N₃ N₄ ε₃ ε₄ a b c} {S : Slab r} {t : ℝ} {Λ Λ₁ Λ₂ Λ' Λ₁' Λ₂' : Type}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁]
  [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ']
  [NormedAddCommGroup Λ₁'] [NormedSpace ℝ Λ₁'] [NormedAddCommGroup Λ₂'] [NormedSpace ℝ Λ₂']
  {P : Family X.bundle Λ} {l : Λ} {P₁ : Family Y.bundle Λ₁} {l₁ : Λ₁} {P₂ : Family Z.bundle Λ₂}
  {l₂ : Λ₂} {P' : Family X'.bundle Λ'} {l' : Λ'} {P₁' : Family Y'.bundle Λ₁'} {l₁' : Λ₁'}
  {P₂' : Family Z'.bundle Λ₂'} {l₂' : Λ₂'} {jX : X'.part → X.part} {jY : Y'.part → Y.part}
  {jZ : Z'.part → Z.part} {C : Set M} {D : M' → Matrix (Fin 4) (Fin 4) ℝ}

/-- Joined families in the frames of the wall. -/
private theorem WallPart.Neck.Joins.exists_isHalfAt (h : n.Joins S t P l P₁ l₁ P₂ l₂) :
    ∃ (q : Family (X.bundle.stretch n.metric) Unit) (c : ℝ), c < r ∧
      n.neck.IsHalfAt c q () P₁ l₁ ∧ n.neck.swap.IsHalfAt c q () P₂ l₂ ∧
        (∀ y, (P.metric l).toFun y =
          (n.neck.longer S t).toFun y * (q.metric ()).toFun y * n.metric.toFun y) ∧
        ∀ A, X.bundle.IsConnection A → P.term l A = q.term () (n.metric.components A) := by
  obtain ⟨q, ⟨c, -, hc, k₁, k₂⟩, hm, hq⟩ := h
  refine ⟨q, c, hc, k₁, k₂, fun y => ?_, fun A hA => ?_⟩
  · have h1 : (P.metric l).toFun y * (n.metric.toFun y)⁻¹ =
        (n.neck.longer S t).toFun y * (q.metric ()).toFun y := congrArg (fun G => G.toFun y) hm
    rw [← h1, Matrix.nonsing_inv_mul_cancel_right _ _ (n.metric.det_pos y).ne'.isUnit]
  · rw [← hq _ ((X.bundle.isConnection_components _).2 hA)]
    exact (Family.term_stretch ..).symm

omit [T2Space M] [T2Space M'] in
/-- **The halves of both necks** correspond to each other. -/
theorem WallPart.Neck.halves_eq (n : X.Neck Y Z u N₃ N₄ ε₃ ε₄ a b c)
    (n' : X'.Neck Y' Z' u' N₃ N₄ ε₃ ε₄ a b c) (hu : u'.IsReplica u i K)
    (hX : ∀ x : X'.part, (x : M') ∈ i.source ∧ (jX x : M) = i x) (hY : ∀ x, (jY x : M) = i x)
    (hZ : ∀ x, (jZ x : M) = i x) :
    (∀ x, placeTime r (u.place (jY x)) = placeTime r (u'.place x)) ∧
      (∀ x, placeTime r (-u.place (jZ x)) = placeTime r (-u'.place x)) ∧
      (∀ x ∈ n'.neck.left.source, jX (n'.neck.left x) = n.neck.left (jY x)) ∧
        ∀ x ∈ n'.neck.right.source, jX (n'.neck.right x) = n.neck.right (jZ x) := by
  have hp {x : M'} (hx : x ∈ i.source) (hx' : u'.place x < r + 4) : u.place (i x) = u'.place x := by
    have h1 := hu.min_place hx
    rw [min_eq_left hx'.le] at h1
    rcases min_choice (u.place (i x)) (r + 4) with h2 | h2 <;> linarith
  have hp' {x : M'} (hx : x ∈ i.source) :
      placeTime r (-u.place (i x)) = placeTime r (-u'.place x) := by
    rcases lt_or_ge (u'.place x) (r + 4) with h1 | h1
    · rw [hp hx h1]
    · have h2 := hu.min_place hx
      rw [min_eq_right h1, min_eq_right_iff] at h2
      rw [placeTime_of_le (by linarith), placeTime_of_le (by linarith)]
  have hY' (x : Y'.part) : placeTime r (u.place (jY x)) = placeTime r (u'.place x) := by
    obtain ⟨h1, h2⟩ := n'.mem_left_iff.1 x.2
    rw [hY, hp (hX ⟨x, h1⟩).1 (by linarith)]
  have hZ' (x : Z'.part) : placeTime r (-u.place (jZ x)) = placeTime r (-u'.place x) := by
    rw [hZ, hp' (hX ⟨x, (n'.mem_right_iff.1 x.2).1⟩).1]
  refine ⟨hY', hZ', fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : jY x ∈ n.neck.left.source := n.neck.isNeckHalf_left.source_eq.superset
      ((hY' x).trans_lt (n'.neck.isNeckHalf_left.source_eq.subset hx))
    exact Subtype.ext (by rw [(hX _).2, n'.coe_left x hx, n.coe_left _ h1, hY])
  · have h1 : jZ x ∈ n.neck.right.source := n.neck.isNeckHalf_right.source_eq.superset
      ((hZ' x).trans_lt (n'.neck.isNeckHalf_right.source_eq.subset hx))
    exact Subtype.ext (by rw [(hX _).2, n'.coe_right x hx, n.coe_right _ h1, hZ])

/-- **Joined families of copies** are copies of the joined family. -/
theorem WallPart.Neck.Joins.isCopyAt (h : n.Joins S t P l P₁ l₁ P₂ l₂)
    (h' : n'.Joins S t P' l' P₁' l₁' P₂' l₂') (hr : 2 ≤ r) (ht : 0 ≤ t) (hu : u'.IsReplica u i K)
    (hX : ∀ x : X'.part, (x : M') ∈ i.source ∧ (jX x : M) = i x) (hY : ∀ x, (jY x : M) = i x)
    (hZ : ∀ x, (jZ x : M) = i x) (hD : ∀ x ∉ K, D x = 1)
    (h₁ : P₁'.IsCopyAt l₁' P₁ l₁ jY {x | (x : M) ∈ C} fun x => D x)
    (h₂ : P₂'.IsCopyAt l₂' P₂ l₂ jZ {x | (x : M) ∈ C} fun x => D x) :
    P'.IsCopyAt l' P l jX {x | (x : M) ∈ C} fun x => D x := by
  obtain ⟨q, c, hc, k₁, k₂, hm, hq⟩ := h.exists_isHalfAt
  obtain ⟨q', c', hc', k₁', k₂', hm', hq'⟩ := h'.exists_isHalfAt
  obtain ⟨hY', hZ', hl, hl'⟩ := n.halves_eq n' hu hX hY hZ
  have hC (x) (hx : x ∈ n.neck.left.source) (hxC : (x : M) ∈ C) :
      n.neck.left x ∈ {x : X.part | (x : M) ∈ C} :=
    show (n.neck.left x : M) ∈ C from (n.coe_left x hx).symm ▸ hxC
  have hC' (x) (hx : x ∈ n.neck.right.source) (hxC : (x : M) ∈ C) :
      n.neck.right x ∈ {x : X.part | (x : M) ∈ C} :=
    show (n.neck.right x : M) ∈ C from (n.coe_right x hx).symm ▸ hxC
  have key (y : X'.part) : n.neck.time (jX y) = n'.neck.time y ∧
      (q'.metric ()).toFun y = (q.metric ()).toFun (jX y) * D y ∧
        ∀ B' B, (X'.bundle.stretch n'.metric).IsConnection B' →
          (X.bundle.stretch n.metric).IsConnection B → (∀ x, (jX x : M) ∈ C → B' x = B (jX x)) →
            q'.term () B' y = q.term () B (jX y) := by
    rcases le_total (n'.neck.time y) 0 with hy | hy
    · exact eq_of_isHalfAt (D := fun x => D x) k₁ k₁' hr hc hc' n.joinsEnds.isIdentification_left
        n'.joinsEnds.isIdentification_left hY' hl hC (fun x hx => by rw [n'.coe_left x hx]) h₁ hy
    · obtain ⟨h1, h2⟩ := eq_of_isHalfAt (X := n.neck.swap) (X' := n'.neck.swap) (D := fun x => D x)
        k₂ k₂' hr hc hc' n.joinsEnds.isIdentification_right n'.joinsEnds.isIdentification_right hZ'
        hl' hC' (fun x hx => by rw [LongNeck.swap_left, n'.coe_right x hx]) h₂ (neg_nonpos.2 hy)
      exact ⟨neg_injective h1, h2⟩
  have hG (x : X'.part) : n'.metric.toFun x = n.metric.toFun (jX x) := by
    rw [n'.metric_eq, n.metric_eq, (hX x).2, hu.metric_eq (hX x).1]
  refine ⟨fun x => ?_, fun {A y} hA hy => ?_, fun {A' A} x hA' hA hAA' => ?_⟩
  · obtain ⟨h1, h2, -⟩ := key x
    have h3 : (n'.neck.longer S t).toFun x = (n.neck.longer S t).toFun (jX x) := by
      rw [n'.joinsEnds.longer_eq S ht, n.joinsEnds.longer_eq S ht, h1]
    rw [hm', hm, h3, h2, hG]
    by_cases hx : (x : M') ∈ K
    · rw [← hG, n'.metric_eq, u'.metric_eq_one (disjoint_left.1 hu.disjoint_core hx), mul_one,
        mul_one, mul_assoc]
    · rw [hD _ hx, mul_one, mul_one]
  · have h1 := (X.bundle.isConnection_components n.metric).2 hA
    rw [hq A hA]
    rcases le_total (n.neck.time y) 0 with h2 | h2
    · exact eq_zero_of_isHalfAt k₁ hc n.joinsEnds.isIdentification_left hC h₁.eq_zero h2 hy h1
    · exact eq_zero_of_isHalfAt k₂ hc n.joinsEnds.isIdentification_right hC' h₂.eq_zero
        (neg_nonpos.2 h2) hy h1
  · rw [hq' A' hA', hq A hA]
    refine (key x).2.2 _ _ ((X'.bundle.isConnection_components _).2 hA')
      ((X.bundle.isConnection_components _).2 hA) fun z hz => ?_
    ext i : 1
    rw [n'.metric.components_apply, n.metric.components_apply, hG, hAA' z hz]

end FurtherProofs.Orbifold
