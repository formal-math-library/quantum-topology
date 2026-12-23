import Canon.Lemmas.Links3.Hopf.StrandProducts

/-!
# The universal invariant as a sum

Let `R = ∑ α ⊗ β` and `R⁻¹ = ∑ α' ⊗ β'`.  The universal invariant of a bottom tangle is the sum,
over the choices of a summand at each crossing of a diagram, of the tensors `x₁ ⊗ ⋯ ⊗ xₙ`, where
`xᵢ` is the product of the elements on the `i`-th component in the order opposite to its direction.

## Main definitions

* `Hopf.strandElement`: the element on a strand where it enters a piece of the diagram.

## Main results

* `Hopf.universalInvariant_eq_sum`: the formula.
-/

open TensorProduct Diagram Diagram.Sliced

namespace Hopf

open Published3.Links.BeadProduct Published3.Links.BeadDecoration Published3.Links.StrandProducts

variable (k : Type*) {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The element that the universal invariant puts on a strand where it enters a piece of a diagram
at the end `e`, when the crossing `c` carries the pure tensor of the pair `φ c`.  At a crossing it
is the first factor if the strand passes under and the second one if it passes over, in both cases
with the antipode applied unless the strand is directed downwards.  At a minimum it is `g` and at a
maximum `g⁻¹` if the strand is directed from left to right.  Elsewhere it is `1`. -/
noncomputable def strandElement (g : A) (φ : ℕ × ℕ → A × A) (w : List (List Elementary))
    (e : ℕ × Bool × ℕ) : A :=
  match pieceAt w e with
  | none => 1
  | some (p, x, l) =>
    if x.isCross then
      (if e.2.1 then LinearMap.id else HopfAlgebra.antipode k)
        (if x.over (e.2.1, l) then (φ (e.1, p)).2 else (φ (e.1, p)).1)
    else if x = .min ∧ l = 0 then g else if x = .max ∧ l = 0 then Ring.inverse g else 1

variable {k}

theorem strandElement_eq (g : A) (φ : ℕ × ℕ → A × A) (w : List (List Elementary))
    (e : ℕ × Bool × ℕ) : strandElement k g φ w e =
      ((tangleBeadAt w e).map (value k g (Ring.inverse g) φ)).prod := by
  rw [strandElement, tangleBeadAt]
  rcases pieceAt w e with _ | ⟨i, x, a⟩
  · rfl
  · cases x <;> rcases a with _ | a <;> rcases e.2.1 with _ | _ <;>
      simp [value, rawValue, Elementary.isCross]

/-- A product of beads is a sum over the choices of summands at the crossings, when every crossing
has one first and one second leg. -/
theorem beadProduct_eq_sum (R : A ⊗[k] A) (g : A) {n : ℕ} (b : Fin n → List Bead)
    {K : Finset (ℕ × ℕ)} {neg : ℕ × ℕ → Prop} [DecidablePred neg]
    (hK : ∀ i c s inv anti, (i, Sum.inl (c, s, inv, anti)) ∈ beadSlots (List.ofFn b) →
      c ∈ K ∧ (inv = true ↔ neg c))
    (hone : ∀ c ∈ K, ∀ s, (beadSlots (List.ofFn b)).countP (isLeg c s) = 1)
    {S : K → Finset (A × A)}
    (hS : ∀ c : K, ∑ a ∈ S c, a.1 ⊗ₜ[k] a.2 = if neg c then Ring.inverse R else R) :
    beadProduct k R g n (List.ofFn b) =
      ∑ f ∈ Fintype.piFinset S, PiTensorProduct.tprod k fun i =>
        ((b i).map (value k g (Ring.inverse g) (Function.extend Subtype.val f 0))).prod := by
  obtain ⟨T, hT⟩ : ∃ T : MultilinearMap k (fun _ : K => A ⊗[k] A)
      (PiTensorProduct k fun _ : Fin n => A), ∀ Y, T Y =
        total n (Function.extend Subtype.val Y 0) g (Ring.inverse g) (beadSlots (List.ofFn b)) := by
    have hext (Y : K → A ⊗[k] A) (c : K) (z : A ⊗[k] A) :
        Function.extend Subtype.val (Function.update Y c z) (0 : ℕ × ℕ → A ⊗[k] A) =
          Function.update (Function.extend Subtype.val Y 0) c.1 z := by
      funext c'
      by_cases h : c' ∈ K
      · lift c' to K using h
        rw [Subtype.val_injective.extend_apply]
        rcases eq_or_ne c' c with rfl | hc
        · simp
        · rw [Function.update_of_ne hc, Function.update_of_ne (Subtype.coe_ne_coe.mpr hc),
            Subtype.val_injective.extend_apply]
      · have hc : ¬∃ x : K, x.1 = c' := fun ⟨x, hx⟩ => h (hx ▸ x.2)
        have hne : c' ≠ c.1 := fun e => h (e ▸ c.2)
        rw [Function.update_of_ne hne, Function.extend_apply' _ _ _ hc,
          Function.extend_apply' _ _ _ hc]
    refine ⟨MultilinearMap.mk' (fun Y => total n (Function.extend Subtype.val Y 0) g
      (Ring.inverse g) (beadSlots (List.ofFn b))) (fun Y c x y => ?_) (fun Y c r x => ?_),
      fun _ => rfl⟩
    all_goals
      obtain ⟨L, hL⟩ := exists_total_update_eq n (Function.extend Subtype.val Y 0) g
        (Ring.inverse g) (hone c c.2)
      simp only [hext, hL, map_add, map_smul]
  rw [beadProduct_eq_total R g n _ (Function.extend Subtype.val (fun c : K =>
    if neg c then Ring.inverse R else R) 0) fun i c s inv anti hb => ?_, ← hT, ← funext hS,
    MultilinearMap.map_sum_finset]
  · refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, ← total_tmul g (Ring.inverse g) (Function.extend Subtype.val f 0) _
      fun i c s inv anti hb => hone c (hK i c s inv anti hb).1]
    congr 1
    funext c
    by_cases h : c ∈ K
    · lift c to K using h
      simp
    · have hc : ¬∃ x : K, x.1 = c := fun ⟨x, hx⟩ => h (hx ▸ x.2)
      rw [Function.extend_apply' _ _ _ hc, Function.extend_apply' _ _ _ hc]
      simp
  · obtain ⟨hc, h⟩ := hK i c s inv anti hb
    lift c to K using hc
    simp [h]

/-- The product of the elements on a strand in the order opposite to its direction. -/
theorem prod_map_strandElement (g : A) (φ : ℕ × ℕ → A × A) (w : List (List Elementary))
    (o : List (ℕ × Bool × ℕ)) : (o.map (strandElement k g φ w)).reverse.prod =
      ((code w o).map (value k g (Ring.inverse g) φ)).prod := by
  rw [code]
  induction o with
  | nil => rfl
  | cons e o ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, ih, List.flatMap_cons,
      List.reverse_append, List.map_append, List.prod_append, strandElement_eq]
    rcases tangleBeadAt_eq_nil_or w e with h | ⟨x, h⟩ <;> simp [h]

/-- **The universal invariant as a sum.** For `R = ∑ α ⊗ β` and `R⁻¹ = ∑ α' ⊗ β'` it is the sum of
the tensors `x₁ ⊗ ⋯ ⊗ xₙ` over the choices `f` of a summand at each crossing `c ∈ K` of the diagram,
where `xᵢ` is the product of the elements on the `i`-th component in the order opposite to its
direction. -/
theorem universalInvariant_eq_sum {R : A ⊗[k] A} {v : A} {w : List (List Elementary)} {n : ℕ}
    (hw : IsBottomTangle w n) {K : Finset (ℕ × ℕ)}
    (hK : ∀ c, c ∈ K ↔ ∃ x, (layer w c.1)[c.2]? = some x ∧ x.isCross)
    {S S' : Finset (A × A)} (hS : ∑ a ∈ S, a.1 ⊗ₜ[k] a.2 = R)
    (hS' : ∑ a ∈ S', a.1 ⊗ₜ[k] a.2 = Ring.inverse R) :
    universalInvariant k R v w n =
      ∑ f ∈ Fintype.piFinset fun c : K =>
          if (layer w c.1.1)[c.1.2]? = some .crossNeg then S' else S,
        PiTensorProduct.tprod k fun i : Fin n =>
          ((orbit w (w.length - 1, false, 2 * i + 1)).map (strandElement k (balancingElement k R v)
            (Function.extend Subtype.val f 0) w)).reverse.prod := by
  set g : Fin n → ℕ × Bool × ℕ := fun i => (w.length - 1, false, 2 * i.val + 1)
  have hleg : ∀ i c s inv anti, (i, Sum.inl (c, s, inv, anti)) ∈
      beadSlots (List.ofFn fun i => code w (orbit w (g i))) →
        c ∈ K ∧ (inv = true ↔ (layer w c.1)[c.2]? = some .crossNeg) := by
    intro i c s inv anti hb
    rw [beadSlots_ofFn, List.mem_flatten] at hb
    obtain ⟨l, hl, hb⟩ := hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    obtain ⟨b, hb, hb'⟩ := List.mem_map.1 hb
    obtain rfl : b = Sum.inl (c, s, inv, anti) := (Prod.mk.inj hb').2
    rw [code, List.mem_reverse, List.mem_flatMap] at hb
    obtain ⟨e, he, hb⟩ := hb
    rw [tangleBeadAt] at hb
    split at hb
    all_goals simp at hb
    all_goals
      rename_i h
      have := simplePiece_getElem? h
      simp [hK, hb, this, Elementary.isCross]
  have hone : ∀ c ∈ K, ∀ s, (beadSlots (List.ofFn fun i =>
      code w (orbit w (g i)))).countP (isLeg c s) = 1 := by
    intro c hc s
    obtain ⟨x, hx, hcross⟩ := (hK c).1 hc
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    have hc1 : c.1 < w.length := by
      by_contra h
      simp [layer, List.getElem?_eq_none (not_lt.1 h)] at hlt
    have hrow : (closure w n)[c.1]? = some ((layer w c.1).take c.2 ++ (layer w c.1)[c.2] ::
        (layer w c.1).drop (c.2 + 1)) := by
      rw [closure_getElem?_of_lt w n hc1, List.getElem_cons_drop, List.take_append_drop, layer,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc1, Option.getD_some]
    have hbase : Hennings.closureBracket.IsBasePoints (closure w n) (List.ofFn g) := by
      have h := Hennings.closureBracket.isBasePoints_closure hw
      rwa [← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map] at h
    obtain ⟨hend, hone⟩ := countP_of_mem_orbit hbase fun i =>
      ((hbase.isEnd (List.mem_ofFn.2 ⟨i, rfl⟩)).orbit_closed hbase.1).2.2.2.2
    obtain ⟨q, i, inv, anti, hq⟩ := exists_slot (countP_isLeg_eq_one hend hone hrow hcross false)
    have h := ((countP_isLeg_of_isBottomTangle hw (List.mem_append_left _
      (hq ▸ List.getElem_mem q.isLt))).2 s).2
    rwa [List.length_take_of_le hlt.le] at h
  rw [universalInvariant_of_isBottomTangle R v hw, tangleBeads, ← List.map_coe_finRange_eq_range,
    List.map_map, ← List.ofFn_eq_map]
  refine (beadProduct_eq_sum R _ _ hleg hone (S := fun c : K =>
    if (layer w c.1.1)[c.1.2]? = some .crossNeg then S' else S) fun c => ?_).trans ?_
  · split_ifs
    exacts [hS', hS]
  · exact Finset.sum_congr rfl fun f _ =>
      congrArg _ (funext fun i => (prod_map_strandElement _ _ _ _).symm)

end Hopf
