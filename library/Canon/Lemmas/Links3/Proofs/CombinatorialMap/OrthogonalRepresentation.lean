import Canon.Lemmas.CombinatorialMap.Turning
import Canon.Published3.CombinatorialMap.OrthogonalRepresentation

/-!
# Turnings and orthogonal representations

The proofs about turning numbers of circles of a link diagram attach to a map of genus zero angles
at its corners and turnings along its edges, in quarter turns, such that every face turns by four
quarter turns to one side or the other.  On a connected map, with positive angles, this is an
orthogonal representation of a plane graph: the turning along an edge is the number of its bends to
one side minus the number of those to the other, and the face that turns the other way is the
unbounded one.

## Main results

* `isTurning_iff`: turnings with positive angles come from orthogonal representations.
-/

open Equiv Finset CombinatorialMapB

namespace Published3.Links.OrthogonalRepresentation

variable {D V E F : Type*} [Fintype D] [DecidableEq D] {M : CombinatorialMapB D V E F}

omit [DecidableEq D] in
/-- Any two darts of a connected map lie in one piece. -/
theorem rel_of_hasGenus {g : ℕ} (h : M.HasGenus g) (d d' : D) :
    (Perm.SameCycle.setoid M.rot⁻¹ ⊔ Perm.SameCycle.setoid M.flip) d d' := by
  obtain ⟨s, hs, rfl⟩ := h.2.1 d d'
  induction hs using Subgroup.closure_induction generalizing d with
  | mem s hs =>
    rcases hs with rfl | rfl
    · exact (le_sup_left : Perm.SameCycle.setoid M.rot⁻¹ ≤ _)
        (Perm.sameCycle_inv.2 (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
    · exact (le_sup_right : Perm.SameCycle.setoid M.flip ≤ _)
        (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  | one => exact Setoid.refl' _ _
  | mul s t _ _ hs ht => exact Setoid.trans' _ (ht d) (hs (t d))
  | inv s _ hs => exact Setoid.symm' _ (by simpa using hs (s⁻¹ d))

omit [DecidableEq D] in
/-- The darts of an edge form a cycle. -/
theorem edge_eq_iff_sameCycle (M : CombinatorialMapB D V E F) (d d' : D) :
    M.edge d = M.edge d' ↔ M.flip.SameCycle d d' := by
  rw [M.edge_eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Perm.SameCycle.refl _ _
    · exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)
  · intro h
    have := (iff_of_sameCycle (P := fun z => M.edge z = M.edge d) (fun z => ?_) h).1 rfl
    · exact (M.edge_eq_iff d d').1 this.symm
    · rw [(M.edge_eq_iff z (M.flip z)).2 (Or.inr rfl)]

/-- The pair of permutations of a connected map of genus zero has genus zero. -/
theorem isGenusZero_of_hasGenus (h : M.HasGenus 0) : IsGenusZero M.rot⁻¹ M.flip := by
  classical
  have hv : Perm.SameCycle.setoid M.rot⁻¹ = Setoid.ker M.vert := Setoid.ext fun d d' =>
    Perm.sameCycle_inv.trans (M.vert_eq_iff d d').symm
  have hf : Perm.SameCycle.setoid (M.rot⁻¹ * M.flip) = Setoid.ker M.face := Setoid.ext fun d d' =>
    (M.face_eq_iff d d').symm
  have he : Perm.SameCycle.setoid M.flip = Setoid.ker M.edge := Setoid.ext fun d d' =>
    (edge_eq_iff_sameCycle M d d').symm
  have h1 : Nat.card (Quotient (Perm.SameCycle.setoid M.rot⁻¹ ⊔ Perm.SameCycle.setoid M.flip)) =
      1 := by
    obtain ⟨d⟩ := h.1
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => by
      induction x using Quotient.inductionOn
      induction y using Quotient.inductionOn
      exact Quotient.sound (rel_of_hasGenus h _ _)⟩, ⟨Quotient.mk _ d⟩⟩
  have h2 := sum_eq_sum_cycleSum M.flip (P := univ) (fun _ _ _ _ => mem_univ _) fun _ => (1 : ℤ)
  simp only [cycleSum_edge M.flip_flip M.flip_ne, sum_const, card_univ, nsmul_eq_mul, mul_one,
    image_univ_of_surjective Quotient.mk_surjective] at h2
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at h2
  rw [isGenusZero_iff, h1]
  have h3 := h.2.2
  rw [hv, hf, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ M.vert_surjective),
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ M.face_surjective)]
  rw [he, Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ M.edge_surjective)] at h2 ⊢
  omega

variable {angle : D → ℕ} {bends : D → List Bool} {γ τ : D → ℤ}

/-- The sum of the corners at a vertex. -/
theorem cycleSum_vertex [DecidableEq V] (hγ : ∀ d, γ d = angle (M.rot⁻¹ d) - 2) (d : D) :
    cycleSum M.rot⁻¹ (fun y => γ y + 2) d = ((∑ y with M.vert y = M.vert d, angle y : ℕ) : ℤ) := by
  rw [cycleSum, Nat.cast_sum]
  refine sum_equiv M.rot⁻¹ (fun y => ?_) fun y _ => by rw [hγ]; ring
  simp only [mem_filter, mem_univ, true_and]
  rw [eq_comm, M.vert_eq_iff, Perm.sameCycle_inv]
  simp

/-- The turning of a face is that of its boundary, with the other sign. -/
theorem cycleSum_face [DecidableEq F] (hγ : ∀ d, γ d = angle (M.rot⁻¹ d) - 2)
    (hτ : ∀ d, τ d = (bends d).count true - (bends d).count false) (d : D) :
    cycleSum (M.rot⁻¹ * M.flip) (stepTurn M.flip γ τ) d =
      -faceTurn M angle bends (M.face d) := by
  have hF : (univ.filter fun y => (M.rot⁻¹ * M.flip).SameCycle d y) =
      univ.filter fun y => M.face y = M.face d := filter_congr fun y _ => by
    rw [eq_comm, M.face_eq_iff]
  have h1 : ∑ y with M.face y = M.face d, ((angle ((M.rot⁻¹ * M.flip) y) : ℤ)) =
      ∑ y with M.face y = M.face d, (angle y : ℤ) := by
    refine sum_equiv (M.rot⁻¹ * M.flip) (fun y => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_univ, true_and]
    rw [eq_comm, M.face_eq_iff, eq_comm, M.face_eq_iff, Perm.sameCycle_apply_right]
  rw [cycleSum, hF, faceTurn, ← sum_neg_distrib]
  simp only [stepTurn, hγ, hτ]
  have h2 : ∀ y, (angle (M.rot⁻¹ (M.flip y)) : ℤ) = angle ((M.rot⁻¹ * M.flip) y) := fun _ => rfl
  simp only [h2]
  rw [← sub_eq_zero, ← sum_sub_distrib]
  rw [← sub_eq_zero, ← sum_sub_distrib] at h1
  rw [← h1]
  exact sum_congr rfl fun y _ => by ring

/-- The bends along an edge with a given total turning, all to the same side. -/
def bendsOf (t : ℤ) : List Bool :=
  List.replicate t.toNat true ++ List.replicate (-t).toNat false

/-- From the other end of the edge one meets the bends of the opposite turning. -/
theorem bendsOf_neg (t : ℤ) : bendsOf (-t) = (bendsOf t).reverse.map not := by
  simp [bendsOf]

/-- The difference of the numbers of bends is the turning. -/
theorem count_bendsOf (t : ℤ) : t = (bendsOf t).count true - (bendsOf t).count false := by
  simp only [bendsOf, List.count_append, List.count_replicate]
  simp
  omega

/-- On a connected map of genus zero, angles at the corners and turnings along the edges in quarter
turns form a turning with positive angles if and only if they are those of an **orthogonal
representation** of the plane graph.  In a turning the turnings are counted to the right, and
`γ d + 2` is the angle, in right angles, between the dart `d` and the one before it at the
vertex. -/
theorem isTurning_iff [DecidableEq V] [DecidableEq F] (h : M.HasGenus 0) (γ τ : D → ℤ) :
    (IsTurning M.rot⁻¹ M.flip γ τ ∧ ∀ d, -2 < γ d) ↔
      ∃ (outer : F) (angle : D → ℕ) (bends : D → List Bool),
        IsOrthogonalRepresentation M outer angle bends ∧
          (∀ d, γ d = angle (M.rot⁻¹ d) - 2) ∧
            ∀ d, τ d = (bends d).count true - (bends d).count false := by
  constructor
  · rintro ⟨ht, hpos⟩
    let T := cycleSum (M.rot⁻¹ * M.flip) (stepTurn M.flip γ τ)
    obtain ⟨x, hx⟩ : ∃ x, T x = 4 := by
      by_contra hne
      push Not at hne
      obtain ⟨d⟩ := h.1
      have h8 := ht.sum_faces d
      rw [sum_eq_zero fun q _ => ?_] at h8
      · omega
      · have := (ht.face q.out).resolve_left (hne _)
        omega
    have hγ : ∀ d, γ d = ((γ (M.rot (M.rot⁻¹ d)) + 2).toNat : ℤ) - 2 := fun d => by
      have := hpos d
      rw [show M.rot (M.rot⁻¹ d) = d from M.rot.apply_symm_apply d]
      omega
    refine ⟨M.face x, fun d => (γ (M.rot d) + 2).toNat, fun d => bendsOf (τ d),
      ⟨h, fun d => ?_, fun v => ?_, fun d => ?_, fun f => ?_⟩, hγ, fun d => count_bendsOf _⟩
    · have := hpos (M.rot d)
      omega
    · obtain ⟨d, rfl⟩ := M.vert_surjective v
      exact_mod_cast (cycleSum_vertex hγ d).symm.trans (ht.vertex d)
    · rw [ht.odd, bendsOf_neg]
    · obtain ⟨d, rfl⟩ := M.face_surjective f
      have hd := cycleSum_face (angle := fun d => (γ (M.rot d) + 2).toNat) hγ
        (fun d => count_bendsOf (τ d)) d
      change T d = _ at hd
      split_ifs with hf
      · have : T d = 4 := (cycleSum_eq_of_sameCycle _ ((M.face_eq_iff d x).1 hf)).trans hx
        omega
      · have : T d = -4 := (ht.face d).resolve_left fun h4 =>
          hf ((M.face_eq_iff d x).2 (ht.sameCycle_of_eq_four (rel_of_hasGenus h d x) h4 hx))
        omega
  · rintro ⟨outer, angle, bends, ho, hγ, hτ⟩
    refine ⟨⟨⟨M.flip_flip, M.flip_ne, isGenusZero_of_hasGenus h, fun d => ?_, fun d => ?_⟩,
      fun d => ?_⟩, fun d => ?_⟩
    · rw [cycleSum_vertex hγ, ho.sum_angle]
      rfl
    · have h1 := List.count_map_of_injective (bends d).reverse not Bool.not_injective true
      have h2 := List.count_map_of_injective (bends d).reverse not Bool.not_injective false
      rw [Bool.not_true, List.count_reverse] at h1
      rw [Bool.not_false, List.count_reverse] at h2
      rw [hτ, hτ, ho.bends_flip, h1, h2]
      ring
    · rw [cycleSum_face hγ hτ, ho.faceTurn_eq]
      split_ifs <;> simp
    · have := ho.angle_pos (M.rot⁻¹ d)
      rw [hγ]
      omega

end Published3.Links.OrthogonalRepresentation
