/-
The relations between the regions of the diagram of a knot and of its band moves.
-/
import Canon.Knot.BallSurface.HaydenSundberg
import Canon.Lemmas.Diagram.Raw.Drawing.Pieces
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/-!
# Regions of the diagrams of the knot `J` and of its band moves

Let a function on the darts, with values in a group, take one value along every face of the
diagram of `J` and along every face of the diagram after a band move, and satisfy at every crossing
the relation of the values of the four regions there in the group of a link.  Then its values lie
in one coset of a cyclic subgroup.  For the two bands this is the computation that the complements
of the two discs have cyclic fundamental groups.

## Main results

* `FurtherProofs.HaydenSundberg.exists_forall_mem_zpowers_of_faces`
* `FurtherProofs.HaydenSundberg.isPieceMap_knotPD`, `isPieceMap_bandPD`: the diagrams are
  connected.
-/

open Knot.HaydenSundberg Diagram

namespace FurtherProofs.HaydenSundberg

/-- The regions that the diagram of `J` and the one after the band move number `i` have together:
the region on the right of a dart, or between it and the dart before it. -/
def bandRegion : Fin 2 → Fin 17 → ZMod 4 → Fin 18 :=
  ![![![0, 1, 2, 3], ![4, 5, 6, 7], ![8, 9, 10, 11], ![12, 8, 13, 14], ![15, 16, 11, 4],
    ![6, 1, 0, 7], ![17, 10, 9, 2], ![16, 13, 8, 11], ![3, 8, 15, 0], ![17, 2, 1, 6],
    ![4, 11, 10, 5], ![15, 8, 13, 16], ![2, 9, 14, 3], ![5, 10, 17, 6], ![7, 0, 15, 4],
    ![14, 13, 8, 3], ![12, 14, 9, 8]],
    ![![0, 1, 2, 3], ![4, 5, 6, 7], ![8, 9, 10, 11], ![12, 8, 13, 14], ![15, 14, 11, 4],
    ![6, 1, 0, 7], ![16, 10, 9, 2], ![14, 13, 8, 11], ![3, 17, 15, 0], ![16, 2, 1, 6],
    ![4, 11, 10, 5], ![15, 17, 13, 14], ![2, 9, 14, 3], ![5, 10, 16, 6], ![7, 0, 15, 4],
    ![14, 13, 17, 3], ![12, 14, 9, 8]]]

/-- A dart with the region on its right. -/
def regionDart : Fin 2 → Fin 18 → Fin 17 × ZMod 4 :=
  ![![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2),
    (2, 3), (3, 0), (3, 2), (3, 3), (4, 0), (4, 1), (6, 0)],
    ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2),
    (2, 3), (3, 0), (3, 2), (3, 3), (4, 0), (6, 0), (8, 1)]]

/-- Along a face of one of the two diagrams towards the dart of the region. -/
def regionStep (i : Fin 2) (x : Fin 17 × ZMod 4) : Fin 17 × ZMod 4 :=
  if x = regionDart i (bandRegion i x.1 x.2) then x
  else if x = ![(11, 1), (7, 0)] i ∨ x = ![(15, 1), (7, 0)] i then
    ((bandArcs i x).1, (bandArcs i x).2 + 1)
  else ((knotArcs x.1 x.2).1, (knotArcs x.1 x.2).2 + 1)

/-- Four steps lead to the dart of the region. -/
theorem regionStep_iterate : ∀ i x,
    regionStep i (regionStep i (regionStep i (regionStep i x))) =
      regionDart i (bandRegion i x.1 x.2) := by decide +kernel

/-- A function that is constant along the faces of both diagrams is a function of the region. -/
theorem eq_regionDart {H : Type*} {i : Fin 2} {g : Fin 17 × ZMod 4 → H}
    (hF : ∀ x, g ((knotArcs x.1 x.2).1, (knotArcs x.1 x.2).2 + 1) = g x)
    (hG : ∀ x, g ((bandArcs i x).1, (bandArcs i x).2 + 1) = g x) (x : Fin 17 × ZMod 4) :
    g x = g (regionDart i (bandRegion i x.1 x.2)) := by
  have h : ∀ y, g (regionStep i y) = g y := fun y => by
    unfold regionStep
    split_ifs
    exacts [rfl, hG y, hF y]
  rw [← regionStep_iterate, h, h, h, h]

variable {H : Type*} [Group H]

/-- Each of the four values at a crossing is given by the other three. -/
theorem eq_of_rel {p q r s : H} (h : q * r⁻¹ = p * s⁻¹) :
    q = p * s⁻¹ * r ∧ p = q * r⁻¹ * s ∧ r = s * p⁻¹ * q ∧ s = r * q⁻¹ * p := by
  have h1 : q = p * s⁻¹ * r := by rw [← h, inv_mul_cancel_right]
  refine ⟨h1, by rw [h, inv_mul_cancel_right], ?_, ?_⟩ <;> rw [h1] <;> group

/-- A relation that says that a conjugate of an element is trivial. -/
theorem eq_one_of_rel {p q r s g x : H} (h : q * r⁻¹ = p * s⁻¹)
    (e : q * r⁻¹ * (s * p⁻¹) = g * x * g⁻¹) : x = 1 := by
  rw [h, mul_assoc, inv_mul_cancel_left, mul_inv_cancel] at e
  exact conj_eq_one_iff.1 e.symm

/-- The relations at the crossings for the band move number `0`. -/
theorem forall_mem_zpowers_zero {a : Fin 18 → H}
    (h : ∀ c, a (bandRegion 0 c 1) * (a (bandRegion 0 c 2))⁻¹ =
      a (bandRegion 0 c 0) * (a (bandRegion 0 c 3))⁻¹) (h16 : a 16 = 1) :
    ∀ j, a j ∈ Subgroup.zpowers (a 11) := by
  have h13 : a 13 = (a 11)⁻¹ * a 8 := by
    have e : a 13 = a 16 * (a 11)⁻¹ * a 8 := (eq_of_rel (h 7)).1
    rw [e, h16]
    group
  have h15 : a 15 = a 11 := by
    have e : a 15 = a 8 * (a 13)⁻¹ * a 16 := (eq_of_rel (h 11)).2.1
    rw [e, h13, h16]
    group
  have h12 : a 12 = a 11 * a 14 := by
    have e : a 12 = a 8 * (a 13)⁻¹ * a 14 := (eq_of_rel (h 3)).2.1
    rw [e, h13]
    group
  have h4 : a 4 = a 11 * a 11 := by
    have e : a 4 = a 11 * (a 16)⁻¹ * a 15 := (eq_of_rel (h 4)).2.2.2
    rw [e, h16, h15]
    group
  have h3 : a 3 = a 11 * a 14 := by
    have e : a 3 = a 8 * (a 13)⁻¹ * a 14 := (eq_of_rel (h 15)).2.2.2
    rw [e, h13]
    group
  have h0 : a 0 = a 11 * (a 8)⁻¹ * a 11 * a 14 := by
    have e : a 0 = a 15 * (a 8)⁻¹ * a 3 := (eq_of_rel (h 8)).2.2.2
    rw [e, h15, h3]
    group
  have h9 : a 9 = a 8 * (a 14)⁻¹ * (a 11)⁻¹ * a 14 := by
    have e : a 9 = a 8 * (a 12)⁻¹ * a 14 := (eq_of_rel (h 16)).2.2.1
    rw [e, h12]
    group
  have h2 : a 2 = a 8 := by
    have e : a 2 = a 9 * (a 14)⁻¹ * a 3 := (eq_of_rel (h 12)).2.1
    rw [e, h9, h3]
    group
  have h1 : a 1 = a 11 := by
    have e : a 1 = a 0 * (a 3)⁻¹ * a 2 := (eq_of_rel (h 0)).1
    rw [e, h0, h3, h2]
    group
  have h10 : a 10 = a 11 * (a 14)⁻¹ * (a 11)⁻¹ * a 14 := by
    have e : a 10 = a 11 * (a 8)⁻¹ * a 9 := (eq_of_rel (h 2)).2.2.1
    rw [e, h9]
    group
  have h17 : a 17 = a 11 := by
    have e : a 17 = a 10 * (a 9)⁻¹ * a 2 := (eq_of_rel (h 6)).2.1
    rw [e, h10, h9, h2]
    group
  have h6 : a 6 = a 11 * (a 8)⁻¹ * a 11 := by
    have e : a 6 = a 1 * (a 2)⁻¹ * a 17 := (eq_of_rel (h 9)).2.2.2
    rw [e, h1, h2, h17]
  have h5 : a 5 = a 11 * (a 14)⁻¹ * (a 11)⁻¹ * a 14 * a 11 := by
    have e : a 5 = a 10 * (a 11)⁻¹ * a 4 := (eq_of_rel (h 10)).2.2.2
    rw [e, h10, h4]
    group
  have h7 : a 7 = a 11 * (a 8)⁻¹ * a 11 * a 14 * a 11 := by
    have e : a 7 = a 0 * (a 15)⁻¹ * a 4 := (eq_of_rel (h 14)).2.1
    rw [e, h0, h15, h4]
    group
  have k8 : a 8 = 1 := eq_one_of_rel (g := a 11) (h 5) (by
    show a 1 * (a 0)⁻¹ * (a 7 * (a 6)⁻¹) = _
    rw [h1, h0, h7, h6]
    group)
  have k14 : a 14 = 1 := eq_one_of_rel (g := a 11 * (a 14)⁻¹ * (a 11)⁻¹) (h 1) (by
    show a 5 * (a 6)⁻¹ * (a 7 * (a 4)⁻¹) = _
    rw [h5, h6, h7, h4, k8]
    group)
  intro j
  fin_cases j
  exacts [⟨2, by simp [h0, k8, k14, pow_two]⟩, ⟨1, by simp [h1]⟩, ⟨0, by simp [h2, k8]⟩,
    ⟨1, by simp [h3, k14]⟩, ⟨2, by simp [h4, pow_two]⟩, ⟨1, by simp [h5, k14]⟩,
    ⟨2, by simp [h6, k8, pow_two]⟩, ⟨3, by simp [h7, k8, k14, pow_succ]⟩, ⟨0, by simp [k8]⟩,
    ⟨-1, by simp [h9, k8, k14]⟩, ⟨0, by simp [h10, k14]⟩, Subgroup.mem_zpowers _,
    ⟨1, by simp [h12, k14]⟩, ⟨-1, by simp [h13, k8]⟩, ⟨0, by simp [k14]⟩, ⟨1, by simp [h15]⟩,
    ⟨0, by simp [h16]⟩, ⟨1, by simp [h17]⟩]

/-- The relations at the crossings for the band move number `1`. -/
theorem forall_mem_zpowers_one {a : Fin 18 → H}
    (h : ∀ c, a (bandRegion 1 c 1) * (a (bandRegion 1 c 2))⁻¹ =
      a (bandRegion 1 c 0) * (a (bandRegion 1 c 3))⁻¹) (h17 : a 17 = 1) :
    ∀ j, a j ∈ Subgroup.zpowers (a 3) := by
  have h13 : a 13 = a 14 * (a 3)⁻¹ := by
    have e : a 13 = a 14 * (a 3)⁻¹ * a 17 := (eq_of_rel (h 15)).1
    rw [e, h17]
    group
  have h15 : a 15 = a 3 := by
    have e : a 15 = a 17 * (a 13)⁻¹ * a 14 := (eq_of_rel (h 11)).2.1
    rw [e, h17, h13]
    group
  have h12 : a 12 = a 8 * a 3 := by
    have e : a 12 = a 8 * (a 13)⁻¹ * a 14 := (eq_of_rel (h 3)).2.1
    rw [e, h13]
    group
  have h11 : a 11 = a 8 * a 3 := by
    have e : a 11 = a 8 * (a 13)⁻¹ * a 14 := (eq_of_rel (h 7)).2.2.2
    rw [e, h13]
    group
  have h0 : a 0 = a 3 * a 3 := by
    have e : a 0 = a 15 * (a 17)⁻¹ * a 3 := (eq_of_rel (h 8)).2.2.2
    rw [e, h15, h17]
    group
  have h4 : a 4 = a 8 * a 3 * (a 14)⁻¹ * a 3 := by
    have e : a 4 = a 11 * (a 14)⁻¹ * a 15 := (eq_of_rel (h 4)).2.2.2
    rw [e, h11, h15]
  have h9 : a 9 = a 8 * (a 3)⁻¹ * (a 8)⁻¹ * a 14 := by
    have e : a 9 = a 8 * (a 12)⁻¹ * a 14 := (eq_of_rel (h 16)).2.2.1
    rw [e, h12]
    group
  have h10 : a 10 = a 14 := by
    have e : a 10 = a 11 * (a 8)⁻¹ * a 9 := (eq_of_rel (h 2)).2.2.1
    rw [e, h11, h9]
    group
  have h5 : a 5 = a 3 := by
    have e : a 5 = a 10 * (a 11)⁻¹ * a 4 := (eq_of_rel (h 10)).2.2.2
    rw [e, h10, h11, h4]
    group
  have h2 : a 2 = a 8 * (a 3)⁻¹ * (a 8)⁻¹ * a 3 := by
    have e : a 2 = a 9 * (a 14)⁻¹ * a 3 := (eq_of_rel (h 12)).2.1
    rw [e, h9]
    group
  have h16 : a 16 = a 3 := by
    have e : a 16 = a 10 * (a 9)⁻¹ * a 2 := (eq_of_rel (h 6)).2.1
    rw [e, h10, h9, h2]
    group
  have h6 : a 6 = a 3 * (a 14)⁻¹ * a 3 := by
    have e : a 6 = a 16 * (a 10)⁻¹ * a 5 := (eq_of_rel (h 13)).2.2.2
    rw [e, h16, h10, h5]
  have h1 : a 1 = a 3 * a 8 * (a 3)⁻¹ * (a 8)⁻¹ * a 3 := by
    have e : a 1 = a 0 * (a 3)⁻¹ * a 2 := (eq_of_rel (h 0)).1
    rw [e, h0, h2]
    group
  have h7 : a 7 = a 3 * a 8 * a 3 * (a 14)⁻¹ * a 3 := by
    have e : a 7 = a 0 * (a 15)⁻¹ * a 4 := (eq_of_rel (h 14)).2.1
    rw [e, h0, h15, h4]
    group
  have k14 : a 14 = 1 := eq_one_of_rel (g := 1) (h 1) (by
    show a 5 * (a 6)⁻¹ * (a 7 * (a 4)⁻¹) = _
    rw [h5, h6, h7, h4]
    group)
  have k8 : a 8 = 1 := eq_one_of_rel (g := a 3) (h 5) (by
    show a 1 * (a 0)⁻¹ * (a 7 * (a 6)⁻¹) = _
    rw [h1, h0, h7, h6, k14]
    group)
  intro j
  fin_cases j
  exacts [⟨2, by simp [h0, pow_two]⟩, ⟨1, by simp [h1, k8]⟩, ⟨0, by simp [h2, k8]⟩,
    Subgroup.mem_zpowers _, ⟨2, by simp [h4, k8, k14, pow_two]⟩, ⟨1, by simp [h5]⟩,
    ⟨2, by simp [h6, k14, pow_two]⟩, ⟨3, by simp [h7, k8, k14, pow_succ]⟩, ⟨0, by simp [k8]⟩,
    ⟨-1, by simp [h9, k8, k14]⟩, ⟨0, by simp [h10, k14]⟩, ⟨1, by simp [h11, k8]⟩,
    ⟨1, by simp [h12, k8]⟩, ⟨-1, by simp [h13, k14]⟩, ⟨0, by simp [k14]⟩, ⟨1, by simp [h15]⟩,
    ⟨1, by simp [h16]⟩, ⟨0, by simp [h17]⟩]

/-- **The values lie in one coset of a cyclic subgroup.** -/
theorem exists_forall_mem_zpowers_of_faces (i : Fin 2) {g : Fin 17 × ZMod 4 → H}
    (hF : ∀ x, g ((knotArcs x.1 x.2).1, (knotArcs x.1 x.2).2 + 1) = g x)
    (hG : ∀ x, g ((bandArcs i x).1, (bandArcs i x).2 + 1) = g x)
    (hc : ∀ c, g (c, 1) * (g (c, 2))⁻¹ = g (c, 0) * (g (c, 3))⁻¹) :
    ∃ (b : Fin 17 × ZMod 4) (m : H), ∀ x, g x * (g b)⁻¹ ∈ Subgroup.zpowers m := by
  have hr := eq_regionDart hF hG
  have hrel : ∀ b c, g (regionDart i (bandRegion i c 1)) * b *
      (g (regionDart i (bandRegion i c 2)) * b)⁻¹ = g (regionDart i (bandRegion i c 0)) * b *
      (g (regionDart i (bandRegion i c 3)) * b)⁻¹ := fun b c => by
    rw [← hr (c, 1), ← hr (c, 2), ← hr (c, 0), ← hr (c, 3), mul_inv_rev, mul_inv_rev,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_right, hc]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ⟨regionDart 0 16, _, fun x => hr x ▸ forall_mem_zpowers_zero
      (a := fun j => g (regionDart 0 j) * (g (regionDart 0 16))⁻¹) (hrel _) (mul_inv_cancel _) _⟩
  · exact ⟨regionDart 1 17, _, fun x => hr x ▸ forall_mem_zpowers_one
      (a := fun j => g (regionDart 1 j) * (g (regionDart 1 17))⁻¹) (hrel _) (mul_inv_cancel _) _⟩

/-- A code in which arcs lead from every crossing to one of them has one piece. -/
theorem isPieceMap_of_iterate {P : RawPD} {f : P.Crossing → P.Crossing} {r : P.Crossing}
    (hf : ∀ c, f c = c ∨ ∃ i : ZMod 4, (P.edge (c, i)).1 = f c) {n : ℕ} (hn : ∀ c, f^[n] c = r) :
    P.IsPieceMap fun _ => () := by
  have : Std.Symm fun a b : P.Crossing => ∃ i : ZMod 4, (P.edge (a, i)).1 = b :=
    ⟨fun a b ⟨i, hi⟩ => ⟨(P.edge (a, i)).2, by
      rw [← hi]
      exact congrArg Prod.fst (P.edge_edge (a, i))⟩⟩
  have hr : ∀ m c, Relation.ReflTransGen (fun a b => ∃ i : ZMod 4, (P.edge (a, i)).1 = b) c
      (f^[m] c) := fun m => by
    induction m with
    | zero => exact fun c => .refl
    | succ m ih =>
      intro c
      rw [Function.iterate_succ_apply]
      refine .trans ?_ (ih (f c))
      rcases hf c with h | h
      · rw [h]
      · exact .single h
  exact ⟨fun _ => rfl, fun c c' _ => (hn c ▸ hr n c).trans (symm (hn c' ▸ hr n c'))⟩

/-- The next crossing on a way to a fixed one, in the diagrams after the band moves. -/
def bandParent : Fin 2 → Fin 17 → Fin 17 :=
  ![![0, 5, 6, 16, 14, 0, 9, 11, 0, 0, 1, 8, 0, 9, 5, 12, 12],
    ![8, 10, 7, 7, 4, 14, 2, 4, 11, 13, 4, 4, 15, 10, 4, 11, 3]]

/-- The diagram of `J` is connected. -/
theorem isPieceMap_knotPD : knotPD.toRaw.IsPieceMap fun _ => () := by
  have h : ∀ c, bandParent 0 c = c ∨ ∃ i, (knotArcs c i).1 = bandParent 0 c := by decide +kernel
  have h' : ∀ c, (bandParent 0)^[3] c = 0 := by decide +kernel
  exact isPieceMap_of_iterate (P := knotPD.toRaw) h h'

/-- The diagrams after the band moves are connected. -/
theorem isPieceMap_bandPD (i : Fin 2) : (bandPD i).toRaw.IsPieceMap fun _ => () := by
  have h : ∀ i c, bandParent i c = c ∨ ∃ j, (bandArcs i (c, j)).1 = bandParent i c := by
    decide +kernel
  have h' : ∀ i c, (bandParent i)^[3] c = ![0, 4] i := by decide +kernel
  exact isPieceMap_of_iterate (P := (bandPD i).toRaw) (h i) (h' i)

end FurtherProofs.HaydenSundberg
