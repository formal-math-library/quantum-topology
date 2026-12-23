/-
The contour of an upper face of a code.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.StepOne.UpperStrips.Colouring

/-!
# The contour of an upper face

From a slot one goes over the band to the far side of a circle, and along this side to the next
band.  The circles met on the way are never crossed back, as the code is planar, so the slots over
the bands at the far side of a circle come before the slots on it.  By this order, the route along
an upper face that starts at a slot comes back to it.  So an upper face of a code is made of cycles
of the walk round the upper polyhedron, which are joined at the nodes.

Route: Futer–Kalfagianni–Purcell, Lemma 3.4 (Escher stairs) and Theorem 3.12.  Departure: the order
of the slots comes from potentials of the sides of circles.

## Main results

* `FurtherTheory.wellFounded_side_arcPartner`: the order of the slots.
* `FurtherTheory.rel_of_upperFace_eq`: what joins the slots of an upper face.
-/

noncomputable section

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram
open SkeinStructure.Guts.StateMap
open SkeinStructure.StateSurface (acrossBand leftFace_empty_acrossBand)

namespace FurtherTheory

variable {D : Canon.UnorientedDiagram}

/-- From circle to circle over the bands, always across the circle that is reached, one leaves a
region for good until the circle crossed first is crossed back. -/
theorem leftFace_ne_of_chain (hD : D.IsPlanar) {x : ℕ → Slot D} {n : ℕ}
    (h : ∀ i < n, D.side (x (i + 1)).1 = D.side (D.arcPartner true (x i).1)) {i m : ℕ}
    (him : i < m) (hm : m ≤ n)
    (hno : ∀ k, i < k → k < m → D.side (x (k + 1)).1 ≠ D.side (D.edge (x (i + 1)).1)) :
    D.leftFace ∅ (x m).1 ≠ D.leftFace ∅ (x i).1 := by
  classical
  obtain ⟨ψ, hψ⟩ := hD.exists_sidePotential (D.side (x (i + 1)).1)
  have hstep : ∀ k < n, ψ (D.leftFace ∅ (x (k + 1)).1) - ψ (D.leftFace ∅ (x k).1) =
      (if D.side (x (k + 1)).1 = D.side (x (i + 1)).1 then 1 else 0) -
        (if D.side (D.edge (x (k + 1)).1) = D.side (x (i + 1)).1 then 1 else 0) := by
    intro k hk
    have h₁ : D.leftFace ∅ (x k).1 = Quotient.mk _ (x (k + 1)).1 := by
      have h₂ := leftFace_eq_edge ∅ (D.edge (x (k + 1)).1)
      rw [D.edge_edge] at h₂
      rw [← h₂, ← leftFace_empty_acrossBand (x k).2]
      refine leftFace_eq_of_side_eq ?_ fun _ _ _ => Finset.notMem_empty _
      rw [side_edge_congr (h k hk), acrossBand, side_arcPartner]
    rw [h₁]
    exact hψ _
  suffices key : ∀ m, i < m → m ≤ n → (∀ k, i < k → k < m →
      D.side (x (k + 1)).1 ≠ D.side (D.edge (x (i + 1)).1)) →
      ψ (D.leftFace ∅ (x i).1) < ψ (D.leftFace ∅ (x m).1) from
    fun e => (key m him hm hno).ne (congrArg ψ e.symm)
  clear hno hm him m
  intro m him
  induction m, him using Nat.le_induction with
  | base =>
    intro hn _
    have := hstep i hn
    rw [if_pos rfl, if_neg (side_edge_ne _)] at this
    linarith
  | succ m him ih =>
    intro hn hno
    have h₁ := ih (by omega) fun k hk hk' => hno k hk (by omega)
    have h₂ := hstep m (by omega)
    have hne : D.side (D.edge (x (m + 1)).1) ≠ D.side (x (i + 1)).1 := fun e =>
      hno m him (Nat.lt_succ_self m) (by rw [← side_edge_congr e, D.edge_edge])
    rw [if_neg hne] at h₂
    split_ifs at h₂ <;> linarith

/-- The chain never crosses a circle back. -/
theorem side_ne_of_chain (hD : D.IsPlanar) (hA : D.IsAAdequate) {x : ℕ → Slot D} {n : ℕ}
    (h : ∀ i < n, D.side (x (i + 1)).1 = D.side (D.arcPartner true (x i).1)) (d : ℕ) :
    ∀ i, i + d < n → D.side (x (i + d + 1)).1 ≠ D.side (D.edge (x i).1) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi e
    have h₁ := (h _ hi).symm.trans e
    rcases d.eq_zero_or_pos with rfl | hd
    · exact hA.circleAt_ne (x i).1 ((circleAt_eq_of_side_eq h₁).trans (circleAt_edge _))
    · refine leftFace_ne_of_chain hD h (i := i) (m := i + d) (by omega) hi.le
        (fun k hk hk' => ?_) ?_
      · obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_lt hk
        rw [show i + d' + 1 + 1 = i + 1 + d' + 1 by omega]
        exact ih d' (by omega) (i + 1) (by omega)
      · rw [← leftFace_empty_acrossBand (x (i + d)).2]
        refine leftFace_eq_of_side_eq ?_ fun _ _ _ => Finset.notMem_empty _
        rw [acrossBand, side_arcPartner, side_edge_congr h₁, D.edge_edge]

/-- The chain does not close up. -/
theorem ne_of_chain (hD : D.IsPlanar) (hA : D.IsAAdequate) {x : ℕ → Slot D} {n : ℕ}
    (h : ∀ i < n, D.side (x (i + 1)).1 = D.side (D.arcPartner true (x i).1)) (hn : 0 < n) :
    x n ≠ x 0 := fun e => by
  refine leftFace_ne_of_chain hD h (i := 0) (m := n) hn le_rfl (fun k hk hk' => ?_) (by rw [e])
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show 0 + d + 1 + 1 = 0 + 1 + d + 1 by omega]
  exact side_ne_of_chain hD hA h d (0 + 1) (by omega)

/-- The slots over the bands at the far side of a circle come before those on the circle. -/
theorem wellFounded_side_arcPartner (hD : D.IsPlanar) (hA : D.IsAAdequate) :
    WellFounded fun y x : Slot D => D.side x.1 = D.side (D.arcPartner true y.1) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨i, j, hne, e⟩ := Finite.exists_ne_map_eq_of_infinite x
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm e.symm (by omega)
  refine ne_of_chain hD hA (x := fun k => x (j - k)) (n := j - i) (fun k hk => ?_) (by omega) ?_
  · have := hx (j - (k + 1))
    rwa [show j - (k + 1) + 1 = j - k by omega] at this
  · show x (j - (j - i)) = x (j - 0)
    rw [show j - (j - i) = i by omega, e, Nat.sub_zero]

/-- A route that starts with an undercrossing ends there. -/
theorem reaches_of_not_facesBand {z : Fin D.numCrossings × Fin 4} (h : ¬D.FacesBand (D.edge z)) :
    Reaches z ⟨D.arcPartner true (D.edge z), (facesBand_bandPartner _).2 h⟩ :=
  ⟨0, (D.arcPartner_arcPartner true _).symm, by omega⟩

/-- A route that starts with an overcrossing goes on behind it. -/
theorem reaches_iff_of_facesBand {z : Fin D.numCrossings × Fin 4} (h : D.FacesBand (D.edge z))
    (g : Slot D) : Reaches z g ↔ Reaches (D.arcPartner true (D.nextSlot z)) g := by
  have hz : D.arcPartner true (D.nextSlot z) = ((D.edge z).1, (D.edge z).2 + 2) := by
    rw [nextSlot_apply]
    generalize D.edge z = e at h
    obtain ⟨c, s⟩ := e
    obtain rfl | rfl : s = 1 ∨ s = 3 := h <;>
      simp [arcPartner_false_apply, arcPartner_true_apply]
  rw [hz]
  constructor
  · rintro ⟨_ | k, hk, hk'⟩
    · exact absurd (hk ▸ h) fun h => (facesBand_bandPartner g.1).1 h g.2
    · exact ⟨k, hk, fun j hj => hk' (j + 1) (by omega)⟩
  · rintro ⟨k, hk, hk'⟩
    refine ⟨k + 1, hk, fun j hj => ?_⟩
    cases j with
    | zero => exact h
    | succ j => exact hk' j (by omega)

/-- The route over the band of a slot leads to its partner. -/
theorem eq_upperPartner_of_reaches {x g : Slot D} (h : Reaches (D.arcPartner true x.1) g) :
    g = upperPartner D x :=
  (reaches_edge_arcPartner x).eq_upperPartner (by rwa [D.edge_edge])

section Contour

variable {R : Setoid (Slot D)} (hR : ∀ x, R x (faceWalk D (upperPartner D x)))
include hR

/-- **The contour of an upper face.**  The route from a slot along the upper face on its left comes
back to the slot. -/
theorem exists_reaches_slot (hD : D.IsPlanar) (hA : D.IsAAdequate) (x : Slot D) :
    ∃ g, Reaches x.1 g ∧ R (faceWalk D g) x := by
  induction x using (wellFounded_side_arcPartner hD hA).induction with
  | _ x ih =>
    obtain ⟨k, hk, hk'⟩ := nextOnSide_spec x
    suffices key : ∀ j ≤ k, ∃ g, Reaches ((⇑D.nextSlot)^[k - j] x.1) g ∧ R (faceWalk D g) x by
      simpa using key k le_rfl
    intro j
    induction j with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      set z := (⇑D.nextSlot)^[k] x.1
      have hz : D.nextSlot z = (nextOnSide D x).1 := by
        rw [hk, Function.iterate_succ_apply']
      have hno : ¬D.FacesBand (D.edge z) := by
        rw [← facesBand_arcPartner, ← nextSlot_apply, hz]
        exact (nextOnSide D x).2
      refine ⟨_, reaches_of_not_facesBand hno, ?_⟩
      rw [faceWalk, mul_apply, show overBand D _ = nextOnSide D x from Subtype.ext ?_,
        ← mul_apply, inv_mul_cancel, one_apply]
      rw [← hz, nextSlot_apply]
      show D.arcPartner false (D.arcPartner true (D.arcPartner true (D.edge z))) = _
      rw [D.arcPartner_arcPartner]
    | succ j hj =>
      intro hjk
      obtain ⟨g, hg, hgx⟩ := hj (by omega)
      set z := (⇑D.nextSlot)^[k - (j + 1)] x.1
      have hz : D.nextSlot z = (⇑D.nextSlot)^[k - j] x.1 := by
        rw [show k - j = k - (j + 1) + 1 by omega, Function.iterate_succ_apply']
      have hno : ¬D.FacesBand (D.nextSlot z) := by
        have := hk' (k - (j + 1)) (by omega)
        rwa [Function.iterate_succ_apply'] at this
      let y : Slot D := ⟨D.arcPartner true (D.nextSlot z), (facesBand_bandPartner _).2 hno⟩
      have hy : D.arcPartner true y.1 = D.nextSlot z := D.arcPartner_arcPartner true _
      obtain ⟨g', hg', hgy⟩ := ih y (by rw [hy, side_nextSlot]; exact (side_iterate _ _).symm)
      refine ⟨g', (reaches_iff_of_facesBand ?_ g').2 hg', ?_⟩
      · by_contra h
        exact hno (by rw [nextSlot_apply]; exact (facesBand_arcPartner _).2 h)
      · have e : g = upperPartner D y := eq_upperPartner_of_reaches (by rwa [hy, hz])
        exact R.trans' (R.trans' hgy (hR y)) (e ▸ hgx)

/-- **Upper faces of a code** are joined by the walk round the upper polyhedron and by the nodes. -/
theorem rel_of_upperFace_eq (hD : D.IsPlanar) (hA : D.IsAAdequate)
    (hnode : ∀ x y, (faceWalk D).SameCycle x y → lo D x = lo D y → R x y) {x y : Slot D}
    (h : upperFace D x = upperFace D y) : R x y := by
  have hslot := exists_reaches_slot hR hD hA
  have hex : ∀ z, ∃ g, Reaches z g := fun z => by
    by_cases hz : D.FacesBand (D.edge z)
    · have hn : ¬D.FacesBand (D.nextSlot z) := fun h =>
        (facesBand_arcPartner _).1 (by rwa [nextSlot_apply] at h) hz
      obtain ⟨g, hg, -⟩ := hslot ⟨_, (facesBand_bandPartner (D.nextSlot z)).2 hn⟩
      exact ⟨g, (reaches_iff_of_facesBand hz g).2 hg⟩
    · exact ⟨_, reaches_of_not_facesBand hz⟩
  choose g hg using hex
  have hself : ∀ x : Slot D, R (faceWalk D (g x.1)) x := fun x => by
    obtain ⟨g', hg', h⟩ := hslot x
    rwa [(hg x.1).eq hg']
  have hband : ∀ x : Slot D, g (D.arcPartner true x.1) = upperPartner D x := fun x =>
    eq_upperPartner_of_reaches (hg _)
  let col : UpperColouring D (Quotient (SameCycle.setoid (facePerm D))) (Sym2 D.Side)
      (Quotient R) :=
    { face := Quotient.mk _
      circle := D.circleAt
      value := fun z => Quotient.mk _ (faceWalk D (g z))
      face_apply := fun x => Quotient.sound (sameCycle_apply_left.2 .rfl)
      circle_edge := circleAt_edge
      circle_arc := circleAt_arcPartner
      value_of_not_facesBand := fun z hz => by
        let y : Slot D := ⟨D.arcPartner true (D.nextSlot z), (facesBand_bandPartner _).2 hz⟩
        have hy : D.arcPartner true y.1 = D.nextSlot z := D.arcPartner_arcPartner true _
        have h₁ : g z = g y.1 := (hg z).eq ((reaches_iff_of_facesBand (by
          by_contra h
          exact hz (by rw [nextSlot_apply]; exact (facesBand_arcPartner _).2 h)) _).2 (hg y.1))
        refine Quotient.sound ?_
        rw [← hy, hband, h₁]
        exact R.symm' (R.trans' (hself y) (hR y))
      value_band := fun z hz => Quotient.sound (by
        rw [hband ⟨z, hz⟩]
        exact R.symm' (R.trans' (hself ⟨z, hz⟩) (hR ⟨z, hz⟩)))
      value_eq := fun x z hx hz hf hc => Quotient.sound
        (R.trans' (R.trans' (hself ⟨x, hx⟩) (hnode ⟨x, hx⟩ ⟨z, hz⟩
          ((sameCycle_faceWalk_iff _ _).2 (Quotient.exact hf)) hc)) (R.symm' (hself ⟨z, hz⟩))) }
  exact R.trans' (R.trans' (R.symm' (hself x)) (Quotient.exact (col.value_eq_of_upperFace h)))
    (hself y)

end Contour

end FurtherTheory

end
