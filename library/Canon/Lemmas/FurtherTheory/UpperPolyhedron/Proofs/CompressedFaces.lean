/-
The upper faces of a fully compressed face walk.
-/
import Canon.Knot.StateSurface.Proofs.CodeBridge
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.PairCount
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.Contour
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Proofs.DiscNumber

/-!
# The upper faces of a fully compressed face walk

The circles of a connected code and the pieces of its face walk make a tree, so the slots of a
planar code have as many upper faces as a sphere leaves room for.  Then the upper faces of the code
are the shaded faces of the upper polyhedron.

## Main results

* `FurtherTheory.upperFace_of_card_le`: the upper faces are found by counting.
* `FurtherTheory.exists_apply_apply_ne`: not all white faces are bigons.
-/

open Equiv Equiv.Perm Canon Canon.UnorientedDiagram Diagram
open SkeinStructure.Guts SkeinStructure.Guts.StateMap

noncomputable section

namespace FurtherTheory

variable {P : PD} {o : P.Orientation}

/-- At every crossing there is a slot on the circle of a given corner. -/
theorem exists_slot_circleAt (D : Canon.UnorientedDiagram) (z : Fin D.numCrossings × Fin 4) :
    ∃ y : Slot D, y.1.1 = z.1 ∧ lo D y = D.circleAt z := by
  obtain ⟨c, s⟩ := z
  fin_cases s
  exacts [⟨⟨(c, 1), Or.inl rfl⟩, rfl, circleAt_arcPartner (c, 0)⟩,
    ⟨⟨(c, 1), Or.inl rfl⟩, rfl, rfl⟩, ⟨⟨(c, 3), Or.inr rfl⟩, rfl, circleAt_arcPartner (c, 2)⟩,
    ⟨⟨(c, 3), Or.inr rfl⟩, rfl, rfl⟩]

/-- **The bands join the circles of a connected code.** -/
theorem ker_lo_sup_eq_top (hc : P.IsConnected) {R : Setoid (Slot (slotCode P o))}
    (hR : SameCycle.setoid (across _) ≤ R) : Setoid.ker (lo _) ⊔ R = ⊤ := by
  rcases hc with ⟨h0, -⟩ | ⟨-, hc⟩
  · exact top_unique fun x _ _ => Fin.elim0 (h0 ▸ x.1.1 : Fin 0)
  set T := Setoid.ker (lo (slotCode P o)) ⊔ R
  -- the slots of one crossing are related
  have hone : ∀ x y : Slot (slotCode P o), x.1.1 = y.1.1 → T x y := fun x y h => by
    rcases eq_or_eq_overBand h with rfl | rfl
    · exact T.refl' _
    · exact (hR.trans le_sup_right) (sameCycle_apply_right.2 .rfl)
  have hadj : ∀ c c' : P.Crossing, (∃ i, (P.edge (c, i)).1 = c') → ∀ x y : Slot (slotCode P o),
      x.1.1 = c → y.1.1 = c' → T x y := by
    rintro c c' ⟨i, hi⟩ x y hx hy
    obtain ⟨z, hz⟩ := (codeDart P o).surjective (c, i)
    obtain ⟨u, hu, hu'⟩ := exists_slot_circleAt _ z
    obtain ⟨v, hv, hv'⟩ := exists_slot_circleAt _ ((slotCode P o).edge z)
    have huv : T u v := (le_sup_left : Setoid.ker (lo (slotCode P o)) ≤ T)
      (hu'.trans ((circleAt_edge z).symm.trans hv'.symm))
    have h₁ : z.1 = c := congrArg Prod.fst hz
    have h₂ : ((slotCode P o).edge z).1 = c' := by
      have := congrArg Prod.fst (codeDart_edge P o z)
      rw [hz, hi] at this
      exact this
    exact T.trans' (hone x u (hx.trans (hu.trans h₁).symm))
      (T.trans' huv (hone v y ((hv.trans h₂).trans hy.symm)))
  refine top_unique fun x y _ => ?_
  obtain ⟨p⟩ := hc.preconnected x.1.1 y.1.1
  suffices key : ∀ (c c' : P.Crossing), (SimpleGraph.fromRel fun c c' : P.Crossing =>
      ∃ i, (P.edge (c, i)).1 = c').Walk c c' → ∀ x y : Slot (slotCode P o),
      x.1.1 = c → y.1.1 = c' → T x y from key _ _ p x y rfl rfl
  intro c c' p
  induction p with
  | nil => exact fun x y hx hy => hone x y (hx.trans hy.symm)
  | @cons a b _ h p ih =>
    intro x y hx hy
    let z : Slot (slotCode P o) := ⟨(b, 1), Or.inl rfl⟩
    refine T.trans' ?_ (ih z y rfl hy)
    rcases (SimpleGraph.fromRel_adj _ _ _).1 h with ⟨-, h | h⟩
    exacts [hadj _ _ h x z hx rfl, T.symm' (hadj _ _ h z x rfl hx)]

/-- The circles of a connected code with crossings are the classes of its slots. -/
theorem card_ker_lo (hc : P.IsConnected) (hn : P.numCrossings ≠ 0) :
    Nat.card (Quotient (Setoid.ker (lo (slotCode P o)))) =
      Nat.card (P.Circle fun _ : Fin P.numCrossings => false) := by
  have hloops : P.loops = 0 := hc.elim (fun h => absurd h.1 hn) fun h => h.1
  refine Nat.card_eq_of_bijective (Quotient.lift (fun x : Slot (slotCode P o) =>
    P.dartCircle (fun _ => false) (codeDart P o x.1)) fun x y h =>
      (SkeinStructure.StateSurface.circleAt_eq_iff_dartCircle _ _).1 h)
    ⟨fun q q' => ?_, fun C => ?_⟩
  · induction q using Quotient.inductionOn with | _ x
    induction q' using Quotient.inductionOn with | _ y
    exact fun h => Quotient.sound ((SkeinStructure.StateSurface.circleAt_eq_iff_dartCircle _ _).2 h)
  · rcases P.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, -⟩
    · obtain ⟨z, rfl⟩ := (codeDart P o).surjective d
      obtain ⟨y, -, hy⟩ := exists_slot_circleAt _ z
      exact ⟨Quotient.mk _ y, (SkeinStructure.StateSurface.circleAt_eq_iff_dartCircle _ _).1 hy⟩
    · exact Fin.elim0 (hloops ▸ l)

/-- Genus zero is carried over. -/
theorem isGenusZero_permCongr {S D : Type*} (e : S ≃ D) (σ β : Perm S) :
    CombinatorialMapB.IsGenusZero (e.permCongr σ) (e.permCongr β) ↔
      CombinatorialMapB.IsGenusZero σ β := by
  have h := CombinatorialMapB.numOrbits_image_permCongr e
  have h₁ := h {σ}
  have h₂ := h {β}
  have h₃ := h {σ * β}
  have h₄ := h {σ, β}
  rw [Set.image_singleton] at h₁ h₂ h₃
  rw [Set.image_pair] at h₄
  rw [CombinatorialMapB.IsGenusZero, ← permCongr_mul, h₁, h₂, h₃, h₄, ← Nat.card_congr e]
  rfl

/-- **The upper faces of a fully compressed face walk.**  A partition of the slots inside the upper
faces of the code that is no finer than the circles allow is that into the upper faces, and these
are the shaded faces of the upper polyhedron. -/
theorem upperFace_of_card_le (hc : P.IsConnected) (hn : P.numCrossings ≠ 0)
    (hU : (slotCode P o).IsPlanar) (hA : (slotCode P o).IsAAdequate)
    {σ : Perm (Slot (slotCode P o))} (h : Relation.ReflTransGen (IsWalkCut (lo _)) (faceWalk _) σ)
    (hinj : ∀ a b, σ.SameCycle a b → lo _ a = lo _ b → a = b)
    {r : Setoid (Slot (slotCode P o))} (hr : r ≤ Setoid.ker (upperFace _))
    (hcard : Nat.card (Quotient (SameCycle.setoid (σ * across _))) + Nat.card (Quotient r) ≤
      2 * Nat.card (P.Circle fun _ : Fin P.numCrossings => false)) :
    r = Setoid.ker (upperFace _) ∧
      Setoid.ker (upperFace _) = SameCycle.setoid (σ * upperPartner _) ∧
      SameCycle.setoid σ ⊔ SameCycle.setoid (upperPartner _) = ⊤ := by
  have hσ := isPrimed_of_cuts (isPrimed hU) h
  have : Nonempty (Slot (slotCode P o)) :=
    ⟨⟨(⟨0, Nat.pos_of_ne_zero hn⟩, 1), Or.inl rfl⟩⟩
  have hone : Nat.card (Quotient (Setoid.ker (lo (slotCode P o)) ⊔ pieces σ (across _))) = 1 := by
    rw [ker_lo_sup_eq_top hc le_sup_right]
    exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => Quotient.inductionOn₂ a b fun _ _ =>
      Quotient.sound trivial⟩, ⟨Quotient.mk _ (Classical.arbitrary _)⟩⟩
  have hS : Nat.card (Slot (slotCode P o)) = 2 * P.numCrossings := card_slot
  have hτ : Nat.card (Quotient (SameCycle.setoid (across (slotCode P o)))) = P.numCrossings :=
    card_cycles_across
  have hv := hσ.card_vertices
  have hg : _ = _ + 2 * Nat.card (Quotient (pieces σ (across _))) :=
    (CombinatorialMapB.isGenusZero_iff _ _).1 hσ.genusZero
  rw [card_ker_lo hc hn, hone] at hv
  have hρ : Nat.card (Quotient (SameCycle.setoid (upperPartner (slotCode P o)))) =
      P.numCrossings := by
    have h₁ := two_mul_card_cycles_involution (alongStrand_alongStrand P)
    have : IsEmpty {d // alongStrand P d = d} := ⟨fun d => alongStrand_ne P d.1 d.2⟩
    rw [Nat.card_of_isEmpty (α := {d // alongStrand P d = d}), ← permCongr_upperPartner P o,
      card_cycles_permCongr, ← Nat.card_congr (slotEnd P o)] at h₁
    omega
  have hle := Setoid.card_quotient_le_of_le hr
  obtain ⟨h₁, h₂, h₃⟩ := setoid_eq_of_cuts (C := Setoid.ker (upperFace (slotCode P o)))
    (isPrimed hU) (ρ := upperPartner _) (fun R hR hnode x y hxy => rel_of_upperFace_eq
      (fun z => hR (sameCycle_apply_right.2 .rfl)) hU hA hnode hxy) h hinj
    ((isGenusZero_permCongr (slotEnd P o) _ _).1 (by
      rw [permCongr_faceWalk, permCongr_upperPartner]
      exact isGenusZero_alongStrand P))
    (fun x y hxy => upperFace_eq_of_sameCycle hU hA hσ hxy) (by
      show _ ≤ _
      rw [hρ]
      omega)
  exact ⟨Setoid.eq_of_le_of_card_le hr (by omega), h₁, h₂⟩

/-- On a fully compressed face two neighbours are not on one upper face. -/
theorem upperFace_faceWalk_ne {U : Canon.UnorientedDiagram} (hU : U.IsPlanar) (hA : U.IsAAdequate)
    {σ : Perm (Slot U)} (hσ : IsPrimed (faceWalk U) σ (across U) (lo U))
    (hinj : ∀ a b, σ.SameCycle a b → lo U a = lo U b → a = b) (g : Slot U) :
    upperFace U g ≠ upperFace U (faceWalk U g) := fun hg => by
  let C := hσ.clusters (isUpperNodes hU hA) hinj
  rw [← upperFace_primeWalk hU hA hσ] at hg
  have hr := SimpleGraph.ConnectedComponent.eq.1 hg
  have hup : C.UpRel g (σ g) := by
    simpa [C, Clusters.UpRel, Clusters.upper, IsPrimed.clusters, upperGraph] using hr
  exact C.lo_succ_ne (σ g) (C.next_eq_of_upRel (C.block_succ g).symm hup).symm

/-- **Not all white faces are bigons** when the reduced state graph is no tree. -/
theorem exists_apply_apply_ne (hn : P.numCrossings ≠ 0) (hc : P.IsConnected)
    (hA : P.IsAAdequate) {σ : Perm (Slot (slotCode P o))}
    (hσ : IsPrimed (faceWalk _) σ (across _) (lo _))
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤
      (P.reducedStateGraph fun _ : Fin P.numCrossings => false).edgeSet.ncard) :
    ∃ x, σ (σ x) ≠ x := by
  by_contra! hall
  have hA' : (slotCode P o).IsAAdequate := (P.isAAdequate_toLinkDiagram_iff o).2 hA
  have hne : ∀ x, lo (slotCode P o) (σ x) ≠ lo _ x := fun x => by
    rw [hσ.lo_next]
    exact lo_faceWalk_ne hA' x
  have hτ : ∀ x, lo (slotCode P o) (across _ x) = lo _ (σ x) := fun x => by
    rw [hσ.lo_next, lo_faceWalk]
  -- the two circles of a piece are those of each of its slots
  have hpieces : pieces σ (across _) ≤
      Setoid.ker fun x => s(lo (slotCode P o) x, lo _ (across _ x)) := by
    refine sup_le (sameCycle_setoid_le_of_step _ _ fun x => ?_)
      (sameCycle_setoid_le_of_step _ _ fun x => ?_)
    · show s(_, _) = s(_, _)
      rw [hτ, hτ, hall, Sym2.eq_swap]
    · show s(_, _) = s(_, _)
      rw [across_across, Sym2.eq_swap]
  have h₁ := Setoid.card_quotient_le_of_le hpieces
  rw [Nat.card_congr (Setoid.quotientKerEquivRange _), Nat.card_coe_set_eq] at h₁
  have h₂ := ncard_range_pair_eq_edgeSet P o hA hσ
    (fun x => (lo _ x, Quotient.mk (pieces σ (across _)) x)) fun a b => Prod.ext_iff.trans
      (and_congr_right' Quotient.eq)
  rw [hσ.ncard_range_pair (fun x => (hτ x ▸ hne x).symm) _ fun a b => Prod.ext_iff.trans
      (and_congr_right' Quotient.eq)] at h₂
  have h₃ := two_mul_card_cycles_involution hall
  have : IsEmpty {d // σ d = d} := ⟨fun d => hne d.1 (congrArg _ d.2)⟩
  rw [Nat.card_of_isEmpty (α := {d // σ d = d})] at h₃
  have hS : Nat.card (Slot (slotCode P o)) = 2 * P.numCrossings := card_slot
  have hτ' : Nat.card (Quotient (SameCycle.setoid (across (slotCode P o)))) = P.numCrossings :=
    card_cycles_across
  have hg : _ = _ + 2 * Nat.card (Quotient (pieces σ (across _))) :=
    (CombinatorialMapB.isGenusZero_iff _ _).1 hσ.genusZero
  have hv := hσ.card_vertices
  have hpos : 0 < Nat.card (Quotient (Setoid.ker (lo (slotCode P o)) ⊔ pieces σ (across _))) :=
    Nat.card_pos_iff.2
      ⟨⟨Quotient.mk _ ⟨(⟨0, Nat.pos_of_ne_zero hn⟩, 1), Or.inl rfl⟩⟩, inferInstance⟩
  rw [card_ker_lo hc hn] at hv
  omega

end FurtherTheory

end
