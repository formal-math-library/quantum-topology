/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowMoves
import Canon.Lemmas.FurtherTheorems.SLnInjective.TriangleIndependence

/-!
# Webs with the highest states at their ends

The webs all of whose states are highest are closed under isotopy and under products, and the
numbers of their ends add.

## Main definitions

* `FurtherTheorems.SLnInjective.highestClasses o R v k`: the classes of these webs with `k` ends.

## Main results

* `FurtherTheorems.SLnInjective.HasHighestStates.exists_of_isotopic`: isotopic webs.
* `FurtherTheorems.SLnInjective.mul_mem_highestClasses`: products.
-/

open scoped Manifold ContDiff
open Set Skein

universe u

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {ι : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {R : Type*} [CommRing R] {v : Rˣ} {W W' : FramedWeb (𝓡∂ 2) S n} {p : ι → S × ℝ} {d : ι → Bool}
  {w : ι → Set S} {r : ι → ℝ} {G : (ι → Fin n) → StatedSLnSkein n o R v}

/-- The number of the ends in a list of them. -/
theorem HasEnds.endNumber_eq [Fintype ι] (h : HasEnds W p d) : endNumber W = Fintype.card ι := by
  obtain ⟨nC, nE, c, e, s, x, hp, hf, hv, hs, hx, hr, he⟩ := h
  have hb : ∀ i, (endFrame e (x i)).proj.1 ∈ (𝓡∂ 2).boundary S := fun i =>
    hr.subset (mem_range_self i)
  have hinj : Function.Injective p := fun i j hij => by
    rw [← (he i).1, ← (he j).1] at hij
    exact hx (hp.2.2.2.2.2.2.1 _ _ (hb i) (hb j) (by rw [hij]) (by rw [hij]))
  rw [endNumber, ← Nat.card_eq_fintype_card, ← Nat.card_range_of_injective hinj,
    ← Nat.card_coe_set_eq]
  congr! 3
  ext q
  constructor
  · rintro ⟨hq, hqb⟩
    obtain ⟨y, rfl⟩ := FramedWeb.exists_endFrame_eq hp hf hq hqb
    obtain ⟨i, rfl⟩ := hr.superset hqb
    exact ⟨i, (he i).1.symm⟩
  · rintro ⟨i, rfl⟩
    rw [← (he i).1]
    exact ⟨FramedWeb.endFrame_mem_carrier hf _, hb i⟩

/-- A web has the highest states if the states in the list of its ends are highest. -/
theorem HasEnds.hasHighestStates_restate (h : HasEnds W p d) {s : ι → Fin n} :
    HasHighestStates (h.restate s) ↔ ∀ i, (s i : ℕ) + 1 = n := by
  constructor
  · intro hs i
    by_contra hi
    exact eq_empty_iff_forall_notMem.1 (hs (s i) hi) (p i) ⟨i, rfl, rfl⟩
  · rintro hs k hk
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨i, rfl, rfl⟩
    exact hk (hs i)

/-- **A web isotopic to one with the highest states** has them too, after a change of its states
only. -/
theorem HasHighestStates.exists_of_isotopic [T2Space S] (hn : 2 ≤ n) (hW : HasHighestStates W)
    (h : W.Isotopic W') : ∃ U : FramedWeb (𝓡∂ 2) S n, W.Isotopic U ∧ HasHighestStates U ∧
      U.frames = W'.frames ∧ U.vertices = W'.vertices := by
  obtain ⟨m, p, d, hp⟩ := exists_hasEnds W
  obtain ⟨s, hs⟩ := hp.exists_restate_eq
  obtain ⟨p', h', -, hi⟩ := hp.exists_of_isotopic hn h
  refine ⟨h'.restate s, hs ▸ hi s, h'.hasHighestStates_restate.2 ?_, rfl, rfl⟩
  exact hp.hasHighestStates_restate.1 (hs.symm ▸ hW)

/-- The classes of the webs with the highest states and `k` ends. -/
def highestClasses (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (v : Rˣ) (k : ℕ) :
    Set (StatedSLnSkein n o R v) :=
  StatedSLnSkein.mk o R v '' {U | HasHighestStates U ∧ endNumber U = k}

/-- The class of a row with the highest states. -/
theorem IsRow.mem_highestClasses [Fintype ι] (h : IsRow o v d w r G) {s : ι → Fin n}
    (hs : ∀ i, (s i : ℕ) + 1 = n) : G s ∈ highestClasses o R v (Fintype.card ι) := by
  obtain ⟨W, p, hW, -, hG⟩ := h
  exact ⟨hW.restate s, ⟨hW.hasHighestStates_restate.2 hs, hW.endNumber_eq⟩, (hG s).symm⟩

/-- The empty web has no ends. -/
theorem one_mem_highestClasses : (1 : StatedSLnSkein n o R v) ∈ highestClasses o R v 0 := by
  refine ⟨∅, ⟨fun k _ => rfl, ?_⟩, (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans
    (map_one _)⟩
  have : (∅ : FramedWeb (𝓡∂ 2) S n).carrier = ∅ := image_empty _
  simp [endNumber, this]

/-- **The numbers of ends add under multiplication.** -/
theorem mul_mem_highestClasses [T2Space S] (hn : 2 ≤ n) {x y : StatedSLnSkein n o R v} {k l : ℕ}
    (hx : x ∈ highestClasses o R v k) (hy : y ∈ highestClasses o R v l) :
    x * y ∈ highestClasses o R v (k + l) := by
  obtain ⟨U, ⟨hU, rfl⟩, rfl⟩ := hx
  obtain ⟨V, ⟨hV, rfl⟩, rfl⟩ := hy
  obtain ⟨m, p, d, h⟩ := exists_hasEnds U
  obtain ⟨m', p', d', h'⟩ := exists_hasEnds V
  obtain ⟨s, hs⟩ := h.exists_restate_eq
  obtain ⟨s', hs'⟩ := h'.exists_restate_eq
  have hF : IsRow o v d (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (p i).1)
      (fun i => Real.exp (p i).2) fun s => StatedSLnSkein.mk o R v (h.restate s) :=
    ⟨U, p, h, ⟨fun i => rfl, fun i j _ => Real.exp_lt_exp.symm⟩, fun s => rfl⟩
  have hG : IsRow o v d' (fun i => connectedComponentIn ((𝓡∂ 2).boundary S) (p' i).1)
      (fun i => -Real.exp (-(p' i).2)) fun s => StatedSLnSkein.mk o R v (h'.restate s) :=
    ⟨V, p', h', ⟨fun i => rfl, fun i j _ => by
      rw [neg_lt_neg_iff, Real.exp_lt_exp, neg_lt_neg_iff]⟩, fun s => rfl⟩
  have key := (hF.mul hn hG fun i j => (neg_lt_zero.2 (Real.exp_pos _)).trans
    (Real.exp_pos _)).mem_highestClasses (s := Sum.elim s s') ?_
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, hs, hs', Fintype.card_sum] at key
    rwa [h.endNumber_eq, h'.endNumber_eq]
  · rintro (i | i)
    · exact h.hasHighestStates_restate.1 (hs.symm ▸ hU) i
    · exact h'.hasHighestStates_restate.1 (hs'.symm ▸ hV) i

end FurtherTheorems.SLnInjective
