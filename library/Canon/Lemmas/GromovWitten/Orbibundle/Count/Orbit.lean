/-
The number of representatives of a vector of an orbibundle.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Chart

/-!
# Representatives of a vector

The vectors of a chart of an orbibundle which represent a given vector over the centre form one
orbit of the group of the chart, so their number times the order of the stabilizer is the order of
the group.

## Main results

* `GromovWitten.Orbibundle.card_fibre_mul_stabilizerCard`.
-/

open Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type u} [TopologicalSpace B] {chart : B → OrbifoldChart D B}
  {w : Fin v → ℕ} (E : Orbibundle chart w)

/-- **The number of representatives** of a vector over the centre. -/
theorem card_fibre_mul_stabilizerCard {x : E.Total} {b : B} (hb : E.proj x = b) :
    ((E.chartAt b).total.map ⁻¹' {x}).ncard * E.stabilizerCard x = Nat.card (chart b).G := by
  subst hb
  set e := E.chartAt (E.proj x)
  have hy := (E.exists_eq x).choose_spec
  set y := (E.exists_eq x).choose
  let q : e.total.source := ⟨(splitCoord v D).symm (y, 0), by
    simpa [OrbibundleChart.total] using e.zero_mem⟩
  have hq : e.total.map q = x := by
    change e.toFun ((splitCoord v D ((splitCoord v D).symm (y, 0))).2,
      (splitCoord v D ((splitCoord v D).symm (y, 0))).1) = x
    rw [ContinuousLinearEquiv.apply_symm_apply, hy]
  have h1 : e.total.map ⁻¹' {x} = MulAction.orbit e.total.G q := by
    ext q'
    refine Iff.trans ?_ (e.total.map_eq_iff q q')
    rw [hq, eq_comm]
    exact Iff.rfl
  have h2 : ∀ γ : e.total.G, e.rep γ y = y ↔ γ ∈ MulAction.stabilizer e.total.G q := fun γ => by
    refine Iff.trans ?_ (Subtype.ext_iff (a1 := γ • q) (a2 := q)).symm
    change _ ↔ (splitCoord v D).symm (e.rep γ (splitCoord v D ((splitCoord v D).symm (y, 0))).1,
      (chart (E.proj x)).act γ (splitCoord v D ((splitCoord v D).symm (y, 0))).2) =
        (splitCoord v D).symm (y, 0)
    rw [ContinuousLinearEquiv.apply_symm_apply, (splitCoord v D).symm.injective.eq_iff, map_zero,
      Prod.mk_left_inj]
  have h3 : E.stabilizerCard x = Nat.card (MulAction.stabilizer e.total.G q) :=
    Nat.card_congr (Equiv.subtypeEquivRight h2)
  rw [h1, h3, ← MulAction.index_stabilizer, mul_comm]
  exact Subgroup.card_mul_index _

/-- The vectors of a chart which represent one of finitely many vectors over the centre. -/
def zerosOver (Z : Finset E.Total) (b : B) : Set (E.chartAt b).total.source :=
  {q | (E.chartAt b).total.map q ∈ Z ∧ E.proj ((E.chartAt b).total.map q) = b}

variable {E}

/-- There are finitely many representatives. -/
theorem finite_zerosOver (Z : Finset E.Total) (b : B) : (E.zerosOver Z b).Finite := by
  refine (Z.finite_toSet.preimage' (f := (E.chartAt b).total.map) fun x _ => ?_).subset
    fun q hq => hq.1
  rcases ((E.chartAt b).total.map ⁻¹' {x}).eq_empty_or_nonempty with h | ⟨q, rfl⟩
  · rw [h]
    exact finite_empty
  · refine (finite_range fun γ : (E.chartAt b).total.G => γ • q).subset fun q' hq' => ?_
    exact ((E.chartAt b).total.map_eq_iff q q').1 hq'.symm

open Classical in
/-- **Sums over the representatives.**  The sum of the values at the representatives over the order
of the group is the sum of the values over the orders of the stabilizers. -/
theorem sum_zerosOver_mul_inv (Z : Finset E.Total) (b : B) (a : E.Total → ℂ) :
    (∑ q ∈ (finite_zerosOver Z b).toFinset, a ((E.chartAt b).total.map q)) *
        (Nat.card (chart b).G : ℂ)⁻¹ =
      ∑ x ∈ Z with E.proj x = b, a x * (E.stabilizerCard x : ℂ)⁻¹ := by
  have hfin := finite_zerosOver Z b
  rw [← Finset.sum_fiberwise_of_maps_to (g := (E.chartAt b).total.map)
    (t := {x ∈ Z | E.proj x = b}) fun q hq => Finset.mem_filter.2 (hfin.mem_toFinset.1 hq),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 : ((E.chartAt b).total.map ⁻¹' {x}).ncard =
      (hfin.toFinset.filter fun q => (E.chartAt b).total.map q = x).card := by
    rw [← ncard_coe_finset]
    congr 1
    ext q
    rw [Finset.mem_coe, Finset.mem_filter, hfin.mem_toFinset]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    change _ ∧ _
    rw [mem_singleton_iff.1 h]
    exact Finset.mem_filter.1 hx
  rw [Finset.sum_congr rfl fun q hq => congrArg a (Finset.mem_filter.1 hq).2, Finset.sum_const,
    nsmul_eq_mul, ← h1]
  have h2 := E.card_fibre_mul_stabilizerCard (Finset.mem_filter.1 hx).2
  have hG : (Nat.card (chart b).G : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [← h2, Nat.cast_mul] at hG ⊢
  rw [mul_inv, mul_right_comm, mul_inv_cancel_left₀ (left_ne_zero_of_mul hG), mul_comm]

end GromovWitten.Orbibundle
