/-
Cutting off the path of a bridge.
-/
import Canon.Lemmas.Knot.SliceRibbon.Lisca.Irreducible

/-!
# Cutting off the path of a bridge

Deleting the two halves of the path of a bridge with their columns keeps irreducibility, isolates
the bridge, removes one bridge and raises the excess by one.

## Main results

* `Knot.SliceRibbon.Lisca.IsBridged.configExcess_cut`, `IsBridged.bridges_cut`.
* `Knot.SliceRibbon.Lisca.IsBridged.irreducible_cut`: the remainder is irreducible.
-/

open Finset

namespace Knot.SliceRibbon.Lisca

variable {v : ℕ → ℕ → ℤ} {R C P : Finset ℕ} {X Y : List ℕ} {r k : ℕ}

open scoped Classical in
/-- The bridges. -/
noncomputable def bridges (v : ℕ → ℕ → ℤ) (R C : Finset ℕ) : Finset ℕ :=
  R.filter fun r => IsBridge v R C r

/-- Membership among the bridges. -/
@[simp] theorem mem_bridges : r ∈ bridges v R C ↔ IsBridge v R C r := by
  classical
  simpa [bridges] using fun h : IsBridge v R C r => h.mem

namespace IsBridged

variable (hB : IsBridged v R C r k X Y P)
include hB

omit hB in
/-- The rows left by the cut. -/
theorem mem_cut {x : ℕ} : x ∈ R \ (X ++ Y).toFinset ↔ x ∈ R ∧ x ∉ X ++ Y := by
  simp

/-- The bridge is left by the cut. -/
theorem bridge_mem_cut : r ∈ R \ (X ++ Y).toFinset :=
  mem_cut.2 ⟨hB.mem_rows r List.mem_cons_self, (List.nodup_cons.1 hB.nodup).1⟩

/-- A row left by the cut, other than the bridge, vanishes on the deleted columns. -/
theorem zero_of_mem_cut {x : ℕ} (hx : x ∈ R \ (X ++ Y).toFinset) (hxr : x ≠ r) {j : ℕ}
    (hj : j ∈ P) : v x j = 0 :=
  hB.zero_rest x (mem_cut.1 hx).1
    (by simp only [List.mem_cons, not_or]; exact ⟨hxr, (mem_cut.1 hx).2⟩) j hj

/-- The products of the rows left by the cut are kept. -/
theorem ip_cut {x y : ℕ} (hx : x ∈ R \ (X ++ Y).toFinset) (hy : y ∈ R \ (X ++ Y).toFinset)
    (hxy : x ≠ y) : ip v (C \ P) x y = ip v C x y := by
  by_cases hxr : x = r
  · rw [ip_comm, ip_comm v C]
    exact ip_eq_of_subset sdiff_subset fun j hj hj' =>
      hB.zero_of_mem_cut hy (hxr ▸ hxy.symm) (by simpa [hj] using hj')
  · exact ip_eq_of_subset sdiff_subset fun j hj hj' =>
      hB.zero_of_mem_cut hx hxr (by simpa [hj] using hj')

/-- The squares of the rows left by the cut. -/
theorem ip_self_cut {x : ℕ} (hx : x ∈ R \ (X ++ Y).toFinset) :
    ip v (C \ P) x x = ip v C x x - if x = r then 1 else 0 := by
  have hsplit : ip v (C \ P) x x + ∑ j ∈ P, v x j * v x j = ip v C x x := sum_sdiff hB.subset
  split_ifs with hxr
  · subst hxr
    rw [sum_eq_single k (fun j hj hjk => by rw [hB.zero_bridge j hj hjk, mul_zero])
      (fun hh => absurd hB.col_mem hh), hB.col_sq] at hsplit
    omega
  · rw [sum_eq_zero fun j hj => by rw [hB.zero_of_mem_cut hx hxr hj, mul_zero]] at hsplit
    omega

/-- The cut leaves a configuration when the bridge has square at least three. -/
theorem isConfig_cut (h : IsConfig v R C) (h3 : 3 ≤ ip v C r r) :
    IsConfig v (R \ (X ++ Y).toFinset) (C \ P) := by
  refine h.restrict sdiff_subset ?_ (fun x hx => ?_) fun x hx y hy hxy =>
    .inr (hB.ip_cut hx hy hxy)
  · have hsub : (X ++ Y).toFinset ⊆ R := fun x hx =>
      hB.mem_rows x (List.mem_cons_of_mem _ (List.mem_toFinset.1 hx))
    rw [card_sdiff_of_subset hsub, card_sdiff_of_subset hB.subset, hB.card_eq, h.card_eq,
      List.toFinset_card_of_nodup (List.nodup_cons.1 hB.nodup).2, List.length_append]
  · rw [hB.ip_self_cut hx]
    have := h.two_le x (mem_cut.1 hx).1
    split_ifs with e
    · subst e; omega
    · omega

/-- The first half is not empty. -/
theorem left_ne_nil : X ≠ [] := fun e => hB.grow.ne_nil.1 (by simp [e])

/-- The cut leaves fewer rows. -/
theorem card_cut_lt : (R \ (X ++ Y).toFinset).card < R.card := by
  refine card_lt_card (ssubset_iff_of_subset sdiff_subset |>.2 ?_)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hB.left_ne_nil
  exact ⟨x, hB.mem_rows x (by simp [hx]), by simp [hx]⟩

/-- The bridge is isolated by the cut. -/
theorem not_adj_cut {y : ℕ} : ¬ Adj v (R \ (X ++ Y).toFinset) (C \ P) r y := fun ha => by
  have hold : Adj v R C r y :=
    ha.of_restrict sdiff_subset fun x hx z hz hxz => .inr (hB.ip_cut hx hz hxz)
  rcases List.mem_cons.1 (hB.closed r List.mem_cons_self y hold) with e | e
  · exact ha.spec.2.2.1 e.symm
  · exact (mem_cut.1 ha.spec.2.1).2 e

/-- The cut keeps irreducibility. -/
theorem irreducible_cut (hirr : Irreducible v R C) :
    Irreducible v (R \ (X ++ Y).toFinset) (C \ P) := by
  intro T hT hne hcl
  have old : ∀ U ⊆ R \ (X ++ Y).toFinset, r ∉ U → U.Nonempty →
      (∀ x ∈ U, ∀ y ∈ R \ (X ++ Y).toFinset, ∀ j ∈ C \ P, v x j ≠ 0 → v y j ≠ 0 → y ∈ U) →
      False := by
    intro U hU hrU hne hcl
    have hUR : U = R := by
      refine hirr U (hU.trans sdiff_subset) hne fun x hx y hy j hj hxj hyj => ?_
      have hjP : j ∉ P := fun hjP =>
        hxj (hB.zero_of_mem_cut (hU hx) (fun e => hrU (e ▸ hx)) hjP)
      refine hcl x hx y (mem_cut.2 ⟨hy, fun hm => ?_⟩) j (mem_sdiff.2 ⟨hj, hjP⟩) hxj hyj
      exact hyj (hB.zero_outside y hm j hj hjP)
    exact hrU (hUR ▸ hB.mem_rows r List.mem_cons_self)
  by_cases hr : r ∈ T
  · by_contra hTne
    refine old ((R \ (X ++ Y).toFinset) \ T) sdiff_subset (fun hm => (mem_sdiff.1 hm).2 hr) ?_
      fun x hx y hy j hj hxj hyj => ?_
    · rw [sdiff_nonempty]
      exact fun hh => hTne (subset_antisymm hT hh)
    · obtain ⟨hx, hxT⟩ := mem_sdiff.1 hx
      exact mem_sdiff.2 ⟨hy, fun hyT => hxT (hcl y hyT x hx j hj hyj hxj)⟩
  · exact absurd (old T hT hr hne hcl) not_false

/-- The cut raises the excess by one. -/
theorem configExcess_cut :
    configExcess v (R \ (X ++ Y).toFinset) (C \ P) = configExcess v R C + 1 := by
  have hsub : (X ++ Y).toFinset ⊆ R := fun x hx =>
    hB.mem_rows x (List.mem_cons_of_mem _ (List.mem_toFinset.1 hx))
  have hL : ∑ x ∈ (X ++ Y).toFinset, (ip v C x x - 3) = -2 := by
    rw [← configExcess,
      configExcess_eq_excess (List.nodup_cons.1 hB.nodup).2 rfl, wts_append, excess_append,
      hB.grow.excess_add]
  simp only [configExcess]
  rw [sum_congr rfl fun x hx => show ip v (C \ P) x x - 3 =
      (ip v C x x - 3) - if x = r then 1 else 0 by rw [hB.ip_self_cut hx]; ring,
    sum_sub_distrib, sum_ite_eq', if_pos hB.bridge_mem_cut,
    ← sum_sdiff hsub (f := fun x => ip v C x x - 3), hL]
  ring

/-- The cut removes exactly the bridge. -/
theorem bridges_cut :
    bridges v (R \ (X ++ Y).toFinset) (C \ P) = (bridges v R C).erase r := by
  have hprod : ∀ x ∈ R \ (X ++ Y).toFinset, ∀ y ∈ R \ (X ++ Y).toFinset, x ≠ y →
      ip v (C \ P) x y = 0 ∨ ip v (C \ P) x y = ip v C x y :=
    fun x hx y hy hxy => .inr (hB.ip_cut hx hy hxy)
  ext b
  simp only [mem_erase, mem_bridges]
  constructor
  · intro hb
    have hbr : b ≠ r := by
      rintro rfl
      obtain ⟨j, -, l, -, -, hl, -⟩ := hb
      exact hB.not_adj_cut hl
    obtain ⟨j, hj, l, q, hlq, hl, hq, h0, h1, h2, h3⟩ := hb
    obtain ⟨hjC, hjP⟩ := mem_sdiff.1 hj
    refine ⟨hbr, j, hjC, l, q, hlq, hl.of_restrict sdiff_subset hprod,
      hq.of_restrict sdiff_subset hprod, fun x hx e1 e2 e3 => ?_, h1, h2, ?_⟩
    · by_cases hm : x ∈ X ++ Y
      · exact hB.zero_outside x hm j hjC hjP
      · exact h0 x (mem_cut.2 ⟨hx, hm⟩) e1 e2 e3
    · rwa [hB.ip_self_cut hl.spec.1, if_neg hbr, sub_zero] at h3
  · rintro ⟨hbr, hb⟩
    have hout : b ∉ r :: (X ++ Y) := fun hm => hbr (hB.eq_of_isBridge hm hb)
    obtain ⟨j, hj, l, q, hlq, hl, hq, h0, h1, h2, h3⟩ := hb
    have hb' : b ∈ R \ (X ++ Y).toFinset :=
      mem_cut.2 ⟨hl.spec.1, fun hm => hout (List.mem_cons_of_mem _ hm)⟩
    have hnb : ∀ z, Adj v R C b z → z ∈ R \ (X ++ Y).toFinset := fun z hz =>
      mem_cut.2 ⟨hz.spec.2.1, fun hm =>
        hout (hB.closed z (List.mem_cons_of_mem _ hm) b hz.symm)⟩
    have hjP : j ∉ P := fun hjP => by
      have := hB.zero_of_mem_cut hb' hbr hjP
      simp [this] at h1
    refine ⟨j, mem_sdiff.2 ⟨hj, hjP⟩, l, q, hlq, hl.restrict hb' (hnb l hl)
      (hB.ip_cut hb' (hnb l hl) hl.spec.2.2.1), hq.restrict hb' (hnb q hq)
      (hB.ip_cut hb' (hnb q hq) hq.spec.2.2.1),
      fun x hx e1 e2 e3 => h0 x (mem_cut.1 hx).1 e1 e2 e3, h1, h2, ?_⟩
    rwa [hB.ip_self_cut hb', if_neg hbr, sub_zero]

end IsBridged

end Knot.SliceRibbon.Lisca
