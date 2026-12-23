/-
The cyclic symmetry of Milnor's numbers: the algebraic statement.
-/
import Canon.Lemmas.GroupTheory.MilnorCongruence.Quotient
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Cyclic symmetry

Suppose that, besides the lifting property of the tori, the tori satisfy their one relation: in
every central extension of a quotient of the group the commutators of preimages of the images of
the meridians and longitudes multiply to `1`. In the free group this says that the product of the
commutators `[x_i, w i]` lies in the commutator of the free group with the relations. Comparing
the coefficients at the sequence itself shows that its number does not change, modulo the
indeterminacy, under rotation (Milnor).

## Main results

* `FreeGroup.list_prod_commutator_mem`: the relation in the free group.
* `FreeGroup.dvd_magnusCoeff_rotate_sub`: the symmetry.
-/

universe u v

open scoped List commutatorElement

namespace FreeGroup

variable {α : Type u} {G : Type v} [Group G]

/-- The relation of the tori: in central extensions the commutators of preimages of the meridians
and longitudes multiply to `1`. -/
def HasTorusRelation [Fintype α] (f : FreeGroup α →* G) (l : α → G) : Prop :=
  ∀ (E Q : Type u) [Group E] [Group Q] (p : E →* Q), Function.Surjective p →
    p.ker ≤ Subgroup.center E → ∀ (ψ : G →* Q) (u v : α → E), (∀ i, p (u i) = ψ (f (of i))) →
      (∀ i, p (v i) = ψ (l i)) → ∀ (A : Type u) [CommGroup A] (χ : p.ker →* A)
        (hmem : ∀ i, ⁅u i, v i⁆ ∈ p.ker), ∏ i, χ ⟨⁅u i, v i⁆, hmem i⟩ = 1

/-- The product of the relations, in any order, lies in their commutator with the free group. -/
theorem list_prod_commutator_mem [Fintype α] {f : FreeGroup α →* G} {l : α → G}
    (hab : Function.Bijective (Abelianization.map f)) (hlift : HasTorusLifting f l)
    (hrel : HasTorusRelation f l) {w : α → FreeGroup α} {n : ℕ}
    (hl : ∀ i, (f (w i))⁻¹ * l i ∈ (⊤ : Subgroup G).lowerCentralSeries n) :
    ((Finset.univ : Finset α).toList.map fun i => ⁅of i, w i⁆).prod ∈
      ⁅milnorRelations w n, (⊤ : Subgroup (FreeGroup α))⁆ := by
  obtain ⟨ψ, hψ⟩ := exists_leftInverse_milnorRelations hab hlift hl n le_rfl
  let N := milnorRelations w n
  let N' : Subgroup (FreeGroup α) := ⁅N, ⊤⁆
  have hψl : ∀ i, ψ (l i) = QuotientGroup.mk (w i) := by
    intro i
    have h : ψ ((f (w i))⁻¹ * l i) ∈ ((⊤ : Subgroup G).lowerCentralSeries n).map ψ :=
      Subgroup.mem_map_of_mem _ (hl i)
    rw [Subgroup.map_lowerCentralSeries] at h
    have h0 : ((⊤ : Subgroup (FreeGroup α)).lowerCentralSeries n).map (QuotientGroup.mk' N) =
        ⊥ := by
      refine (Subgroup.map_eq_bot_iff _).2 ?_
      rw [QuotientGroup.ker_mk']
      exact le_sup_right
    rw [Subgroup.map_lowerCentralSeries,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at h0
    have h2 := Subgroup.lowerCentralSeries_mono n (le_top : (⊤ : Subgroup G).map ψ ≤ ⊤) h
    simp only [N] at h0
    simp only [h0, Subgroup.mem_bot] at h2
    rw [_root_.map_mul, _root_.map_inv, hψ, inv_mul_eq_one] at h2
    exact h2.symm
  let p : FreeGroup α ⧸ N' →* FreeGroup α ⧸ N :=
    QuotientGroup.map N' N (MonoidHom.id (FreeGroup α)) (Subgroup.commutator_le_left N ⊤)
  have hp : Function.Surjective p := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨QuotientGroup.mk x, rfl⟩
  have hker : p.ker ≤ Subgroup.center (FreeGroup α ⧸ N') := by
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    have hx : x ∈ N := (QuotientGroup.eq_one_iff x).1 hy
    rw [Subgroup.mem_center_iff]
    intro z
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    have h1 := (QuotientGroup.eq_one_iff (N := N') ⁅x, a⁆).2
      (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top a))
    rw [← QuotientGroup.mk'_apply, map_commutatorElement] at h1
    exact (commutatorElement_eq_one_iff_mul_comm.1 h1).symm
  let _ : CommGroup p.ker :=
    { (inferInstance : Group p.ker) with
      mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 (hker b.2) a) }
  have hmem : ∀ i, ⁅QuotientGroup.mk' N' (of i), QuotientGroup.mk' N' (w i)⁆ ∈ p.ker := by
    intro i
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).2
      (Subgroup.mem_sup_left (Subgroup.subset_normalClosure ⟨i, rfl⟩))
  have key := hrel (FreeGroup α ⧸ N') (FreeGroup α ⧸ N) p hp hker ψ
    (fun i => QuotientGroup.mk' N' (of i)) (fun i => QuotientGroup.mk' N' (w i))
    (fun i => (hψ (of i)).symm) (fun i => (hψl i).symm) p.ker (MonoidHom.id _) hmem
  rw [← Finset.prod_map_toList] at key
  have key' := congrArg p.ker.subtype key
  rw [map_list_prod, List.map_map, _root_.map_one] at key'
  refine (QuotientGroup.eq_one_iff _).1 ?_
  rw [← QuotientGroup.mk'_apply, map_list_prod, List.map_map, ← key']
  congr 1

/-- Proper subwords of `I` see the relations as `1`, so their commutators with anything are
congruent to `1` at `I` itself. -/
theorem commutator_milnorRelations_le {d : ℤ} {w : α → FreeGroup α} {I : List α}
    (H : DvdSubindices d w I) {n : ℕ} (hn : I.length ≤ n + 1) :
    ⁅milnorRelations w n, (⊤ : Subgroup (FreeGroup α))⁆ ≤ magnusCongruenceSubgroup d I := by
  rw [Subgroup.commutator_le]
  intro r hr y _
  have hN : ∀ v, v <+ I → v ≠ I → r ∈ magnusCongruenceSubgroup d v := fun v hv hvI => by
    have hlt : v.length < I.length :=
      lt_of_le_of_ne hv.length_le fun h => hvI (hv.eq_of_length h)
    exact normalClosure_sup_lowerCentralSeries_le H hv hlt (n := n) (by omega) hr
  have hdown : ∀ {g : FreeGroup α}, (∀ v, v <+ I → v ≠ I → g ∈ magnusCongruenceSubgroup d v) →
      ∀ v, v <+ I → v ≠ [] → v ≠ I → d ∣ magnusSubwordCoeff v g :=
    fun hg v hv hv0 hvI => hg v hv hvI v (List.Sublist.refl v) hv0
  intro v hv hv0
  by_cases hvI : v = I
  · subst hvI
    have h1 := dvd_magnusCoeff_conj_sub (d := d) (u := v) y r⁻¹
      (hdown fun t ht htv => inv_mem (hN t ht htv))
    have h2 : d ∣ magnusSubwordCoeff v (r * (y * r⁻¹ * y⁻¹)) -
        (magnusSubwordCoeff v r + magnusSubwordCoeff v (y * r⁻¹ * y⁻¹)) := by
      have h := dvd_magnusCoeff_mul_mul_sub (d := d) (u := v) (1 : FreeGroup α)
        (y * r⁻¹ * y⁻¹) r (hdown hN)
      rwa [one_mul, one_mul, magnusCoeff_one hv0, add_zero, sub_sub] at h
    have h3 : d ∣ magnusSubwordCoeff v r + magnusSubwordCoeff v r⁻¹ := by
      have h := dvd_magnusCoeff_mul_mul_sub (d := d) (u := v) (1 : FreeGroup α) r⁻¹ r (hdown hN)
      rw [one_mul, one_mul, magnusCoeff_one hv0, add_zero, mul_inv_cancel, magnusCoeff_one hv0,
        zero_sub, ← neg_add', dvd_neg] at h
      exact h
    rw [commutatorElement_def, mul_assoc r y, mul_assoc r]
    have := dvd_add (dvd_add h1 h2) h3
    rw [show ∀ a b c e : ℤ, b - c + (a - (e + b)) + (e + c) = a from
      fun a b c e => by ring] at this
    exact this
  · have hr' := hN v hv hvI
    refine (?_ : ⁅r, y⁆ ∈ magnusCongruenceSubgroup d v) v (List.Sublist.refl v) hv0
    rw [commutatorElement_def, mul_assoc r y, mul_assoc r]
    exact mul_mem hr' ((magnusCongruenceSubgroup_normal d v).conj_mem _ (inv_mem hr') y)

/-- The coefficient at `I` of a relation, when `d` divides the numbers of the subindices. -/
theorem dvd_magnusCoeff_commutator_sub [DecidableEq α] {d : ℤ} {w : α → FreeGroup α}
    {I : List α} (hI : I ≠ []) (H : DvdSubindices d w I) (i : α) :
    d ∣ magnusSubwordCoeff I ⁅of i, w i⁆ - ((if I.head? = some i then magnusSubwordCoeff I.tail (w i) else 0) -
      if I.getLast? = some i then magnusSubwordCoeff I.dropLast (w i) else 0) := by
  have h := dvd_magnusCoeff_mul_mul_sub (d := d) (u := I) (1 : FreeGroup α) (w i * of i)
    ⁅of i, w i⁆ fun v hv hv0 hvI =>
      commutator_mem_magnusCongruenceSubgroup H hv
        (lt_of_le_of_ne hv.length_le fun h => hvI (hv.eq_of_length h)) i v (List.Sublist.refl v) hv0
  rw [one_mul, one_mul, magnusCoeff_one hI, add_zero,
    show ⁅of i, w i⁆ * (w i * of i) = of i * w i by rw [commutatorElement_def]; group,
    magnusCoeff_of_mul, magnusCoeff_mul_of] at h
  rw [← dvd_neg]
  refine Eq.subst (motive := fun z => d ∣ z) ?_ h
  ring

/-- **Cyclic symmetry.** Modulo the indeterminacy, rotating the sequence does not change its
number. -/
theorem dvd_magnusCoeff_rotate_sub [Fintype α] {f : FreeGroup α →* G} {l : α → G}
    (hab : Function.Bijective (Abelianization.map f)) (hlift : HasTorusLifting f l)
    (hrel : HasTorusRelation f l) {w : α → FreeGroup α} {n : ℕ}
    (hl : ∀ i, (f (w i))⁻¹ * l i ∈ (⊤ : Subgroup G).lowerCentralSeries n) {d : ℤ} (u : List α)
    (a j : α) (hn : u.length + 1 ≤ n) (H : DvdSubindices d w (a :: u ++ [j])) :
    d ∣ magnusSubwordCoeff (a :: u) (w j) - magnusSubwordCoeff (u ++ [j]) (w a) := by
  classical
  let I := a :: u ++ [j]
  have hI : I ≠ [] := by simp [I]
  have hmem := commutator_milnorRelations_le H (n := n) (by simp; omega)
    (list_prod_commutator_mem hab hlift hrel hl) I (List.Sublist.refl I) hI
  have hsum : ∀ L : List α,
      d ∣ magnusSubwordCoeff I (L.map fun i => ⁅of i, w i⁆).prod -
        (L.map fun i => (if I.head? = some i then magnusSubwordCoeff I.tail (w i) else 0) -
          if I.getLast? = some i then magnusSubwordCoeff I.dropLast (w i) else 0).sum := by
    intro L
    induction L with
    | nil => simp [magnusCoeff_one hI]
    | cons i L ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons]
      have h := dvd_magnusCoeff_mul_mul_sub (d := d) (u := I) (1 : FreeGroup α)
        (L.map fun i => ⁅of i, w i⁆).prod ⁅of i, w i⁆ fun v hv hv0 hvI =>
          commutator_mem_magnusCongruenceSubgroup H hv
            (lt_of_le_of_ne hv.length_le fun h => hvI (hv.eq_of_length h)) i v
            (List.Sublist.refl v) hv0
      rw [one_mul, one_mul, magnusCoeff_one hI, add_zero] at h
      have := dvd_add (dvd_add h (dvd_magnusCoeff_commutator_sub hI H i)) ih
      refine Eq.subst (motive := fun z => d ∣ z) ?_ this
      ring
  have h := hsum (Finset.univ : Finset α).toList
  rw [Finset.sum_map_toList, Finset.sum_sub_distrib] at h
  have h' := dvd_sub hmem h
  rw [sub_sub_cancel] at h'
  simp only [I, List.cons_append, List.head?_cons, List.tail_cons,
    show (a :: (u ++ [j])).getLast? = some j by rw [← List.cons_append]; exact List.getLast?_concat,
    show (a :: (u ++ [j])).dropLast = a :: u by rw [← List.cons_append, List.dropLast_concat],
    Option.some.injEq, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h'
  rwa [← dvd_neg, neg_sub] at h'

end FreeGroup
