/-
Blocks with crosscaps that act on leaf orders.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.BlockDouble
import Canon.Lemmas.FurtherProofs.GraphManifold.BlockEnds
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSlopes

/-!
# The places of a block with crosscaps

The group of a block acts on a leaf order.  If the fibre does not alternate, the group keeps a line,
or two of the places are vertical.  A place may alternate if it is a crosscap.

## Main results

* `GraphManifold.IsVertical.of_conj`: conjugates of vertical places.
* `GraphManifold.IsFreeList.exists_isLine_or_isVertical`: a common line or two vertical places.
-/

open Function FurtherProofs.GraphManifold.LeafOrder

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {L : Type u} [PartialOrder L] [IsLeafOrder L]

section Vertical

variable {h c n : L ≃o L}

/-- Boundary curves of a torus differ by powers of the fibre. -/
theorem IsVertical.of_mul_zpow (hc : Commute c h) (hh : ¬ Alternates h) {b : ℤ}
    (hv : IsVertical h (c * h ^ b)) : IsVertical h c := by
  rcases hv with ⟨x, hx, hx'⟩ | hv
  · have h1 : (h ^ b) x = x := (MulAction.stabilizer (L ≃o L) x).zpow_mem hx b
    exact .inl ⟨x, hx, by simpa [h1] using hx'⟩
  · let C := Subgroup.centralizer {c * h ^ b}
    let c' : C := ⟨c, Subgroup.mem_centralizer_singleton_iff.2
      ((Commute.refl c).mul_left (hc.zpow_right b).symm).eq.symm⟩
    let h' : C := ⟨h, Subgroup.mem_centralizer_singleton_iff.2
      (hc.mul_left ((Commute.refl h).zpow_left b)).eq.symm⟩
    obtain ⟨x, -⟩ := not_forall.1 hh
    obtain ⟨φ, h1, h2, -⟩ := exists_hom_of_alternates C.subtype (h := c' * h' ^ b)
      (fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 g.2)) hv x
    have h3 : φ h' = 1 := not_not.1 fun h3 => hh (h2 _ h3)
    exact .inr (h2 c' fun h4 => h1 (by rw [map_mul, map_zpow, h3, h4, one_zpow, mul_one]))

omit [IsLeafOrder L] in
/-- The inverse of a vertical place. -/
theorem IsVertical.of_inv (hv : IsVertical h c⁻¹) : IsVertical h c :=
  hv.imp (fun ⟨x, hx, hx'⟩ => ⟨x, hx, hx'.symm.imp c.symm_apply_lt.1 c.lt_symm_apply.1⟩)
    alternates_inv.1

omit [IsLeafOrder L] in
/-- A conjugate of a vertical place. -/
theorem IsVertical.of_conj (hn : n * h * n⁻¹ = h⁻¹) (hv : IsVertical h (n * c * n⁻¹)) :
    IsVertical h c := by
  rcases hv with ⟨x, hx, hx'⟩ | hv
  · have h1 : h * n⁻¹ = n⁻¹ * h⁻¹ := by rw [← hn]; group
    refine .inl ⟨n⁻¹ x, ?_, hx'.imp n.symm_apply_lt.2 n.lt_symm_apply.2⟩
    exact (DFunLike.congr_fun h1 x).trans (congrArg n.symm (h.symm_apply_eq.2 hx.symm))
  · refine .inr fun x hx => hv (n x) ?_
    have h1 : (n * c * n⁻¹) (n x) = n (c x) := by simp
    rw [h1]
    exact hx.imp n.le_iff_le.2 n.le_iff_le.2

end Vertical

variable {G : Type u} [Group G] {ρ : G →* (L ≃o L)} {z : G} {l l' : List G}

variable (ρ z) in
/-- The element `n` generates the group of the place with the boundary curve `s`: either they are
equal, or the place is a crosscap, with an alternating boundary curve. -/
def IsPlace (s n : G) : Prop :=
  ¬ Alternates (ρ s) ∧ n = s ∨
    Alternates (ρ s) ∧ n * z * n⁻¹ = z⁻¹ ∧ ∃ b : ℤ, s = n ^ 2 * z ^ b

open Classical in
/-- A common line or two vertical places, if no place alternates. -/
theorem IsFreeList.exists_isLine_of_not_alternates (hl : IsFreeList z l)
    (hc : ∀ g ∈ l, Commute g z) (htor : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) (hz : z ≠ 1)
    (hlast : ∀ n : ℕ, l.prod ^ n ∈ Subgroup.zpowers z → n = 0)
    (hN : ∀ f : Lattice →* G, Injective f → ∀ x, ∃ v, ρ (f v) x ≠ x) (hh : ¬ Alternates (ρ z))
    (hA : ∀ s ∈ l.prod :: l, ¬ Alternates (ρ s)) :
    (∃ J : Set L, IsLine J ∧ ∀ g ∈ Subgroup.closure (insert z {g | g ∈ l}),
      ∀ x, ρ g x ∈ J ↔ x ∈ J) ∨ 2 ≤ (l.prod :: l).countP fun s => IsVertical (ρ z) (ρ s) := by
  obtain ⟨K, _, κ, w, r, hκ, rfl, rfl, hr⟩ := hl
  have hw (g) : Commute g w := by
    have h1 : Subgroup.closure (insert w {g | g ∈ r}) ≤ Subgroup.centralizer {w} := by
      rw [Subgroup.closure_le]
      rintro g (rfl | hg)
      · exact Subgroup.mem_centralizer_singleton_iff.2 rfl
      · refine Subgroup.mem_centralizer_singleton_iff.2 (hκ ?_)
        simpa using (hc _ (List.mem_map_of_mem hg)).eq
    exact Subgroup.mem_centralizer_singleton_iff.1 (h1 (hr.closure_eq ▸ Subgroup.mem_top g))
  have hprod : (r.map κ).prod :: r.map κ = (r.prod :: r).map κ := by
    rw [List.map_cons, map_list_prod]
  rw [hprod] at hA ⊢
  have key := hr.exists_isLine_or_isVertical hw (fun g n hn h => hκ (by
    rw [htor (κ g) n hn (by rw [← map_pow, h, map_one]), map_one])) (fun h => hz (by
      rw [h, map_one])) (fun n hn => hlast n ?_) (ρ := ρ.comp κ)
      (fun f hf => hN (κ.comp f) (hκ.comp hf)) hh fun s hs => ?_
  · rcases key with ⟨J, hJ, hJ'⟩ | h
    · refine .inl ⟨J, hJ, fun g hg => ?_⟩
      have h1 : Subgroup.closure (insert (κ w) {g | g ∈ r.map κ}) ≤ κ.range := by
        rw [Subgroup.closure_le]
        rintro g (rfl | hg)
        · exact ⟨w, rfl⟩
        · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hg
          exact ⟨k, rfl⟩
      obtain ⟨k, rfl⟩ := h1 hg
      exact hJ' k
    · rw [List.countP_map]
      exact .inr h
  · obtain ⟨m, hm⟩ := hn
    exact ⟨m, (map_zpow κ w m).symm.trans ((congrArg κ hm).trans (by rw [map_pow, map_list_prod]))⟩
  · exact hA _ (List.mem_map_of_mem hs)

omit [IsLeafOrder L] in
/-- Places that do not alternate are generated by their boundary curves. -/
theorem eq_of_forall₂_isPlace (h : List.Forall₂ (IsPlace ρ z) l l')
    (ha : ∀ s ∈ l, ¬ Alternates (ρ s)) : l' = l := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    rw [ih fun s hs => ha s (List.mem_cons_of_mem _ hs)]
    rcases h with ⟨-, rfl⟩ | ⟨h, -⟩
    · rfl
    · exact absurd h (ha _ List.mem_cons_self)

/-- An alternating element has infinite order modulo one that does not alternate. -/
theorem eq_zero_of_pow_mem {s : G} (hs : Alternates (ρ s)) (hsz : Commute s z)
    (hh : ¬ Alternates (ρ z)) {m : ℕ} (hm : s ^ m ∈ Subgroup.zpowers z) : m = 0 := by
  let C := Subgroup.centralizer {s}
  let s' : C := ⟨s, Subgroup.mem_centralizer_singleton_iff.2 rfl⟩
  let z' : C := ⟨z, Subgroup.mem_centralizer_singleton_iff.2 hsz.eq.symm⟩
  obtain ⟨x, -⟩ := not_forall.1 hh
  obtain ⟨φ, h1, h2, -⟩ := exists_hom_of_alternates (ρ.comp C.subtype) (h := s')
    (fun g => Subtype.ext (Subgroup.mem_centralizer_singleton_iff.1 g.2)) hs x
  have h3 : φ z' = 1 := not_not.1 fun h3 => hh (h2 _ h3)
  obtain ⟨i, hi⟩ := hm
  have h4 : z' ^ i = s' ^ m := Subtype.ext hi
  have h5 : φ s' ^ m = 1 := by rw [← map_pow, ← h4, map_zpow, h3, one_zpow]
  by_contra hm
  have h6 := congrArg Multiplicative.toAdd h5
  rw [toAdd_pow, toAdd_one, smul_eq_zero] at h6
  exact h1 (Multiplicative.toAdd.injective (h6.resolve_left hm))

open Classical in
/-- **A common line or two vertical places.** -/
theorem IsFreeList.exists_isLine_or_isVertical (hl : IsFreeList z l')
    (hp : List.Forall₂ (IsPlace ρ z) l l') (hc : ∀ g ∈ l, Commute g z)
    (htor : ∀ (g : G) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) (hz : z ≠ 1)
    (hlast : ∀ n : ℕ, l.prod ^ n ∈ Subgroup.zpowers z → n = 0)
    (hN : ∀ f : Lattice →* G, Injective f → ∀ x, ∃ v, ρ (f v) x ≠ x) (hh : ¬ Alternates (ρ z))
    (h0 : ¬ Alternates (ρ l.prod)) :
    (∃ J : Set L, IsLine J ∧ ∀ g ∈ z :: l, ∀ x, ρ g x ∈ J ↔ x ∈ J) ∨
      2 ≤ (l.prod :: l).countP fun s => IsVertical (ρ z) (ρ s) := by
  by_cases ha : ∀ s ∈ l, ¬ Alternates (ρ s)
  · obtain rfl := eq_of_forall₂_isPlace hp ha
    refine (hl.exists_isLine_of_not_alternates hc htor hz hlast hN hh ?_).imp_left ?_
    · exact List.forall_mem_cons.2 ⟨h0, ha⟩
    · exact fun ⟨J, hJ, hJ'⟩ => ⟨J, hJ, fun g hg =>
        hJ' g (Subgroup.subset_closure ((List.mem_cons.1 hg).imp id id))⟩
  push Not at ha
  obtain ⟨s, hs, hs'⟩ := ha
  obtain ⟨x, y, rfl⟩ := List.append_of_mem hs
  obtain ⟨x', r, rfl, hx, hr⟩ := exists_eq_append_of_forall₂ hp
  obtain ⟨n, y', hn, hy, rfl⟩ := List.forall₂_cons_left_iff.1 hr
  by_cases hV : ∃ g ∈ (x ++ s :: y).prod :: (x ++ y), IsVertical (ρ z) (ρ g)
  · right
    have h1 : ((x ++ s :: y).prod :: (x ++ s :: y)).Perm
        (s :: ((x ++ s :: y).prod :: (x ++ y))) :=
      (List.perm_middle.cons _).trans (.swap ..)
    have h2 : IsVertical (ρ z) (ρ s) := .inr hs'
    rw [h1.countP_eq, List.countP_cons_of_pos (by simpa using h2)]
    exact Nat.succ_le_succ (List.countP_pos_iff.2 (by simpa using hV))
  push Not at hV
  have hV' (g) (hg : g ∈ (x ++ s :: y).prod :: (x ++ y)) : ¬ Alternates (ρ g) := fun h =>
    hV g hg (.inr h)
  obtain rfl := eq_of_forall₂_isPlace hx fun g hg => hV' g (by simp [hg])
  obtain rfl := eq_of_forall₂_isPlace hy fun g hg => hV' g (by simp [hg])
  obtain ⟨hn', b, rfl⟩ := (hn.resolve_left fun h => h.1 hs').2
  have hsz := hc _ hs
  have hxy (g) (hg : g ∈ x' ++ y') : Commute g z := hc g (by
    simpa using (List.mem_append.1 hg).imp_right Or.inr)
  have hprod := prod_doubleList_mul_zpow (x := x') (n := n)
    (fun g hg => hxy g (List.mem_append_right _ hg)) b
  -- the double has no vertical place
  have hD : Commute (doubleList x' n y').prod z :=
    Commute.list_prod_left _ _ fun g hg => commute_of_mem_doubleList hn' hxy hg
  have hvert₀ : ¬ IsVertical (ρ z) (ρ (doubleList x' n y').prod) := fun h => by
    rw [← mul_inv_eq_iff_eq_mul.2 hprod.symm, ← zpow_neg, map_mul, map_zpow] at h
    exact hV _ List.mem_cons_self (h.of_mul_zpow ((Commute.list_prod_left _ _ hc).map ρ) hh)
  have hvert₁ {g : G} (hg : ¬ IsVertical (ρ z) (ρ g)) : ¬ IsVertical (ρ z) (ρ (n * g * n⁻¹)) :=
    fun h => hg (IsVertical.of_conj (n := ρ n) (by simpa using congrArg ρ hn') (by simpa using h))
  have hvert₂ {g : G} (hg : g ∈ x' ++ y') : ¬ IsVertical (ρ z) (ρ (n * g⁻¹ * n⁻¹)) :=
    hvert₁ fun h => hV g (List.mem_cons_of_mem _ hg) (IsVertical.of_inv (by simpa using h))
  have hvert : ∀ g ∈ (doubleList x' n y').prod :: doubleList x' n y',
      ¬ IsVertical (ρ z) (ρ g) := by
    refine List.forall_mem_cons.2 ⟨hvert₀, fun g hg => ?_⟩
    rw [prod_doubleList] at hvert₀
    simp only [doubleList, List.mem_append, List.mem_cons, List.mem_reverse, List.mem_map] at hg
    rcases hg with hg | ⟨g, hg, rfl⟩ | rfl | ⟨g, hg, rfl⟩ | hg
    · exact hV g (by simp [hg])
    · exact hvert₂ (by simp [hg])
    · exact hvert₁ hvert₀
    · exact hvert₂ (by simp [hg])
    · exact hV g (by simp [hg])
  exfalso
  have key := (hl.double hn' fun m ⟨i, hi⟩ => eq_zero_of_pow_mem hs' hsz hh (m := m) ?_)
    |>.exists_isLine_of_not_alternates (ρ := ρ) (fun g hg => commute_of_mem_doubleList hn' hxy hg)
      htor hz (fun m ⟨i, hi⟩ => hlast m ?_) hN hh fun g hg h => hvert g hg (.inr h)
  · rcases key with ⟨J, hJ, hJ'⟩ | h
    · obtain ⟨j, hj⟩ := hJ.nonempty
      refine hs' j (hJ.cmp _ hj _ ((hJ' _ (mul_mem ?_ (zpow_mem ?_ b)) j).2 hj))
      · exact Subgroup.closure_mono (Set.subset_insert ..) sq_mem_closure_doubleList
      · exact Subgroup.subset_closure (.inl rfl)
    · obtain ⟨g, hg, h1⟩ := List.countP_pos_iff.1 (two_pos.trans_le h)
      exact hvert g hg (by simpa using h1)
  · have hnz : Commute (n ^ 2) z := by
      have h1 := hsz.mul_left ((Commute.refl z).zpow_left (-b))
      simpa [mul_assoc, ← zpow_add] using h1
    rw [(hnz.zpow_right b).mul_pow, pow_right_comm, ← hi]
    exact mul_mem (pow_mem (Subgroup.zpow_mem_zpowers z i) 2)
      (pow_mem (Subgroup.zpow_mem_zpowers z b) m)
  · rw [← hprod, (hD.zpow_right b).mul_pow, ← hi]
    exact mul_mem (Subgroup.zpow_mem_zpowers z i) (pow_mem (Subgroup.zpow_mem_zpowers z b) m)

end FurtherProofs.GraphManifold
