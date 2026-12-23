/-
Centralisers of elements of infinite dihedral subgroups of right-angled Coxeter groups.
-/
import Canon.Lemmas.GroupTheory.RightAngledCoxeter.Splitting

/-!
# Centralisers of infinite dihedral elements

In a right-angled Coxeter group the centraliser of an element of infinite order written in two
nonadjacent generators lies in the subgroup of those two and their common neighbours, and squares
in such subgroups are powers of the product of two generators.

## Main results

* `SimpleGraph.coxeterRetraction_eq_self_of_commute`: the centraliser.
* `SimpleGraph.exists_sq_eq_zpow_of_pair`: squares in an infinite dihedral subgroup.
* `SimpleGraph.mul_self_eq_of_subset_pair_union`: squares next to a pair.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

namespace SimpleGraph

variable {V : Type*} {D : SimpleGraph V}

/-- An element of infinite order has two distinct nonadjacent vertices in its support. -/
theorem exists_pair_of_not_isOfFinOrder {S : Set V} {x : D.coxeterMatrix.Group}
    (hx : D.coxeterRetraction S x = x) (h : ¬IsOfFinOrder x) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ¬D.Adj u v := by
  by_contra hcon
  refine h (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, ?_⟩)
  rw [pow_two]
  refine mul_self_eq_one_of_isClique (fun u hu v hv huv => ?_) hx
  by_contra hadj
  exact hcon ⟨u, hu, v, hv, huv, hadj⟩

/-- An element of infinite order supported in a pair that also has a conjugate supported in `K`
has the pair in `K`. -/
theorem pair_subset_of_conj {u v : V} {K : Set V} {e g : D.coxeterMatrix.Group}
    (he : D.coxeterRetraction {u, v} e = e) (hinf : ¬IsOfFinOrder e)
    (hg : D.coxeterRetraction K (g⁻¹ * e * g) = g⁻¹ * e * g) : u ∈ K ∧ v ∈ K := by
  obtain ⟨k, hk⟩ := exists_coxeterRetraction_conj_inter he hg
  obtain ⟨a, ⟨ha, haK⟩, b, ⟨hb, hbK⟩, hab, -⟩ := exists_pair_of_not_isOfFinOrder hk fun hf =>
    hinf (by
      have := (MulAut.conj k).toMonoidHom.isOfFinOrder hf
      simpa [MulAut.conj_apply, mul_assoc] using this)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  exacts [absurd rfl hab, ⟨haK, hbK⟩, ⟨hbK, haK⟩, absurd rfl hab]

/-- **Centralisers.** What commutes with an element of infinite order written in `u` and `v` is
written in `u`, `v` and their common neighbours. -/
theorem coxeterRetraction_eq_self_of_commute {u v : V} {e d : D.coxeterMatrix.Group}
    (he : D.coxeterRetraction {u, v} e = e) (hinf : ¬IsOfFinOrder e) (hde : Commute d e) :
    D.coxeterRetraction ({u, v} ∪ (D.neighborSet u ∩ D.neighborSet v)) d = d := by
  classical
  set U := ({u, v} : Set V) ∪ (D.neighborSet u ∩ D.neighborSet v) with hU
  suffices ∀ (S : Finset V) d, Commute d e → D.coxeterRetraction (U ∪ ↑S) d = d →
      D.coxeterRetraction U d = d by
    obtain ⟨S, hS⟩ := D.exists_finset_coxeterRetraction_eq_self d
    exact this S d hde (coxeterRetraction_eq_self_of_subset Set.subset_union_right hS)
  intro S
  induction S using Finset.induction with
  | empty => intro d _ h; simpa using h
  | insert w S _ ih =>
    intro d hd h
    by_cases hw : w ∈ U
    · refine ih d hd (coxeterRetraction_eq_self_of_subset ?_ h)
      intro z hz
      simp only [Finset.coe_insert, Set.mem_union, Set.mem_insert_iff] at hz ⊢
      rcases hz with hz | rfl | hz
      exacts [Or.inl hz, Or.inl hw, Or.inr hz]
    have heU : D.coxeterRetraction {w}ᶜ e = e := coxeterRetraction_eq_self_of_subset
      (fun z hz hzw => hw (Or.inl ((hzw : z = w) ▸ hz))) he
    set d' := D.coxeterRetraction {w}ᶜ d with hd'
    have hd'e : Commute d' e := by simpa [hd', heU] using hd.map (D.coxeterRetraction {w}ᶜ)
    have hd'U : D.coxeterRetraction U d' = d' := ih d' hd'e (by
      rw [hd', coxeterRetraction_coxeterRetraction]
      conv_lhs => rw [← h, coxeterRetraction_coxeterRetraction]
      conv_rhs => rw [← h, coxeterRetraction_coxeterRetraction]
      congr 2
      ext z
      simp only [Set.mem_inter_iff, Set.mem_union, Finset.coe_insert, Set.mem_insert_iff,
        Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_coe]
      tauto)
    by_cases hne : d = d'
    · rw [hne, hd'U]
    obtain ⟨m, g, hm, hg⟩ := exists_pow_conj_link_of_commute (u := w) (n := d * d'⁻¹) heU
      (by
        rw [map_mul, map_inv, hd', coxeterRetraction_coxeterRetraction, Set.inter_self,
          mul_inv_cancel])
      (fun e' => hne (mul_inv_eq_one.1 e')) (hd.symm.mul_right hd'e.symm.inv_right)
    obtain ⟨h₁, h₂⟩ := pair_subset_of_conj
      (by rw [map_pow, he] : D.coxeterRetraction {u, v} (e ^ m) = e ^ m)
      (fun hf => hinf (hf.of_pow hm.ne')) hg
    exact absurd (Or.inr ⟨D.adj_symm h₁, D.adj_symm h₂⟩) hw

/-- A generator of a pair inverts the product of the two. -/
theorem simple_mul_zpow_pair (u v : V) (j : ℤ) :
    D.coxeterMatrix.toCoxeterSystem.simple u * (D.coxeterMatrix.toCoxeterSystem.simple u *
        D.coxeterMatrix.toCoxeterSystem.simple v) ^ j =
      (D.coxeterMatrix.toCoxeterSystem.simple u *
        D.coxeterMatrix.toCoxeterSystem.simple v) ^ (-j) *
        D.coxeterMatrix.toCoxeterSystem.simple u := by
  set a := D.coxeterMatrix.toCoxeterSystem.simple u
  set b := D.coxeterMatrix.toCoxeterSystem.simple v
  have ha : a⁻¹ = a := CoxeterSystem.inv_simple _ _
  have hb : b⁻¹ = b := CoxeterSystem.inv_simple _ _
  have h : a * (a * b) * a⁻¹ = (a * b)⁻¹ := by
    rw [mul_inv_rev, ← mul_assoc a a b, ha, hb, CoxeterSystem.simple_mul_simple_self, one_mul]
  rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, h, inv_zpow']

/-- In the subgroup of a pair every element is a power of the product of the two generators, or
such a power times the first generator. -/
theorem exists_eq_zpow_of_pair {u v : V} (y : D.coxeterMatrix.Group) :
    ∃ j : ℤ, D.coxeterRetraction {u, v} y = (D.coxeterMatrix.toCoxeterSystem.simple u *
        D.coxeterMatrix.toCoxeterSystem.simple v) ^ j ∨
      D.coxeterRetraction {u, v} y = (D.coxeterMatrix.toCoxeterSystem.simple u *
        D.coxeterMatrix.toCoxeterSystem.simple v) ^ j *
          D.coxeterMatrix.toCoxeterSystem.simple u := by
  set a := D.coxeterMatrix.toCoxeterSystem.simple u with ha
  set b := D.coxeterMatrix.toCoxeterSystem.simple v with hb
  have haa : a * a = 1 := CoxeterSystem.simple_mul_simple_self _ _
  have hbb : b * b = 1 := CoxeterSystem.simple_mul_simple_self _ _
  have hinv : (a * b)⁻¹ = b * a := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right haa, inv_eq_of_mul_eq_one_right hbb]
  have hflip : ∀ j : ℤ, a * (a * b) ^ j = (a * b) ^ (-j) * a := simple_mul_zpow_pair u v
  have hstep : ∀ (j : ℤ), b * (a * b) ^ j = (a * b) ^ (-1 - j) * a := fun j => by
    have hb' : b = (a * b)⁻¹ * a := by rw [hinv, mul_assoc, haa, mul_one]
    conv_lhs => arg 1; rw [hb']
    rw [mul_assoc, hflip, ← mul_assoc, ← zpow_neg_one, ← zpow_add, sub_eq_add_neg]
  induction y using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (by simp)⟩
  | mul_simple_left y w ih =>
    obtain ⟨j, ih⟩ := ih
    rw [map_mul]
    by_cases hw : w ∈ ({u, v} : Set V)
    swap
    · rw [coxeterRetraction_simple_of_notMem _ hw, one_mul]
      exact ⟨j, ih⟩
    rw [coxeterRetraction_simple_of_mem _ hw]
    rcases hw with rfl | rfl
    · rw [← ha]
      rcases ih with ih | ih <;> rw [ih]
      · exact ⟨-j, Or.inr (hflip j)⟩
      · exact ⟨-j, Or.inl (by rw [← mul_assoc, hflip, mul_assoc, haa, mul_one])⟩
    · rw [← hb]
      rcases ih with ih | ih <;> rw [ih]
      · exact ⟨-1 - j, Or.inr (hstep j)⟩
      · exact ⟨-1 - j, Or.inl (by rw [← mul_assoc, hstep, mul_assoc, haa, mul_one])⟩

/-- The square of an element written in a pair is a power of the product of the two
generators. -/
theorem exists_sq_eq_zpow_of_pair {u v : V} {y : D.coxeterMatrix.Group}
    (hy : D.coxeterRetraction {u, v} y = y) :
    ∃ j : ℤ, y * y = (D.coxeterMatrix.toCoxeterSystem.simple u *
      D.coxeterMatrix.toCoxeterSystem.simple v) ^ j := by
  obtain ⟨j, h | h⟩ := exists_eq_zpow_of_pair (u := u) (v := v) y <;> rw [hy] at h
  · exact ⟨j + j, by rw [zpow_add, ← h]⟩
  · refine ⟨0, ?_⟩
    rw [h, mul_assoc, ← mul_assoc (D.coxeterMatrix.toCoxeterSystem.simple u),
      simple_mul_zpow_pair, mul_assoc, CoxeterSystem.simple_mul_simple_self, mul_one, ← zpow_add,
      add_neg_cancel]

/-- Squares next to a pair: if every vertex of `S` outside the pair `b, d` is adjacent to both
and to the other such vertices, squares in the subgroup of `S` are squares in that of the pair. -/
theorem mul_self_eq_of_subset_pair_union {b d : V} {C : Set V} (hC : D.IsClique C)
    (hb : ∀ c ∈ C, D.Adj c b) (hd : ∀ c ∈ C, D.Adj c d) {y : D.coxeterMatrix.Group}
    (hy : D.coxeterRetraction ({b, d} ∪ C) y = y) :
    y * y = D.coxeterRetraction {b, d} y * D.coxeterRetraction {b, d} y := by
  set ρ := D.coxeterRetraction {b, d}
  set π := D.coxeterRetraction C
  have hout : ∀ c ∈ C, c ∉ ({b, d} : Set V) := fun c hc h => by
    rcases h with rfl | rfl
    · exact (hb c hc).ne rfl
    · exact (hd c hc).ne rfl
  have hcomm : ∀ c ∈ C, ∀ z, Commute (D.coxeterMatrix.toCoxeterSystem.simple c) (ρ z) :=
    fun c hc z => by
      have := commute_simple_coxeterRetraction_neighborSet D c (ρ z)
      rwa [coxeterRetraction_eq_self_of_subset (U := {b, d}) (x := ρ z) ?_ ?_] at this
      · rintro z (rfl | rfl)
        exacts [hb c hc, hd c hc]
      · rw [coxeterRetraction_coxeterRetraction, Set.inter_self]
  have hρπ : ∀ z w, Commute (π z) (ρ w) := fun z w => by
    induction z using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
    | one => simp
    | mul_simple_left z c ih =>
      rw [map_mul]
      refine Commute.mul_left ?_ ih
      by_cases hc : c ∈ C
      · rw [coxeterRetraction_simple_of_mem _ hc]; exact hcomm c hc w
      · rw [coxeterRetraction_simple_of_notMem _ hc]; exact Commute.one_left _
  have hsplit : ∀ z, D.coxeterRetraction ({b, d} ∪ C) z = ρ z * π z := fun z => by
    induction z using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
    | one => simp
    | mul_simple_left z c ih =>
      rw [map_mul, ih, map_mul, map_mul]
      by_cases hc : c ∈ C
      · rw [coxeterRetraction_simple_of_mem (U := {b, d} ∪ C) _ (Or.inr hc),
          coxeterRetraction_simple_of_notMem (U := {b, d}) _ (hout c hc),
          coxeterRetraction_simple_of_mem _ hc, one_mul, ← mul_assoc, (hcomm c hc z).eq,
          mul_assoc]
      by_cases hc' : c ∈ ({b, d} : Set V)
      · rw [coxeterRetraction_simple_of_mem (U := {b, d} ∪ C) _ (Or.inl hc'),
          coxeterRetraction_simple_of_mem _ hc',
          coxeterRetraction_simple_of_notMem _ hc, one_mul, mul_assoc]
      · rw [coxeterRetraction_simple_of_notMem _ (show c ∉ ({b, d} : Set V) ∪ C by simp_all),
          coxeterRetraction_simple_of_notMem _ hc', coxeterRetraction_simple_of_notMem _ hc,
          one_mul, one_mul, one_mul]
  have hπ : π y * π y = 1 :=
    mul_self_eq_one_of_isClique hC (by rw [coxeterRetraction_coxeterRetraction, Set.inter_self])
  nth_rw 1 [← hy]
  nth_rw 2 [← hy]
  rw [hsplit, mul_assoc, ← mul_assoc (π y), (hρπ y y).eq, mul_assoc (ρ y) (π y), hπ, mul_one]

end SimpleGraph
