import Canon.Lemmas.Hecke.Seminormal.Connected
import Canon.Lemmas.Hecke.Seminormal.Young
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Matrix units of the seminormal modules of Young diagrams

For a generic parameter `q`, the seminormal representations of the Hecke algebra on `m` strands
attached to the Young diagrams with `m` cells are jointly surjective: every family of
endomorphisms of the seminormal modules is given by one element of the algebra
(`HeckeAlgebraB.Seminormal.exists_yrep_eq`).

The proof produces matrix units. A product of Lagrange factors in the Jucys–Murphy elements
(`HeckeAlgebraB.Seminormal.tabIdem`) fixes one standard tableau and kills all the other standard
tableaux of all shapes, because a standard tableau is determined by the contents of its cells;
a generator between two such idempotents gives the matrix unit between two tableaux that differ
by an exchange of consecutive entries; and any two standard tableaux of the same shape are
joined by such exchanges.
-/

namespace HeckeAlgebraB

namespace Seminormal

open TensorRep

variable {k : Type*} [Field k] {q : k} {m : ℕ}

/-- The standard tableaux with `m` cells of all shapes. -/
abbrev Tab (m : ℕ) : Type := Σ μ : YD m, Std μ.1.cells m

/-- The seminormal representation attached to a Young diagram with `m` cells. -/
noncomputable abbrev yrep (hq : IsGeneric q) (μ : YD m) :
    HeckeAlgebraB k (q - 1) q m →ₐ[k] Module.End k (Std μ.1.cells m →₀ k) :=
  rep hq (ordConnected_cells μ.1) m

/-- The weight of the cell at the position `j` of a standard tableau, as a function of a natural
number `j`: zero when there is no such position. -/
noncomputable def wtAt (q : k) (t : Tab m) (j : ℕ) : k :=
  if h : j < m then wt q (t.2.1 ⟨j, h⟩) else 0

/-- The `j`-th Jucys–Murphy element multiplies a standard tableau by the weight of its `j`-th
cell. -/
theorem yrep_jm_single (hq : IsGeneric q) (t : Tab m) (j : ℕ) (hj : j < m) :
    yrep hq t.1 (jm q m j) (Finsupp.single t.2 1) = wtAt q t j • Finsupp.single t.2 1 := by
  rw [wtAt, dif_pos hj]
  exact rep_jm_single_young hq t.1.1 j hj t.2

/-- For a generic parameter, two different standard tableaux with `m` cells differ in the weight
of the cell at some position. -/
theorem exists_wtAt_ne (hq : IsGeneric q) {s t : Tab m} (h : s ≠ t) :
    ∃ j, j < m ∧ wtAt q s j ≠ wtAt q t j := by
  by_contra hcon
  push Not at hcon
  obtain ⟨μ, s₀⟩ := s
  obtain ⟨ν, t₀⟩ := t
  have hw : ∀ i : Fin m, wt q (s₀.1 i) = wt q (t₀.1 i) := fun i => by
    have := hcon i.val i.isLt
    simpa [wtAt, i.isLt] using this
  have hμν : μ = ν := Subtype.ext (shape_eq_of_wt_eq hq s₀ t₀ hw)
  subst hμν
  have := eq_of_wt_eq hq s₀ t₀ hw
  subst this
  exact h rfl

open scoped Classical in
/-- A position at which two different standard tableaux have cells of different weights; zero
for two equal tableaux. -/
noncomputable def sepPos (hq : IsGeneric q) (s t : Tab m) : ℕ :=
  if h : s = t then 0 else Classical.choose (exists_wtAt_ne hq h)

/-- The separating position of two different standard tableaux is a position. -/
theorem sepPos_lt (hq : IsGeneric q) {s t : Tab m} (h : s ≠ t) : sepPos hq s t < m := by
  rw [sepPos, dif_neg h]
  exact (Classical.choose_spec (exists_wtAt_ne hq h)).1

/-- Two different standard tableaux have cells of different weights at their separating
position. -/
theorem wtAt_sepPos_ne (hq : IsGeneric q) {s t : Tab m} (h : s ≠ t) :
    wtAt q s (sepPos hq s t) ≠ wtAt q t (sepPos hq s t) := by
  rw [sepPos, dif_neg h]
  exact (Classical.choose_spec (exists_wtAt_ne hq h)).2

/-- A product of elements each of which multiplies a vector by a scalar multiplies the vector by
the product of the scalars. -/
theorem map_list_prod_apply {A V α : Type*} [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
    (ρ : A →ₐ[k] Module.End k V) (v : V) (x : α → A) (c : α → k) (l : List α)
    (h : ∀ a ∈ l, ρ (x a) v = c a • v) : ρ (l.map x).prod v = (l.map c).prod • v := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb), map_smul, h a List.mem_cons_self,
      List.map_cons, List.prod_cons, smul_smul, mul_comm]

/-- The Lagrange factor of the idempotent of the tableau `t` that kills the tableau `s`. -/
noncomputable def lagFactor (hq : IsGeneric q) (t s : Tab m) : HeckeAlgebraB k (q - 1) q m :=
  (wtAt q t (sepPos hq s t) - wtAt q s (sepPos hq s t))⁻¹ •
    (jm q m (sepPos hq s t) - algebraMap k _ (wtAt q s (sepPos hq s t)))

/-- A Lagrange factor multiplies every standard tableau by a scalar. -/
theorem yrep_lagFactor_single (hq : IsGeneric q) {t s : Tab m} (h : s ≠ t) (u : Tab m) :
    yrep hq u.1 (lagFactor hq t s) (Finsupp.single u.2 1) =
      ((wtAt q t (sepPos hq s t) - wtAt q s (sepPos hq s t))⁻¹ *
        (wtAt q u (sepPos hq s t) - wtAt q s (sepPos hq s t))) • Finsupp.single u.2 1 := by
  rw [lagFactor, map_smul, map_sub, AlgHom.commutes, LinearMap.smul_apply, LinearMap.sub_apply,
    yrep_jm_single hq u _ (sepPos_lt hq h), Module.algebraMap_end_apply, ← sub_smul, smul_smul]

open scoped Classical in
/-- The idempotent of a standard tableau `t`: the product of its Lagrange factors against all
other standard tableaux with the same number of cells. -/
noncomputable def tabIdem (hq : IsGeneric q) (t : Tab m) : HeckeAlgebraB k (q - 1) q m :=
  haveI : Fintype (Tab m) := Fintype.ofFinite _
  (((Finset.univ : Finset (Tab m)).erase t).toList.map (lagFactor hq t)).prod

/-- The idempotent of a standard tableau fixes this tableau and kills every other standard
tableau, of any shape. -/
theorem yrep_tabIdem_single (hq : IsGeneric q) (t u : Tab m) [Decidable (u = t)] :
    yrep hq u.1 (tabIdem hq t) (Finsupp.single u.2 1) =
      if u = t then Finsupp.single u.2 1 else 0 := by
  classical
  have : Fintype (Tab m) := Fintype.ofFinite _
  have hmem : ∀ s ∈ ((Finset.univ : Finset (Tab m)).erase t).toList, s ≠ t := fun s hs =>
    (Finset.mem_erase.1 (Finset.mem_toList.1 hs)).1
  have key := map_list_prod_apply (yrep hq u.1) (Finsupp.single u.2 (1 : k)) (lagFactor hq t)
    (fun s => (wtAt q t (sepPos hq s t) - wtAt q s (sepPos hq s t))⁻¹ *
      (wtAt q u (sepPos hq s t) - wtAt q s (sepPos hq s t)))
    ((Finset.univ : Finset (Tab m)).erase t).toList
    (fun s hs => yrep_lagFactor_single hq (hmem s hs) u)
  have htab : tabIdem hq t =
      (((Finset.univ : Finset (Tab m)).erase t).toList.map (lagFactor hq t)).prod := by
    unfold tabIdem
    congr!
  rw [htab, key]
  split_ifs with hut
  · subst hut
    rw [List.prod_eq_one, one_smul]
    intro c hc
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hc
    exact inv_mul_cancel₀ (sub_ne_zero.2 (wtAt_sepPos_ne hq (hmem s hs)).symm)
  · rw [List.prod_eq_zero, zero_smul]
    refine List.mem_map.2 ⟨u, Finset.mem_toList.2 (Finset.mem_erase.2 ⟨hut, Finset.mem_univ _⟩), ?_⟩
    rw [sub_self, mul_zero]

section MatrixUnits

variable {D : Finset (ℕ × ℕ)}

/-- The matrix unit of the free module on the standard fillings that sends the filling `t` to
the filling `s` and the other fillings to zero. -/
noncomputable def mu (s t : Std D m) : Module.End k (Std D m →₀ k) :=
  Finsupp.lsingle s ∘ₗ Finsupp.lapply t

/-- The value of a matrix unit on a standard filling. -/
theorem mu_single (s t u : Std D m) [Decidable (u = t)] :
    (mu s t : Module.End k (Std D m →₀ k)) (Finsupp.single u 1) =
      if u = t then Finsupp.single s 1 else 0 := by
  classical
  simp only [mu, LinearMap.comp_apply, Finsupp.lapply_apply, Finsupp.lsingle_apply,
    Finsupp.single_apply]
  split_ifs with h1
  · rfl
  · simp

/-- The product of two matrix units with a common middle filling. -/
theorem mu_mul_mu (s t u : Std D m) :
    (mu s t : Module.End k (Std D m →₀ k)) * mu t u = mu s u := by
  classical
  apply hom_ext_single
  intro v
  rw [Module.End.mul_apply, mu_single, mu_single]
  split_ifs with h
  · rw [mu_single, if_pos rfl]
  · rw [map_zero]

/-- Every endomorphism of the free module on the standard fillings is a combination of matrix
units. -/
theorem eq_sum_mu [Fintype (Std D m)] (y : Module.End k (Std D m →₀ k)) :
    y = ∑ s, ∑ t, (y (Finsupp.single t 1)) s • mu s t := by
  classical
  apply hom_ext_single
  intro u
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, mu_single, smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  conv_lhs => rw [← Finsupp.univ_sum_single (y (Finsupp.single u 1))]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

end MatrixUnits

/-- The endomorphisms of the seminormal module of a Young diagram that are given by an element
of the Hecke algebra acting by zero on the seminormal modules of all other Young diagrams with
the same number of cells. -/
noncomputable def realized (hq : IsGeneric q) (μ : YD m) :
    Submodule k (Module.End k (Std μ.1.cells m →₀ k)) where
  carrier := {y | ∃ x, yrep hq μ x = y ∧ ∀ ν, ν ≠ μ → yrep hq ν x = 0}
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨x', rfl, hx'⟩
    exact ⟨x + x', map_add _ _ _, fun ν hν => by rw [map_add, hx ν hν, hx' ν hν, add_zero]⟩
  zero_mem' := ⟨0, map_zero _, fun _ _ => map_zero _⟩
  smul_mem' := by
    rintro c _ ⟨x, rfl, hx⟩
    exact ⟨c • x, map_smul _ _ _, fun ν hν => by rw [map_smul, hx ν hν, smul_zero]⟩

/-- Membership in the realized endomorphisms. -/
theorem mem_realized (hq : IsGeneric q) (μ : YD m) (y : Module.End k (Std μ.1.cells m →₀ k)) :
    y ∈ realized hq μ ↔ ∃ x, yrep hq μ x = y ∧ ∀ ν, ν ≠ μ → yrep hq ν x = 0 :=
  Iff.rfl

/-- The realized endomorphisms are closed under products. -/
theorem mul_mem_realized (hq : IsGeneric q) (μ : YD m)
    {y y' : Module.End k (Std μ.1.cells m →₀ k)} (hy : y ∈ realized hq μ)
    (hy' : y' ∈ realized hq μ) : y * y' ∈ realized hq μ := by
  obtain ⟨x, rfl, hx⟩ := hy
  obtain ⟨x', rfl, hx'⟩ := hy'
  exact ⟨x * x', map_mul _ _ _, fun ν hν => by rw [map_mul, hx ν hν, zero_mul]⟩

/-- The diagonal matrix units are realized, by the idempotents of the tableaux. -/
theorem mu_self_mem_realized (hq : IsGeneric q) (μ : YD m) (t : Std μ.1.cells m) :
    (mu t t : Module.End k (Std μ.1.cells m →₀ k)) ∈ realized hq μ := by
  classical
  refine ⟨tabIdem hq ⟨μ, t⟩, ?_, fun ν hν => ?_⟩
  · apply hom_ext_single
    intro u
    rw [yrep_tabIdem_single hq ⟨μ, t⟩ ⟨μ, u⟩, mu_single]
    by_cases h : u = t
    · subst h
      simp
    · have : (⟨μ, u⟩ : Tab m) ≠ ⟨μ, t⟩ := fun e => h (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      rw [if_neg this, if_neg h]
  · apply hom_ext_single
    intro u
    have : (⟨ν, u⟩ : Tab m) ≠ ⟨μ, t⟩ := fun e => hν (Sigma.mk.inj_iff.1 e).1
    rw [yrep_tabIdem_single hq ⟨μ, t⟩ ⟨ν, u⟩, if_neg this, LinearMap.zero_apply]

/-- The matrix unit between two standard tableaux that differ by an exchange of consecutive
entries is realized. -/
theorem mu_mem_realized_of_step (hq : IsGeneric q) (μ : YD m) {t t' : Std μ.1.cells m}
    (h : Step t t') : (mu t' t : Module.End k (Std μ.1.cells m →₀ k)) ∈ realized hq μ := by
  classical
  obtain ⟨i, hi⟩ := h
  have hs : IsStd μ.1.cells (t.1 ∘ Equiv.swap (posL i) (posR i)) := hi ▸ t'.2
  have ht' : t' = ⟨_, hs⟩ := Subtype.ext hi
  have hne : t ≠ t' := by
    intro e
    have h1 := congrFun (congrArg Subtype.val e) (posL i)
    rw [hi] at h1
    simp only [Function.comp_apply, Equiv.swap_apply_left] at h1
    have := t.2.injective h1
    have h2 := posR_val_eq (m := m) i
    rw [← this] at h2
    omega
  have hB := wB_ne_zero_of_isStd hq i t hs
  refine ⟨(wB q (wt q) (t.1 (posL i)) (t.1 (posR i)))⁻¹ •
    (tabIdem hq ⟨μ, t'⟩ * T (q - 1) q i * tabIdem hq ⟨μ, t⟩), ?_, fun ν hν => ?_⟩
  · apply hom_ext_single
    intro u
    rw [map_smul, map_mul, map_mul, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, yrep_tabIdem_single hq ⟨μ, t⟩ ⟨μ, u⟩, mu_single]
    by_cases h : u = t
    · subst h
      rw [if_pos rfl, if_pos rfl, rep_T, sop_single_of_isStd i u hs, map_add, map_smul, map_smul,
        yrep_tabIdem_single hq ⟨μ, t'⟩ ⟨μ, u⟩, ← ht',
        yrep_tabIdem_single hq ⟨μ, t'⟩ ⟨μ, t'⟩, if_pos rfl]
      have : (⟨μ, u⟩ : Tab m) ≠ ⟨μ, t'⟩ := fun e => hne (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      rw [if_neg this, smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hB, one_smul]
    · have : (⟨μ, u⟩ : Tab m) ≠ ⟨μ, t⟩ := fun e => h (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
      rw [if_neg this, if_neg h, map_zero, map_zero, smul_zero]
  · apply hom_ext_single
    intro u
    have : (⟨ν, u⟩ : Tab m) ≠ ⟨μ, t⟩ := fun e => hν (Sigma.mk.inj_iff.1 e).1
    rw [map_smul, map_mul, map_mul, LinearMap.smul_apply, Module.End.mul_apply,
      Module.End.mul_apply, yrep_tabIdem_single hq ⟨μ, t⟩ ⟨ν, u⟩, if_neg this, map_zero,
      map_zero, smul_zero, LinearMap.zero_apply]

/-- The matrix units between connected standard tableaux are realized. -/
theorem mu_mem_realized_of_conn (hq : IsGeneric q) (μ : YD m) {t t' : Std μ.1.cells m}
    (h : Conn t t') :
    (mu t' t : Module.End k (Std μ.1.cells m →₀ k)) ∈ realized hq μ ∧
      (mu t t' : Module.End k (Std μ.1.cells m →₀ k)) ∈ realized hq μ := by
  induction h with
  | refl => exact ⟨mu_self_mem_realized hq μ t, mu_self_mem_realized hq μ t⟩
  | tail _ hbc ih =>
    refine ⟨?_, ?_⟩
    · rw [← mu_mul_mu _ _ _]
      exact mul_mem_realized hq μ (mu_mem_realized_of_step hq μ hbc) ih.1
    · rw [← mu_mul_mu _ _ _]
      exact mul_mem_realized hq μ ih.2 (mu_mem_realized_of_step hq μ hbc.symm)

/-- Every endomorphism of the seminormal module of a Young diagram is given by an element of
the Hecke algebra that acts by zero on the seminormal modules of the other Young diagrams with
the same number of cells. -/
theorem realized_eq_top (hq : IsGeneric q) (μ : YD m) : realized hq μ = ⊤ := by
  have : Fintype (Std μ.1.cells m) := Fintype.ofFinite _
  rw [eq_top_iff]
  intro y _
  rw [eq_sum_mu y]
  exact Submodule.sum_mem _ fun s _ => Submodule.sum_mem _ fun t _ =>
    Submodule.smul_mem _ _ (mu_mem_realized_of_conn hq μ (conn_all s t)).1

/-- For a generic parameter, the seminormal representations of the Young diagrams with `m`
cells are jointly surjective: every family of endomorphisms of the seminormal modules comes
from one element of the Hecke algebra. -/
theorem exists_yrep_eq (hq : IsGeneric q)
    (y : ∀ μ : YD m, Module.End k (Std μ.1.cells m →₀ k)) :
    ∃ x : HeckeAlgebraB k (q - 1) q m, ∀ μ, yrep hq μ x = y μ := by
  classical
  have : Fintype (YD m) := Fintype.ofFinite _
  have h : ∀ μ : YD m, ∃ x, yrep hq μ x = y μ ∧ ∀ ν, ν ≠ μ → yrep hq ν x = 0 := fun μ =>
    (mem_realized hq μ (y μ)).1 (by rw [realized_eq_top]; exact Submodule.mem_top)
  choose x hx hx' using h
  refine ⟨∑ μ, x μ, fun ν => ?_⟩
  rw [map_sum, Finset.sum_eq_single ν (fun μ _ hμ => hx' μ ν hμ.symm)
    (fun h => absurd (Finset.mem_univ ν) h), hx]

end Seminormal

end HeckeAlgebraB
