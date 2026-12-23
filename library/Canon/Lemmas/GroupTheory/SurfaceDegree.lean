/-
The degree of a product of commutators over a surface group.
-/
import Canon.Lemmas.Port.Combinatorics.SurfaceWord.Standard
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The degree of a product of commutators over a surface group

Let `r` be the product of `g` commutators of free generators and `π` the map to the surface
group.  Call `n` the degree of a product of commutators `w` in the kernel of `π` when `w` is
`r ^ n` up to commutators of the kernel with the free group.  If `w` is a product of commutators
of elements over a subgroup `H` of the surface group, the index of `H` divides `n`: lifted to the
coset graph, `w` bounds the translates of the relator with multiplicities summing to `n`, a sum
of translates is closed only if the multiplicities are constant, and constant and finitely
supported means zero or finite index.  So a map of degree one is surjective.

A free infinite cyclic factor does not change the degree, so for a relation in `B * ℤ` of degree
one the image of `B` is the whole surface group.

## Main results

* `SurfaceDegree.index_dvd`: the index divides the degree.
* `SurfaceDegree.range_comp_inl_eq_top`: a relation in `B * ℤ` of degree one.

This file contains lemmas and auxiliary definitions only.
-/

open Subgroup Port.SurfaceWord
open scoped commutatorElement

namespace SurfaceDegree

variable {X C : Type*} [Group C] (π : FreeGroup X →* C) (H : Subgroup C)

/-- Chains of edges of the coset graph. -/
abbrev Chain := X × (C ⧸ H) →₀ ℤ

/-- Words act on pairs of a point and a chain by walking along and adding the edges crossed. -/
noncomputable def walk : FreeGroup X →* Equiv.Perm ((C ⧸ H) × Chain (X := X) H) :=
  FreeGroup.lift fun x =>
    { toFun := fun p => (π (.of x) • p.1, p.2 + Finsupp.single (x, p.1) 1)
      invFun := fun p => ((π (.of x))⁻¹ • p.1,
        p.2 - Finsupp.single (x, (π (.of x))⁻¹ • p.1) 1)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }

/-- The chain crossed by a word from a point. -/
noncomputable def chain (w : FreeGroup X) (y : C ⧸ H) : Chain (X := X) H :=
  (walk π H w (y, 0)).2

theorem walk_apply (w : FreeGroup X) : ∀ (y : C ⧸ H) (m : Chain (X := X) H),
    walk π H w (y, m) = (π w • y, m + chain π H w y) := by
  suffices h : ∀ (y : C ⧸ H) (m : Chain (X := X) H),
      (walk π H w (y, m)).1 = π w • y ∧
        (walk π H w (y, m)).2 = m + (walk π H w (y, 0)).2 from
    fun y m => Prod.ext (h y m).1 (h y m).2
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of x => intro y m; simp [walk]
  | inv_of x _ => intro y m; simp [walk, Equiv.Perm.inv_def, sub_eq_add_neg]
  | mul u v hu hv =>
    intro y m
    have h : ∀ n, walk π H (u * v) (y, n) =
        (π (u * v) • y, n + (walk π H v (y, 0)).2 + (walk π H u (π v • y, 0)).2) := fun n => by
      rw [map_mul (walk π H), Equiv.Perm.mul_apply,
        show walk π H v (y, n) = (π v • y, n + (walk π H v (y, 0)).2) from
          Prod.ext (hv y n).1 (hv y n).2,
        show walk π H u (π v • y, n + (walk π H v (y, 0)).2) = (π u • π v • y,
          n + (walk π H v (y, 0)).2 + (walk π H u (π v • y, 0)).2) from
          Prod.ext (hu _ _).1 (hu _ _).2, map_mul, mul_smul]
    exact ⟨by rw [h], by rw [h, h]; simp [add_assoc]⟩

theorem chain_mul (u v : FreeGroup X) (y : C ⧸ H) :
    chain π H (u * v) y = chain π H v y + chain π H u (π v • y) := by
  rw [chain, map_mul, Equiv.Perm.mul_apply, walk_apply π H v, zero_add, walk_apply π H u]

@[simp] theorem chain_one (y : C ⧸ H) : chain π H 1 y = 0 := by simp [chain]

theorem chain_of (x : X) (y : C ⧸ H) :
    chain π H (.of x) y = Finsupp.single (x, y) 1 := by simp [chain, walk]

theorem chain_inv (u : FreeGroup X) (y : C ⧸ H) :
    chain π H u⁻¹ y = -chain π H u ((π u)⁻¹ • y) := by
  have h := chain_mul π H u u⁻¹ y
  rw [mul_inv_cancel, chain_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- On the preimage of `H` the chain from the base point is a homomorphism, so it is zero on the
commutators. -/
theorem chain_eq_zero_of_mem_commutator {w : FreeGroup X}
    (hw : w ∈ ⁅H.comap π, H.comap π⁆) : chain π H w ((1 : C) : C ⧸ H) = 0 := by
  have hfix : ∀ u ∈ H.comap π, π u • ((1 : C) : C ⧸ H) = ((1 : C) : C ⧸ H) := fun u hu => by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.2 (by simpa using H.inv_mem (mem_comap.1 hu))
  let f : H.comap π →* Multiplicative (Chain (X := X) H) :=
    MonoidHom.mk' (fun u => .ofAdd (chain π H u ((1 : C) : C ⧸ H))) fun u v => by
      rw [Subgroup.coe_mul, chain_mul, hfix v v.2, add_comm, ofAdd_add]
  obtain ⟨u, hu, rfl⟩ := Subgroup.mem_map.1
    ((Subgroup.map_subtype_commutator (H.comap π)).ge hw)
  exact congrArg Multiplicative.toAdd (MonoidHom.mem_ker.1
    ((commutator_le.2 fun a _ b _ => MonoidHom.mem_ker.2 (by
      rw [map_commutatorElement]; exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)) :
      commutator (H.comap π) ≤ f.ker) hu))

variable (r : FreeGroup X)

/-- The chain bounded by translates of `r` with multiplicities. -/
noncomputable def boundary : ((C ⧸ H) →₀ ℤ) →+ Chain (X := X) H :=
  Finsupp.liftAddHom fun y => zmultiplesHom _ (chain π H r y)

/-- Pairs of an element of the kernel and a number, the element bounding from every point
translates of `r` with multiplicities summing to the number. -/
def bounding : Subgroup (FreeGroup X × Multiplicative ℤ) where
  carrier := {p | π p.1 = 1 ∧ ∀ y, ∃ f : (C ⧸ H) →₀ ℤ,
    boundary π H r f = chain π H p.1 y ∧ f.sum (fun _ n => n) = p.2.toAdd}
  one_mem' := ⟨map_one π, fun y => ⟨0, by simp, by simp⟩⟩
  mul_mem' := by
    rintro ⟨u, m⟩ ⟨v, n⟩ ⟨hu, hfu⟩ ⟨hv, hfv⟩
    refine ⟨by simp [hu, hv], fun y => ?_⟩
    obtain ⟨f, hf, hf'⟩ := hfu y
    obtain ⟨f', hg, hg'⟩ := hfv y
    refine ⟨f' + f, ?_, ?_⟩
    · simp [hf, hg, chain_mul, hv]
    · rw [Finsupp.sum_add_index' (h := fun _ (n : ℤ) => n) (fun _ => rfl) (fun _ _ _ => rfl),
        hf', hg']
      simp [add_comm]
  inv_mem' := by
    rintro ⟨u, m⟩ ⟨hu, hfu⟩
    refine ⟨by simp [hu], fun y => ?_⟩
    obtain ⟨f, hf, hf'⟩ := hfu y
    refine ⟨-f, ?_, ?_⟩
    · simp [hf, chain_inv, hu]
    · simp only [Finsupp.sum, Finsupp.support_neg, Finsupp.neg_apply, Finset.sum_neg_distrib]
        at hf' ⊢
      simp [hf']

instance : (bounding π H r).Normal where
  conj_mem := by
    rintro ⟨u, m⟩ ⟨hu, hfu⟩ ⟨x, k⟩
    refine ⟨by simp [hu], fun y => ?_⟩
    obtain ⟨f, hf, hf'⟩ := hfu ((π x)⁻¹ • y)
    refine ⟨f, ?_, by simpa using hf'⟩
    simp [hf, chain_mul, chain_inv, hu]

theorem relator_mem_bounding (hr : π r = 1) : (r, Multiplicative.ofAdd 1) ∈ bounding π H r :=
  ⟨hr, fun y => ⟨Finsupp.single y 1, by simp [boundary], by simp⟩⟩

/-- An element of degree `n` bounds multiplicities of sum `n`. -/
theorem exists_boundary_eq (hker : π.ker ≤ normalClosure {r}) (hr : π r = 1) {w : FreeGroup X}
    {n : ℤ} (hdeg : (r ^ n)⁻¹ * w ∈ ⁅π.ker, (⊤ : Subgroup (FreeGroup X))⁆) (y : C ⧸ H) :
    ∃ f : (C ⧸ H) →₀ ℤ, boundary π H r f = chain π H w y ∧ f.sum (fun _ m => m) = n := by
  have hsome : π.ker ≤ (bounding π H r).map (MonoidHom.fst _ _) := by
    have := Subgroup.Normal.map (inferInstance : (bounding π H r).Normal)
      (MonoidHom.fst (FreeGroup X) (Multiplicative ℤ)) fun x => ⟨(x, 1), rfl⟩
    refine hker.trans (normalClosure_le_normal (Set.singleton_subset_iff.2 ?_))
    exact ⟨_, relator_mem_bounding π H r hr, rfl⟩
  have hzero : ⁅π.ker, (⊤ : Subgroup (FreeGroup X))⁆ ≤ (bounding π H r).comap
      (MonoidHom.inl (FreeGroup X) (Multiplicative ℤ)) := commutator_le.2 fun u hu x _ => by
    obtain ⟨⟨v, m⟩, hm, hv⟩ := hsome hu
    obtain rfl : v = u := hv
    have h := (bounding π H r).mul_mem hm ((inferInstance : (bounding π H r).Normal).conj_mem _
      ((bounding π H r).inv_mem hm) (x, (1 : Multiplicative ℤ)))
    show ((⁅v, x⁆, 1) : FreeGroup X × Multiplicative ℤ) ∈ bounding π H r
    convert h using 1
    simp [commutatorElement_def, mul_assoc]
  have h := (bounding π H r).mul_mem
    ((bounding π H r).zpow_mem (relator_mem_bounding π H r hr) n) (hzero hdeg)
  have e : (r, Multiplicative.ofAdd (1 : ℤ)) ^ n * MonoidHom.inl _ _ ((r ^ n)⁻¹ * w) =
      (w, Multiplicative.ofAdd n) := by
    ext <;> simp [← ofAdd_zsmul]
  exact (e ▸ h).2 y

section Surface

variable {g : ℕ} (π : FreeGroup (Fin g × Fin 2) →* C)

/-- A product of commutators of distinct handles. -/
abbrev handles (L : List (Fin g)) : FreeGroup (Fin g × Fin 2) :=
  (L.map fun i => ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆).prod

/-- One commutator crosses two edges of each generator. -/
theorem chain_commutator (i : Fin g) (y : C ⧸ H) :
    chain π H ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆ y =
      Finsupp.single ((i, 0), (π (.of (i, 1)) * (π (.of (i, 0)))⁻¹ * (π (.of (i, 1)))⁻¹) • y) 1 -
        Finsupp.single ((i, 0), ((π (.of (i, 0)))⁻¹ * (π (.of (i, 1)))⁻¹) • y) 1 +
      (Finsupp.single ((i, 1), ((π (.of (i, 0)))⁻¹ * (π (.of (i, 1)))⁻¹) • y) 1 -
        Finsupp.single ((i, 1), (π (.of (i, 1)))⁻¹ • y) 1) := by
  rw [commutatorElement_def]
  simp only [chain_mul, chain_inv, chain_of, map_inv, map_mul, ← mul_smul, mul_assoc]
  abel

theorem chain_handles_apply (L : List (Fin g)) {i : Fin g} (hi : i ∉ L) (b : Fin 2)
    (p y : C ⧸ H) : chain π H (handles L) y ((i, b), p) = 0 := by
  induction L generalizing y with
  | nil => simp [handles]
  | cons j L ih =>
    obtain ⟨hij, hiL⟩ : i ≠ j ∧ i ∉ L := by simpa using hi
    simp only [handles, List.map_cons, List.prod_cons, chain_mul, Finsupp.add_apply, ih hiL,
      chain_commutator, Finsupp.sub_apply, zero_add]
    simp [Ne.symm hij]

/-- The multiplicities summed over the points. -/
theorem boundary_apply (r : FreeGroup (Fin g × Fin 2)) (f : (C ⧸ H) →₀ ℤ)
    (e : (Fin g × Fin 2) × (C ⧸ H)) :
    boundary π H r f e = f.sum fun y n => n * chain π H r y e := by
  simp [boundary, Finsupp.liftAddHom_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    Finsupp.coe_smul]

theorem sum_mul_single_smul (f : (C ⧸ H) →₀ ℤ) (x : Fin g × Fin 2) (c : C) (p : C ⧸ H) :
    (f.sum fun y n => n * Finsupp.single (x, c • y) (1 : ℤ) (x, p)) = f (c⁻¹ • p) := by
  classical
  have hiff : ∀ y : C ⧸ H, (c • y = p) ↔ (y = c⁻¹ • p) := fun y => smul_eq_iff_eq_inv_smul _
  simp only [Finsupp.single_apply, Prod.mk.injEq, true_and, hiff, mul_ite, mul_one, mul_zero]
  rw [Finsupp.sum_eq_single (c⁻¹ • p) (fun y _ h => if_neg h) (fun _ => by simp), if_pos rfl]

/-- Closed multiplicities are invariant under each generator. -/
theorem invariant_of_boundary_eq_zero {L : List (Fin g)} (hL : L.Nodup) (f : (C ⧸ H) →₀ ℤ)
    (hf : ∀ i ∈ L, ∀ b p, (f.sum fun y n => n * chain π H (handles L) y ((i, b), p)) = 0) :
    ∀ i ∈ L, ∀ b p, f (π (.of (i, b)) • p) = f p := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hiL, hLn⟩ := List.nodup_cons.1 hL
    have hcons : ∀ y e, chain π H (handles (i :: L)) y e = chain π H (handles L) y e +
        chain π H ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆
          (π (handles L) • y) e := fun y e => by
      simp only [handles, List.map_cons, List.prod_cons, chain_mul, Finsupp.add_apply]
    -- the other handles
    have hL' : ∀ j ∈ L, ∀ b p, f (π (.of (j, b)) • p) = f p := ih hLn fun j hj b p => by
      have hij : i ≠ j := fun h => hiL (h ▸ hj)
      rw [← hf j (List.mem_cons_of_mem _ hj) b p]
      refine Finsupp.sum_congr fun y _ => ?_
      rw [hcons, chain_commutator]
      simp [hij]
    -- so their product keeps the multiplicities
    have hfix : ∀ p, f ((π (handles L))⁻¹ • p) = f p := by
      let stab : Subgroup C :=
        { carrier := {c | ∀ p, f (c • p) = f p}
          one_mem' := by simp
          mul_mem' := fun ha hb p => by rw [mul_smul, ha, hb]
          inv_mem' := fun ha p => by rw [← ha, smul_inv_smul] }
      intro p
      refine (stab.inv_mem ?_ : (π (handles L))⁻¹ ∈ stab) p
      show handles L ∈ stab.comap π
      refine list_prod_mem fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have h : ∀ b, FreeGroup.of (j, b) ∈ stab.comap π := fun b p => hL' j hj b p
      exact mul_mem (mul_mem (mul_mem (h 0) (h 1)) (inv_mem (h 0))) (inv_mem (h 1))
    set a := π (.of (i, (0 : Fin 2)))
    set b := π (.of (i, (1 : Fin 2)))
    have hcoord : ∀ (x : Fin 2) p, (f.sum fun y n => n * chain π H (handles (i :: L)) y ((i, x), p))
        = f.sum fun y n => n * chain π H ⁅FreeGroup.of (i, (0 : Fin 2)),
          FreeGroup.of (i, (1 : Fin 2))⁆ (π (handles L) • y) ((i, x), p) := fun x p =>
      Finsupp.sum_congr fun y _ => by rw [hcons, chain_handles_apply H π L hiL, zero_add]
    have h0 : ∀ p, f ((b * a * b⁻¹) • p) = f ((b * a) • p) := fun p => by
      have := (hcoord 0 p).symm.trans (hf i List.mem_cons_self 0 p)
      simp only [chain_commutator, ← mul_smul, Finsupp.add_apply, Finsupp.sub_apply,
        mul_add, mul_sub, Finsupp.sum_add, Finsupp.sum_sub, sum_mul_single_smul] at this
      simp [mul_inv_rev, mul_smul, hfix, ← mul_assoc, sub_eq_zero] at this
      simpa [mul_smul] using this
    have h1 : ∀ p, f ((b * a) • p) = f (b • p) := fun p => by
      have := (hcoord 1 p).symm.trans (hf i List.mem_cons_self 1 p)
      simp only [chain_commutator, ← mul_smul, Finsupp.add_apply, Finsupp.sub_apply,
        mul_add, mul_sub, Finsupp.sum_add, Finsupp.sum_sub, sum_mul_single_smul] at this
      simp [mul_inv_rev, mul_smul, hfix, ← mul_assoc, sub_eq_zero] at this
      simpa [mul_smul] using this
    have hu : ∀ p, f ((b * a * b⁻¹) • p) = f p := fun p => by
      rw [mul_smul, h1, smul_inv_smul]
    have hb : ∀ p, f (b • p) = f p := fun p => by rw [← h1, ← h0, hu]
    have ha : ∀ p, f (a • p) = f p := fun p => by rw [← hb, ← mul_smul, h1, hb]
    intro j hj x p
    rcases List.mem_cons.1 hj with rfl | hj
    · fin_cases x
      exacts [ha p, hb p]
    · exact hL' j hj x p

theorem handles_finRange : handles (List.finRange g) = orientableWord g := by
  rw [orientableWord, List.ofFn_eq_map]

/-- The relator is a product of commutators. -/
theorem orientableWord_mem_commutator (g : ℕ) :
    orientableWord g ∈ commutator (FreeGroup (Fin g × Fin 2)) := by
  rw [← handles_finRange]
  refine list_prod_mem fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  exact commutator_mem_commutator (mem_top _) (mem_top _)

/-- A product of commutators goes to a product of commutators of a subgroup containing the
image. -/
theorem map_mem_commutator' {G K : Type*} [Group G] [Group K] (f : G →* K) {P : Subgroup K}
    (hf : ∀ x, f x ∈ P) {x : G} (hx : x ∈ commutator G) : f x ∈ ⁅P, P⁆ := by
  refine (commutator_le.2 fun a _ b _ => ?_ : commutator G ≤ ⁅P, P⁆.comap f) hx
  rw [mem_comap, map_commutatorElement]
  exact commutator_mem_commutator (hf a) (hf b)

/-- **The index divides the degree.** -/
theorem index_dvd (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) (H : Subgroup C)
    {w : FreeGroup (Fin g × Fin 2)} {n : ℤ} (hw : w ∈ ⁅H.comap π, H.comap π⁆)
    (hdeg : (orientableWord g ^ n)⁻¹ * w ∈ ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆) : (H.index : ℤ) ∣ n := by
  obtain ⟨f, hf, hn⟩ := exists_boundary_eq π H (orientableWord g) hker.le
    (MonoidHom.mem_ker.1 (hker ▸ subset_normalClosure (Set.mem_singleton _))) hdeg
    ((1 : C) : C ⧸ H)
  rw [chain_eq_zero_of_mem_commutator π H hw] at hf
  have hgen : ∀ x p, f (π (.of x) • p) = f p := fun x p =>
    invariant_of_boundary_eq_zero H π (List.nodup_finRange g) f
      (fun i _ b p => by
        rw [handles_finRange, ← boundary_apply, hf]
        simp) x.1 (List.mem_finRange _) x.2 p
  have hall : ∀ (c : C) p, f (c • p) = f p := by
    intro c
    obtain ⟨u, rfl⟩ := hπ c
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of x => exact hgen x
    | inv_of x _ => intro p; rw [← hgen x, ← mul_smul, map_inv, mul_inv_cancel, one_smul]
    | mul u v hu hv => intro p; rw [map_mul, mul_smul, hu, hv]
  have hconst : ∀ p, f p = f ((1 : C) : C ⧸ H) := fun p => by
    obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective p
    rw [← hall c ((1 : C) : C ⧸ H), MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  by_cases h0 : f ((1 : C) : C ⧸ H) = 0
  · have : f = 0 := Finsupp.ext fun p => by rw [hconst, h0, Finsupp.zero_apply]
    simp [← hn, this]
  · have hfull : (f.support : Set (C ⧸ H)) = Set.univ :=
      Set.eq_univ_of_forall fun p => by simpa [hconst p] using h0
    have : Finite (C ⧸ H) := Set.finite_univ_iff.1 (hfull ▸ f.support.finite_toSet)
    have := Fintype.ofFinite (C ⧸ H)
    refine ⟨f ((1 : C) : C ⧸ H), ?_⟩
    rw [← hn, Finsupp.sum_fintype _ _ fun _ => rfl, Subgroup.index, Nat.card_eq_fintype_card,
      Finset.sum_congr rfl fun p _ => hconst p]
    simp

/-- The relator of positive genus has no power among the commutators of the kernel with the free
group. -/
theorem eq_zero_of_zpow_mem (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) {n : ℤ}
    (hn : orientableWord g ^ n ∈ ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆) : n = 0 := by
  have hinf : Infinite C := by
    let i₀ : Fin g := ⟨0, Nat.pos_of_ne_zero hg⟩
    let f : FreeGroup (Fin g × Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun x => if x = (i₀, 0) then Multiplicative.ofAdd 1 else 1
    have hf : π.ker ≤ f.ker := hker ▸ normalClosure_le_normal (Set.singleton_subset_iff.2
      (MonoidHom.mem_ker.2 (by
        rw [orientableWord, map_list_prod, List.map_ofFn]
        refine List.prod_eq_one fun x hx => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
          mul_comm])))
    have : Infinite (Multiplicative ℤ) :=
      Infinite.of_injective _ (Multiplicative.ofAdd (α := ℤ)).injective
    refine Infinite.of_surjective (π.liftOfSurjective hπ ⟨f, hf⟩) fun m =>
      ⟨π (.of (i₀, 0)) ^ m.toAdd, ?_⟩
    rw [map_zpow, show π.liftOfSurjective hπ ⟨f, hf⟩ (π (.of (i₀, 0))) = f (.of (i₀, 0)) from
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨f, hf⟩ _]
    simp [f, ← ofAdd_zsmul]
  have h := index_dvd π hπ hker ⊥ (n := -n) (one_mem _) (by simpa using hn)
  rw [index_bot, Nat.card_eq_zero_of_infinite, Nat.cast_zero, zero_dvd_iff] at h
  omega

/-- **The degree of a relation in a free product splits over the factors.** -/
theorem exists_degree_split (hg : g ≠ 0) (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) {B₁ B₂ P₁ P₂ ι : Type*} [Group B₁]
    [Group B₂] [Group P₁] [Group P₂] (h : Monoid.Coprod B₁ B₂ →* C) {p₁ : P₁ →* B₁}
    {p₂ : P₂ →* B₂} (hp₁ : Function.Surjective p₁) (hp₂ : Function.Surjective p₂)
    (L₁ : P₁ →* FreeGroup (Fin g × Fin 2)) (L₂ : P₂ →* FreeGroup (Fin g × Fin 2))
    (hL₁ : ∀ u, π (L₁ u) = h (Monoid.Coprod.inl (p₁ u)))
    (hL₂ : ∀ u, π (L₂ u) = h (Monoid.Coprod.inr (p₂ u)))
    (ξ : FreeGroup ι →* Monoid.Coprod B₁ B₂)
    (ψ : FreeGroup ι →* FreeGroup (Fin g × Fin 2)) (hψ : π.comp ψ = h.comp ξ)
    {s : FreeGroup ι} (hs : s ∈ commutator (FreeGroup ι)) (hξ : ξ s = 1)
    (hψs : ψ s = orientableWord g) :
    ∃ n₁ n₂ : ℤ, n₁ + n₂ = 1 ∧
      (∃ w ∈ ⁅L₁.range, L₁.range⁆, (orientableWord g ^ n₁)⁻¹ * w ∈
        ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆) ∧
      ∃ w ∈ ⁅L₂.range, L₂.range⁆, (orientableWord g ^ n₂)⁻¹ * w ∈
        ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆ := by
  set K := ⁅π.ker, (⊤ : Subgroup (FreeGroup (Fin g × Fin 2)))⁆
  let q := QuotientGroup.mk' K
  let p : Monoid.Coprod P₁ P₂ →* Monoid.Coprod B₁ B₂ := Monoid.Coprod.map p₁ p₂
  let Φ : Monoid.Coprod P₁ P₂ →* FreeGroup (Fin g × Fin 2) := Monoid.Coprod.lift L₁ L₂
  let Ψ₁ : Monoid.Coprod P₁ P₂ →* FreeGroup (Fin g × Fin 2) := Monoid.Coprod.lift L₁ 1
  let Ψ₂ : Monoid.Coprod P₁ P₂ →* FreeGroup (Fin g × Fin 2) := Monoid.Coprod.lift 1 L₂
  have hpΦ : π.comp Φ = h.comp p := Monoid.Coprod.hom_ext
    (MonoidHom.ext fun u => by simp [Φ, p, hL₁]) (MonoidHom.ext fun u => by simp [Φ, p, hL₂])
  have hp : Function.Surjective p := fun x => by
    induction x using Monoid.Coprod.induction_on with
    | inl b => exact ⟨Monoid.Coprod.inl (hp₁ b).choose, by simp [p, (hp₁ b).choose_spec]⟩
    | inr b => exact ⟨Monoid.Coprod.inr (hp₂ b).choose, by simp [p, (hp₂ b).choose_spec]⟩
    | mul x y hx hy =>
      obtain ⟨u, rfl⟩ := hx
      obtain ⟨v, rfl⟩ := hy
      exact ⟨u * v, map_mul _ _ _⟩
  have hcentral : ∀ u ∈ π.ker, ∀ x, q u * x = x * q u := fun u hu x => by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective K x
    show q u * q v = q v * q u
    rw [← commutatorElement_eq_one_iff_mul_comm]
    exact (map_commutatorElement q u v).symm.trans ((QuotientGroup.eq_one_iff _).2
      (commutator_mem_commutator hu (mem_top v)))
  -- on the kernel the lift is central and the product of the two partial lifts
  let D : Subgroup (Monoid.Coprod P₁ P₂) :=
    { carrier := {u | π (Ψ₁ u) = 1 ∧ π (Ψ₂ u) = 1 ∧ q (Φ u) = q (Ψ₁ u) * q (Ψ₂ u)}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by
        simp only [map_mul, ha.2.2, hb.2.2]
        calc q (Ψ₁ a) * q (Ψ₂ a) * (q (Ψ₁ b) * q (Ψ₂ b))
            = q (Ψ₁ a) * (q (Ψ₂ a) * q (Ψ₁ b)) * q (Ψ₂ b) := by group
          _ = q (Ψ₁ a) * q (Ψ₁ b) * (q (Ψ₂ a) * q (Ψ₂ b)) := by
            rw [hcentral _ (MonoidHom.mem_ker.2 ha.2.1)]; group⟩
      inv_mem' := fun {a} ha => ⟨by simp [ha.1], by simp [ha.2.1], by
        simp only [map_inv, ha.2.2, mul_inv_rev]
        exact hcentral _ (π.ker.inv_mem (MonoidHom.mem_ker.2 ha.2.1)) _ |>.trans (by simp)⟩ }
  have : D.Normal := ⟨fun u hu x => ⟨by simp [hu.1], by simp [hu.2.1], by
    have e : ∀ v ∈ π.ker, ∀ y, y * q v * y⁻¹ = q v := fun v hv y => by
      rw [← hcentral v hv, mul_inv_cancel_right]
    have h₁ := MonoidHom.mem_ker.2 hu.1
    have h₂ := MonoidHom.mem_ker.2 hu.2.1
    have hΦ : ∀ y, y * q (Φ u) * y⁻¹ = q (Φ u) := fun y => by
      rw [hu.2.2, show y * (q (Ψ₁ u) * q (Ψ₂ u)) * y⁻¹ =
        (y * q (Ψ₁ u) * y⁻¹) * (y * q (Ψ₂ u) * y⁻¹) by group, e _ h₁, e _ h₂]
    simp only [map_mul, map_inv, e _ h₁, e _ h₂]
    rw [hΦ, hu.2.2]⟩⟩
  have hD : p.ker ≤ D := by
    let mk := QuotientGroup.mk' D
    have h₁ : p₁.ker ≤ (mk.comp Monoid.Coprod.inl).ker := fun u hu => MonoidHom.mem_ker.2
      ((QuotientGroup.eq_one_iff _).2 ⟨by simp [Ψ₁, hL₁, MonoidHom.mem_ker.1 hu],
        by simp [Ψ₂], by simp [Φ, Ψ₁, Ψ₂]⟩)
    have h₂ : p₂.ker ≤ (mk.comp Monoid.Coprod.inr).ker := fun u hu => MonoidHom.mem_ker.2
      ((QuotientGroup.eq_one_iff _).2 ⟨by simp [Ψ₁],
        by simp [Ψ₂, hL₂, MonoidHom.mem_ker.1 hu], by simp [Φ, Ψ₁, Ψ₂]⟩)
    have e : (Monoid.Coprod.lift (p₁.liftOfSurjective hp₁ ⟨_, h₁⟩)
        (p₂.liftOfSurjective hp₂ ⟨_, h₂⟩)).comp p = mk :=
      Monoid.Coprod.hom_ext
        (MonoidHom.ext fun u => by
          simp [p, MonoidHom.liftOfSurjective])
        (MonoidHom.ext fun u => by
          simp [p, MonoidHom.liftOfSurjective])
    intro u hu
    exact (QuotientGroup.eq_one_iff u).1 ((DFunLike.congr_fun e u).symm.trans
      (by simp [MonoidHom.mem_ker.1 hu]))
  -- lift the relation
  let ξ' : FreeGroup ι →* Monoid.Coprod P₁ P₂ :=
    FreeGroup.lift fun i => Function.surjInv hp (ξ (.of i))
  have hξ' : p.comp ξ' = ξ := FreeGroup.ext_hom _ _ fun i => by simp [ξ', Function.surjInv_eq hp]
  have hk := hD (MonoidHom.mem_ker.2 ((DFunLike.congr_fun hξ' s).trans hξ))
  have hagree : commutator (FreeGroup ι) ≤ MonoidHom.eqLocus (q.comp ψ) (q.comp (Φ.comp ξ')) := by
    have hdiff : ∀ u, (ψ u)⁻¹ * Φ (ξ' u) ∈ π.ker := fun u => by
      have h₁ : π (ψ u) = h (ξ u) := DFunLike.congr_fun hψ u
      have h₂ : π (Φ (ξ' u)) = h (ξ u) := (DFunLike.congr_fun hpΦ (ξ' u)).trans
        (congrArg h (DFunLike.congr_fun hξ' u))
      simp [h₁, h₂]
    refine commutator_le.2 fun a _ b _ => ?_
    show q (ψ ⁅a, b⁆) = q (Φ (ξ' ⁅a, b⁆))
    have key : ∀ {X Y c d : _ ⧸ K}, (∀ x, c * x = x * c) → (∀ x, d * x = x * d) →
        ⁅X * c, Y * d⁆ = ⁅X, Y⁆ := fun {X Y c d} hc hd => by
      rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev]
      calc X * c * (Y * d) * (c⁻¹ * X⁻¹) * (d⁻¹ * Y⁻¹)
          = X * (c * (Y * d)) * c⁻¹ * X⁻¹ * d⁻¹ * Y⁻¹ := by group
        _ = X * Y * (d * X⁻¹) * d⁻¹ * Y⁻¹ := by rw [hc]; group
        _ = X * Y * X⁻¹ * Y⁻¹ := by rw [hd]; group
    rw [map_commutatorElement ψ, map_commutatorElement q, map_commutatorElement ξ',
      map_commutatorElement Φ, map_commutatorElement q,
      show q (Φ (ξ' a)) = q (ψ a) * q ((ψ a)⁻¹ * Φ (ξ' a)) by rw [← map_mul, mul_inv_cancel_left],
      show q (Φ (ξ' b)) = q (ψ b) * q ((ψ b)⁻¹ * Φ (ξ' b)) by rw [← map_mul, mul_inv_cancel_left],
      key (hcentral _ (hdiff a)) (hcentral _ (hdiff b))]
  -- every element of the kernel has a degree
  have hdegree : π.ker ≤ (Subgroup.zpowers (q (orientableWord g))).comap q := by
    have hc : ∀ x, q (orientableWord g) * x = x * q (orientableWord g) :=
      hcentral _ (hker ▸ subset_normalClosure (Set.mem_singleton _))
    have : ((Subgroup.zpowers (q (orientableWord g))).comap q).Normal := Normal.comap
      ⟨fun x hx y => by
        obtain ⟨m, rfl⟩ := hx
        have hy : Commute (q (orientableWord g)) y := hc y
        have : Commute (q (orientableWord g) ^ m) y := hy.zpow_left m
        rw [← this.eq, mul_inv_cancel_right]
        exact Subgroup.zpow_mem_zpowers _ _⟩ q
    exact hker.le.trans
      (normalClosure_le_normal (Set.singleton_subset_iff.2 (Subgroup.mem_zpowers _)))
  obtain ⟨n₁, hn₁⟩ := Subgroup.mem_zpowers_iff.1 (hdegree (MonoidHom.mem_ker.2 hk.1))
  obtain ⟨n₂, hn₂⟩ := Subgroup.mem_zpowers_iff.1 (hdegree (MonoidHom.mem_ker.2 hk.2.1))
  refine ⟨n₁, n₂, ?_, ⟨_, ?_, QuotientGroup.eq.1 ((map_zpow q _ _).trans hn₁)⟩,
    _, ?_, QuotientGroup.eq.1 ((map_zpow q _ _).trans hn₂)⟩
  · have h1 : q (orientableWord g ^ (n₁ + n₂ - 1)) = 1 := by
      have := (hagree hs).trans hk.2.2
      simp only [MonoidHom.comp_apply, hψs, ← hn₁, ← hn₂, ← zpow_add] at this
      rw [map_zpow, zpow_sub, zpow_one, ← this, mul_inv_cancel]
    have := eq_zero_of_zpow_mem π hg hπ hker ((QuotientGroup.eq_one_iff _).1 h1)
    omega
  · refine map_mem_commutator' (Ψ₁.comp ξ') (fun x => ?_) hs
    show Ψ₁ (ξ' x) ∈ L₁.range
    induction ξ' x using Monoid.Coprod.induction_on with
    | inl b => simp [Ψ₁]
    | inr b => simp [Ψ₁]
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  · refine map_mem_commutator' (Ψ₂.comp ξ') (fun x => ?_) hs
    show Ψ₂ (ξ' x) ∈ L₂.range
    induction ξ' x using Monoid.Coprod.induction_on with
    | inl b => simp [Ψ₂]
    | inr b => simp [Ψ₂]
    | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy

/-- A relation of degree one in the free product with an infinite cyclic group: the other factor
maps onto the surface group. -/
theorem range_comp_inl_eq_top (hπ : Function.Surjective π)
    (hker : π.ker = normalClosure {orientableWord g}) {B ι : Type*} [Group B]
    (h : Monoid.Coprod B (Multiplicative ℤ) →* C)
    (ξ : FreeGroup ι →* Monoid.Coprod B (Multiplicative ℤ))
    (ψ : FreeGroup ι →* FreeGroup (Fin g × Fin 2)) (hψ : π.comp ψ = h.comp ξ)
    {s : FreeGroup ι} (hs : s ∈ commutator (FreeGroup ι)) (hξ : ξ s = 1)
    (hψs : ψ s = orientableWord g) : (h.comp Monoid.Coprod.inl).range = ⊤ := by
  rcases eq_or_ne g 0 with rfl | hg
  · exact eq_top_iff.2 fun c _ => by
      obtain ⟨u, rfl⟩ := hπ c
      rw [Subsingleton.elim u 1, map_one]
      exact one_mem _
  obtain ⟨n₁, n₂, hn, ⟨w₁, hw₁, hd₁⟩, w₂, hw₂, hd₂⟩ := exists_degree_split π hg hπ hker h
    (p₁ := FreeGroup.lift id) (p₂ := MonoidHom.id _) (fun b => ⟨FreeGroup.of b, by simp⟩)
    Function.surjective_id (FreeGroup.lift fun b => Function.surjInv hπ (h (Monoid.Coprod.inl b)))
    (zpowersHom _ (Function.surjInv hπ (h (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ))))))
    (fun u => DFunLike.congr_fun (FreeGroup.ext_hom (π.comp (FreeGroup.lift fun b =>
        Function.surjInv hπ (h (Monoid.Coprod.inl b))))
      ((h.comp Monoid.Coprod.inl).comp (FreeGroup.lift id)) fun b => by
        simp [Function.surjInv_eq hπ]) u)
    (fun u => DFunLike.congr_fun (MonoidHom.ext_mint (f := π.comp (zpowersHom _
        (Function.surjInv hπ (h (Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ℤ)))))))
      (g := h.comp Monoid.Coprod.inr) (by simp [Function.surjInv_eq hπ])) u) ξ ψ hψ hs hξ hψs
  -- the infinite cyclic factor has degree zero
  have h₂ : n₂ = 0 := by
    have hbot : w₂ = 1 := by
      rw [← Subgroup.mem_bot]
      refine (commutator_le.2 fun a ha b hb => ?_ : ⁅MonoidHom.range _, MonoidHom.range _⁆ ≤ ⊥) hw₂
      obtain ⟨i, rfl⟩ := ha
      obtain ⟨j, rfl⟩ := hb
      rw [Subgroup.mem_bot, ← map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.2
        (mul_comm i j), map_one]
    rw [hbot, mul_one, ← zpow_neg] at hd₂
    have := eq_zero_of_zpow_mem π hg hπ hker hd₂
    omega
  have hrange : (FreeGroup.lift fun b => Function.surjInv hπ (h (Monoid.Coprod.inl b))).range ≤
      (h.comp Monoid.Coprod.inl).range.comap π := by
    rintro _ ⟨u, rfl⟩
    induction u using FreeGroup.induction_on with
    | C1 => simp
    | of b => exact ⟨b, by simp [Function.surjInv_eq hπ]⟩
    | inv_of b hb => rw [map_inv]; exact inv_mem hb
    | mul u v hu hv => rw [map_mul]; exact mul_mem hu hv
  have h1 := index_dvd π hπ hker _ (Subgroup.commutator_mono hrange hrange hw₁) hd₁
  obtain rfl : n₁ = 1 := by omega
  exact index_eq_one.1 (Nat.dvd_one.1 (Int.natCast_dvd_natCast.1 (by exact_mod_cast h1)))


end Surface

end SurfaceDegree
