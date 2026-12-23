/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Finsupp.SMul
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Closing up a cell into a torus, one circle at a time

An open cell is turned into a product of circles and intervals by closing up one coordinate after
the other.  In each step the classes that die are the boundaries from the face, and on the cell
such a boundary is `1 - tᵢ` after the shift of degree from the face.  If `1 - tᵢ` is injective
modulo the `1 - t_c` of the circles already present, the classes of the cell that die on the
product are exactly the combinations of the `x - t_c x`, and in positive degree all classes come
from the cell.  The degree is at least the number of circles and fixed coordinates.  For translations by independent vectors on the group of an abelian group the
injectivity holds.

## Main definitions

* `KTheory.shiftRelations`: the sum of the images of `1 - t_c`.

## Main results

* `KTheory.mem_shiftRelations_of_sub_mem`: translations by independent vectors.
* `KTheory.shiftRelations_eq_ker_and_surjective`: the kernel and the image of the cell.
-/

namespace KTheory

universe u v w

variable {ι : Type v}

section Relations

variable {M : Type u} [AddCommGroup M]

/-- The sum of the images of `1 - t_c` for `c` in `C`. -/
def shiftRelations (t : ι → M →+ M) (C : Finset ι) : AddSubgroup M :=
  ⨆ c ∈ C, (AddMonoidHom.id M - t c).range

variable {t : ι → M →+ M} {C : Finset ι}

theorem sub_mem_shiftRelations {c : ι} (hc : c ∈ C) (x : M) : x - t c x ∈ shiftRelations t C :=
  AddSubgroup.mem_iSup_of_mem c (AddSubgroup.mem_iSup_of_mem hc ⟨x, rfl⟩)

theorem shiftRelations_le {N : AddSubgroup M} (h : ∀ c ∈ C, ∀ x, x - t c x ∈ N) :
    shiftRelations t C ≤ N :=
  iSup₂_le fun c hc => by
    rintro _ ⟨x, rfl⟩
    exact h c hc x

theorem shiftRelations_mono {C' : Finset ι} (h : C ⊆ C') :
    shiftRelations t C ≤ shiftRelations t C' :=
  shiftRelations_le fun _ hc => sub_mem_shiftRelations (h hc)

theorem shiftRelations_empty : shiftRelations t (∅ : Finset ι) = ⊥ :=
  le_bot_iff.1 (shiftRelations_le fun _ hc => (Finset.notMem_empty _ hc).elim)

/-- A homomorphism that commutes with the shifts takes relations to relations. -/
theorem map_mem_shiftRelations {M' : Type w} [AddCommGroup M'] {t' : ι → M' →+ M'} (f : M →+ M')
    (hf : ∀ c ∈ C, ∀ x, f (t c x) = t' c (f x)) {x : M} (hx : x ∈ shiftRelations t C) :
    f x ∈ shiftRelations t' C :=
  (shiftRelations_le (N := (shiftRelations t' C).comap f) fun c hc y => by
    rw [AddSubgroup.mem_comap, map_sub, hf c hc]
    exact sub_mem_shiftRelations hc _) hx

/-- An isomorphism that commutes with the shifts reflects the relations. -/
theorem map_mem_shiftRelations_iff {M' : Type w} [AddCommGroup M'] {t' : ι → M' →+ M'}
    (f : M →+ M') (hb : Function.Bijective f) (hf : ∀ c ∈ C, ∀ x, f (t c x) = t' c (f x))
    {x : M} : f x ∈ shiftRelations t' C ↔ x ∈ shiftRelations t C := by
  refine ⟨fun hx => ?_, map_mem_shiftRelations f hf⟩
  have h := map_mem_shiftRelations (AddEquiv.ofBijective f hb).symm.toAddMonoidHom
    (t := t') (t' := t) (fun c hc y => hb.1 (by
      rw [hf c hc]
      simp)) hx
  exact (AddEquiv.ofBijective f hb).symm_apply_apply x ▸ h

/-- Injectivity of `1 - tᵢ` modulo relations passes along an isomorphism that commutes with the
shifts. -/
theorem sub_mem_shiftRelations_of_bijective {M' : Type w} [AddCommGroup M'] {t' : ι → M' →+ M'}
    (f : M →+ M') (hb : Function.Bijective f) {i : ι}
    (hf : ∀ c x, c = i ∨ c ∈ C → f (t c x) = t' c (f x))
    (h : ∀ y, y - t' i y ∈ shiftRelations t' C → y ∈ shiftRelations t' C) {x : M}
    (hx : x - t i x ∈ shiftRelations t C) : x ∈ shiftRelations t C := by
  rw [← map_mem_shiftRelations_iff f hb fun c hc y => hf c y (Or.inr hc)]
  refine h _ ?_
  rw [← hf i x (Or.inl rfl), ← map_sub]
  exact map_mem_shiftRelations f (fun c hc y => hf c y (Or.inr hc)) hx

end Relations

section Translations

variable {Λ : Type u} [AddCommGroup Λ] (v : ι → Λ)

/-- A finitely supported function that is invariant under a shift of infinite order is zero. -/
theorem eq_zero_of_mapDomain_add_eq {Λ' : Type u} [AddCommGroup Λ'] {a : Λ'}
    (ha : ∀ n : ℕ, n • a = 0 → n = 0) {g : Λ' →₀ ℤ} (hg : Finsupp.mapDomain (· + a) g = g) :
    g = 0 := by
  ext x
  by_contra hx
  have hstep : ∀ y, g (y + a) = g y := fun y =>
    calc g (y + a) = Finsupp.mapDomain (· + a) g (y + a) := by rw [hg]
      _ = g y := Finsupp.mapDomain_apply (add_left_injective a) g y
  have hmem : ∀ n : ℕ, x + n • a ∈ g.support := fun n => by
    rw [Finsupp.mem_support_iff]
    induction n with
    | zero => simpa using hx
    | succ n ih => rwa [succ_nsmul, ← add_assoc, hstep]
  have hinj : Function.Injective fun n : ℕ => (⟨x + n • a, hmem n⟩ : g.support) := by
    intro m n h
    have h' : m • a = n • a := add_left_cancel (congrArg Subtype.val h)
    rcases le_total m n with hmn | hmn
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hd := ha d (by simpa [add_nsmul] using h'.symm)
      omega
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hd := ha d (by simpa [add_nsmul] using h')
      omega
  have := Finite.of_injective _ hinj
  exact not_finite ℕ

/-- **For translations by independent vectors `1 - tᵢ` is injective modulo the relations of the
others.** -/
theorem mem_shiftRelations_of_sub_mem {C : Finset ι} {i : ι}
    (hi : ∀ n : ℕ, n • v i ∈ AddSubgroup.closure (v '' C) → n = 0) {f : Λ →₀ ℤ}
    (hf : f - Finsupp.mapDomain (· + v i) f ∈
      shiftRelations (fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ) (· + v c)) C) :
    f ∈ shiftRelations (fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ) (· + v c)) C := by
  set N := AddSubgroup.closure (v '' C)
  set R := shiftRelations (fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ) (· + v c)) C
  let q : Λ →+ Λ ⧸ N := QuotientAddGroup.mk' N
  let π : (Λ →₀ ℤ) →+ (Λ ⧸ N →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (M := ℤ) q
  have hπ : ∀ g, π g = Finsupp.mapDomain q g := fun _ => rfl
  -- the relations are the kernel of `π`
  have hle : R ≤ π.ker := shiftRelations_le fun c hc g => by
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, hπ, hπ,
      Finsupp.mapDomain.addMonoidHom_apply, ← Finsupp.mapDomain_comp]
    refine congrArg (Finsupp.mapDomain · g) (funext fun x => ?_)
    show q x = q (x + v c)
    rw [map_add, left_eq_add, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    exact AddSubgroup.subset_closure (Set.mem_image_of_mem v hc)
  have hvec : ∀ a ∈ N, ∀ x, Finsupp.single x (1 : ℤ) - Finsupp.single (x + a) 1 ∈ R := by
    intro a ha
    induction ha using AddSubgroup.closure_induction with
    | mem a ha =>
      obtain ⟨c, hc, rfl⟩ := ha
      intro x
      have := sub_mem_shiftRelations (t := fun c => Finsupp.mapDomain.addMonoidHom (M := ℤ)
        (· + v c)) hc (Finsupp.single x (1 : ℤ))
      simpa using this
    | zero => exact fun x => by simp [R.zero_mem]
    | add a b _ _ iha ihb =>
      intro x
      have := R.add_mem (iha x) (ihb (x + a))
      rwa [add_assoc, sub_add_sub_cancel] at this
    | neg a _ iha =>
      intro x
      have := R.neg_mem (iha (x + -a))
      rwa [neg_add_cancel_right, neg_sub] at this
  let s : Λ ⧸ N → Λ := Function.surjInv (QuotientAddGroup.mk'_surjective N)
  have hsect : ∀ g, g - Finsupp.mapDomain s (π g) ∈ R := by
    intro g
    induction g using Finsupp.induction_linear with
    | zero => simp [R.zero_mem]
    | add a b ha hb =>
      rw [map_add, Finsupp.mapDomain_add, add_sub_add_comm]
      exact R.add_mem ha hb
    | single x r =>
      rw [hπ, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
      have hmem : s (q x) - x ∈ N := by
        rw [← QuotientAddGroup.eq_zero_iff]
        show q (s (q x) - x) = 0
        rw [map_sub, Function.surjInv_eq (QuotientAddGroup.mk'_surjective N), sub_self]
      have := R.zsmul_mem (hvec _ hmem x) r
      rw [add_sub_cancel] at this
      simpa only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one] using this
  have h0 : π f = 0 := by
    refine eq_zero_of_mapDomain_add_eq (a := q (v i)) (fun n hn => hi n ?_) ?_
    · rw [← map_nsmul] at hn
      exact (QuotientAddGroup.eq_zero_iff _).1 hn
    · have h := hle hf
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero] at h
      rw [hπ, hπ, ← Finsupp.mapDomain_comp] at h
      rw [hπ, ← Finsupp.mapDomain_comp]
      refine Eq.trans ?_ h.symm
      exact congrArg (Finsupp.mapDomain · f) (funext fun x => (map_add q x (v i)).symm)
  simpa [h0] using hsect f

end Translations

section ClosingUp

variable [DecidableEq ι] {A : Finset ι → Finset ι → ℕ → Type u}
  [∀ C Z j, AddCommGroup (A C Z j)]
  {incl : ∀ C Z j, A ∅ Z j →+ A C Z j}
  {ext : ∀ C Z i j, A C Z j →+ A (insert i C) Z j}
  {res : ∀ C Z i j, A (insert i C) Z j →+ A C (insert i Z) j}
  {δ : ∀ C Z i j, A C (insert i Z) (j + 1) →+ A C Z j}
  {D : ∀ Z i j, A ∅ (insert i Z) (j + 1) →+ A ∅ Z j}
  {t : ∀ Z j, ι → A ∅ Z j →+ A ∅ Z j}

/-- **The classes of the cell that die on the product are the relations of its circles, and in
positive degree all classes come from the cell.** -/
theorem shiftRelations_eq_ker_and_surjective
    (hempty : ∀ Z j, Function.Bijective (incl ∅ Z j))
    (hinsert : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → ∀ x,
      ext C Z i j (incl C Z j x) = incl (insert i C) Z j x)
    (hker : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → ∀ x,
      ext C Z i j x = 0 ↔ ∃ y, δ C Z i j y = x)
    (hmid : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → ∀ x,
      res C Z i (j + 1) x = 0 → ∃ x', ext C Z i (j + 1) x' = x)
    (hres : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → ∀ x,
      δ C Z i j (res C Z i (j + 1) x) = 0)
    (hboundary : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → ∀ z,
      δ C Z i j (incl C (insert i Z) (j + 1) z) = incl C Z j (D Z i j z - t Z j i (D Z i j z)))
    (hD : ∀ Z i j, i ∉ Z → Function.Bijective (D Z i j))
    (hDt : ∀ Z i j c, i ∉ Z → c ∉ Z → c ≠ i → ∀ x,
      D Z i j (t (insert i Z) (j + 1) c x) = t Z j c (D Z i j x))
    (hinj : ∀ C Z i j, i ∉ C → i ∉ Z → Disjoint C Z → C.card + Z.card < j → ∀ x,
      x - t Z j i x ∈ shiftRelations (t Z j) C → x ∈ shiftRelations (t Z j) C)
    (C : Finset ι) : ∀ Z j, Disjoint C Z → C.card + Z.card ≤ j →
      (∀ x, incl C Z j x = 0 ↔ x ∈ shiftRelations (t Z j) C) ∧
        Function.Surjective (incl C Z (j + 1)) := by
  induction C using Finset.induction_on with
  | empty =>
    refine fun Z j _ _ => ⟨fun x => ?_, (hempty Z (j + 1)).2⟩
    rw [shiftRelations_empty, AddSubgroup.mem_bot]
    exact map_eq_zero_iff _ (hempty Z j).1
  | @insert i C hiC ih =>
    intro Z j hdisj hcard
    rw [Finset.card_insert_of_notMem hiC] at hcard
    obtain ⟨hiZ, hCZ⟩ := Finset.disjoint_insert_left.1 hdisj
    have hC' : Disjoint C (insert i Z) := Finset.disjoint_insert_right.2 ⟨hiC, hCZ⟩
    have hle : C.card + Z.card < j := by omega
    have hle' : C.card + (insert i Z).card ≤ j := by
      rw [Finset.card_insert_of_notMem hiZ]; omega
    have hdeg : ∀ k, ∀ z, D Z i k z ∈ shiftRelations (t Z k) C ↔
        z ∈ shiftRelations (t (insert i Z) (k + 1)) C := fun k z =>
      map_mem_shiftRelations_iff (D Z i k) (hD Z i k hiZ) fun c hc y =>
        hDt Z i k c hiZ (Finset.disjoint_left.1 hCZ hc) (fun h => hiC (h ▸ hc)) y
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [← hinsert C Z i j hiC hiZ hCZ, hker C Z i j hiC hiZ hCZ]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨z, rfl⟩ := (ih (insert i Z) j hC' hle').2 y
        rw [hboundary C Z i j hiC hiZ hCZ, ← sub_eq_zero, ← map_sub, (ih Z j hCZ hle.le).1] at hy
        have h1 := shiftRelations_mono (Finset.subset_insert i C) hy
        have h2 := sub_mem_shiftRelations (t := t Z j) (Finset.mem_insert_self i C) (D Z i j z)
        have := (shiftRelations (t Z j) (insert i C)).sub_mem h2 h1
        rwa [sub_sub_cancel] at this
      · intro hx
        refine (shiftRelations_le (N := (δ C Z i j).range.comap (incl C Z j))
          (fun c hc y => ?_) hx : _)
        rw [AddSubgroup.mem_comap, AddMonoidHom.mem_range]
        rcases Finset.mem_insert.1 hc with rfl | hc
        · obtain ⟨z, rfl⟩ := (hD Z c j hiZ).2 y
          exact ⟨_, hboundary C Z c j hiC hiZ hCZ z⟩
        · refine ⟨0, ?_⟩
          rw [map_zero]
          exact (((ih Z j hCZ hle.le).1 _).2 (sub_mem_shiftRelations hc y)).symm
    · obtain ⟨z, hz⟩ := (ih (insert i Z) j hC' hle').2 (res C Z i (j + 1) x)
      have h0 := hres C Z i j hiC hiZ hCZ x
      rw [← hz, hboundary C Z i j hiC hiZ hCZ, (ih Z j hCZ hle.le).1] at h0
      have hz0 := ((ih (insert i Z) (j + 1) hC' (hle'.trans j.le_succ)).1 z).2
        ((hdeg j z).1 (hinj C Z i j hiC hiZ hCZ hle _ h0))
      obtain ⟨x', rfl⟩ := hmid C Z i j hiC hiZ hCZ x (by rw [← hz, hz0])
      obtain ⟨w, rfl⟩ := (ih Z j hCZ hle.le).2 x'
      exact ⟨w, (hinsert C Z i (j + 1) hiC hiZ hCZ w).symm⟩

end ClosingUp

end KTheory
