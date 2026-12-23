/-
The components of a Cartan datum and the ratio of symmetrisers inside one of them.
-/
import Canon.RootSystem.Basic
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.RootSystem.ReducedWord
import Canon.Lemmas.Tilting.Linkage.Separation
import Mathlib.Data.Fintype.Quotient
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# The components of a Cartan datum

The components are the classes of the indices under the edges of the Cartan matrix, numbered.

## Main definitions

* `GarsideBaxter.FiniteGeneration.Pointed.component`: the number of the component of an index.

## Main statements

* `GarsideBaxter.FiniteGeneration.Pointed.eq_of_component_eq`: what is constant along the edges is
  constant on a component.
* `GarsideBaxter.FiniteGeneration.Pointed.component_of_wordRoot_ne_zero`: a root lies in one
  component.
* `GarsideBaxter.FiniteGeneration.Pointed.exists_d_eq_mul_of_component_eq`: in finite type the
  symmetrisers of a component differ by a factor of at most three.
-/

noncomputable section

open QuantumGroup

namespace GarsideBaxter.FiniteGeneration.Pointed

variable {ι : Type*}

/-- Connected by edges of the Cartan datum. -/
def componentSetoid (C : CartanDatum ι) : Setoid ι :=
  Relation.EqvGen.setoid fun i j => C.cartan i j ≠ 0

variable [Finite ι] (C : CartanDatum ι)

/-- The number of the component of an index. -/
def component (i : ι) : ℕ :=
  Finite.equivFin (Quotient (componentSetoid C)) (Quotient.mk _ i)

variable {C}

/-- Two vertices have the same component exactly when a path joins them. -/
theorem component_eq_iff {i j : ι} :
    component C i = component C j ↔ Relation.EqvGen (fun a b => C.cartan a b ≠ 0) i j := by
  rw [component, component, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq, Quotient.eq]
  rfl

/-- Neighbours have the same component. -/
theorem component_eq_of_cartan_ne_zero {i j : ι} (h : C.cartan i j ≠ 0) :
    component C i = component C j :=
  component_eq_iff.2 (Relation.EqvGen.rel i j h)

/-- Vertices of different components are not joined. -/
theorem cartan_eq_zero_of_component_ne {i j : ι} (h : component C i ≠ component C j) :
    C.cartan i j = 0 :=
  of_not_not fun h' => h (component_eq_of_cartan_ne_zero h')

/-- There are no more components than vertices. -/
theorem component_lt (C : CartanDatum ι) (i : ι) : component C i < Nat.card ι :=
  (Finite.equivFin (Quotient (componentSetoid C)) (Quotient.mk _ i)).isLt.trans_le
    (Nat.card_le_card_of_surjective (Quotient.mk _) Quotient.mk_surjective)

/-- What is constant along the edges is constant on a component. -/
theorem eq_of_component_eq {α : Type*} {f : ι → α} (hf : ∀ i j, C.cartan i j ≠ 0 → f i = f j)
    {i j : ι} (h : component C i = component C j) : f i = f j := by
  rw [component_eq_iff] at h
  induction h with
  | rel a b h => exact hf a b h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [Finite ι] in
/-- An edge in one direction is an edge in the other. -/
theorem cartan_ne_zero_symm {i j : ι} (h : C.cartan i j ≠ 0) : C.cartan j i ≠ 0 := fun h' => by
  have := C.symm i j
  rw [h', mul_zero, mul_eq_zero, Nat.cast_eq_zero] at this
  exact this.elim (C.d_pos i).ne' h

variable [Fintype ι]

/-- A word moves an element of one component inside it. -/
theorem component_of_wordProd_ne_zero (u : List ι) {μ : ι →₀ ℤ} {n : ℕ}
    (hμ : ∀ j, μ j ≠ 0 → component C j = n) {j : ι} (hj : C.wordProd u μ j ≠ 0) :
    component C j = n := by
  induction u generalizing j with
  | nil => exact hμ j hj
  | cons l u ih =>
    rw [C.wordProd_cons, AddMonoidHom.comp_apply, C.rootLatticeReflection_apply] at hj
    by_cases hlj : j = l
    · subst hlj
      by_contra hne
      have hz : C.wordProd u μ j = 0 := of_not_not fun h => hne (ih h)
      rw [Finsupp.sub_apply, Finsupp.single_eq_same, hz, zero_sub, neg_ne_zero,
        C.simpleCoroot_eq_sum] at hj
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
      obtain ⟨ha1, ha2⟩ := mul_ne_zero_iff.1 ha
      exact hne ((component_eq_of_cartan_ne_zero ha2).trans (ih ha1))
    · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hlj, sub_zero] at hj
      exact ih hj

/-- A root of a word lies in the component of its letter. -/
theorem component_of_wordRoot_ne_zero {w : List ι} {r : Fin w.length} {j : ι}
    (hj : C.wordRoot w r j ≠ 0) : component C j = component C (w.get r) := by
  classical
  refine component_of_wordProd_ne_zero _ (fun b hb => ?_) hj
  rw [Finsupp.single_apply] at hb
  rw [(ite_ne_right_iff.1 hb).1]

/-- In finite type two symmetrisers of one component differ by a factor of at most three. -/
theorem exists_d_eq_mul_of_component_eq (hC : C.IsFiniteType) {i j : ι}
    (h : component C i = component C j) :
    ∃ r : ℕ, r ≤ 3 ∧ (C.d j = r * C.d i ∨ C.d i = r * C.d j) := by
  classical
  let J := {a : ι // component C a = component C i}
  let C' : CartanDatum J :=
    { cartan := fun a b => C.cartan a b
      d := fun a => C.d a
      cartan_diag := fun a => C.cartan_diag a
      cartan_nonpos := fun a b hab => C.cartan_nonpos a b fun e => hab (Subtype.ext e)
      d_pos := fun a => C.d_pos a
      symm := fun a b => C.symm a b }
  have hfin : C'.IsFiniteType := fun β hβ => by
    set γ : ι → ℤ := fun a => if h : component C a = component C i then β ⟨a, h⟩ else 0 with hγ
    have hval : ∀ a : J, γ a = β a := fun a => dif_pos a.2
    have hne : γ ≠ 0 := fun e => hβ (funext fun a => by rw [← hval a, e]; rfl)
    refine (hC γ hne).trans_le (le_of_eq ?_)
    rw [C.rootNorm_eq_sum, C'.rootNorm_eq_sum]
    have hout : ∀ a, component C a ≠ component C i → γ a = 0 := fun a ha => dif_neg ha
    have hsum : ∀ f : ι → ℤ, (∀ a, component C a ≠ component C i → f a = 0) →
        ∑ a, f a = ∑ a : J, f a := fun f hf => by
      rw [← Finset.sum_filter_of_ne (p := fun a => component C a = component C i)
        fun a _ ha => of_not_not fun h' => ha (hf a h')]
      exact Finset.sum_subtype _ (by simp) f
    rw [hsum _ fun a ha => Finset.sum_eq_zero fun b _ => by rw [hout a ha]; ring]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsum _ fun b hb => by rw [hout b hb]; ring]
    exact Finset.sum_congr rfl fun b _ => by rw [hval, hval]
  have hind : C'.IsIndecomposable := by
    refine ⟨⟨⟨i, rfl⟩⟩, fun S hS hclosed => Finset.eq_univ_iff_forall.2 fun b => ?_⟩
    obtain ⟨a, ha⟩ := hS
    have hiff : ∀ x y : ι, Relation.EqvGen (fun a b => C.cartan a b ≠ 0) x y →
        ((∃ hx : component C x = component C i, (⟨x, hx⟩ : J) ∈ S) ↔
          ∃ hy : component C y = component C i, (⟨y, hy⟩ : J) ∈ S) := by
      intro x y hxy
      induction hxy with
      | rel x y hxy =>
        have hc := component_eq_of_cartan_ne_zero hxy
        refine ⟨fun ⟨hx, hm⟩ => ⟨hc.symm.trans hx, of_not_not fun hn =>
          hxy (hclosed _ hm _ hn)⟩, fun ⟨hy, hm⟩ => ⟨hc.trans hy, of_not_not fun hn => ?_⟩⟩
        exact cartan_ne_zero_symm hxy (hclosed _ hm _ hn)
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact ((hiff a.1 b.1 (component_eq_iff.1 (a.2.trans b.2.symm))).1 ⟨a.2, ha⟩).2
  obtain ⟨r, hr, hd⟩ := hfin.exists_d_eq_mul hind ⟨i, rfl⟩ ⟨j, h.symm⟩
  exact ⟨r, by omega, hd⟩

end GarsideBaxter.FiniteGeneration.Pointed
