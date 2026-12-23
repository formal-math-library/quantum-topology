import Canon.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.Cabling.LapSort
import Canon.Lemmas.Jacobi.Wheeling.StrutGlue

/-!
# Cabling and symmetrization: the count

Bar-Natan, Le and Thurston, Lemma 3.7: the operation `ψ^(n)` on diagrams on the circle, the sum
of the cables along all lifts of the legs to the `n` sheets of the connected cover, multiplies
the symmetrization of an open diagram with `m` legs by `n ^ m`. Behind it is a count: every
ordering of `m` legs is the lap-sorted form of exactly `n ^ m` pairs of an ordering and an
assignment of sheets. For a numbering `σ` of the legs and an assignment `g` of sheets to the
numbers, the lap-sorted form of the list of `σ` along `g ∘ σ⁻¹` is the list of `σ ∘ ρ`, for a
permutation `ρ` of the numbers that depends on `g` alone; so for fixed `g` the sum over `σ` is
the sum over all numberings.

## Main statements

* `Jacobi.sum_permutations_sum_lapSort`: the count, for lists.
* `Jacobi.TangleDiagram.sum_permutations_sum_cable`: the count for the cables of a diagram.
* `Jacobi.TangleSpace.sum_permutations_cableSum`: the sum over the orderings of the legs of the
  classes of all cables is `n ^ m` times the sum of the classes of the orderings.
-/

namespace Jacobi

/-- A list without repetition that contains all elements of a type lists the values of a
numbering of the type. -/
theorem exists_equiv_ofFn_eq {α : Type*} {l : List α} (hnd : l.Nodup) (hall : ∀ a, a ∈ l)
    {m : ℕ} (hm : l.length = m) : ∃ ρ : Fin m ≃ α, List.ofFn ρ = l := by
  subst hm
  have hsurj : Function.Surjective l.get := fun a => by
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hall a)
    exact ⟨i, hi⟩
  exact ⟨Equiv.ofBijective l.get ⟨List.nodup_iff_injective_get.mp hnd, hsurj⟩, List.ofFn_get l⟩

/-- The count behind the cabling of symmetrized diagrams: summing a function of the lap-sorted
list over all orderings of the elements of a finite type and all assignments of one of `n` laps
to each element gives `n ^ m` times the sum over the orderings, `m` being the number of
elements. Every ordering is the lap-sorted form of `n ^ m` pairs of an ordering and an
assignment. -/
theorem sum_permutations_sum_lapSort {α M : Type*} [AddCommMonoid M] [Fintype α]
    [DecidableEq α] {l₀ : List α} (hnd : l₀.Nodup) (hall : ∀ a, a ∈ l₀) (n : ℕ)
    (G : List α → M) :
    (l₀.permutations.map fun l => ∑ f : α → Fin n, G (lapSort f l)).sum
      = n ^ l₀.length • (l₀.permutations.map G).sum := by
  rw [List.sum_map_permutations_eq_sum_equiv hnd hall rfl,
    List.sum_map_permutations_eq_sum_equiv hnd hall rfl]
  have h1 : ∀ σ : Fin l₀.length ≃ α, ∑ f : α → Fin n, G (lapSort f (List.ofFn σ))
      = ∑ g : Fin l₀.length → Fin n, G ((lapSort g (List.finRange l₀.length)).map σ) := by
    intro σ
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun f => ?_
    have hf : (Equiv.arrowCongr σ.symm (Equiv.refl (Fin n))) f = f ∘ σ :=
      funext fun i => by simp
    rw [List.ofFn_eq_map, lapSort_map, hf]
  have h2 : ∀ g : Fin l₀.length → Fin n,
      ∑ σ : Fin l₀.length ≃ α, G ((lapSort g (List.finRange l₀.length)).map σ)
        = ∑ σ : Fin l₀.length ≃ α, G (List.ofFn σ) := by
    intro g
    have hp := lapSort_perm g (List.finRange l₀.length)
    obtain ⟨ρ, hρ⟩ := exists_equiv_ofFn_eq (hp.nodup_iff.mpr (List.nodup_finRange _))
      (fun a => hp.mem_iff.mpr (List.mem_finRange a))
      (hp.length_eq.trans (List.length_finRange))
    refine Fintype.sum_equiv ⟨fun σ => ρ.trans σ, fun σ => ρ.symm.trans σ,
      fun σ => by ext; simp, fun σ => by ext; simp⟩ _ _ fun σ => ?_
    rw [← hρ, List.map_ofFn]
    rfl
  rw [Finset.sum_congr rfl fun σ _ => h1 σ, Finset.sum_comm,
    Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

namespace TangleDiagram

/-- The cable of a diagram whose legs have been listed in a new order: the legs are listed in
the lap-sorted form of that order. -/
theorem cable_setLegs (D : TangleDiagram Unit) {l : List D.L} (hl : l.Perm (D.legs ())) {n : ℕ}
    (f : D.L → Fin n) : (D.setLegs () l).cable f = D.setLegs () (lapSort f l) := by
  have h0 : (D.setLegs () l).legs () = l := setLegs_legs_self D hl
  have hp : (lapSort f l).Perm (D.legs ()) := (lapSort_perm f l).trans hl
  have h1 : (D.setLegs () l).reorder () (lapSort f ((D.setLegs () l).legs ())) = lapSort f l := by
    rw [h0]
    exact (D.setLegs () l).reorder_of_perm ((lapSort_perm f l).trans (h0.symm ▸ List.Perm.refl l))
  refine mk_legs_congr _ (funext fun r => ?_) ..
  cases r
  rw [Function.update_self, Function.update_self, D.reorder_of_perm hp]
  exact h1

/-- **Cabling and symmetrization, the count** (Bar-Natan, Le and Thurston, Lemma 3.7). Sum a
function of diagrams over the cables of a diagram on the circle along all lifts of its legs to
the `n` sheets, and over all orderings of its legs: the result is `n ^ m` times the sum over the
orderings, where `m` is the number of legs. -/
theorem sum_permutations_sum_cable {M : Type*} [AddCommMonoid M] (D : TangleDiagram Unit)
    (n : ℕ) (F : TangleDiagram Unit → M) :
    ((D.legs ()).permutations.map fun l => ∑ f : D.L → Fin n, F ((D.setLegs () l).cable f)).sum
      = n ^ D.numLegs () • ((D.legs ()).permutations.map fun l => F (D.setLegs () l)).sum := by
  have h : (D.legs ()).permutations.map
        (fun l => ∑ f : D.L → Fin n, F ((D.setLegs () l).cable f))
      = (D.legs ()).permutations.map
        (fun l => ∑ f : D.L → Fin n, F (D.setLegs () (lapSort f l))) :=
    List.map_congr_left fun l hl => Finset.sum_congr rfl fun f _ =>
      congrArg F (cable_setLegs D (List.mem_permutations.mp hl) f)
  rw [h]
  exact sum_permutations_sum_lapSort (D.legs_nodup ()) (fun a => D.mem_legs_unit a) n
    fun l => F (D.setLegs () l)

end TangleDiagram

/-- **Cabling and symmetrization, on formal sums** (Bar-Natan, Le and Thurston, Lemma 3.7). In
the space of diagrams on the circle, the sum over the orderings of the legs of a diagram of the
classes of all cables of the reordered diagram is `n ^ m` times the sum of the classes of the
reordered diagrams, where `m` is the number of legs. -/
theorem TangleSpace.sum_permutations_cableSum (k : Type*) [CommRing k] (n : ℕ)
    (D : TangleDiagram Unit) :
    ((D.legs ()).permutations.map fun l => ∑ f : D.L → Fin n,
        TangleSpace.of k (fun _ : Unit => SiteKind.circle) ((D.setLegs () l).cable f)).sum
      = (n : k) ^ D.numLegs () • ((D.legs ()).permutations.map fun l =>
        TangleSpace.of k (fun _ : Unit => SiteKind.circle) (D.setLegs () l)).sum := by
  rw [TangleDiagram.sum_permutations_sum_cable D n
    (TangleSpace.of k (fun _ : Unit => SiteKind.circle)), ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul]

end Jacobi
