/-
Conjugates of all the letters whose product is the product of the letters in some order generate
the free group.
-/
import Canon.Lemmas.GarsideBaxter.Artin.HurwitzMove
import Canon.Lemmas.GroupTheory.FreeGroup.HurwitzNormalForm
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Generation by conjugates of letters with the product of the letters

Artin: a list that holds one conjugate of each letter of a free group and whose product is
conjugate to the product of the letters in some order generates the free group.  Hurwitz moves
keep the generated subgroup and carry such a list, after one global conjugation, to the list of
the letters themselves.

## Main results

* `FreeGroup.closure_range_conj_eq_top_of_isConj`: the generation statement.

## See more

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947).
-/

namespace FreeGroup

variable {α : Type*}

/-- Artin: if `σ` and `π` list the letters and the product of the conjugates `u i σ_i (u i)⁻¹`
is conjugate to the product of the letters in the order `π`, then these conjugates generate the
free group. -/
theorem closure_range_conj_eq_top_of_isConj {n : ℕ} (σ π : Fin n ≃ α)
    (u : Fin n → FreeGroup α)
    (h : IsConj (List.ofFn fun i => u i * of (σ i) * (u i)⁻¹).prod
      (List.ofFn fun i => of (π i)).prod) :
    Subgroup.closure (Set.range fun i => u i * of (σ i) * (u i)⁻¹) = ⊤ := by
  classical
  obtain ⟨g, hg⟩ := isConj_iff.1 h
  set c : Fin n → FreeGroup α := fun i => u i * of (σ i) * (u i)⁻¹
  set φ : FreeGroup α →* FreeGroup α := (MulAut.conj g).toMonoidHom
  have hconj : ∀ x ∈ List.ofFn (φ ∘ c), IsConjLetter x := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact ((isConjLetter_of (σ i)).conj (u i)).conj g
  have hprod : (List.ofFn (φ ∘ c)).prod = ((List.ofFn π).map of).prod := by
    rw [← List.map_ofFn, ← map_list_prod, List.map_ofFn]
    exact hg
  obtain ⟨Y, -, hreach⟩ := exists_hurwitzReach_of_prod_eq _ hconj _ hprod
  have hY : (Y.flatMap fun y => [y, y⁻¹]) = [] := by
    have := hreach.length_eq
    simp only [List.length_append, List.length_map, List.length_ofFn] at this
    exact List.length_eq_zero_iff.1 (by omega)
  rw [hY, List.append_nil] at hreach
  have htop : Subgroup.closure {y | y ∈ List.ofFn (φ ∘ c)} = ⊤ := by
    rw [GarsideBaxter.HurwitzReach.closure_eq hreach, ← closure_range_of α]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, List.mem_map, List.mem_ofFn, exists_exists_eq_and, Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ => ⟨π a, ha⟩, fun ⟨b, hb⟩ => ⟨π.symm b, by simp [hb]⟩⟩
  have hmap : (Subgroup.closure (Set.range c)).map φ = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp, ← htop]
    congr 1
    ext y
    simp [List.mem_ofFn]
  exact Subgroup.map_injective (f := φ) (MulAut.conj g).injective (hmap.trans
    (Subgroup.map_top_of_surjective φ (MulAut.conj g).surjective).symm)

end FreeGroup
