import Canon.Lemmas.GradedModule.SimpleRestrict
import Canon.Lemmas.KLR.TailSimple

/-!
# A graded simple module is determined by its tail

Let `S` and `S'` be graded simple modules over the Khovanov–Lauda–Rouquier algebra
`R(ν' + n j)` in which some sequence ending in `j^n` occurs and no sequence ending in `j^(n+1)`
does. Their tails `KLRAlgebra.tailObj` are the graded `R(ν')`-modules `f S` and `f S'` cut out
by the idempotent `f = ι(1 ⊗ ψ(e_{j,n}))`. If the tails are isomorphic, then so are `S` and
`S'` (`KLRAlgebra.nonempty_iso_of_tailObj_iso`): the tail of `S` is not zero, the corner ring
`f R f` acts on both tails through `R(ν')`, by the same elements
(`KLRAlgebra.exists_tailHom_smul_eq`), and graded simple modules with isomorphic nonzero
corners are isomorphic (`GradedModuleCatB.IsSimple.nonempty_iso_of_restrictObj_iso`).
-/

universe u v

open CategoryTheory

namespace KLRAlgebra

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- Two graded simple modules over `R(ν' + n j)` in which no sequence ending in `j^(n+1)`
occurs, and some sequence ending in `j^n` does, are isomorphic as soon as their tails are
isomorphic graded modules over `R(ν')`. -/
theorem nonempty_iso_of_tailObj_iso (hc : ∀ i j, c i j = c j i) (hpos : ∀ i, 0 < c i i)
    (ν' : Multiset I) (j : I) (n : ℕ)
    (S S' : GradedModuleCatB (grading c Q (ν' + n • ({j} : Multiset I))))
    (hS : S.IsSimple) (hS' : S'.IsSimple)
    (hne : ∃ x : S, splitIdem Q ν' (n • ({j} : Multiset I)) • x ≠ 0)
    (hmax : ∀ x : S, tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0)
    (hmax' : ∀ x : S', tailIdem Q (ν' + n • ({j} : Multiset I)) j (n + 1) • x = 0)
    (e : tailObj Q c hc ν' j n S ≅ tailObj Q c hc ν' j n S') : Nonempty (S ≅ S') := by
  obtain ⟨x, hx⟩ := (isSimple_tailObj c Q hc hpos ν' j n S hS hne hmax).1
  have hx1 : tailHom Q ν' j n 1 • x.1 = x.1 := x.2
  refine hS.nonempty_iso_of_restrictObj_iso (tailHom Q ν' j n)
    (tailHom_mem_grading Q c hc ν' j n) hS' (fun r => ?_)
    ⟨x.1, fun h => hx (Subtype.ext (hx1.symm.trans h))⟩ e
  obtain ⟨a, ha⟩ := exists_tailHom_smul_eq c Q hc hpos ν' j n r
  exact ⟨a, ha S hS hmax, ha S' hS' hmax'⟩

end KLRAlgebra
