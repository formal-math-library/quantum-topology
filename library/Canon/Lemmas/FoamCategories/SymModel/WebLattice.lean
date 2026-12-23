/-
Polynomial functions on the colourings of a web.
-/
import Canon.Lemmas.FoamCategories.SymModel.FoamWeight
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Set.Finite.List
import Mathlib.RingTheory.Adjoin.Basic

/-!
# The lattice of a web in the colouring model

The colouring model gives a web the space of all functions on its colourings.  The functions that
are polynomial in the elementary functions of the facets form a lattice in it, over any ring `k`
of constants.  Only colourings whose sets are pairwise disjoint are kept, so that distinct edges
of a sequence see independent pigments; this is kept along every web.

* `FoamCat.SymModel.disjointOk`, `FoamCat.SymModel.disjointStates`: the colourings kept.
* `FoamCat.SymModel.pathPolynomials`: the polynomial functions on a set of paths.
* `FoamCat.SymModel.webLattice`: the lattice, in the space of combinations of paths.
* `FoamCat.SymModel.exists_mem_webLattice`: every polynomial function gives a member.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ}

/-- The colourings allowed at an object with pairwise disjoint sets. -/
def disjointOk (o : Option (List ℕ)) (c : List (Finset (Fin n))) : Prop :=
  webOk o c ∧ c.Pairwise Disjoint

/-- The coloured paths of the web `u` out of `o` that start at disjoint sets. -/
def disjointStates (o : Option (List ℕ)) (u : List WebStep) :
    Set (List (List (Finset (Fin n)))) :=
  {s | IsPathState (succStep webSucc) disjointOk o u s}

/-- Passing a vertex keeps the sets disjoint. -/
theorem pairwise_disjoint_of_mem_webSucc {l : WebStep} {c c' : List (Finset (Fin n))}
    (hc : c.Pairwise Disjoint) (h : c' ∈ webSucc l c) : c'.Pairwise Disjoint := by
  cases l with
  | merge p =>
    obtain ⟨pre, A, B, post, -, hAB, -, rfl, rfl⟩ := mem_mergeSucc.1 h
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc ⊢
    grind [Finset.disjoint_union_left, Finset.disjoint_union_right]
  | split p a =>
    obtain ⟨pre, A, B, post, -, hAB, -, -, -, rfl, rfl⟩ := mem_splitSucc.1 h
    simp only [List.pairwise_append, List.pairwise_cons, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hc ⊢
    grind [Finset.disjoint_union_left, Finset.disjoint_union_right]

/-- Disjoint colourings follow the action of the vertices on the labels. -/
theorem stepsAllowed_disjointOk :
    StepsAllowed (succStep (webSucc (n := n))) disjointOk (webAct n) :=
  fun l a c c' hc h =>
    ⟨stepsAllowed_webSucc l a c c' hc.1 h, pairwise_disjoint_of_mem_webSucc hc.2 h⟩

/-- A web has finitely many disjointly coloured paths. -/
theorem finite_disjointStates (o : Option (List ℕ)) (u : List WebStep) :
    (disjointStates (n := n) o u).Finite := by
  cases o with
  | none => exact Set.finite_empty.subset fun s ⟨_, _, ⟨⟨_, h, _⟩, _⟩, _⟩ => by cases h
  | some l =>
    have hc : {c : List (Finset (Fin n)) | c.length = l.length}.Finite :=
      List.finite_length_eq _ _
    refine (hc.biUnion fun c _ => ((pathsFrom webSucc u c).finite_toSet.image Prod.snd)).subset ?_
    rintro s ⟨c, c', ⟨⟨l', e, hl⟩, -⟩, hs⟩
    cases e
    exact Set.mem_biUnion (by simpa [Colours] using congrArg List.length hl)
      ⟨(c', s), (mem_pathsFrom webSucc).2 hs, rfl⟩

variable (k : Type*) [CommRing k] {K : Type*} [Field K] [Algebra k K] (x : Fin n → K)

/-- The elementary function `e_(j+1)` of the `p`-th facet in the `r`-th region of a path, counted
from the left. -/
noncomputable def pathVar (q : ℕ × ℕ × ℕ) (s : List (List (Finset (Fin n)))) : K :=
  elemOn x ((s.getD q.1 []).getD q.2.1 ∅) (q.2.2 + 1)

/-- The functions on a set of paths that are polynomial in the elementary functions of their
facets, with constants in `k`. -/
noncomputable def pathPolynomials (T : Set (List (List (Finset (Fin n))))) :
    Subalgebra k (T → K) :=
  Algebra.adjoin k (Set.range fun q => T.domRestrict (pathVar x q))

/-- **The lattice of a web**: the combinations of its disjointly coloured paths whose
coefficients are a polynomial function of the colouring. -/
noncomputable def webLattice (o : Option (List ℕ)) (u : List WebStep) :
    Submodule k (List (List (Finset (Fin n))) →₀ K) :=
  (Finsupp.supported K K (disjointStates o u)).restrictScalars k ⊓
    (pathPolynomials k x (disjointStates o u)).toSubmodule.comap
      (LinearMap.pi fun s : disjointStates o u =>
        (Finsupp.lapply (M := K) (R := K) (s : List (List (Finset (Fin n))))).restrictScalars k)

variable {k x} {o : Option (List ℕ)} {u : List WebStep}

/-- The members of the lattice. -/
theorem mem_webLattice {v : List (List (Finset (Fin n))) →₀ K} :
    v ∈ webLattice k x o u ↔ v ∈ Finsupp.supported K K (disjointStates o u) ∧
      (fun s : disjointStates o u => v s) ∈ pathPolynomials k x (disjointStates o u) :=
  Iff.rfl

/-- The elementary functions of facets are polynomial functions. -/
theorem pathVar_mem_pathPolynomials (T : Set (List (List (Finset (Fin n))))) (q : ℕ × ℕ × ℕ) :
    T.domRestrict (pathVar x q) ∈ pathPolynomials k x T :=
  Algebra.subset_adjoin ⟨q, rfl⟩

/-- Every polynomial function on the paths of a web is the coefficients of a member of its
lattice. -/
theorem exists_mem_webLattice {f : disjointStates o u → K}
    (hf : f ∈ pathPolynomials k x (disjointStates o u)) :
    ∃ v ∈ webLattice k x o u, ∀ s : disjointStates o u, v s = f s := by
  classical
  refine ⟨∑ s ∈ (finite_disjointStates o u).toFinset.attach,
    Finsupp.single s.1 (f ⟨s.1, (finite_disjointStates o u).mem_toFinset.1 s.2⟩), ?_, ?_⟩
  all_goals
    have key : ∀ s : disjointStates o u,
        (∑ t ∈ (finite_disjointStates o u).toFinset.attach, Finsupp.single t.1
          (f ⟨t.1, (finite_disjointStates o u).mem_toFinset.1 t.2⟩)) s.1 = f s := fun s => by
      rw [Finsupp.finsetSum_apply,
        Finset.sum_eq_single ⟨s.1, (finite_disjointStates o u).mem_toFinset.2 s.2⟩]
      · simp
      · exact fun t _ ht => Finsupp.single_eq_of_ne' fun e => ht (Subtype.ext e)
      · exact fun h => absurd (Finset.mem_attach _ _) h
  · refine mem_webLattice.2 ⟨Submodule.sum_mem _ fun t _ => ?_, ?_⟩
    · exact Finsupp.single_mem_supported K _ ((finite_disjointStates o u).mem_toFinset.1 t.2)
    · convert hf using 1
      exact funext key
  · exact key

end FoamCat.SymModel
