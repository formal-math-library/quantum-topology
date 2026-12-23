/-
Colourings that depend polynomially on a parameter.
-/
import Canon.Lemmas.FoamCategories.SymModel.WebLattice
import Mathlib.RingTheory.Adjoin.FG

/-!
# Polynomial families of colourings

A family of colourings is polynomial in an algebra of functions on its parameter when the
elementary functions of each of its facets are in the algebra.  Families cut out of polynomial
ones and glued are polynomial, and so is any polynomial function of such a family of paths.

* `FoamCat.SymModel.IsFacetPolynomial`, `FoamCat.SymModel.IsColouringPolynomial`: the notions.
* `FoamCat.SymModel.forall_getD_splice`: gluing.
* `FoamCat.SymModel.aeval_pathVar_mem`: polynomial functions of a polynomial family of paths.
* `FoamCat.SymModel.exists_aeval_eq_of_mem_webLattice`: members of the lattice are such functions.
-/

namespace FoamCat.SymModel

open PresentedBicategory

variable {n : ℕ} {k K : Type*} [CommRing k] [Field K] [Algebra k K] {x : Fin n → K} {T : Type*}
  {R : Subalgebra k (T → K)}

/-- The elementary functions of a family of facets are in the algebra. -/
def IsFacetPolynomial (x : Fin n → K) (R : Subalgebra k (T → K)) (f : T → Finset (Fin n)) : Prop :=
  ∀ j, (fun t => elemOn x (f t) j) ∈ R

/-- Every place of a family of colourings is a polynomial family of facets. -/
def IsColouringPolynomial (x : Fin n → K) (R : Subalgebra k (T → K))
    (l : T → List (Finset (Fin n))) : Prop :=
  ∀ P, IsFacetPolynomial x R fun t => (l t).getD P ∅

/-- The union of two disjoint polynomial families of facets is polynomial. -/
theorem IsFacetPolynomial.union {f g : T → Finset (Fin n)} (hf : IsFacetPolynomial x R f)
    (hg : IsFacetPolynomial x R g) (h : ∀ t, Disjoint (f t) (g t)) :
    IsFacetPolynomial x R fun t => f t ∪ g t := fun j => by
  rw [show (fun t => elemOn x (f t ∪ g t) j) =
      ∑ l ∈ Finset.range (j + 1), (fun t => elemOn x (f t) (j - l)) * fun t => elemOn x (g t) l from
    funext fun t => by simp [elemOn_union x (h t), Finset.sum_apply]]
  exact sum_mem fun l _ => mul_mem (hf _) (hg _)

/-- A property of the places of families of lists passes to the glued list. -/
theorem forall_getD_splice {X : Type*} (d : X) (Q : (T → X) → Prop)
    {l₁ l₂ : T → List X} (h₁ : ∀ r, Q fun t => (l₁ t).getD r d)
    (h₂ : ∀ r, Q fun t => (l₂ t).getD r d) {p : ℕ} (hlen : ∀ t, p ≤ (l₁ t).length) (r' : ℕ)
    (M : List (T → X)) (hM : ∀ f ∈ M, Q f) (r : ℕ) :
    Q fun t => ((l₁ t).take p ++ M.map (fun f => f t) ++ (l₂ t).drop r').getD r d := by
  rcases lt_or_ge r p with hr | hr
  · convert h₁ r using 2 with t
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, hlen t, hr,
      show r < (l₁ t).length from hr.trans_le (hlen t)]
  rcases lt_or_ge r (p + M.length) with hr' | hr'
  · have hi : r - p < M.length := by omega
    convert hM M[r - p] (List.getElem_mem hi) using 2 with t
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_take, hlen t,
      not_lt.2 hr, hi]
  · convert h₂ (r' + (r - (p + M.length))) using 2 with t
    simp [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_take, hlen t,
      not_lt.2 hr, show ¬ r - p < M.length by omega, Nat.sub_sub]

/-- A colouring glued from polynomial colourings and facets is polynomial. -/
theorem isColouringPolynomial_splice {l₁ l₂ : T → List (Finset (Fin n))}
    (h₁ : IsColouringPolynomial x R l₁) (h₂ : IsColouringPolynomial x R l₂) {p : ℕ}
    (hlen : ∀ t, p ≤ (l₁ t).length) (r' : ℕ) (M : List (T → Finset (Fin n)))
    (hM : ∀ f ∈ M, IsFacetPolynomial x R f) :
    IsColouringPolynomial x R fun t => (l₁ t).take p ++ M.map (fun f => f t) ++ (l₂ t).drop r' :=
  forall_getD_splice ∅ (IsFacetPolynomial x R) h₁ h₂ hlen r' M hM

/-- A polynomial function of a polynomial family of paths is in the algebra. -/
theorem aeval_pathVar_mem {σ : T → List (List (Finset (Fin n)))}
    (h : ∀ r, IsColouringPolynomial x R fun t => (σ t).getD r [])
    (P : MvPolynomial (ℕ × ℕ × ℕ) k) :
    (fun t => MvPolynomial.aeval (fun q => pathVar x q (σ t)) P) ∈ R := by
  let Y : ℕ × ℕ × ℕ → R := fun q => ⟨fun t => pathVar x q (σ t), h q.1 q.2.1 (q.2.2 + 1)⟩
  have e : ∀ t, (MvPolynomial.aeval Y P).1 t =
      MvPolynomial.aeval (fun q => pathVar x q (σ t)) P := fun t =>
    MvPolynomial.comp_aeval_apply Y ((Pi.evalAlgHom k (fun _ : T => K) t).comp R.val) P
  rw [← funext e]
  exact (MvPolynomial.aeval Y P).2

/-- The coefficients of a member of the lattice are one polynomial in the facets. -/
theorem exists_aeval_eq_of_mem_webLattice {o : Option (List ℕ)} {u : List WebStep}
    {v : List (List (Finset (Fin n))) →₀ K} (hv : v ∈ webLattice k x o u) :
    ∃ P : MvPolynomial (ℕ × ℕ × ℕ) k,
      ∀ s ∈ disjointStates o u, v s = MvPolynomial.aeval (fun q => pathVar x q s) P := by
  have h := (mem_webLattice.1 hv).2
  rw [pathPolynomials, Algebra.adjoin_range_eq_range_aeval] at h
  obtain ⟨P, hP⟩ := h
  refine ⟨P, fun s hs => ?_⟩
  have e := congrFun hP ⟨s, hs⟩
  have h := MvPolynomial.comp_aeval_apply
    (fun q => (disjointStates o u).domRestrict (pathVar x q))
    (Pi.evalAlgHom k (fun _ : disjointStates o u => K) ⟨s, hs⟩) P
  simp only [Pi.evalAlgHom_apply] at h
  rw [← e]
  exact h

/-- The facets of a web are polynomial on its coloured paths. -/
theorem isColouringPolynomial_getD {S : Set (List (List (Finset (Fin n))))} (r : ℕ) :
    IsColouringPolynomial x (pathPolynomials k x S) fun s : S => s.1.getD r [] := fun P j => by
  cases j with
  | zero =>
    simp only [elemOn_zero]
    exact one_mem _
  | succ j => exact pathVar_mem_pathPolynomials S (r, P, j)

end FoamCat.SymModel
