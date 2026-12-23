/-
Staircase complexes of knots in the proofs and officially.
-/
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.KnotFloer.SurgeryFormula.InfinityMap
import Canon.Lemmas.Links2.Proofs.KnotComplex.Column
import Canon.Lemmas.Links2.StaircaseComplex.Hooks

/-!
# Staircase complexes of knots

The proofs call the full complex of a knot with a positive L-space surgery a staircase: its line
`i = 0` is the filtered hat complex of the knot, and its hooks have rank one. They speak of the
differential of the full complex, on the basis elements `[x, a]`, and of the two gradings of the
generators `x`. Officially these data are a knot complex, given by a differential over the
polynomials in `U`, and the hooks have the homology `FloerAnalysis.hatSurgeryHomology`. The official
staircase complexes (`Published2.IsStaircaseComplex`) have a basis in the shape of a staircase, and
satisfy the condition of the proofs.

## Main results

* `Published2.Links.KnotComplex.exists_infinityDifferential_eq`: the data of the proofs come from
  knot complexes.
* `Published2.Links.KnotComplex.isStaircaseOf_iff`: the condition of the proofs in official terms.
* `Published2.Links.KnotComplex.isStaircaseOf_of_isStaircaseComplex`: the official staircase
  complexes of a knot satisfy it.
-/

noncomputable section

open Finsupp KnotFloer FloerAnalysis FloerAnalysis.Surgery GridConcordance
open scoped Manifold

namespace Published2.Links.KnotComplex

variable {G : Type} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}

/-- A map of the full complex that commutes with the translation of both levels by one commutes with
every translation. -/
theorem apply_translate
    (shift : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
    (n : ℤ) (x y : G) (a b : ℤ) :
    D (single (x, a + n) 1) (y, b + n) = D (single (x, a) 1) (y, b) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← add_assoc, ← add_assoc, shift, ih]
  | pred n ih =>
    rw [← ih, ← shift]
    simp [add_assoc]

/-- **The full complexes of the proofs are those of knot complexes**: a differential on the basis
elements `[x, a]` that raises neither level, commutes with the translation and lowers the Maslov
grading by one is the differential of the full complex of a knot complex with the same gradings. -/
theorem exists_infinityDifferential_eq [Finite G] (sq : D ∘ₗ D = 0)
    (fil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
    (shift : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
    (deg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1) :
    ∃ C : KnotFloer.KnotComplex G,
      infinityDifferential C.differential = D ∧ C.alexander = A ∧ C.maslov = M := by
  let δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2)) :=
    linearCombination _ fun x => (D (single (x, 0) 1)).sum fun q c =>
      single q.1 (MvPolynomial.monomial (single 0 (-q.2).toNat) c)
  have hδ : infinityDifferential δ = D := by
    refine lhom_ext_one fun ⟨x, a⟩ => ?_
    have h1 : toInfinity a (δ (single x 1)) =
        mapDomain (fun q : G × ℤ => (q.1, q.2 + a)) (D (single (x, 0) 1)) := by
      simp only [δ, linearCombination_single, one_smul, Finsupp.sum, map_sum,
        toInfinity_single_monomial, mapDomain]
      refine Finset.sum_congr rfl fun q hq => ?_
      have := (fil _ _ (mem_support_iff.1 hq)).1
      congr 2
      simp only [single_eq_same]
      omega
    rw [infinityDifferential_single, h1]
    ext ⟨y, b⟩
    have h2 := mapDomain_apply (f := fun q : G × ℤ => (q.1, q.2 + a))
      (fun p q h => Prod.ext (Prod.ext_iff.1 h).1 (add_left_injective a (Prod.ext_iff.1 h).2))
      (D (single (x, 0) 1)) (y, b - a)
    have h3 := apply_translate shift a x y 0 (b - a)
    simp only [sub_add_cancel, zero_add] at h2 h3
    rw [h2, h3]
  have key : ∀ x y, ∀ m ∈ (δ (single x 1) y).support, D (single (x, 0) 1) (y, -(m 0 : ℤ)) ≠ 0 :=
    fun x y m hm => by
      rw [← hδ, infinityDifferential_single, ← zero_sub, toInfinity_apply,
        show single 0 (m 0) = m from Finsupp.ext fun j => by simp [Subsingleton.elim j 0]]
      exact MvPolynomial.mem_support_iff.1 hm
  refine ⟨
    { differential := δ
      maslov := M
      alexander := A
      finite_generator := ‹_›
      differential_sq := infinityDifferential_injective <| by
        rw [infinityDifferential_comp, hδ, sq]
        exact lhom_ext_one fun p => by simp [infinityDifferential_single]
      maslov_differential := fun x y m hm => by
        have := deg _ _ (key x y m hm)
        simp only at this
        omega
      alexander_differential := fun x y m hm => by
        have := (fil _ _ (key x y m hm)).2
        simp only at this
        omega }, hδ, rfl, rfl⟩

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A filtered complex with the generators, gradings and differential of a hat complex of a knot is
a hat complex of the knot. -/
theorem IsFilteredIso.isHatKnotComplex_iff {C C' : FilteredComplex} {e : C.Generator ≃ C'.Generator}
    (he : IsFilteredIso e) : IsHatKnotComplex K C ↔ IsHatKnotComplex K C' := by
  have h : C.Equivalent C' := .of_generatorEquiv e he.1 he.2.1 fun x => by
    rw [← equivMapDomain_eq_mapDomain, he.2.2, equivMapDomain_single]
  exact ⟨fun hK => ⟨hK.1, fun n D hD i => .trans (hK.2 n D hD i) h⟩,
    fun hK => ⟨hK.1, fun n D hD i => .trans (hK.2 n D hD i) h.symm⟩⟩

variable [Fintype G]

/-- The full complex of a knot complex is a staircase of the knot `K` in the sense of the proofs if
and only if the column of the knot complex is the filtered hat complex of `K` and its hooks have
homology of rank one. -/
theorem isStaircaseOf_infinityDifferential_iff (C : KnotFloer.KnotComplex G) :
    IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov ↔
      IsHatKnotComplex K (KnotComplex.column C) ∧
        ∀ s, Module.finrank (ZMod 2) (hatSurgeryHomology C s) = 1 := by
  have h := (isFilteredIso_columnComplex C).isHatKnotComplex_iff (K := K)
  exact ⟨fun hC => ⟨h.1 hC.model, hC.hook⟩, fun hC =>
    ⟨C.infinityDifferential_sq, infinityDifferential_le C, infinityDifferential_translate C,
      infinityDifferential_grading C, hC.2, h.2 hC.1⟩⟩

/-- **Staircases of a knot.** For every knot `K` in the three-sphere, a differential `D` on the
basis elements `[x, a]` with the Alexander grading `A` and the Maslov grading `M` is a staircase of
`K` in the sense of the proofs if and only if it is the full complex of a knot complex whose column
is the filtered hat complex of `K` and whose hooks have homology of rank one. -/
theorem isStaircaseOf_iff :
    IsStaircaseOf K D A M ↔ ∃ C : KnotFloer.KnotComplex G,
      infinityDifferential C.differential = D ∧ C.alexander = A ∧ C.maslov = M ∧
        IsHatKnotComplex K (KnotComplex.column C) ∧
          ∀ s, Module.finrank (ZMod 2) (hatSurgeryHomology C s) = 1 := by
  constructor
  · intro h
    obtain ⟨C, rfl, rfl, rfl⟩ := exists_infinityDifferential_eq h.sq h.fil h.shift h.deg
    exact ⟨C, rfl, rfl, rfl, (isStaircaseOf_infinityDifferential_iff C).1 h⟩
  · rintro ⟨C, rfl, rfl, rfl, h⟩
    exact (isStaircaseOf_infinityDifferential_iff C).2 h

/-- **The official staircase complexes of a knot are staircases in the sense of the proofs.** -/
theorem isStaircaseOf_of_isStaircaseComplex {C : KnotFloer.KnotComplex G}
    (hC : IsStaircaseComplex C) (hK : IsHatKnotComplex K (KnotComplex.column C)) :
    IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov :=
  (isStaircaseOf_infinityDifferential_iff C).2 ⟨hK, hC.finrank_hook⟩

end Published2.Links.KnotComplex
