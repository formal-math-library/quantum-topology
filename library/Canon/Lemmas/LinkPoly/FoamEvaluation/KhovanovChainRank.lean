import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialChain
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovQuotient

/-!
# The graded rank of Khovanov's chain groups

A diagram whose chains are free over symmetric polynomials has, at `x₁ = … = x_N = 0`, free chains
with as many generators in every degree, so the graded rank of the chains of an uncoloured diagram
is, for `N = 3` and `k = ℤ`, that of the terms of Khovanov's complex `F(D)`.

## Main results

* `GlFoam.DrawnDiagram.HasChainRank.finrank_specialComplex`: the chains at zero.
* `GlFoam.DrawnDiagram.HasChainRank.finrank_khovanovComplex`: Khovanov's chain groups.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open CategoryTheory

namespace GlFoam

/-- A quotient of a part of a free module by the multiples of an augmentation ideal is free on the
elements of the basis in that part, when the other coordinates of the part lie in the ideal. -/
theorem free_finrank_of_ker_eq_smul_top {k R M X ι : Type*} [CommRing k] [Nontrivial k] [CommRing R]
    [Algebra k R] [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [AddCommGroup X]
    [Module k X] [Fintype ι] (b : Module.Basis ι R M) (ε : R →ₐ[k] k) {P : Submodule k M}
    {s : Finset ι} (hb : ∀ a ∈ s, b a ∈ P) (hs : ∀ x ∈ P, ∀ a ∉ s, ε (b.repr x a) = 0)
    {π : P →ₗ[k] X} (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ x.1 ∈ RingHom.ker ε.toRingHom • (⊤ : Submodule R M)) :
    Module.Free k X ∧ Module.finrank k X = s.card := by
  classical
  let φ : P →ₗ[k] s → k :=
    LinearMap.pi fun a => ε.toLinearMap ∘ₗ (b.coord a).restrictScalars k ∘ₗ P.subtype
  have hφ : Function.Surjective φ := fun g => ⟨∑ a, g a • ⟨b a, hb a a.2⟩, by
    ext a
    simp [φ, Finsupp.single_apply, apply_ite ε]⟩
  have hφπ : LinearMap.ker π = LinearMap.ker φ := by
    ext x
    refine (hker x).trans ⟨fun hx => funext fun a => ?_, fun hx => ?_⟩
    · refine Submodule.smul_induction_on (p := fun y => ε (b.repr y a) = 0) hx
        (fun r hr m _ => ?_) fun x y hx hy => by rw [map_add, Finsupp.add_apply, map_add, hx, hy,
          add_zero]
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, show ε r = 0 from hr, zero_mul]
    · rw [← b.sum_repr x.1]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
      by_cases ha : a ∈ s
      · exact congrFun hx ⟨a, ha⟩
      · exact hs x x.2 a ha
  let B := (π.quotKerEquivOfSurjective hπ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hφπ).trans (φ.quotKerEquivOfSurjective hφ))
  refine ⟨Module.Free.of_equiv B.symm, ?_⟩
  rw [B.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

namespace DrawnDiagram

variable {D : DrawnDiagram} {i : ℤ} {p : LaurentPolynomial ℤ}

/-- **The graded rank at `x₁ = … = x_N = 0`.** When the chains have the graded rank `p` over
symmetric polynomials, the chains of degree `j` at zero are free of rank the coefficient of `q ^ j`
in `p`. -/
theorem HasChainRank.finrank_specialComplex {N : ℕ} {k : Type} [CommRing k] [Nontrivial k]
    (hp : D.HasChainRank N k i p) (j : ℤ) : Module.Free k ((D.specialComplex N k k j).X i) ∧
      (Module.finrank k ((D.specialComplex N k k j).X i) : ℤ) = p.coeff j := by
  obtain ⟨n, b, deg, hb, rfl⟩ := hp
  obtain ⟨π, hπ, hker, -⟩ := D.exists_complex_specialComplex N k j
  have h0 (a : Fin n) (ha : deg a = j) : b a ∈ D.chainPart N k i j := by
    refine (hb _ _).2 fun c m hm => ?_
    rw [b.repr_self, Finsupp.single_apply] at hm
    split_ifs at hm with hac
    · subst hac
      have := MvPolynomial.support_one (R := k) (σ := Fin N) ▸ hm
      simp_all
    · simp at hm
  obtain ⟨h1, h2⟩ := free_finrank_of_ker_eq_smul_top b (evalZero N k)
    (s := Finset.univ.filter fun a => deg a = j) (fun a ha => h0 a (Finset.mem_filter.1 ha).2)
    (fun x hx a ha => by_contra fun h => ha <| Finset.mem_filter.2 ⟨Finset.mem_univ a, by
      simpa using (hb j x).1 hx a 0 (MvPolynomial.mem_support_iff.2 h)⟩) (hπ i) (hker i)
  exact ⟨h1, by rw [h2]; simp⟩

variable {s : Finset (Fin D.numCrossings) → Fin D.numCrossings → ℤˣ}

/-- **The graded rank is that of Khovanov's chain groups.** For an uncoloured diagram, `N = 3` and
`k = ℤ`, the term of Khovanov's complex `F(D)` in homological degree `i` is in degree `j` a free
abelian group of rank the coefficient of `q ^ j` in the graded rank `p`. -/
theorem HasChainRank.finrank_khovanovComplex (h : D.IsUncoloured) (hs : IsCubeSign s)
    (hp : D.HasChainRank 3 ℤ i p) (j : ℤ) : Module.Free ℤ ((D.khovanovComplex h hs j).X i) ∧
      (Module.finrank ℤ ((D.khovanovComplex h hs j).X i) : ℤ) = p.coeff j := by
  obtain ⟨e⟩ := D.nonempty_specialComplex_iso_khovanovComplex h hs j
  obtain ⟨h1, h2⟩ := hp.finrank_specialComplex j
  let f := (HomologicalComplex.Hom.isoApp e i).toLinearEquiv
  exact ⟨Module.Free.of_equiv f, by rw [← f.finrank_eq, h2]⟩

end DrawnDiagram

end GlFoam
