/-
The Alexander polynomial of a space with an infinite cyclic covering whose first homology is
finitely generated over the deck transformations.
-/
import Canon.Lemmas.Alexander.CyclicCover

/-!
# The Alexander polynomial and the homology of an infinite cyclic covering

Let `p : E → C` be an infinite cyclic covering with `E` path connected, and let `t` be the deck
transformation `y ↦ 1 +ᵥ y`.  Suppose that the first integral homology of `E` is finitely
generated under `t`: finitely many classes lie in no proper subgroup that is stable under the
map induced by `t` and under its inverse.  Then every Alexander polynomial `Δ` of `C`

* takes the value `± 1` at `1`, in particular it is not zero;
* becomes, over the rationals and up to a unit of `ℚ[T;T⁻¹]`, the characteristic polynomial of
  the map induced by `t` on the first rational homology of `E`, which is finite dimensional,
  possibly after the substitution `T ↦ T⁻¹`.

The substitution is needed because an Alexander polynomial of a space is an order of the
Alexander module for either of the two identifications of the first homology of `C` with the
integers, while the covering singles out one of them.

## Main results

* `Alexander.Module.finite_of_homology_covering`: the Alexander module of the covering is a
  finitely generated module over the Laurent polynomials.
* `Alexander.IsAlexanderPolynomial.eval₂_one_and_associated_charpoly_vadd`: the two statements
  above.
-/

namespace Alexander

open LaurentPolynomial CategoryTheory

/-- Let `Δ` be an Alexander polynomial of a group `G` and `ψ` a homomorphism from `G` onto the
infinite cyclic group.  Then the kernel of `ψ` is the commutator subgroup, and `Δ` or `Δ(T⁻¹)` is
an order of the Alexander module of `(G, ψ)`: the homomorphism `ψ` is, up to inversion, the one
to which `Δ` belongs. -/
theorem IsAlexanderPolynomialOfGroup.ker_eq_and_isOrder_or_isOrder_invert {G : Type*} [Group G]
    {Δ : ℤ[T;T⁻¹]} (h : IsAlexanderPolynomialOfGroup G Δ) (ψ : G →* Multiplicative ℤ)
    (hψ : Function.Surjective ψ) :
    ψ.ker = commutator G ∧
      (_root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) Δ ∨
        _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) (LaurentPolynomial.invert Δ)) := by
  obtain ⟨φ, hφ, hker, hord⟩ := h
  rcases Hurewicz.eq_or_eq_inv_of_surjective_int φ ψ hφ hψ hker with h1 | h1
  · have h2 : ψ = φ := MonoidHom.ext h1
    subst h2
    exact ⟨hker, Or.inl hord⟩
  · have h2 : ψ = φ⁻¹ := MonoidHom.ext h1
    subst h2
    exact ⟨by rw [ker_inv, hker],
      Or.inr ((isOrder_inv_iff φ hφ hψ (LaurentPolynomial.invert Δ)).1
        (by rwa [LaurentPolynomial.invert_invert]))⟩

variable {C E : Type} [TopologicalSpace C] [TopologicalSpace E] [AddAction ℤ E] {p : E → C}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- **The Alexander module of an infinite cyclic covering with finitely generated homology is
finitely generated.**  Let `p : E → C` be a quotient covering map for an action of the group of
integers on a path connected space `E`, let `e` be a point of `E` and let `ψ` be the inverse of
the monodromy character of the fundamental group of `C` at `p e`.  If finitely many classes of
the first integral homology of `E` lie in no proper subgroup stable under the map induced by the
deck transformation `y ↦ 1 +ᵥ y` and under its inverse, then the Alexander module of `ψ` is a
finitely generated module over the Laurent polynomials. -/
theorem Module.finite_of_homology_covering [PathConnectedSpace E] (e : E)
    (hfg : ∃ s : Finset (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
      ∀ B : AddSubgroup (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
        (∀ a ∈ s, a ∈ B) →
        (∀ x, (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom x ∈ B ↔
              x ∈ B) →
        B = ⊤) :
    _root_.Module.Finite ℤ[T;T⁻¹]
      (Alexander.Module (Hurewicz.monodromyInt hp e)⁻¹
        (surjective_inv (Hurewicz.monodromyInt_surjective hp e))) := by
  classical
  obtain ⟨s, hs⟩ := hfg
  obtain ⟨Φ, hΦ⟩ := exists_addEquiv_homology_vadd hp e
  set N : Submodule ℤ[T;T⁻¹]
      (Alexander.Module (Hurewicz.monodromyInt hp e)⁻¹
        (surjective_inv (Hurewicz.monodromyInt_surjective hp e))) :=
    Submodule.span ℤ[T;T⁻¹] ((s.image Φ.symm : Finset _) : Set _) with hN
  have hT : ∀ m, (T 1 : ℤ[T;T⁻¹]) • m ∈ N ↔ m ∈ N := by
    intro m
    refine ⟨fun h => ?_, fun h => N.smul_mem _ h⟩
    have h1 := N.smul_mem (T (-1) : ℤ[T;T⁻¹]) h
    rwa [smul_smul, ← T_add, neg_add_cancel, T_zero, one_smul] at h1
  have htop : N.toAddSubgroup.map Φ.toAddMonoidHom = ⊤ := by
    refine hs _ (fun a ha => ?_) (fun x => ?_)
    · refine ⟨Φ.symm a, Submodule.subset_span ?_, Φ.apply_symm_apply a⟩
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ ha)
    · obtain ⟨m, rfl⟩ := Φ.surjective x
      rw [← hΦ m]
      constructor
      · rintro ⟨m', hm', hmm'⟩
        have h1 : m' = (T 1 : ℤ[T;T⁻¹]) • m := Φ.injective hmm'
        exact ⟨m, (hT m).1 (h1 ▸ hm'), rfl⟩
      · rintro ⟨m', hm', hmm'⟩
        have h1 : m' = m := Φ.injective hmm'
        exact ⟨_, (hT m).2 (h1 ▸ hm'), rfl⟩
  have hNtop : N = ⊤ := by
    refine eq_top_iff.2 fun m _ => ?_
    have h1 : Φ m ∈ N.toAddSubgroup.map Φ.toAddMonoidHom := htop ▸ AddSubgroup.mem_top _
    obtain ⟨m', hm', hmm'⟩ := h1
    have h2 : m' = m := Φ.injective hmm'
    exact h2 ▸ hm'
  exact ⟨⟨s.image Φ.symm, hNtop⟩⟩

/-- **An Alexander polynomial is the characteristic polynomial of the deck transformation.**
Let `p : E → C` be a quotient covering map for an action of the group of integers on a path
connected space `E`, such that finitely many classes of the first integral homology of `E` lie
in no proper subgroup stable under the map induced by the deck transformation `y ↦ 1 +ᵥ y` and
under its inverse.  Then every Alexander polynomial `Δ` of `C` satisfies `Δ(1) = ± 1`, the first
rational homology of `E` is finite dimensional, and the image in `ℚ[T;T⁻¹]` of `Δ` or of
`Δ(T⁻¹)` is associated to the characteristic polynomial of the map induced on it by the deck
transformation. -/
theorem IsAlexanderPolynomial.eval₂_one_and_associated_charpoly_vadd [PathConnectedSpace E]
    (hfg : ∃ s : Finset (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
      ∀ B : AddSubgroup (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)),
        (∀ a ∈ s, a ∈ B) →
        (∀ x, (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 1).obj
          (ModuleCat.of ℤ ℤ)).map
            (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom x ∈ B ↔
              x ∈ B) →
        B = ⊤)
    {Δ : ℤ[T;T⁻¹]} (hΔ : IsAlexanderPolynomial C Δ) :
    (eval₂ (RingHom.id ℤ) 1 Δ = 1 ∨ eval₂ (RingHom.id ℤ) 1 Δ = -1) ∧
      ∃ _ : _root_.Module.Finite ℚ
          (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
            (ModuleCat.of ℚ ℚ)).obj (TopCat.of E)),
        Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ) Δ)
            (Polynomial.toLaurent (LinearMap.charpoly
              (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
                (ModuleCat.of ℚ ℚ)).map
                  (TopCat.ofHom ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom)) ∨
          Associated (AddMonoidAlgebra.mapRingHom ℤ (Int.castRingHom ℚ)
              (LaurentPolynomial.invert Δ))
            (Polynomial.toLaurent (LinearMap.charpoly
              (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) 1).obj
                (ModuleCat.of ℚ ℚ)).map
                  (TopCat.ofHom
                    ⟨fun y : E => (1 : ℤ) +ᵥ y, hp.continuous_const_vadd 1⟩)).hom)) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty E)
  set ψ := (Hurewicz.monodromyInt hp e)⁻¹ with hψdef
  have hψ : Function.Surjective ψ := surjective_inv (Hurewicz.monodromyInt_surjective hp e)
  have hfin : _root_.Module.Finite ℤ[T;T⁻¹] (Alexander.Module ψ hψ) :=
    Module.finite_of_homology_covering hp e hfg
  obtain ⟨hkerψ, hordψ⟩ :=
    (hΔ.forall_basepoint (p e)).ker_eq_and_isOrder_or_isOrder_invert ψ hψ
  have := LaurentPolynomial.isNoetherianRing ℤ
  have := _root_.Module.finitePresentation_of_finite ℤ[T;T⁻¹] (Alexander.Module ψ hψ)
  have htors := Module.isTorsion ψ hψ hkerψ
  have hne : ∀ {Δ' : ℤ[T;T⁻¹]},
      _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module ψ hψ) Δ' → Δ' ≠ 0 := fun h =>
    h.ne_zero_iff_isTorsion_of_finitePresentation.2 htors
  have h0 : Δ ≠ 0 := by
    rcases hordψ with h | h
    · exact hne h
    · intro hz
      exact hne h (by rw [hz, map_zero])
  refine ⟨hΔ.eval₂_one h0, ?_⟩
  rcases hordψ with h | h
  · obtain ⟨hf, ha⟩ := associated_charpoly_vadd_of_isOrder hp e h (hne h)
    exact ⟨hf, Or.inl ha⟩
  · obtain ⟨hf, ha⟩ := associated_charpoly_vadd_of_isOrder hp e h (hne h)
    exact ⟨hf, Or.inr ha⟩

end Alexander
