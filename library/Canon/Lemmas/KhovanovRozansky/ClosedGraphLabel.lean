import Canon.Lemmas.KhovanovRozansky.ClosedGraphSequence
import Canon.Lemmas.KhovanovRozansky.LabelCoeff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The ideal of a closed graph for `n = 2` in the basis of labels

Let `Γ` be a closed marked graph, `circ` a labelling of its marks by the circles that are left
when the wide edges are deleted, and `η` a choice of signs at the marks that is constant along
arcs and changes at the two thin edges leaving, or entering, a wide edge.  Then the ideal of the
chosen elements of the Koszul pairs of `Γ` for `n = 2` is the kernel of the substitution
`x_m ↦ η_m Y_{circ m}` followed by the coefficients at the squarefree monomials in the `Y`: the
quotient of the polynomial ring by the ideal is the algebra `ℚ[Y_C] / (Y_C²)` of the circles.

## Main statements

* `KhovanovRozansky.labelCoeff_rename_eq_zero_iff`: an injective relabelling of the variables
  does not change whether the coefficients at the squarefree monomials vanish.
* `KhovanovRozansky.ClosedGraph.mem_ofList_closingPairs_iff`: the ideal as a kernel, for a
  labelling that separates exactly the circles; further labels may be unused.
-/

open MvPolynomial MatrixFactorization

namespace KhovanovRozansky

section rename

variable {σ σ' μ : Type}

/-- Relabelling the variables after a substitution `y_e ↦ η_e x_(circ e)` is the substitution
for the relabelled family. -/
theorem rename_labelHom (ι : σ' → σ) (circ : μ → σ') (η : μ → ℚ) (f : MvPolynomial μ ℚ) :
    rename ι (labelHom circ η f) = labelHom (ι ∘ circ) η f := by
  have h : (rename ι : MvPolynomial σ' ℚ →ₐ[ℚ] MvPolynomial σ ℚ).comp (labelHom circ η)
      = labelHom (ι ∘ circ) η := by
    refine MvPolynomial.algHom_ext fun e => ?_
    rw [AlgHom.comp_apply, labelHom_X, labelHom_X, map_mul, rename_C, rename_X]
    rfl
  exact AlgHom.congr_fun h f

/-- An injective relabelling of the variables does not change whether all coefficients at the
squarefree monomials vanish. -/
theorem labelCoeff_rename_eq_zero_iff [Fintype σ] [Fintype σ'] {ι : σ' → σ}
    (hι : Function.Injective ι) (f : MvPolynomial σ' ℚ) :
    labelCoeff (rename ι f) = 0 ↔ labelCoeff f = 0 := by
  constructor
  · intro h
    funext L'
    obtain ⟨L, hL⟩ := exists_labelExponent_eq (Finsupp.mapDomain ι (labelExponent L')) (by
      intro i
      by_cases hi : i ∈ Set.range ι
      · obtain ⟨j, rfl⟩ := hi
        rw [Finsupp.mapDomain_apply hι, labelExponent_apply]
        split_ifs <;> omega
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hi]
        omega)
    have h1 := congrFun h L
    rw [labelCoeff_apply, hL, coeff_rename_mapDomain ι hι] at h1
    exact h1
  · intro h
    funext L
    rw [labelCoeff_apply]
    refine coeff_rename_eq_zero ι f _ fun u hu => ?_
    obtain ⟨L', hL'⟩ := exists_labelExponent_eq u (by
      intro j
      have hj : u j = labelExponent L (ι j) := by
        rw [← hu, Finsupp.mapDomain_apply hι]
      rw [hj, labelExponent_apply]
      split_ifs <;> omega)
    rw [← hL']
    exact congrFun h L'

end rename

namespace ClosedGraph

variable {M σ : Type} [Fintype σ] (Γ : ClosedGraph M)

omit [Fintype σ] in
/-- The substitution `x_m ↦ η_m Y_{circ m}` sends the chosen elements of the Koszul pairs of a
closed graph into the ideal of the squares of the variables, when `circ` is constant on the
circles, and `η` is constant along arcs and changes sign between the two thin edges that leave,
or enter, a wide edge. -/
theorem labelHom_mem_of_mem_closingPairs (circ : M → σ) (η : M → ℚ)
    (hcirc : ∀ m m', Γ.Joined m m' → circ m = circ m')
    (harc : ∀ a ∈ Γ.arcs, η a.1 = η a.2)
    (hwide : ∀ t ∈ Γ.wide, η (t 0) + η (t 1) = 0 ∧ η (t 2) + η (t 3) = 0)
    {x : MvPolynomial M ℚ} (hx : x ∈ Γ.closingPairs.map Kos.chosen) :
    labelHom circ η x ∈ Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ ℚ) ^ 2) := by
  rw [map_chosen_closingPairs] at hx
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.1 hx
  have hsq : ∀ (i : σ) (q : MvPolynomial σ ℚ), q * X i ^ 2 ∈
      Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ ℚ) ^ 2) := fun i q =>
    Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  rcases p with t | a
  · have ht := Γ.inl_mem_markedPieces.1 hp
    have hc01 : circ (t 0) = circ (t 1) := hcirc _ _ (Or.inr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩)
    have hc23 : circ (t 2) = circ (t 3) := hcirc _ _ (Or.inr ⟨t, ht, Or.inr ⟨rfl, rfl⟩⟩)
    have htop : labelHom circ η (X (t 0)) + labelHom circ η (X (t 1)) = 0 := by
      rw [labelHom_X, labelHom_X, ← hc01, ← add_mul, ← C_add, (hwide t ht).1, C_0, zero_mul]
    have hbot : labelHom circ η (X (t 2)) + labelHom circ η (X (t 3)) = 0 := by
      rw [labelHom_X, labelHom_X, ← hc23, ← add_mul, ← C_add, (hwide t ht).2, C_0, zero_mul]
    simp only [chosenPart, List.mem_cons, List.not_mem_nil, or_false] at hxp
    rcases hxp with rfl | rfl
    · split_ifs
      · rw [wideEdgeU₁_two]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, htop, hbot]
        rw [labelHom_X, labelHom_X, ← hc01]
        have e : (0 : MvPolynomial σ ℚ) ^ 2 + 0 * 0 + 0 ^ 2
            - 3 * (C (η (t 0)) * X (circ (t 0)) * (C (η (t 1)) * X (circ (t 0))))
            = (-3 * C (η (t 0)) * C (η (t 1))) * X (circ (t 0)) ^ 2 := by
          ring
        rw [e]
        exact hsq _ _
      · have e : labelHom circ η (X (t 0) + X (t 1) - X (t 2) - X (t 3))
            = labelHom circ η (X (t 0)) + labelHom circ η (X (t 1))
              - (labelHom circ η (X (t 2)) + labelHom circ η (X (t 3))) := by
          simp only [map_add, map_sub]
          ring
        rw [e, htop, hbot, sub_zero]
        exact zero_mem _
    · rw [wideEdgeU₂_two]
      simp only [map_add, map_mul, map_neg, map_ofNat, hbot, mul_zero]
      exact zero_mem _
  · have ha := Γ.inr_mem_markedPieces.1 hp
    have hc : circ a.2 = circ a.1 := hcirc _ _ (Or.inl ha)
    simp only [chosenPart, List.mem_cons, List.not_mem_nil, or_false] at hxp
    subst hxp
    split_ifs
    · rw [arcPoly_two]
      simp only [map_add, map_mul, map_pow]
      rw [labelHom_X, labelHom_X, hc, ← harc a ha]
      have e : (C (η a.1) * X (circ a.1)) ^ 2 + C (η a.1) * X (circ a.1) * (C (η a.1) *
            X (circ a.1)) + (C (η a.1) * X (circ a.1)) ^ 2
          = (3 * C (η a.1) ^ 2 : MvPolynomial σ ℚ) * X (circ a.1) ^ 2 := by
        ring
      rw [e]
      exact hsq _ _
    · rw [map_sub, labelHom_X, labelHom_X, hc, harc a ha, sub_self]
      exact zero_mem _

/-- For `n = 2` the ideal of the chosen elements of the Koszul pairs of a closed graph is the
kernel of the substitution `x_m ↦ η_m Y_{circ m}` followed by the coefficients at the squarefree
monomials, when `circ` labels the marks by the circles left when the wide edges are deleted,
every label being used and there being as many labels as circles, and the non-zero numbers `η`
are constant along arcs and change sign between the two thin edges that leave, or enter, a wide
edge. -/
theorem mem_ofList_closingPairs_iff_of_surjective (circ : M → σ) (η : M → ℚ)
    (hcirc : ∀ m m', Γ.Joined m m' → circ m = circ m') (hsurj : Function.Surjective circ)
    (hcard : Fintype.card σ = Nat.card (Quot Γ.Joined)) (hη : ∀ m, η m ≠ 0)
    (harc : ∀ a ∈ Γ.arcs, η a.1 = η a.2)
    (hwide : ∀ t ∈ Γ.wide, η (t 0) + η (t 1) = 0 ∧ η (t 2) + η (t 3) = 0)
    (r : MvPolynomial M ℚ) :
    r ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) ↔
      labelCoeff (labelHom circ η r) = 0 := by
  classical
  constructor
  · intro hr
    rw [labelCoeff_eq_zero_iff]
    have hle : Ideal.ofList (Γ.closingPairs.map Kos.chosen) ≤
        Ideal.comap (labelHom circ η)
          (Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ ℚ) ^ 2)) :=
      Ideal.span_le.2 fun x hx =>
        Γ.labelHom_mem_of_mem_closingPairs circ η hcirc harc hwide hx
    exact hle hr
  · intro hr
    have hfin := Γ.finite_quotient_closingPairs
    set I := Ideal.ofList (Γ.closingPairs.map Kos.chosen) with hI
    let π : MvPolynomial M ℚ →ₗ[ℚ] (MvPolynomial M ℚ ⧸ I) := (Ideal.Quotient.mkₐ ℚ I).toLinearMap
    let φ : MvPolynomial M ℚ →ₗ[ℚ] ((σ → Bool) → ℚ) :=
      labelCoeff ∘ₗ (labelHom circ η).toLinearMap
    have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
    have hφ : Function.Surjective φ :=
      labelCoeff_surjective.comp (labelHom_surjective hsurj hη)
    have hIφ : ∀ x ∈ I, φ x = 0 := by
      intro x hx
      show labelCoeff (labelHom circ η x) = 0
      rw [labelCoeff_eq_zero_iff]
      exact (Ideal.span_le.2 fun y hy =>
        Γ.labelHom_mem_of_mem_closingPairs circ η hcirc harc hwide hy :
          I ≤ Ideal.comap (labelHom circ η)
            (Ideal.span (Set.range fun i : σ => (X i : MvPolynomial σ ℚ) ^ 2))) hx
    obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hπ)
    have hsπ : ∀ x, φ (s (π x)) = φ x := by
      intro x
      have h1 : π (s (π x) - x) = 0 := by
        rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]
      have h2 : s (π x) - x ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 h1
      have h3 := hIφ _ h2
      rwa [map_sub, sub_eq_zero] at h3
    have hψ : Function.Surjective (φ ∘ₗ s) := by
      intro y
      obtain ⟨x, rfl⟩ := hφ y
      exact ⟨π x, hsπ x⟩
    have hrank : Module.finrank ℚ (MvPolynomial M ℚ ⧸ I)
        = Module.finrank ℚ ((σ → Bool) → ℚ) := by
      rw [Γ.finrank_quotient_closingPairs, Module.finrank_fintype_fun_eq_card, Fintype.card_fun,
        Fintype.card_bool, hcard]
    have hinj : Function.Injective (φ ∘ₗ s) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).2 hψ
    have h0 : (φ ∘ₗ s) (π r) = 0 := (hsπ r).trans hr
    have h1 : π r = 0 := hinj (h0.trans (map_zero _).symm)
    exact Ideal.Quotient.eq_zero_iff_mem.1 h1

/-- For `n = 2` the ideal of the chosen elements of the Koszul pairs of a closed graph is the
kernel of the substitution `x_m ↦ η_m Y_{circ m}` followed by the coefficients at the squarefree
monomials, when `circ` takes the same value at two marks exactly when they lie on one of the
circles left when the wide edges are deleted, and the non-zero numbers `η` are constant along
arcs and change sign between the two thin edges that leave, or enter, a wide edge. -/
theorem mem_ofList_closingPairs_iff (circ : M → σ) (η : M → ℚ)
    (hcirc : ∀ m m', circ m = circ m' ↔ Relation.EqvGen Γ.Joined m m') (hη : ∀ m, η m ≠ 0)
    (harc : ∀ a ∈ Γ.arcs, η a.1 = η a.2)
    (hwide : ∀ t ∈ Γ.wide, η (t 0) + η (t 1) = 0 ∧ η (t 2) + η (t 3) = 0)
    (r : MvPolynomial M ℚ) :
    r ∈ Ideal.ofList (Γ.closingPairs.map Kos.chosen) ↔
      labelCoeff (labelHom circ η r) = 0 := by
  have := Γ.finite
  let _ : Fintype (Quot Γ.Joined) := Fintype.ofFinite _
  have hι : Function.Injective (Quot.lift circ fun a b h =>
      (hcirc a b).2 (Relation.EqvGen.rel _ _ h) : Quot Γ.Joined → σ) := by
    rintro ⟨a⟩ ⟨b⟩ h
    exact Quot.eqvGen_sound ((hcirc a b).1 h)
  rw [Γ.mem_ofList_closingPairs_iff_of_surjective Γ.circleOf η (fun _ _ h => Quot.sound h)
    (fun c => Quot.exists_rep c) Nat.card_eq_fintype_card.symm hη harc hwide r,
    ← labelCoeff_rename_eq_zero_iff hι, rename_labelHom]
  rfl

end ClosedGraph

end KhovanovRozansky
