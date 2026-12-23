/-
Colourings exist for every datum of finite type.
-/
import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FloerLinks.Webster.IntegralWeylModule
import Canon.Lemmas.FloerLinks.Webster.RibbonData
import Canon.Lemmas.FloerLinks.Webster.WeightBasis
import Canon.Lemmas.FoamCategories.Webster.LongestWords

/-!
# Colourings exist

For a normalised Cartan datum of finite type and a reduced word of the longest element, the Weyl
modules on the weight bases of Lusztig's lattices, with the specialisations of the highest weight
vectors and the coordinates of the extremal vectors of the lowest weight, form a colouring.

## Main results

* `FloerLinks.Webster.foldl_F_specVec`: the extremal sequence makes the extremal vector.
* `FloerLinks.Webster.nonempty_colouring`: colourings exist.
* `FloerLinks.Webster.exists_stData_colouring`: the data of the ribbon element and a
  colouring for their parameter exist together.
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup Module

open scoped LaurentPolynomial

noncomputable section

namespace FloerLinks.Webster

variable {I : Type u} (C : CartanDatum I)

/-- The extremal vector of every word lies in the integral form. -/
theorem extremalVector_mem_integralForm (n : I → ℕ) :
    ∀ l : List I, IntegrableModule.RootForm.extremalVector C n l ∈
      IntegrableModule.RootForm.integralForm C n
  | [] => IntegrableModule.RootForm.vector_mem_dividedPowerSpan C n _
  | i :: l => by
    rw [IntegrableModule.RootForm.extremalVector, IntegrableModule.RootForm.dividedPower_F_smul]
    exact IntegrableModule.RootForm.dividedPower_opF_mem_integralForm C n i _
      (extremalVector_mem_integralForm n l)

variable [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
/-- The operators of an extremal sequence carry the specialised extremal vector of one word to
that of the longer word. -/
theorem foldl_F_specVec {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    (G : ReductiveDatum I Λ) (n : I → ℕ) (lam : Λ) (hn : ∀ i, G.coroot i lam = n i) {N : ℕ}
    (e : Basis (Fin N) (RatFunc ℚ) (IntegrableModule.RootForm G.cartan n))
    (deg : Fin N → I →₀ ℕ)
    (he : ∀ s, e s ∈ IntegrableModule.RootForm.weightSpace G.cartan n (deg s))
    (hspan : Submodule.span (laurentSubalgebra ℤ ℚ) (Set.range e) =
      IntegrableModule.RootForm.integralForm G.cartan n)
    (B : Type) [CommRing B] (ζ : Bˣ) :
    ∀ u v : List I,
      (extremalSequence G.cartan v (G.cartan.weightWord u.reverse fun i => (n i : ℤ))).foldl
        (fun x p => weylRep G n lam hn e deg he hspan B ζ
          (RestrictedUq.F G.latticeDatum B ζ p.1 p.2) x)
        (specVec G n e B ζ (IntegrableModule.RootForm.extremalVector G.cartan n u.reverse)) =
      specVec G n e B ζ (IntegrableModule.RootForm.extremalVector G.cartan n (u ++ v).reverse)
  | u, [] => by rw [extremalSequence, List.foldl_nil, List.append_nil]
  | u, i :: v => by
    have ih := foldl_F_specVec G n lam hn e deg he hspan B ζ (u ++ [i]) v
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      CartanDatum.weightWord_cons, List.append_assoc, List.singleton_append] at ih
    rw [extremalSequence, List.foldl_cons, ← ih,
      weylRep_F_specVec G n lam hn e deg he hspan B ζ i _
        (extremalVector_mem_integralForm G.cartan n u.reverse)]
    congr 2
    rw [IntegrableModule.RootForm.extremalVector, IntegrableModule.RootForm.dividedPower_F_smul,
      IntegrableModule.RootForm.extremalWeight_eq_foldr]
    rfl

variable (hC : C.IsFiniteType) (hN : C.IsNormalized) {w : List I}

/-- For a normalised Cartan datum of finite type and a reduced word of the longest element a
colouring exists, for every parameter. -/
theorem nonempty_colouring (hw : C.IsLongestWord w) (q : ℤ[T;T⁻¹]ˣ) :
    Nonempty (Colouring C hC hN q w) := by
  choose N e deg top low he hspan htop hlow using fun μ : I → ℕ => exists_weightBasis C μ hC hw
  let G := ReductiveDatum.simplyConnected C hC hN
  have hvec : ∀ μ, specVec G μ (e μ) ℤ[T;T⁻¹] q (IntegrableModule.RootForm.vector C μ) =
      Pi.single (top μ) 1 := fun μ => by
    rw [← htop μ]
    exact specVec_basis G μ (e μ) _ q (top μ)
  refine ⟨{
    obj := fun μ => ⟨weylModule G μ (fun i => (μ i : ℤ)) (fun _ => rfl) (e μ) (deg μ) (he μ)
        (hspan μ) ℤ[T;T⁻¹] q,
      inferInstanceAs (Module.Finite ℤ[T;T⁻¹] (Fin (N μ) → ℤ[T;T⁻¹])),
      inferInstanceAs (Module.Free ℤ[T;T⁻¹] (Fin (N μ) → ℤ[T;T⁻¹]))⟩
    vec := fun μ => specVec G μ (e μ) ℤ[T;T⁻¹] q (IntegrableModule.RootForm.vector C μ)
    vec_ne_zero := fun μ h => ?_
    vec_mem := fun μ => ?_
    E_vec := fun μ i m hm => weylRep_E_vector G μ (fun i => (μ i : ℤ)) (fun _ => rfl) (e μ)
      (deg μ) (he μ) (hspan μ) _ q i hm
    generated := fun μ => surjective_weylRep_specVec_vector G μ (fun i => (μ i : ℤ)) (fun _ => rfl)
      (e μ) (deg μ) (he μ) (hspan μ) _ q
    dualVec := fun μ =>
      (LinearMap.proj (low μ) : (Fin (N μ) → ℤ[T;T⁻¹]) →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹])
    dualVec_lowVector := fun μ => ?_
    dualVec_eq_zero := fun μ x hx v hv => ?_ }⟩
  · exact one_ne_zero ((Pi.single_eq_same (M := fun _ : Fin (N μ) => ℤ[T;T⁻¹]) (top μ) 1).symm.trans
      (congrFun ((hvec μ).symm.trans h) (top μ)))
  · have h := specVec_mem_coordDegree G μ (fun i => (μ i : ℤ)) (e μ) (deg μ) (he μ) ℤ[T;T⁻¹] q
      (IntegrableModule.vector_mem_weightSpace C μ)
    rwa [Finsupp.sum_zero_index, sub_zero] at h
  · have h := foldl_F_specVec G μ (fun i => (μ i : ℤ)) (fun _ => rfl) (e μ) (deg μ) (he μ)
      (hspan μ) ℤ[T;T⁻¹] q [] w
    rw [List.nil_append] at h
    refine Eq.trans (congrArg _ h) ?_
    show specVec G μ (e μ) ℤ[T;T⁻¹] q
      (IntegrableModule.RootForm.extremalVector C μ w.reverse) (low μ) = 1
    rw [← hlow μ]
    exact (congrFun (specVec_basis G μ (e μ) _ q (low μ)) (low μ)).trans (Pi.single_eq_same _ _)
  · refine hv (low μ) fun hf => hx ?_
    subst hf
    obtain ⟨ν, hmem, hwt, -⟩ := IntegrableModule.RootForm.prod_braidOp_extremalVector C μ hC
      (CartanDatum.IsLongestWord.reverse C hw).1
    have hν : deg μ (low μ) = ν := by
      by_contra hne
      rw [← hlow μ] at hmem
      have h := repr_eq_zero_of_mem_weightSpace G μ (e μ) (deg μ) (he μ) hmem hne
      have h1 := (DFunLike.congr_fun ((e μ).repr_self (low μ)) (low μ)).symm.trans h
      rw [Finsupp.single_eq_same] at h1
      exact one_ne_zero h1
    funext j
    rw [natCast_dualWeight C hw, neg_neg, basisWeight, hν, Pi.sub_apply, Finsupp.sum,
      Finset.sum_apply]
    refine Eq.trans ?_ ((hwt j).symm.trans
      (congrFun (IntegrableModule.RootForm.extremalWeight_eq_foldr C μ w.reverse) j))
    rw [Finsupp.sum]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [Pi.smul_apply, nsmul_eq_mul]
    rfl

/-- For every normalised Cartan datum of finite type and every reduced word of the longest
element there are data of the ribbon element of Snyder and Tingley with a colouring. -/
theorem exists_stData_colouring (hw : C.IsLongestWord w) :
    ∃ S : STData C hC hN w, Nonempty (Colouring C hC hN S.q w) := by
  obtain ⟨S⟩ := nonempty_stData C hC hN hw
  exact ⟨S, nonempty_colouring C hC hN hw S.q⟩

end FloerLinks.Webster
