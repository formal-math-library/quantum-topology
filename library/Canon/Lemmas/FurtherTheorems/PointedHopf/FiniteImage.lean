import Canon.Lemmas.Hopf.FinitePrimitive
import Canon.Lemmas.FurtherTheorems.PointedHopf.Dimension

/-!
# Finite-dimensional images of `U(D, λ)`

Let the group elements `g_β ^ N_β` be trivial.  Then the powers of the root vectors of `U(D, λ)`
vanish in every finite-dimensional Hopf algebra, since they become primitive there by induction on
the height of the root.  So a finite-dimensional quotient of `U(D, λ)` is a quotient of
`u(D, λ, μ)`, and equal to it if the dimensions agree.

The coproduct of the quotient is read in the opposite order, as for quantum groups.

## Main statements

* `FurtherTheorems.PointedHopf.map_rootPower_eq_zero`: the powers of the root vectors.
* `FurtherTheorems.PointedHopf.exists_algEquiv`: the quotients of the dimension of `u(D, λ, μ)`.
-/

noncomputable section

open Coalgebra TensorProduct

namespace FurtherTheorems.PointedHopf

open LinkedHopfAlgebra

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] [IsAlgClosed k] [CharZero k]
  {D : FiniteCartanDatum θ Γ k} [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  {lam : D.LinkingParameters} {w : List (Fin θ)} (hw : D.IsLongestWord w)
  (h1 : ∀ r, D.powerGroup w r = 1) {H : Type*} [Ring H] [Bialgebra k H] [FiniteDimensional k H]
  {f : LinkedHopfAlgebra lam →ₐ[k] H}
  (hf : ∀ a, comul (R := k) (f a) =
    TensorProduct.comm k H H (Algebra.TensorProduct.map f f (comul a)))
include h3 h1 hf

/-- **The powers of the root vectors vanish** in a finite-dimensional Hopf algebra. -/
theorem map_rootPower_eq_zero (r : Fin w.length) : f (rootPower h3 lam hw r) = 0 := by
  obtain ⟨u, hu, -⟩ := existsUnique_isRootValue h3 lam hw (μ := 0) fun r h => (h rfl).elim
  induction hn : wordHeight D w r using Nat.strong_induction_on generalizing r with
  | _ m ih =>
  obtain ⟨t, ht, hΔ, -⟩ := hu r
  have h0 : ∀ p ∈ t.support, f (powerMonomial h3 lam hw p.2) = 0 := fun p hp => by
    obtain ⟨hb, hc, hsum⟩ := ht p hp
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hc
    rw [powerMonomial, map_list_prod, List.map_ofFn]
    refine List.prod_eq_zero (List.mem_ofFn.2 ⟨s, ?_⟩)
    rw [Function.comp_apply, map_pow, ih _ (hn ▸ wordHeight_lt hw hb hsum hs) s rfl, zero_pow hs]
  refine Bialgebra.eq_zero_of_primitive_of_mem (⊤ : Subalgebra k H) trivial ?_
  rw [hf, hΔ]
  simp only [map_add, map_finsuppSum, map_smul, Algebra.TensorProduct.map_tmul, map_one, h1,
    TensorProduct.comm_tmul]
  rw [Finsupp.sum, Finset.sum_eq_zero fun p hp => by rw [h0 p hp, zero_tmul, smul_zero], add_zero,
    add_comm]

/-- **The quotients of `U(D, λ)` with the dimension of `u(D, λ, μ)`** are isomorphic to it. -/
theorem exists_algEquiv [Finite Γ] (μ : D.RootParameters hw) (hsurj : Function.Surjective f)
    (hdim : Module.finrank k H = Nat.card Γ * ∏ r, D.rootOrder w r) :
    ∃ e : PointedHopfAlgebra h3 lam μ ≃ₐ[k] H,
      ∀ a, e (PointedHopfAlgebra.mk h3 lam μ a) = f a := by
  have hval : ∀ r, rootValue h3 lam μ r = 0 := fun r => by
    have hu : IsRootValue h3 lam hw μ.scalar (rootValue h3 lam μ) :=
      (existsUnique_isRootValue h3 lam hw μ.characterAt_pow).choose_spec.1
    have hμ : ∀ s, μ.scalar s = 0 := fun s => by_contra fun h => (μ.of_ne_zero s h).1 (h1 s)
    obtain ⟨t, ht, -, e⟩ := hu r
    rw [e, h1, map_one, sub_self, smul_zero, zero_add]
    refine Finset.sum_eq_zero fun p hp => ?_
    obtain ⟨s, hs⟩ := Function.ne_iff.1 (ht p hp).1
    have h0 : ∏ s, (-μ.scalar s) ^ p.1 s = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ s) (by rw [hμ, neg_zero, zero_pow hs])
    simp only [h0, neg_zero, mul_zero, zero_smul]
  have hker : ∀ a ∈ rootIdeal h3 lam μ, f a = 0 := fun a ha => by
    refine (TwoSidedIdeal.mem_ker f).1 (TwoSidedIdeal.span_le.2 ?_ (TwoSidedIdeal.mem_asIdeal.1 ha))
    rintro _ ⟨r, rfl⟩
    refine (TwoSidedIdeal.mem_ker f).2 ?_
    simp only [hval, map_zero, sub_zero]
    exact map_rootPower_eq_zero h3 hw h1 hf r
  let φ : PointedHopfAlgebra h3 lam μ →ₐ[k] H := Ideal.Quotient.liftₐ (rootIdeal h3 lam μ) f hker
  have hφ : Function.Surjective φ := fun y => by
    obtain ⟨a, rfl⟩ := hsurj y
    exact ⟨PointedHopfAlgebra.mk h3 lam μ a, rfl⟩
  have : Module.Finite k (PointedHopfAlgebra h3 lam μ) := by
    obtain ⟨-, -, -, b, -⟩ := PointedHopfAlgebra.exists_basis h3 lam μ
    exact .of_basis b
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
    ((PointedHopfAlgebra.finrank_eq h3 lam μ).trans hdim.symm)).2 hφ
  exact ⟨.ofBijective φ ⟨h, hφ⟩, fun a => rfl⟩

end FurtherTheorems.PointedHopf

end
