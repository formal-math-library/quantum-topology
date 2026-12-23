import Canon.Lemmas.LieSuper.Duflo.TanDer
import Canon.Lemmas.LieSuper.Duflo.CampbellHausdorff
import Canon.Lemmas.KashiwaraVergne.TanExp

/-!
# Tangential automorphisms as coalgebra maps of `S(g × g)`

The exponential `tanAut g u = ∑ D_u ^ j / j!` of the coderivation `D_u = tanCoder g u` attached
to a pair `u` of Lie series is a map of coalgebras of `S(g × g)`.  Precomposition with it acts
on the values of noncommutative series at `X₀`, `X₁ : S(g × g) → U(g)` as the tangential
automorphism `KV.tanExp u`.
-/

namespace LieSuper

namespace Duflo

open UniversalEnveloping

open scoped TensorProduct

variable {k : Type*} [Field k] [CharZero k] {L : Type*} [AddCommGroup L] [Module k L]
  (g : LieSuperalgebraB k L)

/-- The coalgebra map `T_u = ∑ D_u ^ j / j!` of `S(g × g)` attached to a pair `u` of Lie
series: the exponential of the coderivation `D_u = tanCoder g u`, which lowers the degree. -/
noncomputable def tanAut (u : Fin 2 → KV.Ass k (Fin 2)) : Sym₂ g →ₗ[k] Sym₂ g :=
  expOf (ab (double g)) (ab_bracket (double g)) (tanCoder g u)

variable {g}

omit [CharZero k] in
/-- On an element with components in the degrees `≤ N` only, `T_u` is the finite sum of the
terms `D_u ^ j / j!` with `j ≤ N`. -/
theorem tanAut_apply (u : Fin 2 → KV.Ass k (Fin 2)) {c : Sym₂ g} {N : ℕ}
    (hc : ∀ n, N < n → degreeComp (ab (double g)) (ab_bracket (double g)) n c = 0) :
    tanAut g u c = ∑ j ∈ Finset.range (N + 1), (j.factorial : k)⁻¹ • (tanCoder g u ^ j) c :=
  expOf_apply (lowersDegree_tanCoder u) hc

/-- **Tangential automorphisms are coalgebra maps.**  For a pair `u` of Lie series and every
noncommutative series `Φ`, the value of `KV.tanExp u Φ` at `X₀`, `X₁` is the value of `Φ`
precomposed with `T_u`. -/
theorem ev_tanExp {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2))
    (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.tanExp u Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (genU g) Φ).ofConv ∘ₗ tanAut g u := by
  -- the two sides agree on every homogeneous component
  have key (n : ℕ) (c₀ : Sym₂ g) :
      (ev (ab (double g)) (ab_bracket (double g)) (genU g) (KV.tanExp u Φ)).ofConv
          (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀) =
        (ev (ab (double g)) (ab_bracket (double g)) (genU g) Φ).ofConv
          (tanAut g u (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀)) := by
    have hc : ∀ m, n < m → degreeComp (ab (double g)) (ab_bracket (double g)) m
        (degreeComp (ab (double g)) (ab_bracket (double g)) n c₀) = 0 := fun m hm => by
      rw [degreeComp_degreeComp, if_neg hm.ne']
    have he : KV.tanExp u Φ =
        KV.Ass.sum fun j => (j.factorial : k)⁻¹ • (KV.tupleDer u ^ j) Φ := rfl
    rw [tanAut_apply u hc, map_sum, ← piece_apply, he, piece_ev_sum, WithConv.ofConv_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [piece_apply, map_smul, WithConv.ofConv_smul, LinearMap.smul_apply, ev_tupleDer_pow hu,
      map_smul, LinearMap.comp_apply]
  ext c
  obtain ⟨N, hN⟩ := exists_degreeComp_eq_zero (ab (double g)) (ab_bracket (double g)) c
  have hsum := sum_degreeComp (ab (double g)) (ab_bracket (double g)) c hN
  rw [LinearMap.comp_apply]
  conv_lhs => rw [← hsum]
  conv_rhs => rw [← hsum]
  rw [map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun n _ => key n c

/-- The same for the values in any algebra `A` at the maps `ρ ∘ X₀`, `ρ ∘ X₁`, for an algebra
map `ρ : U(g) → A`, such as the adjoint representation in the endomorphisms of `g`. -/
theorem ev_algHom_tupleDer {A : Type*} [Ring A] [Algebra k A] (ρ : UniversalEnveloping g →ₐ[k] A)
    {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2)) (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (fun i => ρ.toLinearMap ∘ₗ genU g i)
        (KV.tupleDer u Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (fun i => ρ.toLinearMap ∘ₗ genU g i) Φ).ofConv ∘ₗ
        tanCoder g u := by
  rw [← algHom_comp_ev, ← algHom_comp_ev, ev_tupleDer hu, LinearMap.comp_assoc]

/-- The same for the tangential automorphism. -/
theorem ev_algHom_tanExp {A : Type*} [Ring A] [Algebra k A] (ρ : UniversalEnveloping g →ₐ[k] A)
    {u : Fin 2 → KV.Ass k (Fin 2)} (hu : ∀ i, u i ∈ KV.lie k (Fin 2)) (Φ : KV.Ass k (Fin 2)) :
    (ev (ab (double g)) (ab_bracket (double g)) (fun i => ρ.toLinearMap ∘ₗ genU g i)
        (KV.tanExp u Φ)).ofConv =
      (ev (ab (double g)) (ab_bracket (double g)) (fun i => ρ.toLinearMap ∘ₗ genU g i) Φ).ofConv ∘ₗ
        tanAut g u := by
  rw [← algHom_comp_ev, ← algHom_comp_ev, ev_tanExp hu, LinearMap.comp_assoc]

end Duflo

end LieSuper
