/-
The adjoint torsion of a hyperbolic manifold with one cusp.
-/
import Canon.KnotResurgence.OneLoopTorsion.Proofs.Identity
import Canon.Lemmas.Torsion.Unique

/-!
# The adjoint torsion is one number up to sign

Porti's torsion of a hyperbolic manifold with one cusp, with respect to a curve on the cusp, is a
nonzero complex number that is defined up to sign. The library says which numbers are adjoint
torsions (`TriangulationB.IsAdjointTorsion`). They are this number and its opposite.

## Main results

* `TriangulationB.IsAdjointTorsion.neg`: the opposite of an adjoint torsion is an adjoint torsion.
* `SpineCalculus.OneLoop.exists_isAdjointTorsion_iff`: the adjoint torsions of a hyperbolic manifold
  with one cusp are a nonzero number and its opposite.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace TriangulationB.IsAdjointTorsion

variable {X : Type*} [TopologicalSpace X] {x₀ : X}
  {ρ : FundamentalGroup X x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {n : ℕ}
  {A : Fin n → Set X} {μ : Fin n → C(Circle, X)} {τ : ℂ}

/-- **The opposite of an adjoint torsion is an adjoint torsion.** Two vectors in the basis of the
chains of degree zero change places. -/
theorem neg (h : IsAdjointTorsion ρ A μ τ) : IsAdjointTorsion ρ A μ (-τ) := by
  obtain ⟨T, γ, N, e, b, u, m, v, c, ε, z₁, z₂, h1, h2, h3, h4, h5, rfl⟩ := h
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨w⟩ := T.nonempty_fin_numVertices
  let s : T.Simplex 0 := ⟨{w}, T.complex.singleton_mem w, Finset.card_singleton w⟩
  let σ : Equiv.Perm (Fin (N 0)) := Equiv.swap (e 0 (s, 0)) (e 0 (s, 1))
  have hσ : σ.sign = -1 := Equiv.Perm.sign_swap fun h => by simpa using (e 0).injective h
  let e' : ∀ k, T.Simplex k × Fin 3 ≃ Fin (N k) := Function.update e 0 ((e 0).trans σ)
  have he : e' 0 = (e 0).trans σ := Function.update_self ..
  have hdet : (T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e' 0).det
      (T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e 0) = -1 := by
    have h : ⇑(T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e 0) =
        T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e' 0 ∘ σ :=
      funext fun j => (Module.Basis.reindex_apply (Pi.basisFun ℂ _) (e 0) j).trans <|
        (congrArg (Pi.basisFun ℂ (T.Simplex 0 × Fin 3)) (by
          rw [he, Equiv.symm_trans_apply, Equiv.symm_apply_apply])).trans
            (Module.Basis.reindex_apply (Pi.basisFun ℂ _) (e' 0) (σ j)).symm
    rw [h, AlternatingMap.map_perm, Module.Basis.det_self, hσ]
    simp
  refine ⟨T, γ, N, e', b, u, m, v, c, ε, z₁, z₂, h1, h2, h3, h4, h5, ?_⟩
  rw [Torsion.torsion_chain_basis_change _ (T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e)
    (T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e') b T.numVertices
    (T.eq_zero_of_numVertices_lt e), Finset.prod_eq_single 0 (fun k _ hk => ?_) fun h0 => ?_, hdet]
  · simp
  · have h : T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e' k =
        T.twistedBasis (Hyperbolic.adjointPSL.comp ρ) γ e k :=
      congrArg (fun f => (Pi.basisFun ℂ (T.Simplex k × Fin 3)).reindex f)
        (Function.update_of_ne hk ..)
    rw [h, Module.Basis.det_self, one_zpow]
  · exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h0

end TriangulationB.IsAdjointTorsion

namespace SpineCalculus.OneLoop

variable {M : Type} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- **The adjoint torsion of a hyperbolic manifold with one cusp is a nonzero number, defined up to
sign.** The manifold is complete of finite volume and has an ideal triangulation whose shapes give
its holonomy. The number belongs to an essential simple closed curve on the cusp torus. -/
theorem exists_isAdjointTorsion_iff (hT : T.IsOneCusped)
    (S : Hyperbolic.CompleteStructure ↥(⋃ h, T.cuspTorus h)ᶜ) (hvol : S.volume < ⊤)
    (x₀ : ↥(⋃ h, T.cuspTorus h)ᶜ)
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hρ : S.IsHolonomy (ρ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ x₀)))
    {μ : C(Circle, M)} (hμ : Function.Injective μ) (hμT : ∀ θ, ∃ h, μ θ ∈ T.cuspTorus h)
    (hess : ¬∃ b, μ.HomotopicWith (ContinuousMap.const Circle b)
      fun l => ∀ θ, ∃ h, l θ ∈ T.cuspTorus h)
    {L : T.CuspLoop} (hL : L.Represents μ)
    {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) (hdev : T.HasDevelopingHolonomy z ρ) :
    ∃ τ : ℂ, τ ≠ 0 ∧ ∀ τ', TriangulationB.IsAdjointTorsion ρ
      (fun _ : Fin 1 => ⋃ h, T.cuspTorus h) (fun _ => μ) τ' ↔ τ' = τ ∨ τ' = -τ := by
  classical
  let e : T.Tet ≃ T.Edge :=
    Fintype.equivOfCardEq (isTorusCusped_of_isOneCusped hT).1.card_edge_eq_card_tet.symm
  let r : Fin 1 ↪ T.Tet :=
    ⟨fun _ => (Quot.out (T.homeo.symm x₀)).1, Function.injective_of_subsingleton _⟩
  obtain ⟨⟨f, hf⟩, ⟨τ, hτ⟩, h⟩ := oneLoop_oneCusped hT S hvol x₀ hρ hμ hμT hess hL hz hdev e r
  obtain ⟨h0, -, heq⟩ := h f hf
  refine ⟨τ, fun h1 => h0 ?_, fun τ' => ⟨fun h' => ?_, ?_⟩⟩
  · simpa [h1] using heq τ hτ
  · rcases heq τ hτ with h1 | h1 <;> rcases heq τ' h' with h2 | h2 <;> rw [h1] at h2
    · exact .inl h2.symm
    · exact .inr (by rw [h2, neg_neg])
    · exact .inr h2.symm
    · exact .inl (neg_injective h2.symm)
  · rintro (rfl | rfl)
    exacts [hτ, hτ.neg]

end SpineCalculus.OneLoop

end
