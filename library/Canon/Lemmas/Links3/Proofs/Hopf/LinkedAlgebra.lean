/-
The universal realisation of a linking against the algebra of Andruskiewitsch and Schneider.
-/
import Canon.Lemmas.Links3.Hopf.LinkedAlgebra
import Canon.Lemmas.Links3.Proofs.Hopf.LinkingParameters

/-!
# The algebra of a linking

A linking of a datum of finite Cartan type has a universal algebra, in which the relations of the
linking hold.  It is an algebra `U(D, λ)`, with the same generators, and every algebra `U(D, λ)` is
the universal algebra of a linking.

## Main results

* `Published3.Links.LinkedAlgebraEquiv.exists_parameters`
* `Published3.Links.LinkedAlgebraEquiv.exists_linking`
-/

noncomputable section

namespace Published3.Links.LinkedAlgebraEquiv

open GarsideBaxter.FiniteGeneration Published3.Links.CartanTypeDatum CartanTypeDatum.LinkedAlgebra

universe u v w

variable {k : Type u} {Γ : Type v} {I : Type w} [Field k] [CommGroup Γ] [Fintype I] [LinearOrder I]
  {D : Pointed.Datum k Γ I} (T : Pointed.CartanTypeDatum D.braiding)

/-- A linking with the realisations that belong to linking parameters `P` has the universal algebra
`U(D, P)`. -/
theorem exists_algEquiv {S : Pointed.Linking D} (P : (ofPointed T).LinkingParameters)
    (h : ∀ {A : Type max u v w} [Ring A] [Algebra k A] {K : Γ →* A} {x : I → A},
      S.IsRealisation (Nat.card I) K x ↔
        (LinkingParameters.linking T P).IsRealisation (Nat.card I) K x) :
    ∃ e : S.LinkedAlgebra (Nat.card I) ≃ₐ[k] (ofPointed T).LinkedAlgebra P,
      (∀ μ, e (S.group _ μ) = ofGroup P μ) ∧ ∀ i, e (S.gen _ i) = x P i := by
  have h₁ : S.IsRealisation (Nat.card I) (ofGroup P) (x P) := by
    refine h.2 ((LinkingParameters.isRealisation_linking_iff T P).2
      ⟨ofGroup_mul_x, ?_, fun i j => linking⟩)
    rintro _ ⟨i, j, hij, hc, rfl⟩
    simpa [map_iteratedQCommutator] using serre (l := P) hij hc
  have h₂ := (LinkingParameters.isRealisation_linking_iff T P).1 (h.1 (S.isRealisation _))
  let g : (ofPointed T).LinkedAlgebra P →ₐ[k] S.LinkedAlgebra (Nat.card I) :=
    lift (S.gen _) (S.group _) h₂.1
      (fun i j hij hc => by
        simpa [map_iteratedQCommutator] using h₂.2.1 _ ⟨i, j, hij, hc, rfl⟩) h₂.2.2
  refine ⟨AlgEquiv.ofAlgHom h₁.toHom g ?_ ?_, h₁.toHom_group, h₁.toHom_gen⟩
  · exact hom_ext
      (fun i => (congrArg h₁.toHom (lift_x ..)).trans (h₁.toHom_gen i))
      fun μ => (congrArg h₁.toHom (lift_ofGroup ..)).trans (h₁.toHom_group μ)
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext (Sum.rec (fun μ => ?_)
      fun i => ?_)))
    · exact (congrArg g (h₁.toHom_group μ)).trans (lift_ofGroup ..)
    · exact (congrArg g (h₁.toHom_gen i)).trans (lift_x ..)

/-- **The algebra of a linking** of the proofs is an algebra `U(D, λ)`, with the same generators. -/
theorem exists_parameters (lam : I → I → k) (hlam : ∀ i j, lam i j ≠ 0 → D.χ i * D.χ j = 1) :
    ∃ (P : (ofPointed T).LinkingParameters)
      (e : (T.linking lam hlam).LinkedAlgebra (Nat.card I) ≃ₐ[k] (ofPointed T).LinkedAlgebra P),
      (∀ μ, e ((T.linking lam hlam).group _ μ) = ofGroup P μ) ∧
        ∀ i, e ((T.linking lam hlam).gen _ i) = x P i := by
  obtain ⟨P, hP⟩ := LinkingParameters.exists_isRealisation_iff T (T.linking lam hlam) rfl rfl
  exact ⟨P, exists_algEquiv T P hP⟩

/-- **Every algebra `U(D, λ)`** is the algebra of a linking of the proofs. -/
theorem exists_linking (P : (ofPointed T).LinkingParameters) :
    ∃ (lam : I → I → k) (hlam : ∀ i j, lam i j ≠ 0 → D.χ i * D.χ j = 1)
      (e : (T.linking lam hlam).LinkedAlgebra (Nat.card I) ≃ₐ[k] (ofPointed T).LinkedAlgebra P),
      (∀ μ, e ((T.linking lam hlam).group _ μ) = ofGroup P μ) ∧
        ∀ i, e ((T.linking lam hlam).gen _ i) = x P i :=
  ⟨_, _, exists_algEquiv T P Iff.rfl⟩

end Published3.Links.LinkedAlgebraEquiv
