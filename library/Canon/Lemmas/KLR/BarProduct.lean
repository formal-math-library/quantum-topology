import Canon.Lemmas.KLR.FlipJuxtaposition
import Canon.Lemmas.KLR.GrothendieckRing

/-!
# Duality and induction for the algebras `R(ν)`

The duality `P ↦ Hom(P, R(ν))^ψ` of finitely generated graded projective modules commutes with
induction along `ι_{ν,ν'} : R(ν) ⊗ R(ν') → R(ν + ν')`: on the Grothendieck groups,
`(x y)^* = x^* y^*` for the product `KLRAlgebra.K0.ind` (`KLRAlgebra.K0.dualHom_ind`). On
matrices this is the identity `ψ(ι_{ν,ν'}(a ⊗ b)) = ι_{ν,ν'}(ψ(a) ⊗ ψ(b))`. The general statement
for a product of Grothendieck groups of graded rings is `KTheory.GradedK0.dualHom_extProd`.
-/

universe u u' u'' v w w' w''

namespace KTheory.GradedK0

open IdemModule

variable {B : Type u'} [Ring B] {σ' : Type w'} [SetLike σ' B] [AddSubgroupClass σ' B]
  {ℬ : ℤ → σ'} [GradedRing ℬ]
variable {B' : Type u''} [Ring B'] {σ'' : Type w''} [SetLike σ'' B'] [AddSubgroupClass σ'' B']
  {ℬ' : ℤ → σ''} [GradedRing ℬ']
variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- The dualities of three graded rings commute with a product of their Grothendieck groups
when the anti-multiplicative maps commute with the biadditive map:
`ψ (j a b) = j (ψ₁ a) (ψ₂ b)`. -/
theorem dualHom_extProd (j : B →+ B' →+ A)
    (hj : ∀ a a' b b', j (a * a') (b * b') = j a b * j a' b')
    (hdeg : ∀ (m n : ℤ) (a : B) (b : B'), a ∈ ℬ m → b ∈ ℬ' n → j a b ∈ 𝒜 (m + n))
    (ψ : A →+ A) (hψ : ∀ a b, ψ (a * b) = ψ b * ψ a)
    (hψd : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ψ a ∈ 𝒜 m)
    (ψ₁ : B →+ B) (hψ₁ : ∀ a b, ψ₁ (a * b) = ψ₁ b * ψ₁ a)
    (hψ₁d : ∀ (m : ℤ) (a : B), a ∈ ℬ m → ψ₁ a ∈ ℬ m)
    (ψ₂ : B' →+ B') (hψ₂ : ∀ a b, ψ₂ (a * b) = ψ₂ b * ψ₂ a)
    (hψ₂d : ∀ (m : ℤ) (a : B'), a ∈ ℬ' m → ψ₂ a ∈ ℬ' m)
    (h : ∀ a b, ψ (j a b) = j (ψ₁ a) (ψ₂ b)) (x : GradedK0 ℬ) (y : GradedK0 ℬ') :
    dualHom ψ hψ hψd (extProd j hj hdeg x y) =
      extProd j hj hdeg (dualHom ψ₁ hψ₁ hψ₁d x) (dualHom ψ₂ hψ₂ hψ₂d y) := by
  have key : (extProd j hj hdeg).compr₂ (dualHom ψ hψ hψd) =
      ((extProd j hj hdeg).comp (dualHom ψ₁ hψ₁ hψ₁d)).compl₂ (dualHom ψ₂ hψ₂ hψ₂d) := by
    refine hom_ext_ofIdem fun n P => hom_ext_ofIdem fun n' P' => ?_
    simp only [AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply]
    rw [extProd_ofIdem, dualHom_ofIdem, dualHom_ofIdem, dualHom_ofIdem, extProd_ofIdem]
    refine congrArg ofIdem (Datum.ext' ?_ ?_)
    · funext x
      simp only [Datum.dual, Datum.kron, prodShift, Pi.neg_apply]
      ring
    · ext x y
      simp only [Datum.dual, Datum.kron, dual_apply, kron_apply, h]
  exact DFunLike.congr_fun (DFunLike.congr_fun key x) y

end KTheory.GradedK0

namespace KLRAlgebra

open KTheory.GradedK0

variable {I : Type u} {k : Type v} [CommRing k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The duality `P ↦ Hom(P, R(ν))^ψ` commutes with the product induced by induction: the dual
of `Ind (M ⊠ N)` is induced from the duals of `M` and `N`. -/
theorem K0.dualHom_ind (hc : ∀ i j, c i j = c j i) {ν ν' : Multiset I} (x : K₀ c Q ν)
    (y : K₀ c Q ν') :
    dualHom (𝒜 := grading c Q (ν + ν')) (psi Q (ν + ν')).toAddMonoidHom (psi_mul Q)
        (fun _ _ hx => psi_mem_grading Q c hc hx) (K0.ind c Q ν ν' x y) =
      K0.ind c Q ν ν'
        (dualHom (𝒜 := grading c Q ν) (psi Q ν).toAddMonoidHom (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc hx) x)
        (dualHom (𝒜 := grading c Q ν') (psi Q ν').toAddMonoidHom (psi_mul Q)
          (fun _ _ hx => psi_mem_grading Q c hc hx) y) := by
  rw [K0.ind_eq_extProd]
  exact dualHom_extProd (juxtHom Q ν ν') (juxtHom_mul Q ν ν') (juxtHom_mem_grading c Q ν ν')
    _ _ _ _ _ _ _ _ _ (fun a b => psi_juxt Q a b) x y

end KLRAlgebra
