import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FamilyKernels
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFamily

/-!
# Products of nets

The product of two networks of families is the network of the composite families, and unitary
changes of bundles that carry these to a third family do not change the operator. So two nets of
selected curves multiply to the net of their union once their families at the roots are carried
to those of the union.

## Main results

* `LatticeConjectures.networkOperator_eq_of_intertwines`.
* `LatticeConjectures.networkOperator_mul_eq_of_intertwines`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {Xr X₁ X₂ Yr Y₁ Y₂ : T.Obj}

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [Fintype E] [DecidableEq E] {Γ : CombinatorialMapB D V E F}
  {b : {dir : E → D // Γ.IsBranching dir}} (hΓ : Γ.IsTrivalent)
include hΓ

/-- **Intertwined families give one operator.** If unitary changes `g` of the bundles carry the
family at each root to another one, the networks of the families and their mirrors agree. -/
theorem networkOperator_eq_of_intertwines {X X' : E → T.Obj} {K : BundleKernels Γ b X}
    {K' : BundleKernels Γ b X'}
    (F : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r))))
    (F' : ∀ r, SplitFamily (X' (Γ.edge r)) (X' (Γ.edge (Γ.firstLeg b.1 r)))
      (X' (Γ.edge (Γ.secondLeg b.1 r))))
    (g : ∀ e, X e ⟶ X' e) (hg : ∀ e, g e ≫ adjointHom (g e) = 𝟙 (X e))
    (hg' : ∀ e, adjointHom (g e) ≫ g e = 𝟙 (X' e))
    (hK : ∀ r, Γ.IsRoot b.1 r →
      K r = if b.1 (Γ.edge r) = r then (F r).mirror.kernel else (F r).kernel)
    (hK' : ∀ r, Γ.IsRoot b.1 r →
      K' r = if b.1 (Γ.edge r) = r then (F' r).mirror.kernel else (F' r).kernel)
    (hF : ∀ r, Γ.IsRoot b.1 r → ∀ A B, g (Γ.edge r) ▷ (A ⊗ B) ≫ (F' r).app A B =
      (F r).app A B ≫
        ((g (Γ.edge (Γ.firstLeg b.1 r)) ▷ A) ⊗ₘ (g (Γ.edge (Γ.secondLeg b.1 r)) ▷ B))) :
    networkOperator Γ b X K = networkOperator Γ b X' K' := by
  classical
  rw [networkOperator_eq_sum_of_families hΓ (ι := fun _ => Unit) (W := fun e _ => X' e)
    (K' := fun _ => K') F (fun _ => F') (fun e _ => g e)
    (fun e => (Fintype.sum_unique _).trans (hg e)) hK (fun _ => hK') fun _ r hr A B => ?_]
  · exact Fintype.sum_unique _
  · rw [← hF r hr, ← comp_whiskerRight_assoc, hg', id_whiskerRight, Category.id_comp]

/-- **Two intertwined layers are one.** The product of the networks of two families is the network
of a third one to which unitary changes of the bundles carry the composite families. -/
theorem networkOperator_mul_eq_of_intertwines {X Y Z : E → T.Obj} {K₁ : BundleKernels Γ b X}
    {K₂ : BundleKernels Γ b Y} {K₃ : BundleKernels Γ b Z}
    (F₁ : ∀ r, SplitFamily (X (Γ.edge r)) (X (Γ.edge (Γ.firstLeg b.1 r)))
      (X (Γ.edge (Γ.secondLeg b.1 r))))
    (F₂ : ∀ r, SplitFamily (Y (Γ.edge r)) (Y (Γ.edge (Γ.firstLeg b.1 r)))
      (Y (Γ.edge (Γ.secondLeg b.1 r))))
    (F₃ : ∀ r, SplitFamily (Z (Γ.edge r)) (Z (Γ.edge (Γ.firstLeg b.1 r)))
      (Z (Γ.edge (Γ.secondLeg b.1 r))))
    (g : ∀ e, X e ⊗ Y e ⟶ Z e) (hg : ∀ e, g e ≫ adjointHom (g e) = 𝟙 (X e ⊗ Y e))
    (hg' : ∀ e, adjointHom (g e) ≫ g e = 𝟙 (Z e))
    (hK₁ : ∀ r, Γ.IsRoot b.1 r →
      K₁ r = if b.1 (Γ.edge r) = r then (F₁ r).mirror.kernel else (F₁ r).kernel)
    (hK₂ : ∀ r, Γ.IsRoot b.1 r →
      K₂ r = if b.1 (Γ.edge r) = r then (F₂ r).mirror.kernel else (F₂ r).kernel)
    (hK₃ : ∀ r, Γ.IsRoot b.1 r →
      K₃ r = if b.1 (Γ.edge r) = r then (F₃ r).mirror.kernel else (F₃ r).kernel)
    (hF : ∀ r, Γ.IsRoot b.1 r → ∀ A B, g (Γ.edge r) ▷ (A ⊗ B) ≫ (F₃ r).app A B =
      ((F₁ r).comp (F₂ r)).app A B ≫
        ((g (Γ.edge (Γ.firstLeg b.1 r)) ▷ A) ⊗ₘ (g (Γ.edge (Γ.secondLeg b.1 r)) ▷ B))) :
    networkOperator Γ b X K₁ * networkOperator Γ b Y K₂ = networkOperator Γ b Z K₃ := by
  rw [networkOperator_mul hΓ]
  refine networkOperator_eq_of_intertwines hΓ (fun r => (F₁ r).comp (F₂ r)) F₃ g hg hg'
    (fun r hr => ?_) hK₃ hF
  simp only [hK₁ r hr, hK₂ r hr]
  by_cases ho : b.1 (Γ.edge r) = r
  · simp only [ho, decide_true, if_true, SplitFamily.kernel_mirror_comp]
  · simp only [ho, decide_false, if_false, SplitFamily.kernel_comp]

namespace Modular

variable {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (lab : P → M) (B : T.Braiding)

omit [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] hΓ in
/-- The kernels of a net are those of its families and their mirrors. -/
theorem netKernels_eq_ite (r : D) :
    netKernels L act lab B b r = if b.1 (Γ.edge r) = r
      then (netFamily L act b.1 lab B r (decide (b.1 (Γ.edge r) = r))).mirror.kernel
      else (netFamily L act b.1 lab B r (decide (b.1 (Γ.edge r) = r))).kernel := by
  unfold netKernels
  split_ifs with h
  · rw [decide_eq_true h]
  · rw [decide_eq_false h]

end Modular

end LatticeConjectures
