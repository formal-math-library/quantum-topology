import Canon.Lemmas.FurtherNotions.Proofs.ModuliAlgebra.InternalEnd

/-!
# The ring of the moduli algebra and the distinguished object

The factorisation homology of the surface of genus `g` with one disk removed has a distinguished
object.  The product of the ring of the moduli algebra is the product of the internal endomorphisms
of this object.

## Main results

* `FurtherNotions.ModuliAlgebra.exists_equiv_internalEnd`: the two products agree.
-/

open CategoryTheory MonoidalCategory MonObj TensorProduct PrTensor QuantumGroup ChainFactorization

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The product of an algebra in `Rep_q(G)`, on its space. -/
def spaceMul (A : Mon (LocallyFiniteLusztigRep G ℂ q)) :
    A.X.obj.V ⊗[ℂ] A.X.obj.V →ₗ[ℂ] A.X.obj.V :=
  (μ[A.X]).hom.1

/-- Isomorphic algebras in `Rep_q(G)` have isomorphic spaces with the same product. -/
theorem exists_equiv_spaceMul {A B : Mon (LocallyFiniteLusztigRep G ℂ q)} (f : A ≅ B) :
    ∃ e : A.X.obj.V ≃ₗ[ℂ] B.X.obj.V, ∀ a b, e (spaceMul A (a ⊗ₜ b)) = spaceMul B (e a ⊗ₜ e b) :=
  ⟨.ofLinearMap f.hom.hom.hom.1 f.inv.hom.hom.1
    (LinearMap.ext fun x => congrArg (fun k : B ⟶ B => k.hom.hom.1 x) f.inv_hom_id)
    (LinearMap.ext fun x => congrArg (fun k : A ⟶ A => k.hom.hom.1 x) f.hom_inv_id),
    fun a b => congrArg (fun k : A.X ⊗ A.X ⟶ B.X => k.hom.1 (a ⊗ₜ b)) (IsMonHom.mul_hom f.hom.hom)⟩

/-- `ChainFactorization.moduliAlgebra.ring D g` has the product of the internal endomorphisms of the
distinguished object `O` of the factorisation homology of the surface of genus `g` with one disk
removed: acting on `O` has a right adjoint, so its algebra of internal endomorphisms is defined, and
a linear isomorphism from the moduli algebra to the space of this algebra carries one product to the
other. -/
theorem exists_equiv_internalEnd {D : RibbonDatum G ℂ q} {g : ℕ} {M : Pr.{0, 0, 1} ℂ}
    [MonoidalRightAction (repPr G q).carrier M.carrier] {O : M.carrier}
    (h : IsSurfaceModule D g M O) :
    ∃ _ : (MonoidalRightAction.actionLeft (repPr G q).carrier O).IsLeftAdjoint,
      ∀ A : Mon (LocallyFiniteLusztigRep G ℂ q), Nonempty (A ≅ MonoidalRightAction.internalEnd O) →
        ∃ e : moduliAlgebra D g ≃ₗ[ℂ] A.X.obj.V,
          ∀ a b, e ((moduliAlgebra.ring D g).mul a b) = spaceMul A (e a ⊗ₜ e b) := by
  obtain ⟨hO, ⟨f⟩⟩ := nonempty_iso_internalEnd h
  refine ⟨hO, fun A ⟨k⟩ => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_spaceMul (A := Mon.mk (moduliObject D g)) (B := A) (k ≪≫ f).symm
  exact ⟨toRep D g ≪≫ₗ e, fun a b => (congrArg e (repMul_tmul D g a b).symm).trans (he _ _)⟩

end FurtherNotions.ModuliAlgebra

end
