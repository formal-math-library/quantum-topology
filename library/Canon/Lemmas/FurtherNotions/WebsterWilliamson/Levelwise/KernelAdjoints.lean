import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.ClosedComplement
import Mathlib.CategoryTheory.Adjunction.Restrict

/-!
# Adjoints between full subcategories and for closed complements

An adjoint of the restriction of a functor to full subcategories is the restriction of the adjoint,
if the adjoint restricts. The sections with support in a closed complement are a subobject, and the
restriction to it is a quotient.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_rightAdjoint_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_leftAdjoint_iso`: the restrictions of adjoints.
* `FurtherNotions.WebsterWilliamson.mono_counit_kernelι`,
  `FurtherNotions.WebsterWilliamson.epi_unit_kernelι`: the subobject and the quotient.
-/

open CategoryTheory Functor Limits WebsterWilliamson
open _root_.StatementNotions.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

section Restrict

variable {A₀ A B₀ B : Type*} [Category* A₀] [Category* A] [Category* B₀] [Category* B]
  {i : A₀ ⥤ A} {j : B₀ ⥤ B} [i.Full] [i.Faithful] [j.Full] [j.Faithful] {G : A ⥤ B} {G₀ : A₀ ⥤ B₀}
  (e : i ⋙ G ≅ G₀ ⋙ j)
include e

/-- The right adjoint of the restriction of a functor to full subcategories is the restriction of
the right adjoint. -/
theorem nonempty_rightAdjoint_iso [G.IsLeftAdjoint] [G₀.IsLeftAdjoint]
    (h : ∀ X, i.essImage ((j ⋙ G.rightAdjoint).obj X)) :
    Nonempty (G₀.rightAdjoint ⋙ i ≅ j ⋙ G.rightAdjoint) :=
  let c : essImage.liftFunctor _ i h ⋙ i ≅ j ⋙ G.rightAdjoint := essImage.liftFunctorCompIso ..
  ⟨isoWhiskerRight ((Adjunction.ofIsLeftAdjoint G₀).rightAdjointUniq
    ((Adjunction.ofIsLeftAdjoint G).restrictFullyFaithful (.ofFullyFaithful i) (.ofFullyFaithful j)
      e c.symm)) i ≪≫ c⟩

/-- The left adjoint of the restriction of a functor to full subcategories is the restriction of the
left adjoint. -/
theorem nonempty_leftAdjoint_iso [G.IsRightAdjoint] [G₀.IsRightAdjoint]
    (h : ∀ X, i.essImage ((j ⋙ G.leftAdjoint).obj X)) :
    Nonempty (G₀.leftAdjoint ⋙ i ≅ j ⋙ G.leftAdjoint) :=
  let c : essImage.liftFunctor _ i h ⋙ i ≅ j ⋙ G.leftAdjoint := essImage.liftFunctorCompIso ..
  ⟨isoWhiskerRight ((Adjunction.ofIsRightAdjoint G₀).leftAdjointUniq
    ((Adjunction.ofIsRightAdjoint G).restrictFullyFaithful (.ofFullyFaithful j) (.ofFullyFaithful i)
      c.symm e)) i ≪≫ c⟩

end Restrict

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {L : A ⥤ B} [L.Additive]
  [PreservesFiniteColimits L]

/-- The restriction of an object to a closed complement is a quotient. -/
theorem epi_unit_kernelι [L.IsRightAdjoint] (X : A) :
    Epi ((Adjunction.ofIsRightAdjoint L.kernel.ι).unit.app X) := by
  have := (Adjunction.ofIsRightAdjoint L).left_adjoint_additive
  let adj := complementAdjunction (.ofIsRightAdjoint L)
  have h : adj.unit.app X = (cokernel.π (Adjunction.ofIsRightAdjoint L).counit).app X :=
    Category.comp_id _
  have : Epi (adj.unit.app X) := by
    rw [h]
    exact epi_of_isColimit_cofork (isColimitCokernelApp _ X)
  rw [← Adjunction.unit_leftAdjointUniq_hom_app adj]
  exact epi_comp' this inferInstance

variable [PreservesFiniteLimits L]

/-- The sections with support in a closed complement are a subobject. -/
theorem mono_counit_kernelι [L.IsLeftAdjoint] (X : A) :
    Mono ((Adjunction.ofIsLeftAdjoint L.kernel.ι).counit.app X) := by
  have := (Adjunction.ofIsLeftAdjoint L).right_adjoint_additive
  let adj := supportAdjunction (.ofIsLeftAdjoint L)
  have h : adj.counit.app X = (kernel.ι (Adjunction.ofIsLeftAdjoint L).unit).app X :=
    Category.id_comp _
  have : Mono (adj.counit.app X) := by
    rw [h]
    exact mono_of_isLimit_fork (isLimitKernelApp _ X)
  rw [← Adjunction.rightAdjointUniq_hom_app_counit _ adj]
  infer_instance

end FurtherNotions.WebsterWilliamson
