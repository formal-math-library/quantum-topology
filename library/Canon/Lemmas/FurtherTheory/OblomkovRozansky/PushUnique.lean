import Canon.Lemmas.FurtherTheory.OblomkovRozansky.PushAdjunction
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The derived quotient as an adjoint

The derived quotient by one copy of the Borel subgroup, pushed forward along a projection, is the
right adjoint of the pullback, and this determines it up to isomorphism.

## Main results

* `FurtherTheory.nonempty_iso_push_iff`: the right adjoints of the pullback.
* `FurtherTheory.nonempty_iso_pushHomotopy_iff`: the same on the homotopy categories.
-/

noncomputable section

open CategoryTheory MatrixFactorization

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}
  {S' : BorelSpace G R₀ n (ℓ + 1)} {S : BorelSpace G R₀ n ℓ}

/-- **The derived quotient is the right adjoint of the pullback.**  A functor is isomorphic to the
derived quotient along a projection exactly when it is right adjoint to the pullback. -/
theorem nonempty_iso_push_iff (P : BorelSpace.Projection S' S) (F : S.Point → ℂ)
    (Q : MixedFactorization S' (fun z => F (P.toMorphism.toFun z)) ⥤ MixedFactorization S F) :
    Nonempty (Q ≅ P.push) ↔ Nonempty (P.toMorphism.pullback ⊣ Q) :=
  ⟨fun ⟨e⟩ => ⟨(pullbackPushAdjunction P F).ofNatIsoRight e.symm⟩,
    fun ⟨a⟩ => ⟨a.rightAdjointUniq (pullbackPushAdjunction P F)⟩⟩

/-- **On the homotopy categories** the derived quotient is again the right adjoint of the pullback,
and the only one up to isomorphism. -/
theorem nonempty_iso_pushHomotopy_iff (P : BorelSpace.Projection S' S) (F : S.Point → ℂ)
    (Q : LargeHomotopyCategory S' (fun z => F (P.toMorphism.toFun z)) true false ⥤
      LargeHomotopyCategory S F true false) :
    Nonempty (Q ≅ P.pushHomotopy) ↔ Nonempty (P.toMorphism.pullbackHomotopy ⊣ Q) :=
  ⟨fun ⟨e⟩ => ⟨(pullbackHomotopyPushAdjunction P F).ofNatIsoRight e.symm⟩,
    fun ⟨a⟩ => ⟨a.rightAdjointUniq (pullbackHomotopyPushAdjunction P F)⟩⟩

end FurtherTheory

end
