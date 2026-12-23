/-
The two readings of 2-dualizability agree on regular modules.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.MultifusionDualizable
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularTwoDualizable

/-!
# Regular modules in infinite chains of adjunctions

* `HigherFusion.exists_isTwoDualizable_iff_exists_adjunctionChain`: the regular left module of a
  tensor category is 2-dualizable exactly when it lies in an infinite chain of adjunctions whose
  units and counits lie in infinite chains.
-/

namespace HigherFusion

open CategoryTheory TensorCat

universe w

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]

/-- **Two readings of 2-dualizability.** Over an algebraically closed field of characteristic zero
the regular left module of a tensor category is 2-dualizable, in the sense of one adjoint on either
side whose units and counits have adjoints on both sides, exactly when it is part of an infinite
chain of adjunctions all of whose units and counits are parts of infinite chains. -/
theorem exists_isTwoDualizable_iff_exists_adjunctionChain (Ψ : TensorCatC k) :
    (∃ M : BimodCatC k (TensorCatC.vect k) Ψ, M.IsLeftRegular ∧ M.IsTwoDualizable) ↔
      ∃ M : BimodCatC k (TensorCatC.vect k) Ψ, M.IsLeftRegular ∧
        ∃ c : BimodCatC.AdjunctionChain M, c.HasAdjointChains := by
  refine ⟨fun ⟨M, hM, h⟩ => ?_, fun ⟨M, hM, c, hc⟩ => ⟨M, hM, c.isTwoDualizable hc⟩⟩
  have hΨ := isMultifusion_of_isTwoDualizable hM h
  let C : FinTensorCat.{w, w, w + 1} k :=
    { carrier := Ψ.carrier
      isFiniteAbelian := IsMultifusion.toIsFiniteAbelian
      tensor_bilinear := Ψ.tensor_bilinear
      rigid := hΨ.rigid }
  exact exists_isLeftRegular_adjunctionChain C (IsMultifusion.isSeparable_of_charZero k Ψ.carrier)

end HigherFusion
