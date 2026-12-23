/-
The finite-dimensional comodules of the quantized coordinate ring of `SL_n` form a tensor
category, for every parameter `q`.
-/
import Canon.Lemmas.Comodule.IsTensor
import Canon.Lemmas.QuantumMatrix.TransposeHom

/-!
# The tensor category of comodules of `O_q(SL_n)`

* `QuantumGroup.OqSL.isTensor`: over a field `k` and for every unit `q` of `k`, the category of
  finite-dimensional comodules of `O_q(SL_n)` is a tensor category over `k`: abelian, with
  finite-dimensional spaces of morphisms and objects of finite length, rigid, with bilinear
  tensor product, and with scalar endomorphisms of the unit object. No condition on `q` is
  needed; semisimplicity is a separate matter.
-/

universe u

namespace QuantumGroup

namespace OqSL

variable {k : Type u} [Field k]

/-- The category of finite-dimensional comodules of `O_q(SL_n)` over a field is a tensor
category, for every unit `q`. -/
theorem isTensor (q : kˣ) (n : ℕ) : TensorCat.IsTensor k (FDComod k (OqSL k q n).1) :=
  FDComod.isTensor_of_isCoopAntipode isCoopAntipode_skewAntipode

end OqSL

end QuantumGroup
