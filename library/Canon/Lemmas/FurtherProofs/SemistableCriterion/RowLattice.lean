/-
The lattices of a bundle associated with a torsor.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ExtendedCurve
import Canon.Lemmas.FurtherProofs.SemistableCriterion.GenericTorsor

/-!
# The lattices of an associated bundle

The bundle that a comatrix associates with a torsor on a two-chart curve over a field `K`, as a
space over the field of functions with a lattice at each place.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.Fibre`: the generic fibre.
* `ClassicalLanglands.BunG.TwoChartTorsor.lattice`: the lattices.
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H K F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field K] [Algebra k K]
  [Field F] [Algebra k F] [Algebra K F] [IsScalarTower k K F] {C : TwoChartCurve k}
  (T : TwoChartTorsor H C K) (ψ : K ⊗[k] C.A →ₐ[K] F) {n : ℕ} (c : Fin n → Fin n → H)

/-- The torsor over the field of functions. -/
def generic : AffineTorsor k H F :=
  T.P.baseChange (ψ.restrictScalars k)

/-- Restriction from the overlap to the field of functions. -/
def genericHom : AffineTorsor.Hom (ψ.restrictScalars k) T.P (T.generic ψ) :=
  T.P.baseChangeHom _

/-- Restriction from the first chart to the field of functions. -/
def genericHom₀ : AffineTorsor.Hom ((ψ.comp (C.res₀ K)).restrictScalars k) T.P₀ (T.generic ψ) :=
  (T.genericHom ψ).comp T.ι₀ fun _ ↦ rfl

/-- Restriction from the second chart to the field of functions. -/
def genericHom₁ : AffineTorsor.Hom ((ψ.comp (C.res₁ K)).restrictScalars k) T.P₁ (T.generic ψ) :=
  (T.genericHom ψ).comp T.ι₁ fun _ ↦ rfl

/-- The generic fibre of the bundle of a comatrix. -/
def Fibre : Type u :=
  (T.generic ψ).rows c

instance : AddCommGroup (T.Fibre ψ c) :=
  inferInstanceAs (AddCommGroup ((T.generic ψ).rows c))

instance : Module F (T.Fibre ψ c) :=
  inferInstanceAs (Module F ((T.generic ψ).rows c))

instance : Module K (T.Fibre ψ c) :=
  .compHom _ (algebraMap K F)

instance : IsScalarTower K F (T.Fibre ψ c) :=
  .of_algebraMap_smul fun _ _ ↦ rfl

/-- The sections over the overlap at the generic point. -/
def toFibre : T.P.rows c →+ T.Fibre ψ c :=
  (T.genericHom ψ).mapRows.toAddMonoidHom

/-- The sections over the first chart at the generic point. -/
def toFibre₀ : T.P₀.rows c →+ T.Fibre ψ c :=
  (T.genericHom₀ ψ).mapRows.toAddMonoidHom

/-- The sections over the second chart at the generic point. -/
def toFibre₁ : T.P₁.rows c →+ T.Fibre ψ c :=
  (T.genericHom₁ ψ).mapRows.toAddMonoidHom

open Classical in
/-- The lattices of the bundle of a comatrix. -/
def lattice (x : Place K F) : Submodule K (T.Fibre ψ c) :=
  if ψ (C.coord K) ∈ x.ring then generatedLattice (T.toFibre₀ ψ c) x
  else generatedLattice (T.toFibre₁ ψ c) x

variable {c}

/-- Restriction from the overlap is semilinear. -/
theorem toFibre_smul (b : K ⊗[k] C.A) (v : T.P.rows c) :
    T.toFibre ψ c (b • v) = ψ b • T.toFibre ψ c v :=
  (T.genericHom ψ).mapRows_smul b v

/-- Restriction from the first chart is semilinear. -/
theorem toFibre₀_smul (b : K ⊗[k] C.A₀) (v : T.P₀.rows c) :
    T.toFibre₀ ψ c (b • v) = ψ (C.res₀ K b) • T.toFibre₀ ψ c v :=
  (T.genericHom₀ ψ).mapRows_smul b v

/-- Restriction from the second chart is semilinear. -/
theorem toFibre₁_smul (b : K ⊗[k] C.A₁) (v : T.P₁.rows c) :
    T.toFibre₁ ψ c (b • v) = ψ (C.res₁ K b) • T.toFibre₁ ψ c v :=
  (T.genericHom₁ ψ).mapRows_smul b v

/-- Restriction from the first chart goes through the overlap. -/
theorem toFibre_mapRows₀ (v : T.P₀.rows c) :
    T.toFibre ψ c (T.ι₀.mapRows v) = T.toFibre₀ ψ c v :=
  rfl

/-- Restriction from the second chart goes through the overlap. -/
theorem toFibre_mapRows₁ (v : T.P₁.rows c) :
    T.toFibre ψ c (T.ι₁.mapRows v) = T.toFibre₁ ψ c v :=
  rfl

/-- The dimension of the generic fibre. -/
theorem finrank_fibre (hc : FDComod.IsComatrix (k := k) c) : finrank F (T.Fibre ψ c) = n :=
  (T.generic ψ).finrank_rows hc

/-- The generic fibre has finite dimension. -/
theorem finiteDimensional_fibre (hc : FDComod.IsComatrix (k := k) c) :
    FiniteDimensional F (T.Fibre ψ c) :=
  (T.generic ψ).isTorsor.finite_equivariantRows hc

end ClassicalLanglands.BunG.TwoChartTorsor
