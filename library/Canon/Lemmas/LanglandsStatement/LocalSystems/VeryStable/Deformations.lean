/-
The deformations of a torsor without infinitesimal automorphisms.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Main

/-!
# The deformations of a torsor without infinitesimal automorphisms

The first cohomology of the adjoint bundle of a torsor of a reductive group `G` on a curve of
genus `g` has dimension `(g - 1) dim G` when the torsor has no infinitesimal automorphisms.

* `ClassicalLanglands.BunG.TwoChartTorsor.finrank_quotient_cechBase`.
-/

open HopfAlgebra Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {C : TwoChartCurve k} {n : ℕ}
  {d : Fin n → Fin n → H} {b : Basis (Fin n) k (PointDerivation k H)} {T : TwoChartTorsor H C k}

/-- The dimension of a cokernel of the Čech map of the adjoint bundle, when the map is injective. -/
theorem finrank_eq_of_injective_cech (hH : HopfAlgebra.IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (h : ∀ x, T.cech (fun i l ↦ antipode k (d l i)) 0 x = 0 → x = 0)
    {M : Type u} [AddCommGroup M] [Module k M]
    {f : T.P.rows (fun i l ↦ antipode k (d l i)) →+ M} (hf : Function.Surjective f)
    (hs : ∀ r v, f (algebraMap k (k ⊗[k] C.A) r • v) = r • f v)
    (hker : ∀ v, f v = 0 ↔ ∃ x, T.cech (fun i l ↦ antipode k (d l i)) 0 x = v) :
    (finrank k M : ℤ) = ((finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔
      LinearMap.range C.i₁.toLinearMap)) : ℤ) - 1) * finrank k (PointDerivation k H) := by
  obtain rfl := SatakeTheory.CoarseFunctor.Lambda.coeff_adjointComodule_eq b hb
  have h1 := T.finrank_sections_sub_finrank_quotient_adjoint hH b
  let g : T.P.rows (fun i l ↦ antipode k (FDComod.coeff (adjointComodule k H) b l i)) →ₗ[k] M :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r v ↦ (congrArg f (algebraMap_smul (k ⊗[k] C.A) r v).symm).trans (hs r v) }
  have h2 : LinearMap.ker g = LinearMap.range (T.cech _ 0) := Submodule.ext hker
  dsimp only at h1
  rw [(Submodule.eq_bot_iff (T.sections _ 0)).2 h, finrank_bot, ← h2,
    (g.quotKerEquivOfSurjective hf).finrank_eq] at h1
  linear_combination -h1

attribute [local instance] AffineTorsor.rowsModule

/-- **Torsors without infinitesimal automorphisms have `(g - 1) dim G` deformations.** -/
theorem finrank_quotient_cechBase (hH : HopfAlgebra.IsReductive k H)
    (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)
    (h : LinearMap.ker (T.cechBase (fun i l ↦ antipode k (d l i)) 0) = ⊥) :
    (finrank k (T.P.rows (fun i l ↦ antipode k (d l i)) ⧸
      LinearMap.range (T.cechBase (fun i l ↦ antipode k (d l i)) 0)) : ℤ) =
        ((finrank k (C.A ⧸ (LinearMap.range C.i₀.toLinearMap ⊔
          LinearMap.range C.i₁.toLinearMap)) : ℤ) - 1) * finrank k (PointDerivation k H) :=
  finrank_eq_of_injective_cech (f := (Submodule.mkQ _).toAddMonoidHom) hH hb
    (fun x hx ↦ (Submodule.eq_bot_iff _).1 h x ((T.cechBase_apply x).trans hx))
    (Submodule.mkQ_surjective _) (fun _ _ ↦ rfl) fun v ↦
      (Submodule.Quotient.mk_eq_zero _).trans (exists_congr fun x ↦ by rw [cechBase_apply])

end ClassicalLanglands.BunG.TwoChartTorsor
