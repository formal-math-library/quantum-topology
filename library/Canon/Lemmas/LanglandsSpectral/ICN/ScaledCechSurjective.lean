/-
Surjectivity of the Čech map of a bundle on two charts after twisting by a large pole.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Rows

/-!
# Poles of high order make the scaled Čech map surjective

On a two-chart curve with coordinate `t` on the first chart, allowing poles of order `j` along
`t = 0` replaces the scaling `g` of the Čech map of a bundle by `g / tʲ`. For `j` large the map is
surjective, and it stays surjective after every change of the parameters.

## Main results

* `LanglandsSpectral.exists_forall_surjective_scaledCech`: the order of pole.
* `LanglandsSpectral.surjective_scaledCech_of_hom`: change of parameters.
-/

noncomputable section

open Polynomial TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor overlapUnit)
open HopfAlgebra (AffineTorsor)

universe u

namespace LanglandsSpectral

attribute [local instance] AffineTorsor.rowsModule

variable {k H R R' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [CommRing R'] [Algebra k R'] {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H}

/-- For all large `j` the Čech map scaled by a unit `v` with `v tʲ = g` is surjective. -/
theorem exists_forall_surjective_scaledCech (T : TwoChartTorsor H C R) (g : C.Aˣ)
    (hc : FDComod.IsComatrix (k := k) c) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ v : C.Aˣ, (v : C.A) * C.i₀ C.t ^ j = g →
      Function.Surjective (T.scaledCech c v) := by
  obtain ⟨a, ψ, hψ, -, -⟩ := T.exists_scaledCech_model g hc
  obtain ⟨_, _, -, -, h₀⟩ := T.chart₀ hc
  choose N hN using fun i ↦ h₀.exists_zpow_mem
    ((T.shift c (overlapUnit C R g)).symm (ψ (Pi.single i 1)))
  refine ⟨Finset.univ.sup fun i ↦ (N i).toNat, fun j hj v hv ↦ ?_⟩
  have hunit : overlapUnit C R v * C.coord R ^ (j : ℤ) = overlapUnit C R g := Units.ext <| by
    simp [← hv, Algebra.TensorProduct.tmul_pow, TwoChartCurve.coord]
  have key : ∀ x, (T.shift c (C.coord R) ^ (j : ℤ)) x ∈ LinearMap.range (T.ι₀.rowsRestrict c) →
      T.shift c (overlapUnit C R g) x ∈ LinearMap.range (T.scaledCech c v) := fun x ⟨p, hp⟩ ↦
    ⟨(p, 0), by
      rw [← hunit, map_mul, map_zpow, LinearEquiv.mul_apply, ← hp]
      simp [TwoChartTorsor.scaledCech]⟩
  have hg : LinearMap.range (T.scaledCech c g) ≤ LinearMap.range (T.scaledCech c v) := by
    rw [TwoChartTorsor.scaledCech, LinearMap.range_coprod, sup_le_iff]
    constructor
    · rintro _ ⟨p, rfl⟩
      exact key _ (h₀.zpow_map_mem (Int.natCast_nonneg j) ⟨p, rfl⟩)
    · rintro _ ⟨p, rfl⟩
      exact ⟨(0, p), by simp [TwoChartTorsor.scaledCech]⟩
  have hw : LinearMap.range ψ ≤ LinearMap.range (T.scaledCech c v) := by
    rintro _ ⟨w, rfl⟩
    rw [pi_eq_sum_univ' w, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [← (T.shift c (overlapUnit C R g)).apply_symm_apply (ψ (Pi.single i 1))]
    refine key _ (hN i j ?_)
    have : (N i).toNat ≤ j := le_trans (Finset.le_sup (f := fun i ↦ (N i).toNat)
      (Finset.mem_univ i)) hj
    omega
  rw [← LinearMap.range_eq_top, eq_top_iff, ← LinearMap.range_eq_top.2 hψ,
    LinearMap.range_coprod]
  exact sup_le hg hw

/-- Surjectivity of the scaled Čech map is stable under change of parameters. -/
theorem surjective_scaledCech_of_hom [Algebra R R'] [IsScalarTower k R R']
    {T : TwoChartTorsor H C R} {T' : TwoChartTorsor H C R'} {g : C.Aˣ}
    (h : TwoChartTorsor.Hom (IsScalarTower.toAlgHom k R R') T T')
    (hc : FDComod.IsComatrix (k := k) c) (hs : Function.Surjective (T.scaledCech c g)) :
    Function.Surjective (T'.scaledCech c g) := fun y ↦ by
  have hψ : Function.Surjective ((T.scaledCech c g).coprod (0 : (Fin 0 → R) →ₗ[R] T.P.rows c)) :=
    fun z ↦ (hs z).elim fun x hx ↦ ⟨(x, 0), by simp [hx]⟩
  obtain ⟨x, hx⟩ := h.surjective_scaledCech_coprod hc hψ y
  refine ⟨x.1, ?_⟩
  rwa [LinearMap.coprod_apply, Subsingleton.elim x.2 0, map_zero, add_zero] at hx

end LanglandsSpectral

end
