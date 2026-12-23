/-
Every complex semisimple Lie algebra has a simply connected compact group.
-/
import Canon.Lie.CompactForm
import Canon.Lemmas.Lie.CompactReal.FundamentalSum
import Canon.Lemmas.Lie.CompactReal.TorusLoop
import Canon.Lemmas.Lie.MatrixGroup.GeneratedByExp
import Canon.Lemmas.Lie.MatrixGroup.GeodesicLoop
import Canon.Lemmas.Lie.MatrixGroup.GroupLoop
import Canon.Lemmas.LieAlgebra.Classification.ExistsBasis

/-!
# Existence of simply connected compact forms

For a complex semisimple Lie algebra the compact real form generates, in the sum of the
fundamental representations, a compact connected group with that real form as Lie algebra.  It is
simply connected: a loop is homotopic to a one-parameter loop, which is conjugate into the
maximal torus, where it is null-homotopic as the highest weights are fundamental.

## Main results

* `LieAlgebra.IsKilling.exists_isSimplyConnectedCompactForm`
-/

open NormedSpace Module Topology Set
open scoped Matrix.Norms.L2Operator

namespace LieAlgebra.IsKilling

open Gauge

/-- **The compact form of a basis.**  For a basis of Chevalley generators of `g` with its compact
conjugation `τ` there are a group `G` of complex matrices and a map `φ` making `G` a simply
connected compact form of `g` whose Lie algebra is the image of the fixed points of `τ`. -/
theorem exists_isSimplyConnectedCompactForm_of_basis {ι L : Type*} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
    (b : LieAlgebra.Basis ι H) (τ : L →ₛₗ[starRingEnd ℂ] L) (hlie : ∀ x y, τ ⁅x, y⁆ = ⁅τ x, τ y⁆)
    (hinv : ∀ x, τ (τ x) = x) (hτh : ∀ i, τ (b.h i) = -b.h i) (hτe : ∀ i, τ (b.e i) = -b.f i)
    (hτf : ∀ i, τ (b.f i) = -b.e i) :
    ∃ (N : ℕ) (G : Submonoid (Matrix (Fin N) (Fin N) ℂ)) (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ),
      IsSimplyConnectedCompactForm G φ ∧ ∀ X, X ∈ lieAlgebra G ↔ ∃ x, τ x = x ∧ φ x = X := by
  obtain ⟨N, φ, A, w, hφ, hinj, hAc, hA1, hAexp, hAfin, hAlie, hw0, hw, hsep⟩ :=
    b.exists_fundamental_sum
  have hdef : ∀ x, x ≠ 0 → ∃ r : ℝ, 0 < r ∧ killingForm ℂ L x (τ x) = -(r : ℂ) := fun x hx =>
    b.killingForm_conjugation_eq_neg τ hlie hτh hτe hτf hinv hx
  obtain ⟨G, hGc, hGdet, hGpc, hGlie, hGconj⟩ :=
    exists_compact_group_of_conjugation τ hlie hinv hdef
      (fun D hD hc => LieAlgebra.Basis.exists_eq_ad_of_commutes τ hlie hinv D hD hc)
      φ hφ hinj A hAc hA1 (fun x _ => hAexp x) hAfin hAlie
  have hunit : ∀ g ∈ G, IsUnit g := fun g hg =>
    (Matrix.isUnit_iff_isUnit_det g).2 (by rw [hGdet g hg]; exact isUnit_one)
  have hGinv : ∀ g ∈ G, ∃ h ∈ G, g * h = 1 := fun g hg =>
    let ⟨h, hh, _, h2⟩ := exists_inv_mem_of_isCompact hunit hGc hg
    ⟨h, hh, h2⟩
  obtain ⟨c⟩ := SmallSteps.exists_chart G hGc.isClosed hGdet hGinv
  have : PathConnectedSpace G := isPathConnected_iff_pathConnectedSpace.1 hGpc
  have hK : ∀ x, τ x = x → φ x ∈ lieAlgebra G := fun x hx => (hGlie _).2 ⟨x, hx, rfl⟩
  have hlK : ∀ X ∈ c.lie, ∃ x, τ x = x ∧ φ x = X := fun X hX => (hGlie X).1 ((c.mem_lie X).1 hX)
  -- the invariant inner product
  obtain ⟨B, hBsymm, hB⟩ := LieAlgebra.Basis.exists_killingForm_extension hinj
  let q := LinearMap.toContinuousBilinearMap B
  have hinvq : ∀ X ∈ c.lie, ∀ Y ∈ c.lie, ∀ Z ∈ c.lie,
      q (X * Y - Y * X) Z = -q Y (X * Z - Z * X) := fun X hX Y hY Z hZ => by
    obtain ⟨x, -, rfl⟩ := hlK X hX
    obtain ⟨y, -, rfl⟩ := hlK Y hY
    obtain ⟨z, -, rfl⟩ := hlK Z hZ
    show B (φ x * φ y - φ y * φ x) (φ z) = -B (φ y) (φ x * φ z - φ z * φ x)
    rw [← hφ, ← hφ, hB, hB, ← lie_skew x y, map_neg, LinearMap.neg_apply,
      LieModule.traceForm_apply_lie_apply, Complex.neg_re]
  have hpos : ∀ X ∈ c.lie, X ≠ 0 → 0 < q X X := fun X hX hX0 => by
    obtain ⟨x, hx, rfl⟩ := hlK X hX
    obtain ⟨r, hr, hrB⟩ := hdef x fun h => hX0 (by rw [h, map_zero])
    rw [hx] at hrB
    show 0 < B (φ x) (φ x)
    rw [hB, hrB]
    simpa using hr
  have hloops : ∀ γ : Path (1 : G) 1, γ.Homotopic (Path.refl 1) := fun γ => by
    obtain ⟨X, hXl, hX1, δ, hδ, hγδ⟩ :=
      c.exists_exp_homotopic q hBsymm hinvq hGc hpos γ
    refine hγδ.trans ?_
    obtain ⟨x, hx, rfl⟩ := hlK X hXl
    obtain ⟨g, hg, x', hx'H, -, hgX⟩ :=
      b.exists_conj_mem_cartan hφ hK hinj hlie hτh hdef hGc hGdet hGconj hx
    refine homotopic_refl_of_hasNullLoop_conj hGdet c.adjugate_mem hg ?_ δ hδ
    rw [hgX]
    refine b.hasNullLoop_of_mem_cartan hφ hw hw0 hGdet c.adjugate_mem
      (b.hasNullLoop_coroot hφ hK hw hτh hτe hτf fun y _ => hsep _ (hAexp y)) hx'H ?_
    let u : (Matrix (Fin N) (Fin N) ℂ)ˣ := ⟨g, g.adjugate,
      by rw [Matrix.mul_adjugate, hGdet g hg, one_smul],
      by rw [Matrix.adjugate_mul, hGdet g hg, one_smul]⟩
    let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
    rw [← hgX, show g * φ x * g.adjugate = (u : Matrix (Fin N) (Fin N) ℂ) * φ x *
      ((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) from rfl,
      exp_units_conj, hX1, mul_one, Units.mul_inv]
  refine ⟨N, G, φ, ⟨hunit, hGc, simplyConnectedSpace_of_loops_one hGdet c.adjugate_mem hloops,
    hφ, hinj, le_antisymm ?_ (Submodule.span_le.2 fun X hX => ?_)⟩, hGlie⟩
  · rintro _ ⟨x, rfl⟩
    have hx : x = (2 : ℂ)⁻¹ • (x + τ x) + (-Complex.I / 2) • (Complex.I • (x - τ x)) := by
      rw [smul_smul, show -Complex.I / 2 * Complex.I = (2 : ℂ)⁻¹ by
        rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg, one_div]]
      module
    rw [hx, map_add, map_smul, map_smul]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (hK _ ?_)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (hK _ ?_)))
    · rw [map_add, hinv, add_comm]
    · rw [LinearMap.map_smulₛₗ, map_sub, hinv, Complex.conj_I]
      module
  · obtain ⟨x, -, rfl⟩ := (hGlie X).1 hX
    exact ⟨x, rfl⟩

/-- **Existence of simply connected compact forms.**  For a complex semisimple Lie algebra `g`
there are a group `G` of complex matrices and a map `φ` making `G` a simply connected compact
form of `g`. -/
theorem exists_isSimplyConnectedCompactForm (L : Type*) [LieRing L] [LieAlgebra ℂ L]
    [IsKilling ℂ L] [FiniteDimensional ℂ L] :
    ∃ (N : ℕ) (G : Submonoid (Matrix (Fin N) (Fin N) ℂ))
      (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ), IsSimplyConnectedCompactForm G φ := by
  classical
  obtain ⟨H, hH, b₀, b, -⟩ := exists_cartanSubalgebra_base_basis ℂ L
  obtain ⟨τ, hlie, hinv, hτh, hτe, hτf⟩ := b.exists_compactConjugation
  obtain ⟨N, G, φ, hG, -⟩ :=
    exists_isSimplyConnectedCompactForm_of_basis b τ hlie hinv hτh hτe hτf
  exact ⟨N, G, φ, hG⟩

end LieAlgebra.IsKilling
