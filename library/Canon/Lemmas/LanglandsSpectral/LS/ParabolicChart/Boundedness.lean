import Canon.Lemmas.LanglandsSpectral.LS.FamilyFrames
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.Descend

/-!
# Bundles of a closed subgroup with connection are bounded

As families of torsors of a closed subgroup descend to parameters of finite type, its bundles
with connection over fields have frames at one twist.

## Main results

* `LanglandsSpectral.OrbitChart.exists_forall_localSystem_frame`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open Function
open ClassicalLanglands ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open HopfAlgebra (IsSelfPairing)

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H' : Type u} [CommRing H'] [HopfAlgebra k H']
  [Algebra.FinitePresentation k H'] {π : H →ₐc[k] H'}

/-- **Bundles of a closed subgroup with connection over all fields have frames at one twist.** -/
theorem OrbitChart.exists_forall_localSystem_frame (O : OrbitChart π) (C : TwoChartCover X.hom)
    (hπ : Function.Surjective π) {n : ℕ} {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)}
    (hσ : IsSelfPairing c σ) (hc : FDComod.IsComatrix (k := k) c)
    (hdet : (Matrix.of c).det = 1) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    ∃ (m : ℤ) (a : ℕ), ∀ (L : CommAlgCat.{u} k)
      (E : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op L))), E.ConnectionAlongFst → IsField L →
      ∃ (T : TwoChartTorsor H' C.toTwoChartCurve L) (M : Model T)
        (_ : (⟨(Spec (.of L)).asOver (Spec (.of k)), E⟩ :
          Bun X ((Spec (.of H')).asOver (Spec (.of k)))) ⟶ M.obj)
        (w : Fin a → (T.P₀.rows fun i j ↦ π (c i j)) × T.P₁.rows fun i j ↦ π (c i j)),
        Surjective (T.cech (fun i j ↦ π (c i j)) (m - 1)) ∧
          T.IsFrame (fun i j ↦ π (c i j)) m w := by
  refine exists_forall_localSystem_frame_of_descend C (isComatrix_comp π hc) ?_
    fun L _ _ T ↦ O.exists_descend hπ hσ hc hμ htop T
  rw [show (Matrix.of fun i j ↦ π (c i j)) = (π : H →ₐ[k] H').mapMatrix (Matrix.of c) from rfl,
    ← AlgHom.map_det, hdet, map_one]

end LanglandsSpectral
