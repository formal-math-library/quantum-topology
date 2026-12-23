/-
Semistable members are dense in smooth families of bundles.
-/
import Canon.ClassicalLanglands.AlgebraicStack
import Canon.Lemmas.FurtherProofs.BundleQuotient.StackFrames
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Semistable members are dense

If any two bundles over a curve are members of a family over a line and one bundle is semistable,
then the semistable members are dense in every smooth chart of the stack of bundles.

## Main results

* `AlgebraicGeometry.exists_specOver_mem`: rational points of open parts.
* `BundleQuotient.dense_hasSemistableAdjoint`: semistable members are dense.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Polynomial
open ClassicalLanglands
open ClassicalLanglands.BunG (TwoChartTorsor Model exists_model_hom nonempty_model)
open ClassicalLanglands.Picard (TwoChartCurve TwoChartCover)

/-- A nonempty open part of a scheme over an algebraically closed field has a rational point. -/
theorem AlgebraicGeometry.exists_specOver_mem {k : Type u} [Field k] [IsAlgClosed k]
    (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom] {V : Z.left.Opens}
    (hV : (V : Set Z.left).Nonempty) :
    ∃ j : (Spec (.of k)).asOver (Spec (.of k)) ⟶ Z, j.left (IsLocalRing.closedPoint k) ∈ V := by
  have : JacobsonSpace Z.left := LocallyOfFiniteType.jacobsonSpace (Y := Spec (.of k)) Z.hom
  obtain ⟨v, hv, hv'⟩ := nonempty_inter_closedPoints hV V.isOpen.isLocallyClosed
  exact ⟨Over.homMk (pointOfClosedPoint Z.hom v hv')
    ((pointOfClosedPoint_comp Z.hom v hv').trans (Spec.map_id _).symm),
    (pointOfClosedPoint_apply Z.hom v hv' _).symm ▸ hv⟩

namespace BundleQuotient

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom} {D : Setting C.toTwoChartCurve H}

/-- **Semistable members are dense** in smooth charts, if any two bundles lie on a line. -/
theorem dense_hasSemistableAdjoint (hD : D.DetectsSemistable)
    (hline : ∀ T T' : TwoChartTorsor H C.toTwoChartCurve k,
      ∃ F : TwoChartTorsor H C.toTwoChartCurve k[X],
        Nonempty (TwoChartTorsor.Hom (aeval (0 : k)) F T) ∧
          Nonempty (TwoChartTorsor.Hom (aeval (1 : k)) F T'))
    {T₀ : TwoChartTorsor H C.toTwoChartCurve k} {l₀ w₀} (h₀ : D.IsThetaFrame l₀ T₀ w₀)
    {y : Bun X ((Spec (.of H)).asOver (Spec (.of k)))} (hy : Bun.toBase.IsSchematicAt @Smooth y)
    [LocallyOfFiniteType y.base.hom] {U : y.base.left.Opens}
    (hU : ∀ {z} (f : z ⟶ y), Bun.HasSemistableAdjoint z ↔ f.base.left ⁻¹ᵁ U = ⊤) :
    Dense (U : Set y.base.left) := by
  refine dense_iff_inter_open.2 fun V hV hV' ↦ ?_
  lift V to y.base.left.Opens using hV
  obtain ⟨j, hj⟩ := exists_specOver_mem y.base hV'
  obtain ⟨T, M, u, rfl⟩ := exists_model_hom C y j
  obtain ⟨F, ⟨f₀⟩, ⟨f₁⟩⟩ := hline T T₀
  obtain ⟨N⟩ := nonempty_model F
  obtain ⟨M₀⟩ := nonempty_model T₀
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hy N.obj
  obtain ⟨W, hW⟩ := Setting.exists_opens hD N.obj
  have h₁ : (W : Set N.obj.base.left).Nonempty := by
    have h := (hW (N.map M₀ f₁)).1 (Setting.hasSemistableAdjoint_of_isThetaFrame hD M₀ h₀)
    exact ⟨_, h.ge (Set.mem_univ (IsLocalRing.closedPoint k))⟩
  have h₂ : (ψ.base.left '' (φ.base.left ⁻¹ᵁ V)).Nonempty := by
    let w := hc.lift (BinaryFan.mk u (N.map M f₀))
    have hw : w ≫ φ = u := hc.fac _ ⟨.left⟩
    have hw' : (w ≫ φ).base.left (IsLocalRing.closedPoint k) ∈ V := hw.symm ▸ hj
    exact ⟨_, w.base.left (IsLocalRing.closedPoint k), hw', rfl⟩
  have hψ : Smooth ψ.base.left := hψ
  have : PreirreducibleSpace N.obj.base.left :=
    inferInstanceAs (PreirreducibleSpace (PrimeSpectrum k[X]))
  obtain ⟨_, ⟨q, hq, rfl⟩, hq'⟩ := nonempty_preirreducible_inter
    (ψ.base.left.isOpenMap _ (φ.base.left ⁻¹ᵁ V).isOpen) W.isOpen h₂ h₁
  refine ⟨φ.base.left q, hq, ?_⟩
  obtain ⟨K, _, _, b, s, rfl⟩ := c.base.exists_geometricPoint q
  obtain ⟨g, rfl⟩ := Spec.map_surjective b
  let : Algebra k K := g.hom.toAlgebra
  obtain ⟨T', M', v, rfl⟩ := exists_model_hom C c (R := K) s
  refine ((hU (v ≫ φ)).1 ((hW (v ≫ ψ)).2 (top_unique fun p _ ↦ ?_))).ge
    (Set.mem_univ (IsLocalRing.closedPoint K))
  rw [Subsingleton.elim (α := Spec (.of K)) p (IsLocalRing.closedPoint K)]
  exact hq'

end BundleQuotient
