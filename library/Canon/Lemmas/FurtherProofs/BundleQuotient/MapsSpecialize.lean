/-
Semicontinuity of the maps of bundles along the limits of an orbit of frames.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.GeneralizedInverse
import Canon.Lemmas.FurtherProofs.BundleQuotient.CompatibleMaps
import Canon.Lemmas.FurtherProofs.BundleQuotient.FrameAction
import Canon.Lemmas.FurtherProofs.BundleQuotient.OrbitDimension
import Canon.Lemmas.FurtherProofs.BundleQuotient.OrthogonalMaps

/-!
# Maps of bundles at the limits of an orbit

Let `z` be a limit of the orbit of `x` under changes of the frame.  Over the function field of the
group the members of the orbit become isomorphic to the bundle at `x`, so spaces of maps that are
given by linear equations are not smaller at `z` than at `x`.

## Main results

* `BundleQuotient.Setting.IsFrameAction.finrank_compatibleMaps_le`: maps of the bundle at `x`.
* `BundleQuotient.Setting.IsFrameAction.finrank_orthogonalMaps_le`: endomorphisms orthogonal to the
  Lie algebra.
-/

open Module TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace RightComodule.IsAlgebraCoaction

/-- Functions that vanish on an orbit vanish at its limits. -/
theorem IsOrbitLimit.apply_eq_zero {k H B : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [CommRing B] [Algebra k B] {P : RightComodule k H B} {hP : P.IsAlgebraCoaction}
    {x z : B →ₐ[k] k} (h : hP.IsOrbitLimit x z) {b : B} (hb : hP.orbitHom x b = 0) : z b = 0 :=
  (P.counit_orbitForm z.toLinearMap b).symm.trans
    ((congrArg _ (h.orbitHom_eq_zero hb)).trans (map_zero _))

end RightComodule.IsAlgebraCoaction

namespace BundleQuotient

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}
  {D : Setting C H} {l : Fin (D.r * D.e) → Fin D.r → k} {B : Type u} [CommRing B]
  [Algebra k B] {V : TwoChartTorsor H C B} {v : Fin D.a → V.P₀.rows D.c × V.P₁.rows D.c}
  {L : Type u} [CommRing L] [HopfAlgebra k L] {g : Fin D.a → Fin D.a → L} {P : RightComodule k L B}
  {hP : P.IsAlgebraCoaction} {x z : B →ₐ[k] k} {T T' : TwoChartTorsor H C k}
  (h : TwoChartTorsor.Hom x V T) (h' : TwoChartTorsor.Hom z V T')

/-- **The frame at the generic point of an orbit.** -/
theorem Setting.IsFrameAction.exists_generic (hv : D.IsFrameAction V v g hP)
    (h : TwoChartTorsor.Hom x V T) (E : Type u) [Field E] [Algebra k E] [Algebra L E]
    [IsScalarTower k L E] : ∃ (T' : TwoChartTorsor H C E)
      (f : TwoChartTorsor.Hom (Algebra.ofId k E) T T')
      (h' : TwoChartTorsor.Hom ((IsScalarTower.toAlgHom k L E).comp (hP.orbitHom x)) V T'),
      ∀ j, ∑ i, T'.baseSMul D.c (algebraMap L E (g i j)) (f.mapPair (h.mapPair (v i))) =
        h'.mapPair (v j) := by
  obtain ⟨T', ⟨f⟩⟩ := T.exists_hom (Algebra.ofId k E)
  obtain ⟨h', hh'⟩ := hv E _ (IsScalarTower.toAlgHom k L E) T' (f.comp h)
  have h1 : (Algebra.TensorProduct.lift ((Algebra.ofId k E).comp x) (IsScalarTower.toAlgHom k L E)
      fun _ _ ↦ Commute.all _ _).comp hP.algHom =
        (IsScalarTower.toAlgHom k L E).comp (hP.orbitHom x) := by
    rw [RightComodule.IsAlgebraCoaction.orbitHom, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
    congr 1
    ext <;> simp [← Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_apply]
  refine ⟨T', f, ?_⟩
  rw [← h1]
  exact ⟨h', fun j ↦ (hh' j).symm⟩

/-- **Maps of the bundle at a point into the members of its orbit are semicontinuous.** -/
theorem Setting.IsFrameAction.finrank_compatibleMaps_le [IsDomain L] (hV : D.IsThetaFrame l V v)
    (hg : IsBlockLinear k D.frameBlock g) (hact : D.IsFrameAction V v g hP)
    (hz : hP.IsOrbitLimit x z) {G₀ G₁} (hG : V.IsGram D.σ v G₀ G₁) {F : Type u} [Field F]
    [Algebra k F] {φ : k ⊗[k] C.A₀ →ₐ[k] F} (hφ : Function.Injective φ)
    (p : Module.End k (Fin D.a → k)) :
    finrank k (compatibleMaps F
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀))))
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀)))) p) ≤
    finrank k (compatibleMaps F
      (columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀))))
      (columnMap φ (G₀.map (Algebra.TensorProduct.map z (AlgHom.id k C.A₀)))) p) := by
  obtain ⟨T, ⟨h⟩⟩ := V.exists_hom x
  obtain ⟨T', f, h', hh'⟩ := hact.exists_generic h (FractionRing L)
  have hx := hV.map h
  obtain ⟨K, hK⟩ := Matrix.exists_mul_mul_eq_self_of_minors _ D.n
    (AffineTorsor.span_det_gram_eq_top (hG.map h).1 D.isComatrix
      (TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hx.surjective_cech hx.isFrame).1)
    (AffineTorsor.det_gram_submatrix_eq_zero (hG.map h).1)
  obtain ⟨Γ, hΓ⟩ := hg.isUnit (IsScalarTower.toAlgHom k L (FractionRing L))
  have hψ := ((hG.map h').unique (((hG.map h).map f).mul_mul
    (M := Matrix.of fun i j ↦ IsScalarTower.toAlgHom k L (FractionRing L) (g i j)) hh')).1
  rw [← hΓ] at hψ
  exact finrank_compatibleMaps_le_of_map (fun r hr ↦ hz.apply_eq_zero
    (IsFractionRing.injective L (FractionRing L) (hr.trans (map_zero _).symm))) hK hψ hφ p

/-- **The endomorphisms orthogonal to the Lie algebra are semicontinuous along an orbit.** -/
theorem Setting.IsFrameAction.finrank_orthogonalMaps_le [IsDomain L] (hV : D.IsThetaFrame l V v)
    (hg : IsBlockLinear k D.frameBlock g) (hact : D.IsFrameAction V v g hP)
    (hz : hP.IsOrbitLimit x z) (h : TwoChartTorsor.Hom x V T) (h' : TwoChartTorsor.Hom z V T') :
    finrank k (orthogonalMaps T.P₀ fun j ↦ (h.mapPair (v j)).1) ≤
      finrank k (orthogonalMaps T'.P₀ fun j ↦ (h'.mapPair (v j)).1) := by
  obtain ⟨T'', f, e, he⟩ := hact.exists_generic h (FractionRing L)
  obtain ⟨Γ, hΓ⟩ := hg.isUnit (IsScalarTower.toAlgHom k L (FractionRing L))
  refine finrank_orthogonalMaps_le_of_hom (fun r hr ↦ hz.apply_eq_zero
    (IsFractionRing.injective L (FractionRing L) (hr.trans (map_zero _).symm))) e.hom₀ h'.hom₀
      f.hom₀ D.isComatrix
      (TwoChartTorsor.isGenerating_of_isFrame D.isComatrix hV.surjective_cech hV.isFrame).1
      (Γ := Γ) fun j ↦ ?_
  rw [hΓ]
  exact (Prod.fst_sum ..).symm.trans (congrArg Prod.fst (he j))

end BundleQuotient
