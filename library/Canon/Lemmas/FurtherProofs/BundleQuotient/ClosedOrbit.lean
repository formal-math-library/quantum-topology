/-
Closed orbits of frames of bundles.
-/
import Canon.Lemmas.FurtherProofs.BundleQuotient.ColumnSpace
import Canon.Lemmas.FurtherProofs.BundleQuotient.InfinitesimalAutomorphisms
import Canon.Lemmas.FurtherProofs.BundleQuotient.MapsSpecialize
import Canon.Lemmas.FurtherProofs.BundleQuotient.MaximalRank
import Canon.Lemmas.FurtherProofs.BundleQuotient.SectionBound
import Canon.Lemmas.FurtherProofs.BundleQuotient.Translates

/-!
# Closed orbits of frames

The group of invertible matrices in blocks acts on the universal family of bundles with a frame.  A
bundle at a limit of the orbit of a member has at least as many maps from every summand of the
member as the member itself.  If all spaces of sections of the member that are as large as their
rank allows come from summands, then the two are isomorphic as vector bundles.  The endomorphisms
that are orthogonal to the Lie algebra of the structure group are not fewer at the limit either, so
there are not more infinitesimal automorphisms, and the limit lies in the orbit.

## Main results

* `BundleQuotient.Setting.IsUniversal.isClosedOrbit`
-/

noncomputable section

open Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)
open ShortProofs.GoodLocus (IsClosedOrbit)

universe u

namespace BundleQuotient.Setting.IsUniversal

variable {k H B L : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {C : TwoChartCurve k} {D : Setting C H}
  {l : Fin (D.r * D.e) → Fin D.r → k} [CommRing B] [Algebra k B] [CommRing L] [HopfAlgebra k L]
  [IsDomain L] [Algebra.FiniteType k L] {V : TwoChartTorsor H C B}
  {v : Fin D.a → V.P₀.rows D.c × V.P₁.rows D.c} {g : Fin D.a → Fin D.a → L}
  {P : RightComodule k L B} {hP : P.IsAlgebraCoaction} {x : B →ₐ[k] k} {T : TwoChartTorsor H C k}

/-- **The orbit of a member is closed** if its spaces of sections that are as large as their rank
allows are images of projections that come from endomorphisms of the bundle. -/
theorem isClosedOrbit (hV : D.IsUniversal l V v) (hg : IsBlockLinear k D.frameBlock g)
    (hact : D.IsFrameAction V v g hP)
    (ht : (FDComod.ofMatrix D.c D.isComatrix).traceForm.Nondegenerate)
    (h : TwoChartTorsor.Hom x V T) {F : Type u} [Field F] [Algebra k F]
    {φ : k ⊗[k] C.A₀ →ₐ[k] F} (hφ : Function.Injective φ)
    (hT : ∀ G₀ G₁, T.IsGram D.σ (h.mapPair ∘ v) G₀ G₁ → ∀ S : Submodule k (Fin D.a → k),
      finrank F (Submodule.span F (columnMap φ G₀ '' S)) * D.e ≤ finrank k S →
        ∃ p : Module.End k (Fin D.a → k), IsIdempotentElem p ∧ LinearMap.range p = S ∧
          ∃ Q : Module.End F (Fin D.a → F), ∀ u, Q (columnMap φ G₀ u) = columnMap φ G₀ (p u)) :
    IsClosedOrbit hP x := by
  intro z hz
  have hlim : hP.IsOrbitLimit x z := fun b hb ↦ by
    obtain ⟨b, rfl⟩ := (Algebra.TensorProduct.lid k B).symm.surjective b
    have h1 : ShortProofs.GoodLocus.orbitMap hP x b = 0 := by
      rw [Algebra.TensorProduct.lid_symm_apply, hP.orbitMap_tmul, ← Algebra.TensorProduct.one_def,
        one_mul] at hb
      exact (congrArg (Algebra.TensorProduct.lid k L) hb).trans (map_zero _)
    simpa using hz b h1
  obtain ⟨T', ⟨h'⟩⟩ := V.exists_hom z
  obtain ⟨G₀, G₁, hG⟩ := V.exists_isGram D.isSelfPairing v
  have hw := hV.isThetaFrame
  have h3 := BundleQuotient.finrank_compatibleMaps_le (e := D.e) (K := F)
    (φ := columnMap φ (G₀.map (Algebra.TensorProduct.map x (AlgHom.id k C.A₀))))
    (φ' := columnMap φ (G₀.map (Algebra.TensorProduct.map z (AlgHom.id k C.A₀)))) ?_
    ((hw.map h).finrank_le (hG.map h) hφ) ((hw.map h').finrank_le (hG.map h') hφ)
    (hT _ _ (hG.map h)) fun p _ ↦ hact.finrank_compatibleMaps_le hw hg hlim hG hφ p
  · have h4 := hV.finrank_lieStabilizer_add_le (x := z) h' hg hact ht hG hφ
    have h5 := hV.finrank_compatibleMaps_le (x := x) h hg hact ht hG hφ
    have h6 := hact.finrank_orthogonalMaps_le hw hg hlim h h'
    obtain ⟨s, hs⟩ := hlim.exists_translate (by omega)
    exact ⟨⟨s⟩, hs.symm.trans (hP.translate_eq x s)⟩
  · rw [finrank_fin_fun]
    refine le_trans (Nat.mul_le_mul_right _ ?_) D.a_eq_mul.ge
    have h4 := Matrix.finrank_columnSpace_le (g := (G₀.map (Algebra.TensorProduct.map x
      (AlgHom.id k C.A₀))).map φ) (n := D.n) fun f f' ↦ by
        have h5 := HopfAlgebra.AffineTorsor.det_gram_submatrix_eq_zero (hG.map h).1 f f'
        rw [Matrix.submatrix_map, ← AlgHom.mapMatrix_apply, ← AlgHom.map_det, h5, map_zero]
    refine le_trans (Submodule.finrank_mono (Submodule.span_le.2 ?_)) h4
    rintro _ ⟨u, rfl⟩
    rw [columnMap, Fintype.linearCombination_apply]
    refine sum_mem fun j _ ↦ ?_
    rw [← algebraMap_smul F (u j)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end BundleQuotient.Setting.IsUniversal
