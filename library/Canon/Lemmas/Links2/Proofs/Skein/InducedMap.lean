import Canon.Bridge.Proofs.Skein.LinkClassMap
import Canon.Lemmas.Links2.Proofs.Skein.StackingProduct
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlaneTransport
import Canon.Published2.SkeinAlgebraMap

/-!
# Homomorphisms of skein algebras induced by embeddings of surfaces

An orientation-preserving embedding of surfaces sends a framed link of the thickened surface to its
image, and so induces a homomorphism of skein algebras. The comparison of the skein algebras of the
proofs with the official ones carries the one homomorphism to the other.

## Main results

* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_inducedMap`: for all oriented surfaces.
* `Published2.Links.SkeinAlgebra.kauffmanBracketEquiv_regionAlgHom`: for the regions of the plane
  and the maps of the plane that carry the one into the other.
-/

open Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinAlgebra

open Skein.OtherBridge SkeinBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SecondCountableTopology F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
  [SecondCountableTopology F']
  {o : Canon.ManifoldOrientation I F} {o' : Canon.ManifoldOrientation I' F'}
  (hF : Module.finrank ℝ E = 2) (hF' : Module.finrank ℝ E' = 2)
  (R : Type*) [CommRing R] (A : Rˣ)

omit [T2Space F] [T2Space F'] [SecondCountableTopology F] [SecondCountableTopology F'] in
/-- A map that preserves orientation in the sense of the proofs does so officially. -/
theorem preserves_ofOther {f : F → F'}
    (ho : Canon.IsOrientationPreserving o o' f) :
    (Manifold.Orientation.ofOther o).Preserves (Manifold.Orientation.ofOther o') f :=
  (Manifold.Orientation.preserves_toOther_iff _ _ _).1 ho

/-- **The homomorphisms induced by an embedding of surfaces agree**, for all oriented surfaces with
or without boundary and corners. -/
theorem kauffmanBracketEquiv_inducedMap {f : F → F'} (hf : ContMDiff I I' ∞ f) (hinj : Injective f)
    (ho : Canon.IsOrientationPreserving o o' f) (x : Canon.SkeinAlgebra o R A) :
    kauffmanBracketEquiv o' hF' R A (Canon.SkeinAlgebra.inducedMap R A hf hinj ho x) =
      Published2.SkeinAlgebra.map hf hinj (preserves_ofOther ho) R A
        (kauffmanBracketEquiv o hF R A x) := by
  have ho' := preserves_ofOther ho
  let e : Canon.SkeinAlgebra o R A ≃ₐ[R] Skein.SkeinAlgebra (Manifold.Orientation.ofOther o) R A :=
    algebraEquiv (Manifold.Orientation.ofOther o) hF R A
  let e' : Canon.SkeinAlgebra o' R A ≃ₐ[R]
      Skein.SkeinAlgebra (Manifold.Orientation.ofOther o') R A :=
    algebraEquiv (Manifold.Orientation.ofOther o') hF' R A
  let φ := Published2.SkeinAlgebra.map hf hinj ho' R A
  show e' (Canon.SkeinAlgebra.inducedMap R A hf hinj ho x) = φ (e x)
  induction x using Canon.SkeinAlgebra.induction_on with
  | h0 => simp only [map_zero]
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hmk r K =>
  simp only [map_smul]
  congr 1
  obtain ⟨L, hL, h⟩ := exists_mk_eq (Manifold.Orientation.ofOther o) R A K
  obtain ⟨U, hU⟩ := Quotient.exists_rep (thickeningClass L)
  have h' : Canon.SkeinAlgebra.mk o R A K = Canon.SkeinAlgebra.mk o R A L := h
  have h1 : e (Canon.SkeinAlgebra.mk o R A L) =
      Skein.SkeinModule.mk (Skein.thickenedOrientation (Manifold.Orientation.ofOther o)) R A U :=
    algebraEquiv_mk (Manifold.Orientation.ofOther o) hF R A hL hU.symm
  rw [h', h1, Canon.SkeinAlgebra.inducedMap_mk]
  refine (algebraEquiv_mk (Manifold.Orientation.ofOther o') hF' R A (U := U.map (Prod.map f id))
    (isInterior_map _ _ (Canon.Skein.isOrientationPreserving_thicken hf ho) _ hL) ?_).trans
    (Skein.SkeinModule.map_prodMap_id_mk hf hinj ho' U).symm
  have hi : ∀ p : F × ℝ, Injective (mfderiv (I.prod 𝓘(ℝ)) (I'.prod 𝓘(ℝ)) (Prod.map f id) p) :=
    ((Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (Skein.preserves_prodMap_id_of_contMDiff hf ho')).injective_mfderiv
  rw [← linkClass_map (Skein.contMDiff_prodMap_id hf) (hinj.prodMap injective_id)
    (Skein.preserves_prodMap_id_of_contMDiff hf ho') hi (isInterior_map contMDiff_fromThickening
      fromThickening_injective
      (isOrientationPreserving_fromThickening (Manifold.Orientation.ofOther o))
      injective_mfderiv_fromThickening hL) hU.symm]
  have hc := (contMDiff_fromThickening (I := I') (F := F')).comp (Canon.Skein.contMDiff_thicken hf)
  have hci := (fromThickening_injective (F := F')).comp (hinj.prodMap injective_id)
  have hcd := Canon.injective_mfderiv_comp (contMDiff_fromThickening (I := I') (F := F'))
    (Canon.Skein.contMDiff_thicken hf) injective_mfderiv_fromThickening
    (Canon.Skein.isOrientationPreserving_thicken hf ho).injective_mfderiv
  exact congrArg linkClass ((L.map_map (hgf := hc) (hgfinj := hci) (hgfimm := hcd)).trans
    (L.map_map (f := fromThickening) (g := Prod.map f id) (hf := contMDiff_fromThickening)
      (hinj := fromThickening_injective) (himm := injective_mfderiv_fromThickening)
      (hg := Skein.contMDiff_prodMap_id hf) (hginj := hinj.prodMap injective_id) (hgimm := hi)
      (hgf := hc) (hgfinj := hci) (hgfimm := hcd)).symm)

section Region

open Canon.BHMVPlanar Canon.Skein.Torus

variable {k l : ℝ × ℝ → ℝ × ℝ} {m n : ℕ}

/-- **Skein algebras of planar regions.** The homomorphism that a map of the plane induces between
the skein algebras of two planar regions is the official one of the embedding of the regions. -/
theorem kauffmanBracketEquiv_regionAlgHom (hk : ContDiff ℝ ∞ k) (hlk : LeftInverse l k)
    (hko : Canon.IsOrientationPreserving planeManifoldOrientation planeManifoldOrientation k)
    (hmaps : Set.MapsTo k (planarRegion m) (planarRegion n))
    (x : Canon.SkeinAlgebra (planeManifoldOrientation.restrict (planarRegion m)) R A) :
    kauffmanBracketEquiv _ (by simp) R A (regionAlgHom hk hlk hko hmaps R A x) =
      Published2.SkeinAlgebra.map (contMDiff_regionLift hk hmaps) (regionLift_injective hlk hmaps)
        (preserves_ofOther (isOrientationPreserving_regionLift hk hko hmaps)) R A
        (kauffmanBracketEquiv _ (by simp) R A x) :=
  kauffmanBracketEquiv_inducedMap _ _ R A _ _ _ x

end Region

end Published2.Links.SkeinAlgebra
