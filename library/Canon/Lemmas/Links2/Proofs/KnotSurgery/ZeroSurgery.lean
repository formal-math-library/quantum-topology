/-
Surgery on a knot of the 3-sphere: the relation of the proofs and the official Dehn filling.
-/
import Canon.Bridge.Proofs.Casson.ReciprocalSurgery
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Surgery.OrientedDehnSurgery
import Canon.DehnSurgery.Knot
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold3.OrientedSurgeryCountable
import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Surgery
import Canon.Other.Proofs.Lemmas.Knot.SmoothRationalSurgery
import Canon.Other.Proofs.Lemmas.Knot.Tube.TameUniqueness
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingOfGluingMaps
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Zero surgery on a knot of the 3-sphere

The proofs speak of surgery on a subset of the 3-sphere, the core of a tame tube, and the result is
a topological space: `Canon.IsRationalSurgery A r N`, and `Canon.IsZeroSurgery A N` for the
coefficient zero.  The official Dehn filling `DehnSurgery.IsKnotFilling T p q M` is measured in a
smooth tube `T` of a smooth knot, and its result is a smooth 3-manifold.  On smooth knots and smooth
3-manifolds the two notions are the same.  On other subsets and other spaces the notion of the
proofs is the official one up to ambient isotopy of the subset and homeomorphism of the space.

## Main results

* `Published2.Links.KnotSurgery.isRationalSurgery_carrier_iff`
* `Published2.Links.KnotSurgery.isZeroSurgery_carrier_iff`
* `Published2.Links.KnotSurgery.isZeroSurgery_iff_exists_isKnotFilling`
-/

noncomputable section

open Set Topology Metric
open scoped Manifold ContDiff

namespace Published2.Links.KnotSurgery

variable {A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K} {p q : ℤ}

/-- The fraction `p / q` as a surgery coefficient, which is infinite for `q = 0`. -/
def coefficient (p q : ℤ) : OnePoint ℚ :=
  if q = 0 then OnePoint.infty else (((p : ℚ) / q : ℚ) : OnePoint ℚ)

/-- Two results of surgery on one subset of the 3-sphere with one coefficient are homeomorphic. -/
theorem nonempty_homeomorph_of_isRationalSurgery {r : OnePoint ℚ} {N N' : Type*}
    [TopologicalSpace N] [TopologicalSpace N'] (h : Canon.IsRationalSurgery A r N)
    (h' : Canon.IsRationalSurgery A r N') : Nonempty (N ≃ₜ N') := by
  obtain ⟨τ, ho, hS, hA, hτ, hN⟩ := h
  obtain ⟨τ', ho', hS', hA', hτ', hN'⟩ := h'
  obtain ⟨e, ψ, hψ, he⟩ := Canon.exists_homeomorph_knotExterior (hτ.isTube ()) (hτ'.isTube ())
    ho ho' hS hS' (hA'.trans hA.symm)
  exact Canon.IsDehnFilling.nonempty_homeomorph
    (hN.transfer e (fun _ => ψ) (fun _ t => (he t).symm) fun _ => hψ r) hN'

section Smooth

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The official Dehn filling `E_K(p/q)` is the result of surgery on the image of the knot `K` with
the coefficient `p/q`. -/
theorem isRationalSurgery_of_isKnotFilling (h : DehnSurgery.IsKnotFilling T p q M) :
    Canon.IsRationalSurgery K.carrier (coefficient p q) M := by
  obtain ⟨h0, oM, h⟩ := h
  have := h.1
  rw [show (fun _ => p) = ![p] from funext fun i => (Matrix.cons_val_fin_one p ![] i).symm,
    show (fun _ => q) = ![q] from funext fun i => (Matrix.cons_val_fin_one q ![] i).symm] at h
  exact (h.isSmoothRationalSurgery h0).isRationalSurgery

/-- A smooth 3-manifold homeomorphic to the official Dehn filling `E_K(p/q)` is itself the official
Dehn filling `E_K(p/q)`. -/
theorem isKnotFilling_of_homeomorph (h : DehnSurgery.IsKnotFilling T p q M) (e : M ≃ₜ N) :
    DehnSurgery.IsKnotFilling T p q N := by
  obtain ⟨h0, oM, h⟩ := h
  have : T2Space M := h.1
  have : T2Space N := e.t2Space
  have : SecondCountableTopology M := Manifold3.secondCountableTopology_of_isOrientedDehnSurgery h
  have : SecondCountableTopology N := e.symm.isEmbedding.secondCountableTopology
  obtain ⟨φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  refine ⟨h0, oM.comap φ.symm (φ.symm.contMDiff.of_le (by simp)) fun x => ?_, ?_⟩
  · exact (φ.symm.mfderivToContinuousLinearEquiv (by simp) x).bijective
  · exact FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph h φ
      (Manifold.Orientation.Preserves.diffeomorph_symm (f := φ.symm)
        (oM.preserves_comap _ _ _))

/-- Let `T` be a zero-framed tube of a knot `K` of the 3-sphere that preserves the orientation, and
let `p` and `q` be coprime.  A smooth 3-manifold is the result of surgery on the image of `K` with
the coefficient `p/q` exactly if it is the official Dehn filling `E_K(p/q)` measured in `T`. -/
theorem isRationalSurgery_carrier_iff (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hpq : IsCoprime p q) :
    Canon.IsRationalSurgery K.carrier (coefficient p q) N ↔ DehnSurgery.IsKnotFilling T p q N := by
  refine ⟨fun h => ?_, isRationalSurgery_of_isKnotFilling⟩
  obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT
    (p := fun _ => p) (q := fun _ => q) fun _ => hpq
  have hM' : DehnSurgery.IsKnotFilling T p q M := ⟨h0, oM, hM⟩
  obtain ⟨e⟩ := nonempty_homeomorph_of_isRationalSurgery (isRationalSurgery_of_isKnotFilling hM') h
  exact isKnotFilling_of_homeomorph hM' e

/-- The coefficient zero as the fraction `0 / 1`. -/
theorem coefficient_zero_one : coefficient 0 1 = ((0 : ℚ) : OnePoint ℚ) := by
  simp [coefficient]

/-- **Zero surgery on a smooth knot.**  A smooth 3-manifold `N` is a zero surgery on the image of a
knot `K` of the 3-sphere, in the sense of the proofs, exactly if it is the official Dehn filling
`E_K(0/1)` of the exterior of `K`, measured in some tube of `K`. -/
theorem isZeroSurgery_carrier_iff :
    Canon.IsZeroSurgery K.carrier N ↔ ∃ T : Knot.Tube K, DehnSurgery.IsKnotFilling T 0 1 N := by
  rw [Canon.IsZeroSurgery, ← coefficient_zero_one]
  constructor
  · intro h
    obtain ⟨T, h0, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K
      isOpen_univ (subset_univ _)
    exact ⟨T, (isRationalSurgery_carrier_iff h0 hT isCoprime_one_right).1 h⟩
  · rintro ⟨T, h⟩
    exact isRationalSurgery_of_isKnotFilling h

end Smooth

/-- **Zero surgery on a tame knot.**  For every subset `A` of the 3-sphere and every topological
space `N`: the space `N` is a zero surgery on `A`, in the sense of the proofs, exactly if `A` is
ambient isotopic to the image of a smooth knot `K` and `N` is homeomorphic to an official Dehn
filling `E_K(0/1)` of the exterior of `K`. -/
theorem isZeroSurgery_iff_exists_isKnotFilling {N : Type*} [TopologicalSpace N] :
    Canon.IsZeroSurgery A N ↔
      ∃ (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (T : Knot.Tube K)
        (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
        (_ : IsManifold (𝓡 3) ∞ M), Knot.AmbientIsotopic A K.carrier ∧
          DehnSurgery.IsKnotFilling T 0 1 M ∧ Nonempty (N ≃ₜ M) := by
  constructor
  · intro h
    obtain ⟨τ, ho, -, rfl, hτ, -⟩ := id h
    obtain ⟨ρ, -, ⟨f, hf, hfs, hfd, hfρ⟩, -, ⟨Φ, hΦ, hΦc⟩, -⟩ := (hτ.isTube ()).exists_smooth ho
    have hcore : Φ '' Canon.tubeCore τ = Canon.tubeCore ρ := by
      rw [Canon.tubeCore, Canon.tubeCore, ← range_comp]
      exact congrArg range (funext hΦc)
    obtain ⟨S, hS⟩ := Canon.exists_isOrientedTube (o := Canon.ManifoldOrientation.sphere 3)
      (K := Canon.tubeCore ρ) hf hfs hfd
      (congrArg range (funext fun z => (hfρ (Canon.SolidTorus.core z)).symm))
    have hiso : Canon.AreAmbientIsotopic (Canon.tubeCore τ) hS.link.carrier :=
      ⟨Φ, hΦ, hcore.trans hS.carrier_link.symm⟩
    have hK : Canon.IsZeroSurgery hS.link.carrier N := h.of_areAmbientIsotopic hiso
    obtain ⟨T, h0, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere hS.link
      isOpen_univ (subset_univ _)
    obtain ⟨M, _, _, _, oM, hM⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT
      (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
    have hM' : DehnSurgery.IsKnotFilling T 0 1 M := ⟨h0, oM, hM⟩
    exact ⟨hS.link, T, M, _, _, _, Knot.ambientIsotopic_of_areAmbientIsotopic hiso, hM',
      nonempty_homeomorph_of_isRationalSurgery hK (isZeroSurgery_carrier_iff.2 ⟨T, hM'⟩)⟩
  · rintro ⟨K, T, M, _, _, _, hA, hM, ⟨e⟩⟩
    have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    obtain ⟨τ, ho, hS, hA', hτ, j, h, hf⟩ := (isZeroSurgery_carrier_iff.2 ⟨T, hM⟩)
      |>.of_areAmbientIsotopic (Knot.areAmbientIsotopic_of_ambientIsotopic hA).symm
    exact ⟨τ, ho, hS, hA', hτ, _, _, hf.map_homeomorph e.symm⟩

end Published2.Links.KnotSurgery
