/-
An open part of a manifold as a crossed section.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.OpenEmbedding

/-!
# Open parts as crossed sections

An injective local diffeomorphism that carries one path of structures to another is a crossed
section without normal directions.  Linearised equations at holomorphic discs go to linearised
equations.

## Main definitions and results

* `SeidelSmith.trivialSplitting`: the decomposition with no second part.
* `SeidelSmith.isCrossedSection_of_isLocalDiffeomorph`: the crossed section.
* `SeidelSmith.isLinearization_crossedRep_trivialSplitting`: linearised equations.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation Function FarFloer.Signs
open FarFloer.Sutured HeegaardFloer.ModuliTransport HeegaardFloer.NearlySymmetricTransport
open HeegaardFloer.Conjugation
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The decomposition of tuples with no second part. -/
def trivialSplitting (d : ℕ) : FibreSplitting d 0 d where
  equiv := .prodUnique ℂ _ _
  mem_realVectors_iff v w := by
    exact ⟨fun h => ⟨h, fun i => i.elim0⟩, fun h => h.1⟩

variable {d : ℕ} {Z X : Type} [TopologicalSpace Z] [ChartedSpace (Fin d → ℂ) Z]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {j : C(Z, X)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}

/-- The first block is everything. -/
theorem blockMap_trivialSplitting (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (B : (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) : blockMap (trivialSplitting d) A B = A :=
  ContinuousLinearMap.ext fun v => add_zero (A v)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The inverse of the derivative of a diffeomorphism. -/
theorem inverse_diffeoDeriv {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    (Δ : Z ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ Y) (z : Z) :
    Ring.inverse (diffeoDeriv Δ z) = diffeoDeriv Δ.symm (Δ z) :=
  Ring.inverse_unit (⟨diffeoDeriv Δ z, diffeoDeriv Δ.symm (Δ z),
    ContinuousLinearMap.ext fun v => diffeoDeriv_diffeoDeriv_symm Δ z v,
    ContinuousLinearMap.ext fun v => diffeoDeriv_symm_diffeoDeriv Δ z v⟩ :
      ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ))ˣ)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The diffeomorphism onto the image of an injective local diffeomorphism. -/
theorem exists_diffeomorph_range (hj : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j)
    (hi : Injective j) : ∃ (W : TopologicalSpace.Opens X)
      (Δ : Z ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ W), (∀ z, (Δ z : X) = j z) ∧ ∀ z,
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z = (diffeoDeriv Δ z : (Fin d → ℂ) →L[ℝ] _) := by
  let W : TopologicalSpace.Opens X := ⟨range j, hj.isOpen_range⟩
  have hjW := Manifold.isLocalDiffeomorph_codRestrict_opens hj W mem_range_self
  let Δ := hjW.diffeomorphOfBijective ⟨fun z z' h => hi (congrArg Subtype.val h), by
    rintro ⟨_, z, rfl⟩
    exact ⟨z, rfl⟩⟩
  exact ⟨W, Δ, fun z => rfl, fun z =>
    (mfderiv_comp z ((contMDiff_subtype_val (n := ∞) (Δ z)).mdifferentiableAt (by simp))
      ((Δ.contMDiff z).mdifferentiableAt (by simp))).trans
        (congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L.comp _) (mfderiv_opens_val W (Δ z)))⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The frame is the derivative. -/
theorem crossedFrame_trivialSplitting (z : Z) :
    crossedFrame (trivialSplitting d) j (fun _ => 0) z =
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  ContinuousLinearMap.ext fun _ => add_zero _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] in
/-- **An open part is a crossed section** without normal directions. -/
theorem isCrossedSection_of_isLocalDiffeomorph
    (hj : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) (hi : Injective j)
    (hJJ : IntertwinesPaths j J' J) :
    IsCrossedSection (trivialSplitting d) 0 j (fun _ => 0) J' J (j ⁻¹' Tα) (j ⁻¹' Tβ) Tα Tβ := by
  obtain ⟨W, Δ, hΔ, hD⟩ := exists_diffeomorph_range hj hi
  have hfr z := (crossedFrame_trivialSplitting z).trans (hD z)
  have ht (T : Set X) (z : Z) (S : Set (Fin 0 → ℂ)) (hS : 0 ∈ S) : tangentVectors T (j z) =
      crossedFrame (trivialSplitting d) j (fun _ => 0) z ''
        {u | (trivialSplitting d).fst u ∈ tangentVectors (j ⁻¹' T) z ∧
          (trivialSplitting d).snd u ∈ S} := by
    have h1 : Δ.toHomeomorph '' (j ⁻¹' T) = ((↑) : W → X) ⁻¹' T := by
      ext w
      obtain ⟨z, rfl⟩ := Δ.surjective w
      refine (Δ.injective.mem_set_image (a := z)).trans ?_
      rw [mem_preimage, ← hΔ]
      rfl
    rw [hfr, ← hΔ, ← tangentVectors_preimage_val, ← image_tangentVectors h1]
    refine congrArg _ (Set.ext fun u => (and_iff_left ?_).symm)
    rwa [Subsingleton.elim ((trivialSplitting d).snd u) 0]
  refine ⟨hj.contMDiff, ?_, fun z => ?_, fun i => i.elim0, fun _ h => h, fun _ h => h, hJJ,
    fun s _ z w => ?_, fun z _ => ht Tα z _ ⟨0, fun i => i.elim0, map_zero _⟩,
    fun z _ => ht Tβ z _ fun i => i.elim0⟩
  · exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, Fin d → ℂ) (M := X))).comp
      (hj.contMDiff.comp contMDiff_fst)
  · rw [hfr]
    exact ContinuousLinearMap.isUnit_iff_bijective.2
      ⟨ModuliTransport.mfderiv_injective Δ z, fun v => ⟨_, diffeoDeriv_diffeoDeriv_symm Δ z v⟩⟩
  · exact (map_zero _).symm

/-- **Linearised equations in an open part** are linearised equations in the manifold. -/
theorem isLinearization_crossedRep_trivialSplitting
    (hj : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ j) (hi : Injective j)
    (hJJ : IntertwinesPaths j J' J)
    {Aα Aβ : Set Z} {x y : Z} {φ : WhitneyClass Aα Aβ x y} {u : C(closedBall (0 : ℂ) 1, Z)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J' Aα Aβ x y φ) {r : StripRep d Z} (hr : r.IsOver φ)
    (hmap : ∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p))
    (hl : r.IsLinearization J') :
    (crossedRep (trivialSplitting d) 0 j (fun _ => 0) r).IsLinearization J := by
  obtain ⟨W, Δ, hΔ, hD⟩ := exists_diffeomorph_range hj hi
  have hfr z := (crossedFrame_trivialSplitting z).trans (hD z)
  have hrep : crossedRep (trivialSplitting d) 0 j (fun _ => 0) r = inclRep (pushRep Δ r) := by
    refine Prod.ext (funext fun p => (hΔ _).symm) (Prod.ext (funext fun p => ?_)
      (Prod.ext (funext fun p => ?_) (funext fun p => blockMap_trivialSplitting _ _)))
    · show (crossedFrame _ _ _ _).comp (blockMap _ _ _) = _
      rw [hfr, blockMap_trivialSplitting]
      rfl
    · show (blockMap _ _ _).comp (Ring.inverse (crossedFrame _ _ _ _)) = _
      rw [hfr, blockMap_trivialSplitting]
      exact congrArg ((r.coframe p).comp) (inverse_diffeoDeriv Δ (r.map p))
  let K := transport Δ.symm (restrictPath W J)
  have hK : Intertwines Δ K (restrictPath W J) := (intertwines_transport Δ.symm _).symm
  have hKJ : ∀ s ∈ Icc (0 : ℝ) 1, J' s = K s := fun s hs => funext fun z =>
    ContinuousLinearMap.ext fun v => ModuliTransport.mfderiv_injective Δ z <| by
      have h : (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
          (J' s z v) = J s (j z) ((mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) j z :
            (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) v) := hJJ s hs z v
      rw [hD z, ← hΔ] at h
      exact h.trans (hK s z v).symm
  have hu' := mem_moduliSpace_congr_path hKJ hu
  rw [hrep]
  exact (isLinearization_inclRep J).2 (isLinearization_pushRep hK hu'.1 hu' hr hmap
    (hl.congr_path hu.1 hu'.1 (S := univ) (fun s hs p _ => by rw [hKJ s hs]) (by simp)))

end SeidelSmith
