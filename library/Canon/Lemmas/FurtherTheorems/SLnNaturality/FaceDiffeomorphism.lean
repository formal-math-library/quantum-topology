/-
Quantum traces under diffeomorphisms that carry faces to faces.
-/
import Canon.Lemmas.FurtherTheorems.SLnNaturality.DiffeomorphismLifts
import Canon.Lemmas.FurtherTheorems.SLnNaturality.Relabel
import Canon.Lemmas.FurtherTheorems.SLnNaturality.StateSum
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.QuantumTrace.Reindex.FaceIsotopic

/-!
# Quantum traces and diffeomorphisms that carry faces to faces

Let an orientation-preserving diffeomorphism carry the faces of a smooth ideal triangulation to
those of another one, the side `k` of the face `f` to the side `k + r f` of the face `φ f`.  Read in
the tori of the faces, the quantum traces of a web and of its image differ by the relabelling of the
faces: the lifts to the faces correspond, and so do the values of the triangle map.

## Main results

* `FurtherTheorems.SLnNaturality.toFaceTorus_trace_eq_relabel`.
-/

open scoped Manifold ContDiff
open Set Function Surface Skein SLnTriangle FurtherTheory.CornerGeneration

universe u v t

noncomputable section

namespace FurtherTheorems.SLnNaturality

variable {n : ℕ} {R : Type*} [CommRing R] {w : Rˣ}

section Product

variable {F F' : Type*} [Fintype F] [Fintype F'] {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]
  {o : Manifold.Orientation (𝓡∂ 2) D} {τ : IdealTriangulation D Unit (Fin 3)}

/-- Products over the faces of values that correspond under a relabelling correspond. -/
theorem faceProd_eq_relabel (φ₀ : StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n)
    (φ : F ≃ F') (r : F → Fin 3) {L : F → FramedWeb (𝓡∂ 2) D n} {L' : F' → FramedWeb (𝓡∂ 2) D n}
    (h : ∀ f, faceFactor φ₀ (φ f) (L' (φ f)) = relabel w φ r (faceFactor φ₀ f (L f))) :
    faceProd φ₀ L' = relabel w φ r (faceProd φ₀ L) := by
  rw [faceProd, faceProd, Finset.map_noncommProd]
  simp only [← h]
  unfold Finset.noncommProd
  congr 1
  rw [← Finset.map_univ_equiv φ, Finset.map_val, Multiset.map_map]
  rfl

end Product

variable {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      (StatedSLnSkein n o R (w ^ n) →ₐ[R] FockGoncharovTorus R w lam n)}
  {S S' : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o : Manifold.Orientation (𝓡∂ 2) S}
  {o' : Manifold.Orientation (𝓡∂ 2) S'} {F F' : Type v} {E E' : Type t} [Fintype F] [Fintype F']
  {lam : IdealTriangulation S F E} {lam' : IdealTriangulation S' F' E'}

/-- **The quantum trace is natural under diffeomorphisms that carry faces to faces.**  The
diffeomorphism `Ψ` carries the face `f` of `lam` to the face `φ f` of `lam'`, through a
homeomorphism of the ideal triangle that maps the side `k` to the side `k + r f`. -/
theorem toFaceTorus_trace_eq_relabel (hn : 2 ≤ n) (hTr : IsSLnQuantumTrace n w Tr)
    (h : lam.IsSmooth (𝓡∂ 2) o) (h' : lam'.IsSmooth (𝓡∂ 2) o') (φ : F ≃ F') (r : F → Fin 3)
    (Ψ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S') (hΨ : o.Preserves o' Ψ)
    (hface : ∀ f, ∃ β : idealTriangle ≃ₜ idealTriangle,
      (∀ x, Ψ (lam.faceMap f x) = lam'.faceMap (φ f) (β x)) ∧
      ∀ (i : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) i = 0 →
        ((β x : idealTriangle) : Fin 3 → ℝ) (i + r f) = 0)
    (W : FramedWeb (𝓡∂ 2) S' n) :
    toFaceTorus n lam' w (Tr S' o' F' E' lam' h' (StatedSLnSkein.mk o' R (w ^ n) W)) =
      relabel w φ r (toFaceTorus n lam w (Tr S o F E lam h
        (StatedSLnSkein.mk o R (w ^ n) ((isSummand_diffeomorph Ψ hΨ).webPart W)))) := by
  have hΨ' : o'.Preserves o Ψ.symm := hΨ.diffeomorph_symm
  set j := isSummand_diffeomorph Ψ hΨ with hj
  have k := isSummand_diffeomorph Ψ.symm hΨ'
  obtain ⟨φ₀, hφ₀, -, hcut⟩ := exists_isCutTrace hn hTr
  obtain ⟨χ, hχ, hsum⟩ := hcut S o F E lam h
  obtain ⟨χ', hχ', hsum'⟩ := hcut S' o' F' E' lam' h'
  choose β hβ hβs using hface
  have hβi := fun f => FaceIsotopy.coord_eq_zero_iff_of_side_add (β f) (r f) (hβs f)
  have hτ := ModelTriangle.isSmooth_triangulation.{u}
  choose b c hcb hbc hb hc hbo hco hcomm hbβ using fun f =>
    IdealTriangulation.IsFaceMapFamily.exists_faceDiffeomorph hχ hχ' hτ h h' Ψ.symm_apply_apply
      Ψ.contMDiff Ψ.symm.contMDiff hΨ hΨ' f (φ f) (β f) (hβ f)
  let oD := ModelTriangle.orientation.{u}
  have hB : ∀ f, IsSummand oD oD (b f) (c f) := fun f =>
    isSummand_diffeomorph ⟨⟨b f, c f, hcb f, hbc f⟩, hb f, hc f⟩ (hbo f)
  have hC : ∀ f, IsSummand oD oD (c f) (b f) := fun f =>
    isSummand_diffeomorph ⟨⟨c f, b f, hbc f, hcb f⟩, hc f, hb f⟩ (hco f)
  -- a web transverse to the interior edges
  obtain ⟨W', hi, hW'⟩ := h'.exists_isotopic_isTransverse W
  rw [StatedSLnSkein.mk_eq_of_isotopic hi, StatedSLnSkein.mk_eq_of_isotopic (j.webPart_isotopic hi)]
  have htr : (j.webPart W').IsTransverse lam.interiorEdgeSet := by
    have := (isCutMap_of_isSummand j Ψ.surjective).isTransverse_of_mem_lifts
      lam'.disjoint_interiorEdgeSet_boundary hW' (webPart_mem_lifts j W')
    convert this using 1
    ext x
    rw [mem_preimage, sdiff_empty, lam.mem_interiorEdgeSet_iff, lam'.mem_interiorEdgeSet_iff,
      j.mem_boundary_iff]
    refine and_congr_left fun _ => ?_
    obtain ⟨f, y, rfl⟩ := lam.exists_faceMap_eq x
    rw [hβ, lam.exists_faceMap_mem_edgeSet_iff, lam'.exists_faceMap_mem_edgeSet_iff]
    refine ⟨fun ⟨i, hi⟩ => ⟨i + r f, ?_⟩, fun ⟨i, hi⟩ => ⟨i - r f, (hβi f _ y).2 ?_⟩⟩
    · rw [add_right_comm]
      exact (hβi f _ y).1 hi
    · rwa [sub_add_eq_add_sub, sub_add_cancel]
  have e' := hsum' W' hW'
  have e := hsum _ htr
  rw [AlgHom.comp_apply] at e e'
  rw [e, e', ← finsum_mem_eq_of_bijOn _ (bijOn_faceLifts j k hB hC hcomm
    (fun f y => (hχ.contMDiff hτ h f).mdifferentiableAt (by simp))
    (fun f y => (hχ'.contMDiff hτ h' f).mdifferentiableAt (by simp)) W')
      (f := fun L => faceProd φ₀ fun f => (hB f).webPart (L (φ f))) fun _ _ => rfl]
  have hfin := FramedWeb.finite_faceLifts χ' W'
  refine Eq.trans (finsum_mem_congr rfl fun L _ => ?_)
    ((relabel w φ r).toRingHom.toAddMonoidHom.map_finsum_mem _ hfin).symm
  refine faceProd_eq_relabel φ₀ φ r fun f => ?_
  refine ofTriangle_triangleMap hn hφ₀ φ r f (hB f) (fun y => ⟨c f y, hbc f y⟩) (fun i => ?_) _
  exact IdealTriangulation.image_edgeSet_of_faceMap (lam₁ := ModelTriangle.triangulation.{u})
    (lam₂ := ModelTriangle.triangulation.{u}) (Equiv.addRight (r f)) (Equiv.refl Unit)
    (fun _ => r f) (fun _ _ => rfl) (β := fun _ => β f) (fun _ x => hbβ f x)
    (fun _ i x => hβi f i x) i

end FurtherTheorems.SLnNaturality
