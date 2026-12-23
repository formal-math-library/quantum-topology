/-
The chain of faces around a boundary puncture of a triangulated surface.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.CornerFan
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.StripPush
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.QuantumTrace.Naturality.FaceTrace
import Canon.Lemmas.Skein.BadArcEmbedding
import Canon.Lemmas.Skein.ModelChangeWallTransverse
import Canon.Lemmas.Skein.Wall.CutFamily
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph

/-!
# The chain of faces around a boundary puncture

## Main results

* `FurtherTheorems.SLnInjective.exists_isFaceChain`: a small arc around a boundary puncture cuts off
  one corner after another.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

universe u v t

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein RiseArcs IdealRealization IdealTriangulation

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  {lam : IdealTriangulation S F E} {ψ : EuclideanHalfSpace 2 → S}

/-- **The faces around a boundary puncture.**  A small arc around a boundary puncture of a surface
with a smooth ideal triangulation cuts off the corners of the faces there, one after another. -/
theorem exists_isFaceChain (hlam : lam.IsSmooth (𝓡∂ 2) o) (hψ : IsOrientedCorner o ψ) :
    ∃ (m : ℕ) (c : ℝ → S) (a : Fin m → F) (k : Fin m → Fin 3) (x : Fin m → ℝ → idealTriangle)
      (b : ℝ → puncturedHalfPlane), IsFaceChain lam c a k (fun l => k l + 2) x ∧
      ContinuousOn b (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t) ∧
      (b 0).1.1 1 < 0 ∧ 0 < (b 1).1.1 1 := by
  have := lam.finite_faces
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
  have : Nonempty F := let ⟨f, _⟩ := lam.exists_faceMap_eq (ψ 0); ⟨f⟩
  obtain ⟨Θ, hΘo, hκ⟩ := hlam.exists_diffeomorph_idealRealization_faceMap
  choose κ hΘκ hκ0 using hκ
  have hΘo' := hΘo.diffeomorph_symm
  have hj : IsMarkedEmbedding o (IdealRealization.orientation (side := lam.side))
      ((𝓡∂ 2).boundary S) ((𝓡∂ 2).boundary _) Θ.symm :=
    .of_inverse Θ.apply_symm_apply Θ.symm_apply_apply Θ.symm.contMDiff Θ.contMDiff hΘo' hΘo
  have hj' : IsMarkedEmbedding (IdealRealization.orientation (side := lam.side)) o
      ((𝓡∂ 2).boundary _) ((𝓡∂ 2).boundary S) Θ :=
    .of_inverse Θ.symm_apply_apply Θ.apply_symm_apply Θ.contMDiff Θ.symm.contMDiff hΘo hΘo'
  obtain ⟨f, i, ρ, γ, b, hm, hρ, hρ4, hγ, hΦ, hb, hbγ, hb0, hb1⟩ := exists_halfCircle
    (hψ.mapEmbedding hj hj' Θ.apply_symm_apply Θ.symm_apply_apply)
  obtain ⟨m, a, k, hfan⟩ := exists_isBoundaryFan hs.out hm
  have hκi : ∀ g (z : idealTriangle) j, (z : Fin 3 → ℝ) j = 0 ↔ (κ g z : Fin 3 → ℝ) j = 0 :=
    fun g z j => ⟨fun h0 => by rwa [hκ0 g j z h0], fun h0 => by
      rwa [(κ g).injective (hκ0 g j _ h0)] at h0⟩
  have hΘγ : ∀ t, Θ.symm (Θ (γ t)) = γ t := fun t => Θ.symm_apply_apply _
  set y : Fin m → ℝ → idealTriangle := fun l r => ⟨fanPoint ρ (k l) (projIcc 0 1 zero_le_one r),
    fanPoint_mem_idealTriangle hρ hρ4 _ (projIcc 0 1 zero_le_one r).2⟩ with hy_def
  have hy : ∀ l : Fin m, ∀ r ∈ Icc (0 : ℝ) 1, (y l r : Fin 3 → ℝ) = fanPoint ρ (k l) r :=
    fun l r hr => by simp only [hy_def, projIcc_of_mem _ hr]
  have hyγ : ∀ l : Fin m, ∀ r ∈ Icc (0 : ℝ) 1, IdealRealization.mk lam.side (a l) (y l r) =
      γ ((l + r) / m) := fun l r hr => by
    rw [hfan.eq_fanArc hρ hρ4 hΦ l.2 hr, fanArc_apply _ hρ hρ4 _ hr]
    exact congrArg _ (Subtype.ext (hy l r hr))
  refine ⟨m, Θ ∘ γ, fun l => a l, fun l => k l, fun l r => κ (a l) (y l r), b, ?_, hb,
    fun t ht => ?_, hb0, hb1⟩
  · refine ⟨isArcs_of_comp (e := Θ.symm) Θ.symm.isLocalDiffeomorph (fun z => ?_)
      (Θ.continuous.comp_continuousOn (hγ.contMDiffOn 0).continuousOn) hγ fun t _ => hΘγ t,
      fun l => ?_, fun l r hr => ?_, ?_, fun l => ?_, fun l => ?_, fun l r hr j => ?_, fun l => ?_,
      fun l l' hl => ?_, fun r hr hA => ?_⟩
    · exact hj.mem_boundary_iff
    · refine ((κ _).continuous.comp ?_).continuousOn
      exact ((contDiff_fanPoint ρ _).continuous.comp
        (continuous_subtype_val.comp continuous_projIcc)).subtype_mk _
    · rw [← hΘκ, hyγ l r hr]
      rfl
    · rintro g z ⟨t, ht, hz⟩
      have h1 : IdealRealization.mk lam.side g ((κ g).symm z) = γ t := Θ.injective <|
        (hΘκ _ _).trans (((κ g).apply_symm_apply z).symm ▸ hz.symm)
      obtain ⟨j, hjm, rfl, s, hs', hys, -⟩ := hfan.exists_eq_fanPoint hρ hρ4 hΦ ht h1
      refine ⟨⟨j, hjm⟩, rfl, s, hs', ?_⟩
      have h2 : y ⟨j, hjm⟩ s = (κ (a j)).symm z :=
        Subtype.ext ((hy ⟨j, hjm⟩ s hs').trans hys.symm)
      rw [h2, Homeomorph.apply_symm_apply]
    · exact (hκi _ _ _).1 (by rw [hy l 0 (by simp)]; exact fanPoint_zero_add_two ρ _)
    · refine (hκi _ _ _).1 ?_
      rw [hy l 1 (by simp), add_two_add_two]
      exact fanPoint_one_add_one ρ _
    · refine (idealTriangle_nonneg (κ _ _).2 j).lt_of_ne' fun h0 => ?_
      have h1 := (hκi _ _ _).2 h0
      rw [hy l r ⟨hr.1.le, hr.2.le⟩] at h1
      exact (fanPoint_pos hρ hρ4 _ hr j).ne' h1
    · exact (by decide : ∀ k : Fin 3, k ≠ k + 2) (k l)
    · have h1 := (hfan.side_eq (j := l) (hl ▸ l'.2)).1
      rw [hl] at h1
      exact h1.symm
    · obtain ⟨⟨e, he⟩, hr'⟩ := mem_iUnion.1 hA
      have hedge := image_edgeSet_of_faceMap (lam₁ := .ofSide lam.side lam.side_surjective hs.out)
        (lam₂ := lam) (Equiv.refl E) (Equiv.refl F) (fun _ => 0)
        (fun _ _ => congrArg _ (add_zero _)) (β := κ) hΘκ
        (fun g j z => by rw [add_zero]; exact hκi g z j)
      have hmem : γ r ∈ (IdealTriangulation.ofSide lam.side lam.side_surjective hs.out).edgeSet e :=
        Θ.injective.mem_set_image.1 ((hedge e).symm ▸ hr')
      obtain ⟨j, hj0, hjm, hrj, hje⟩ := hfan.exists_eq_div_of_mem_edgeSet lam.side_surjective hρ hρ4
        hΦ he ⟨hr.1.le, hr.2.le⟩ hmem
      have h1 := (hfan.isTransverseAtB_div lam.side_surjective hρ hρ4 hΦ hj0 hjm).comp_diffeomorph Θ
      rw [hje, ← hrj] at h1
      have := lam.finite_edges
      obtain ⟨V, hV, hVe⟩ := exists_mem_nhds_iUnion_inter_eq
        (c := fun e : {e // lam.IsInteriorEdge e} => lam.edgeSet e)
        (fun e => lam.isClosed_edgeSet e)
        (fun e e' hne => lam.edgeSet_disjoint (Subtype.coe_ne_coe.2 hne)) (k := ⟨e, he⟩) hr'
      exact ((hedge e) ▸ h1).of_inter_eq hV hVe.symm
  · rw [comp_apply, ← hbγ t ht, comp_apply, Θ.apply_symm_apply]

end FurtherTheorems.SLnInjective
