/-
Twists about curves of the topological surface and words of curves under homotopies.
-/
import Canon.Bridge.Proofs.Surface.DehnNielsenBaer.Inner
import Canon.Bridge.Proofs.Surface.ToHomeoMod
import Canon.DefectTQFT.AGS.FatGraph
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Surface.HomeoDehnTwist

/-!
# Curves of the topological surface

The Dehn twists of the group of isotopy classes of homeomorphisms are carried to twists about
smooth curves, and the words of the curves in the loops of a graph go along.

## Main results

* `FurtherProofs.AlekseevSchomerus.isCurveWordAlong_of_homotopic`: the words of a curve and of its
  image under a homeomorphism homotopic to the identity, in homotopic graphs.
* `FurtherProofs.AlekseevSchomerus.exists_isDehnTwist_of_isLeftDehnTwist`: a twist about a simple
  closed curve is the twist about a smooth one.
-/

open Set Function FactorizationHomology
open FundamentalGroup (fundamentalGroupMulEquivOfPath fromPath)
open DefectTQFT DefectTQFT.AGS
open scoped Manifold ContDiff

namespace FurtherProofs.AlekseevSchomerus

section Words

variable {S : Type*} [TopologicalSpace S]

/-- A loop carried along a path, as an equation in the fundamental group. -/
theorem homotopic_iff_fromPath {x y : S} (p : Path y y) (δ : Path x x) (β : Path y x) :
    p.Homotopic ((β.trans δ).trans β.symm) ↔
      fromPath (.mk p) = fundamentalGroupMulEquivOfPath β.symm (fromPath (.mk δ)) := by
  have h : fundamentalGroupMulEquivOfPath β.symm (fromPath (.mk δ)) =
      fromPath (.mk ((β.trans δ).trans β.symm)) := by
    refine congrArg fromPath (Path.Homotopic.Quotient.eq.2 ?_)
    show Path.Homotopic (β.symm.symm.trans (δ.trans β.symm)) _
    rw [Path.symm_symm]
    exact ⟨(Path.Homotopy.transAssoc β δ β.symm).symm⟩
  rw [h]
  exact ⟨fun h => congrArg fromPath (Path.Homotopic.Quotient.eq.2 h),
    fun h => Path.Homotopic.Quotient.eq.1 h⟩

/-- A word that represents a curve along a map represents the image of the curve under a
homeomorphism homotopic to the identity, along any homotopic map. -/
theorem isCurveWordAlong_of_homotopic {n : ℕ} {P : GluingPattern n}
    {e e' : C(GluingPattern.Carrier.{0} P, S)} (H : e.Homotopic e') {k : S ≃ₜ S}
    (K : (ContinuousMap.id S).Homotopic (k : C(S, S))) {c : Set S} {w : FreeGroup (Fin n)}
    (h : IsCurveWordAlong e c w) : IsCurveWordAlong e' (k '' c) w := by
  obtain ⟨γ, x, δ, β, hγ, hi, hr, hh⟩ := h
  obtain ⟨H⟩ := H
  obtain ⟨K⟩ := K
  let q : Path x (k x) := K.evalAt x
  refine ⟨γ, k x, δ.map k.continuous, (H.evalAt _).symm.trans (β.trans q), hγ,
    fun s hs t ht hst => hi hs ht (k.injective hst), ?_, ?_⟩
  · rw [Path.map_coe, range_comp, hr]
  · rw [homotopic_iff_fromPath] at hh ⊢
    have h1 : fromPath (.mk (γ.map e'.continuous)) =
        fundamentalGroupMulEquivOfPath (H.evalAt _) (fromPath (.mk (γ.map e.continuous))) :=
      FundamentalGroup.map_eq_mulEquivOfPath_evalAt H _ (fromPath (.mk γ))
    have h2 : fromPath (.mk (δ.map k.continuous)) =
        fundamentalGroupMulEquivOfPath q (fromPath (.mk δ)) :=
      (FundamentalGroup.map_eq_mulEquivOfPath_evalAt K _ (fromPath (.mk δ))).trans
        (congrArg _ (FundamentalGroup.map_id_apply _ _))
    rw [h1, hh, h2]
    simp only [Path.trans_symm, Path.symm_symm,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

end Words

section Twists

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Manifold.Orientation (𝓡 2) S}

/-- A diffeomorphism carries the twist about a smooth curve to the twist about the image. -/
theorem isDehnTwist_conj {c : Set S} {φ : Surface.Mod o (∅ : Set S)}
    (h : Surface.IsDehnTwist o ∅ c φ) (g : Surface.diffeoGroup o (∅ : Set S)) :
    Surface.IsDehnTwist o ∅ ((g : S ≃ₜ S) '' c)
      (QuotientGroup.mk g * φ * (QuotientGroup.mk g)⁻¹) := by
  obtain ⟨e, f, he, hsm, hor, -, hc, hfe, hfo, rfl⟩ := h
  have hg := Surface.contMDiff_of_mem_diffeoGroup g.2
  refine ⟨(g : S ≃ₜ S) ∘ e, g * f * g⁻¹, (g : S ≃ₜ S).isEmbedding.comp he, hg.comp hsm,
    fun x => Manifold.Orientation.PreservesAt.comp (g.2.1.1.2.2 (e x)) (hor x)
      (hg.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp)),
    disjoint_empty _, by rw [← hc, image_comp], fun p => ?_, fun x hx => ?_, rfl⟩
  · change (g : S ≃ₜ S) ((f : S ≃ₜ S) ((g : S ≃ₜ S).symm ((g : S ≃ₜ S) (e p)))) = _
    rw [Homeomorph.symm_apply_apply, hfe]
    rfl
  · change (g : S ≃ₜ S) ((f : S ≃ₜ S) ((g : S ≃ₜ S).symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, Homeomorph.apply_symm_apply]

/-- A twist about a simple closed curve of a closed surface is the twist about a smooth curve, to
which a homeomorphism homotopic to the identity carries the first. -/
theorem exists_isDehnTwist_of_isLeftDehnTwist [CompactSpace S] [PreconnectedSpace S] {c : Set S}
    {t : Surface.HomeoMod o (∅ : Set S)} (ht : Surface.IsLeftDehnTwist o c t⁻¹) :
    ∃ (k : S ≃ₜ S) (m : Surface.Mod o (∅ : Set S)),
      (ContinuousMap.id S).Homotopic (k : C(S, S)) ∧ Surface.IsDehnTwist o ∅ (k '' c) m ∧
        Surface.toHomeoMod o m = t := by
  obtain ⟨h, f, f', c₀, hf, hpos, rfl, ht⟩ := ht
  obtain ⟨h', hh', H⟩ := Surface.exists_mem_diffeoGroup_isotopicThrough o h.2
  refine ⟨(h : S ≃ₜ S).symm.trans h',
    QuotientGroup.mk (⟨h', hh'⟩ : Surface.diffeoGroup o (∅ : Set S)) * (QuotientGroup.mk f')⁻¹ *
      (QuotientGroup.mk ⟨h', hh'⟩)⁻¹, ?_, ?_, ?_⟩
  · have h1 : (((h : S ≃ₜ S) : C(S, S)).comp ((h : S ≃ₜ S).symm : C(S, S))).Homotopic
        (((h : S ≃ₜ S).symm.trans h' : S ≃ₜ S) : C(S, S)) := H.homotopic.comp (.refl _)
    rwa [show ((h : S ≃ₜ S) : C(S, S)).comp ((h : S ≃ₜ S).symm : C(S, S)) = .id S from
      ContinuousMap.ext (h : S ≃ₜ S).apply_symm_apply] at h1
  · have h1 := isDehnTwist_conj hpos ⟨h', hh'⟩
    convert h1 using 1
    rw [image_image]
    exact image_congr fun x _ => congrArg h' ((h : S ≃ₜ S).symm_apply_apply x)
  · have hcl : (QuotientGroup.mk (⟨h', Surface.diffeoGroup_le_homeoGroup ∅ hh'⟩ :
        Surface.homeoGroup o (∅ : Set S)) : Surface.HomeoMod o (∅ : Set S)) = QuotientGroup.mk h :=
      Surface.HomeoMod.mk_eq_mk_iff.2 H.symm
    have hff : (⟨f', Surface.diffeoGroup_le_homeoGroup ∅ f'.2⟩ :
        Surface.homeoGroup o (∅ : Set S)) = f := Subtype.ext hf
    rw [map_mul, map_mul, map_inv, map_inv, Surface.toHomeoMod_mk, Surface.toHomeoMod_mk, hcl, hff,
      ← inv_inj, ← ht]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rfl

end Twists

end FurtherProofs.AlekseevSchomerus
