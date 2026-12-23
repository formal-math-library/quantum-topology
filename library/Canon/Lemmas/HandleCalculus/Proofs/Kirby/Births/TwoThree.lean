/-
Births of indices two and three in readings.
-/
import Canon.HandleCalculus.KirbyMove
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.TwoThree

/-!
# Births of indices two and three in readings

The diagram of a presentation with the circle of the birth added is that of the presentation
with a distant unknot of framing zero added.

## Main results

* `HandleCalculus.exists_isReading_of_isBirthTwoThree`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink rimPoint)

namespace HandleCalculus

/-- A new loop on the edge of a disc off a pair adds a split unknot to its diagram, of the framing
of the loop. -/
theorem exists_splitUnknot_pairDiagram {F G L : SpatialFramedLink} (hGL : G.IsApart L)
    (h : F.IsApart G) (h' : F.IsApart (G.join L hGL)) (hF : ∀ i, F.framingNumber i = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h).toLink (pairDots h) Δ)
    (hL : L.numComponents = 1) {n : ℤ} (hLn : ∀ i, L.framingNumber i = n)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hds : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i t, L.curve i t = d (rimPoint t))
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ G.toFramedLink.image ∪ F.toFramedLink.image) :
    ∃ (hd' : ∃ Δ, IsSpanningDiscFamily (pairLink h').toLink (pairDots h') Δ)
      (a : Fin (pairDiagram h' hF hd').numComponents)
      (ι : Fin (pairDiagram h hF hd).numComponents ↪ Fin (pairDiagram h' hF hd').numComponents),
      a ∉ (pairDiagram h' hF hd').dotted ∧ Set.range ι = {a}ᶜ ∧
      (pairDiagram h' hF hd').link.toLink.sublink ι = (pairDiagram h hF hd).link.toLink ∧
      (∀ k, (pairDiagram h' hF hd').link.framing (ι k) =
        (pairDiagram h hF hd).link.framing k) ∧
      (∀ k, ι k ∈ (pairDiagram h' hF hd').dotted ↔ k ∈ (pairDiagram h hF hd).dotted) ∧
      (pairDiagram h' hF hd').link.framing a = n ∧
      Kirby.IsSplitUnknot (pairDiagram h' hF hd').link.toLink a := by
  have : Subsingleton (Fin L.numComponents) := by rw [hL]; infer_instance
  let l₀ : Fin L.numComponents := ⟨0, by omega⟩
  let ι := sumEmbedding (Function.Embedding.refl (Fin F.numComponents))
    (Fin.castAddEmb L.numComponents : Fin G.numComponents ↪ Fin (G.join L hGL).numComponents)
  obtain ⟨hsub, hfr, hdot⟩ := sublink_sumEmbedding h h' (Function.Embedding.refl _)
    (Fin.castAddEmb L.numComponents : Fin G.numComponents ↪ Fin (G.join L hGL).numComponents)
    (fun i => ⟨rfl, rfl⟩) fun i => ⟨SpatialFramedLink.join_curve_left hGL i,
      SpatialFramedLink.framingNumber_join_left hGL i⟩
  let a : Fin (F.numComponents + (G.numComponents + L.numComponents)) :=
    Fin.natAdd F.numComponents (Fin.natAdd G.numComponents l₀)
  have hval : ∀ i, (ι i).val = i.val := fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [ι, sumEmbedding]
  have ha : a.val = F.numComponents + G.numComponents := by simp [a, l₀]
  have hι : Set.range ι = {a}ᶜ := by
    ext k
    constructor
    · rintro ⟨i, rfl⟩ (e : ι i = a)
      have := i.isLt
      rw [← e, hval] at ha
      omega
    · intro hk
      have hk' : k.val ≠ a.val := fun e => hk (Fin.ext e)
      have := k.isLt
      exact ⟨⟨k.val, by omega⟩, Fin.ext (hval _)⟩
  have hdots : ι '' pairDots h = pairDots h' := by
    ext k
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hdot i).2 hi
    · intro (hk : k.val < F.numComponents)
      exact ⟨⟨k.val, hk.trans_le (Nat.le_add_right _ _)⟩, hk, Fin.ext (hval _)⟩
  refine ⟨hdots ▸ exists_discs_of_sublink_eq hd ι hsub, a, ι, ?_, hι, hsub, hfr, hdot, ?_,
    Knot.stereoInv ∘ d, Knot.contMDiff_stereoInv.comp hds.contMDiff,
    Knot.stereoInv_injective.comp_injOn hinj, fun w hw => ?_, fun t => ?_, fun k hk t => ?_⟩
  · show ¬ (a.val < F.numComponents)
    omega
  · exact (SpatialFramedLink.framingNumber_join_right h' _).trans
      ((SpatialFramedLink.framingNumber_join_right hGL l₀).trans (hLn l₀))
  · rw [mfderiv_comp w (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))
      (hds.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (Knot.mfderiv_stereoInv_injective _).comp (himm w (mem_closedBall_zero_iff.1 hw))
  · refine congrArg Knot.stereoInv (Eq.trans ?_ ((congrFun ((SpatialFramedLink.join_curve_right h'
      _).trans (SpatialFramedLink.join_curve_right hGL l₀)) _).trans (hrim l₀ _)).symm)
    rw [Canon.rimPoint_eq]
    congr 3
    push_cast
    field_simp
  · show Knot.stereoInv ((F.join (G.join L hGL) h').curve k _) ∉ _
    rintro ⟨z, hz, e⟩
    obtain ⟨i, rfl⟩ : k ∈ Set.range ι := hι ▸ hk
    have hz' := Knot.stereoInv_injective e
    refine hmiss z (mem_closedBall_zero_iff.1 hz) ?_
    rw [hz', image_toFramedLink F, image_toFramedLink G]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine .inr (mem_iUnion.2 ⟨i, (2 * Real.pi)⁻¹ * t, ?_⟩)
      rw [show ι (Fin.castAdd _ i) = Fin.castAdd _ i from Fin.ext (hval _)]
      exact (congrFun (SpatialFramedLink.join_curve_left h' i) _).symm
    · refine .inl (mem_iUnion.2 ⟨i, (2 * Real.pi)⁻¹ * t, ?_⟩)
      rw [show ι (Fin.natAdd _ i) = Fin.natAdd _ (Fin.castAdd _ i) from Fin.ext (hval _)]
      exact ((congrFun (SpatialFramedLink.join_curve_right h' _) _).trans
        (congrFun (SpatialFramedLink.join_curve_left hGL i) _)).symm

/-- A new loop of framing number zero on the edge of a disc off a pair adds a distant unknot to
its diagram. -/
theorem isUnknotAddition_pairDiagram {F G L : SpatialFramedLink} (hGL : G.IsApart L)
    (h : F.IsApart G) (h' : F.IsApart (G.join L hGL)) (hF : ∀ i, F.framingNumber i = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h).toLink (pairDots h) Δ)
    (hL : L.numComponents = 1) (hLn : ∀ i, L.framingNumber i = 0)
    {d : ℂ → EuclideanSpace ℝ (Fin 3)} (hds : ContDiff ℝ ∞ d)
    (himm : ∀ z, ‖z‖ ≤ 1 → Injective (fderiv ℝ d z)) (hinj : InjOn d (closedBall 0 1))
    (hrim : ∀ i t, L.curve i t = d (rimPoint t))
    (hmiss : ∀ z, ‖z‖ ≤ 1 → d z ∉ G.toFramedLink.image ∪ F.toFramedLink.image) :
    ∃ hd', (pairDiagram h hF hd).IsUnknotAddition (pairDiagram h' hF hd') :=
  exists_splitUnknot_pairDiagram hGL h h' hF hd hL hLn hds himm hinj hrim hmiss

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- **Births of indices two and three in readings.** If a diagram is read on a node, some node
isotopic to one born from it has a reading which adds a distant unknot to an
isotopic diagram. -/
theorem exists_isReading_of_isBirthTwoThree [T2Space M] {N N' : Cerf.Node M} (hN : N.IsRegular)
    (hN' : N'.IsRegular) (h : N.IsBirthTwoThree N') {o : Manifold.Orientation (𝓡 4) M}
    {D : KirbyDiagram} (hD : IsReading N o D) :
    ∃ (N'' : Cerf.Node M) (D₁ D₂ : KirbyDiagram), N''.IsRegular ∧ N'.IsTubeIsotopy N'' ∧
      IsReading N'' o D₂ ∧ D.IsIsotopic D₁ ∧ D₁.IsUnknotAddition D₂ := by
  obtain ⟨Y, j, T, F, G, e, hFG, b, q, hj, hT, hp, hF, hm, hq⟩ := hD
  obtain ⟨hd, hiso⟩ :=
    exists_isIsotopic_pairDiagram hFG (framingNumber_eq_zero_of_linkingMatrix hF) hm hq
  obtain ⟨N'', T', L, hGL, e'', hN'', htub, hj'', hT', hp', hL, hLn, d, hds, himm, hinj, hrim,
    hmiss⟩ := exists_pairPresentation_of_isBirthTwoThree hN hN' h hj hT hp
  have h' : F.IsApart (G.join L hGL) := isApart_of_disjoint hp'.1.symm
  obtain ⟨hd', hadd⟩ := isUnknotAddition_pairDiagram hGL hFG h'
    (framingNumber_eq_zero_of_linkingMatrix hF) hd hL hLn hds himm hinj hrim hmiss
  exact ⟨N'', _, _, hN'', htub, isReading_pairDiagram hj'' hT' hp' hF h' hd',
    hiso, hadd⟩

end HandleCalculus

end
