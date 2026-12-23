import Canon.Lemmas.GukovManolescu.TrefoilSum.Surgery
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.Presentation
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.TwinSurgery
import Canon.Lemmas.ShortProofs.SurgeryHQFT.SurgeryMapSource

/-!
# Surgeries on the sum of two trefoils

The surgery with coefficient `-1 / r` on the connected sum of two positive trefoils is the plumbed
manifold of two stars joined to a vertex of weight `-12` that carries a leaf of weight `r`.

## Main results

* `GukovManolescu.TrefoilSum.exists_isPlumbingPresentation`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff
open Metric Knot Knot.SphereTube Plumbing Manifold3
open Disproofs.GukovManolescu (twinParent twinWeight twinGraph)

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- Isotopic knots have the same surgeries. -/
theorem exists_isKnotSurgery_of_isotopicB
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (h : K.IsotopicB K') {p r : ℤ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
    {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} (hψ : IsKnotSurgery K p r o ψ) :
    ∃ ψ' : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M, IsKnotSurgery K' p r o ψ' := by
  obtain ⟨F, hF, h0, h1⟩ := h.exists_diffeomorph_family_sphere
  have hΦ := Manifold.Orientation.preserves_of_diffeomorph_family (Manifold.sphereOrientation 3)
    F hF h0 1
  obtain ⟨U, hU⟩ := hψ
  obtain rfl : K.mapDiffeo (F 1) = K' := Link.ext h1
  refine ⟨ψ ∘ (F 1).symm, U.mapDiffeo (F 1), ?_⟩
  rw [Export.SphereGluing.sphereLinkingNumber_corePair_of_eq (T := U) (i := 0) (F 1) hΦ
    fun p => rfl]
  exact hU.mapDiffeo (F 1) hΦ

/-- **Surgeries on the sum of two positive trefoils**: those with the coefficients `-1 / r` are
plumbed manifolds. -/
theorem exists_isPlumbingPresentation
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsSphereConnectedSum (torusKnot 2 3 (by decide)) (torusKnot 2 3 (by decide)) K) (r : ℕ) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M) (o : Manifold.Orientation (𝓡 3) M)
      (ψ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 8) (V : Tube L),
      IsKnotSurgery K (-1) r o ψ ∧ (twinGraph r).IsPlumbingPresentation V o φ := by
  obtain ⟨L, T, g, K₀, U, h, h0, hT, hw, hg, hU, hUg, hK₀⟩ :=
    exists_isSurgeryMap_isSphereConnectedSum
  have hf := Disproofs.GukovManolescu.framing_twinKnot h hT hw hg U hU hUg
  -- the surgery on the knot
  obtain ⟨M, _, _, _, o, hM⟩ := exists_isOrientedDehnSurgery_sphere U hU
    (p := fun _ => -1) (q := fun _ => (r : ℤ)) fun _ => isCoprime_one_left.neg_left
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hM
  obtain ⟨ψ', hψ'⟩ := exists_isKnotSurgery_of_isotopicB (hK₀.isotopic hK) (p := -1) (r := r)
    (o := o) (ψ := ψ) ⟨U, by simpa [hf] using hψ⟩
  -- the surgery on all seven circles
  let e : Fin 7 ≃ Fin 7 := finRotate 7
  have he : ∀ i : Fin 6, e i.castSucc = Fin.succAboveEmb 0 i := by decide
  have hl : (0 : Fin 7) = e (Fin.last 6) := by decide
  have hg' := hg.of_equiv ((T.sublink e.toEmbedding).sublink Fin.castSuccEmb) (Equiv.refl _)
    fun i x => congrArg (fun a => T a x) (he i)
  have h7 : IsSurgeryMap (Manifold.sphereOrientation 3) T (Pi.single 0 (-1))
      (Function.update 1 0 (r : ℤ)) o (ψ ∘ g) := by
    convert (hg'.snoc (T := T.sublink e.toEmbedding) (fun i => hT _) (fun _ _ => rfl)
      (fun x => (hUg 0 x).trans (congrArg (fun a => g (T a x)) hl)) hψ).of_equiv T e.symm fun i x =>
        (congrArg (fun a => T a x) (e.apply_symm_apply i)).symm using 1 <;>
    · funext i
      fin_cases i <;> rfl
  -- a leaf instead of the coefficient
  obtain ⟨φ, hφ, -⟩ := h7.exists_split 0 0
  have h8 : IsSurgeryMap (Manifold.sphereOrientation 3)
      ((T.splitTube 0 0 hT).twist (Pi.single (Fin.last 7) (r : ℤ))) 0 1 o φ := by
    convert (hφ _ (T.splitTube 0 0 hT) (T.splitTube_castSucc 0 0 hT) (T.splitTube_last 0 0 hT)
      (T.preservesOrientation_splitTube 0 0 hT)).twist (Pi.single (Fin.last 7) (r : ℤ)) using 1 <;>
    · funext i
      fin_cases i <;> simp [Fin.snoc]
  have ht := Disproofs.GukovManolescu.isMeridianTree_withMeridianLink h hT (j := 0)
    (par := twinParent) (by decide)
  have hchain : IsChainedLink (twinGraph r).graph (T.withMeridianLink 0) := by
    refine ht.isChainedLink (Function.Embedding.refl _) strictMono_id
      (fun i hi => ⟨⟨twinParent i, (ht i hi).1.trans i.isLt⟩, rfl⟩) (fun i hi t => ?_)
      (Equiv.refl _) (fun _ _ => rfl) (Disproofs.GukovManolescu.isTree_twinGraph r)
      fun i j hi hj => Or.inl ⟨hi, hj.symm⟩
    obtain rfl : i = (0 : Fin 7).castSucc := Fin.ext hi
    exact (T.withMeridianLink_castSucc 0 0 t).trans (h0 t)
  have hframe : (twinGraph r).HasFramings
      ((T.splitTube 0 0 hT).twist (Pi.single (Fin.last 7) (r : ℤ))) := fun i => by
    rw [Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation
      (T.preservesOrientation_splitTube 0 0 hT)]
    induction i using Fin.lastCases with
    | last =>
      rw [Disproofs.GukovManolescu.framing_splitTube_last, Pi.single_eq_same, zero_add]
      rfl
    | cast a =>
      rw [Disproofs.GukovManolescu.framing_splitTube_castSucc, hw,
        Pi.single_eq_of_ne (Fin.castSucc_ne_last _), add_zero]
      fin_cases a <;> rfl
  obtain ⟨L', V, hV⟩ :=
    FurtherTheorems.PlumbedSurgery.exists_isPlumbingPresentation ⟨hchain, hframe⟩ h8
  exact ⟨M, _, _, _, o, ψ', φ, L', V, hψ', hV⟩

end GukovManolescu.TrefoilSum

end
