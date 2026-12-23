/-
The double of the product of pants and a double torus, with surfaces in its two copies.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ContinuedPart
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.BothClosings
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.JoinedLetters
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.JoinedDouble
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ConnectedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.DoubleLetters
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.DoubleUnion
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.EndRings
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderUnion

/-!
# Surfaces in the double of pants

The double of the product of pants and a double torus lies in a connected space, in which surfaces
next to the ends of the two copies have a number which is not zero.

## Main result

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.hasLetteredDouble`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The images of surfaces in tubes are surfaces in tubes. -/
theorem HasLetters.exists_isImage {ι : Type} [Fintype ι] {N : ι → Type}
    {X Y : Piece (Fin 2 → ℤˣ) pairTwist} {Φ : ∀ i, ℝ × N i → X} {h : ∀ i, ℝ × N i → ℂ} {m : ι → ℕ}
    {l : List (Place X)} (H : HasLetters Φ h m l) {F : X → Y} (hF : Piece.IsPart F) :
    ∃ l', List.Forall₂ (Place.IsImage F) l l' ∧ HasLetters (fun i z => F (Φ i z)) h m l' := by
  obtain ⟨hl, p, hp, hpl⟩ := H
  have h1 : List.Forall₂ (Place.IsImage F) l (l.map (Place.map hF)) :=
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun p _ => p.isImage_map hF)
  refine ⟨_, h1, (IsSeparated.of_isImage hF h1).1 hl, fun a => (p a).map hF, ?_, fun a => ?_⟩
  · rw [← Multiset.map_coe, hp, Multiset.map_map]
    rfl
  · obtain ⟨s, r, hr, hs, hreg, hfun⟩ := hpl a
    refine ⟨s, r, hr, hs, (congrArg (F '' ·) hreg).trans (image_image _ _ _), fun z hz => ?_⟩
    exact (hF.injective.extend_apply _ _ _).trans (hfun z hz)

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {up low : ℂ → R} {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **The double of the product of pants and a double torus**, with surfaces in the two copies. -/
theorem IsFramedDoubleTorus.hasLetteredDouble (h : IsFramedDoubleTorus up low α n u)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) R) (hR : Surface.IsOfType R 2 0 0)
    (hC : ∀ K : SurfaceNeck, K.complexity = 2 → HasOddFibre K.left K.right → K.HasClosure 16) :
    HasLetteredDouble α h.isStableFrame := by
  -- the parts in the middle
  choose P W τ κ m φ L j ψ ι hL hM hP hPR using fun l =>
    h.exists_hasRingNumbers o hR hC l (b := -1) (by norm_num)
  have hα (l) : PreconnectedSpace (circleProductRoots α l).Cover := by
    obtain ⟨_, _, _, _, hN, -⟩ := h.exists_isFramedNeck l
    exact hN.preconnectedSpace
  have hP' (l) : PreconnectedSpace (P l (-1)).toPiece := by
    have := (hL l).preconnectedSpace
    exact (hM l).preconnectedSpace
  have : ∀ l s, PreconnectedSpace (P l s).toPiece := fun l s => by
    rcases Int.units_eq_one_or s with rfl | rfl
    exacts [hP l, hP' l]
  -- the double and its number
  obtain ⟨S, _, _, _, _, _, _, F, B, b, O, χ, i, V, ξ, σ, w, X, p, q, -, -, hO, hV, hξ, hξ', hX,
    hXc⟩ := exists_isUnion_double h (fun l => P l (-1)) hP' ⟨0, by
      rw [(hM 0).card_eq, (hL 0).card_eq]
      exact one_pos⟩
  obtain ⟨k, a, hk, ha, h0⟩ := h.exists_number_double_ne_zero (fun _ => neg_ne_zero.2 one_ne_zero)
    hPR hO hV hξ hξ' hX hXc
  -- the two copies
  obtain ⟨Y, G, ψ, Λ, hY, hG, H, hψ, ε, hε⟩ :=
    exists_isJoinedPants_double hL hM hO hV hξ hξ' hX hXc
  obtain ⟨a₁, h1, h2⟩ := ha.exists_isImage hG
  have h3 : number Y a₁ ≠ 0 := by
    refine right_ne_zero_of_mul ((hε a a₁ ha.1 h1 fun P hP => ?_).symm.trans_ne h0)
    obtain ⟨-, P', hP', hPl⟩ := ha
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 (hP' ▸ Multiset.mem_coe.2 hP)
    obtain ⟨s, r, hr, hs, hreg, -⟩ := hPl x
    rintro _ ⟨hy, -⟩
    obtain ⟨z, hz, rfl⟩ := hreg.subset hy
    refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
    show |z.1| < _
    linarith [abs_sub_abs_le_abs_sub z.1 s, show |z.1 - s| < r from hz]
  -- the coordinates of the tubes
  obtain ⟨ζ, hζ⟩ := hX.exists_isLongNeck
  have h4 : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-(2 * 1 + 2)) (2 * 1 + 2))
      (G ∘ q ∘ w) := hG.isCylinderMap_comp ((IsLongNeck.isPartOn (L := V.toPiece) (R := O.toPiece)
        (X := X.toPiece) hζ.symm le_rfl).isCylinderMap_comp (hV.isProductPart.isCylinderMap.mono
          (subset_univ _)) isOpen_Ioo fun z hz => by
            rw [mem_ofPred_eq, hV.neckTime_coord, lineEndTime_lt_iff (by norm_num)]
            linarith [abs_lt.2 hz]) isOpen_Ioo
  have h5 (x : Fin 3 × ℤˣ) : IsCylinderMap (𝓡 4) (𝓡 3) (Fin 2 → ℤˣ) (Ioo (-(2 * 1 + 2)) (2 * 1 + 2))
      fun z => G (q (w (z.1, Sheets.mk x.2 (endInclusion α x.1 z.2)))) := by
    have h := (isFrameEmbedding_sheetsMk (J := 𝓡 3) (G := Fin 2 → ℤˣ)
      (f := (endRoots α).liftFrame (endSlicesFrame n u)) (fun _ : ℤˣ => 1) x.2)
    simp only [Units.val_one, Int.cast_one, one_smul] at h
    replace h := h.comp (isFrameEmbedding_endInclusion α x.1)
    exact h4.comp_slices isOpen_Ioo contDiff_id (by simp) (injOn_id _) (fun _ h => h)
      h.isLocalDiffeomorph.contMDiff (fun y => ((h.isLocalDiffeomorph
        y).mfderivToContinuousLinearEquiv (by simp)).bijective) h.injective h.map_smul
  have h6 : Pairwise (Disjoint on fun x : Fin 3 × ℤˣ =>
      (fun z : ℝ × (circleProductRoots α x.1).Cover =>
        G (q (w (z.1, Sheets.mk x.2 (endInclusion α x.1 z.2))))) ''
          {z | z.1 ∈ Ioo (-(2 * 1 + 2)) (2 * 1 + 2)}) := by
    rintro ⟨l, s⟩ ⟨l', s'⟩ hxy
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', hzz'⟩
    have h := congrArg Prod.snd (h4.injOn (x₁ := (z'.1, _)) (x₂ := (z.1, _)) hz' hz hzz')
    obtain rfl : s' = s := congrArg Sheets.index h
    obtain rfl : l' = l := congrArg Sigma.fst (bijective_endInclusion.1 (a₁ := ⟨l', z'.2⟩)
      (a₂ := ⟨l, z.2⟩) (congrArg Sheets.proj h))
    exact hxy rfl
  -- the surfaces in the two copies
  obtain ⟨a₂, h7, h8, h9, h10⟩ := H.exists_isPoint isInvariant_number hY (l := Prod.fst)
    (s := Prod.snd) (by norm_num) h5 h6 (fun x t y => hψ x.2 x.1 t y) (c := fun _ => -1)
    (by norm_num) h2 h3
  refine ⟨Y, ψ, Λ, a₂, hY, H, h7, h8, ?_, h10⟩
  rintro rfl
  obtain ⟨-, P, hP, -⟩ := h2
  rw [List.length_nil, ← Multiset.coe_card, hP, Multiset.card_map, eq_comm,
    Multiset.card_eq_zero] at h9
  exact Multiset.notMem_zero (⟨(0, 1), ⟨0, three_pos.trans_le (hk _)⟩⟩ : Σ x, Fin (k x))
    (h9 ▸ Finset.mem_univ_val _)

end FurtherProofs.PropertyP
