/-
Insertions in tubes around odd tori as insertions in unions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.BoundedTube
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.OddTorus
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TubeField
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ComplementNumber
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfField

/-!
# Tubes around odd tori in unions

A tube around an odd torus is the product of the torus and the plane, which is a half of a long
neck.  The space is cut along the end of a bounded tube.  So the law for insertions in tubes is one
for unions with this half.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.vanishesOnTori`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Insertions in tubes around odd tori give zero** if this is so for the unions of a half with
the product of a torus and the plane, where the insertion is. -/
theorem IsInvariant.vanishesOnTori {n : Counting} (hn : IsInvariant n)
    (h : ∀ (m : Fin 2 → ℤ) (c : HalfTori 1 → ℍ[ℝ]) (s : (torusHalf (.whole 1) m).toPiece → ℍ[ℝ])
      (hs : Piece.IsField s) (hc : ∀ t y, 0 < t → s ((torusHalf (.whole 1) m).neck (t, y)) = c y)
      (L : TwistedHalf (slicesFrame 1) (slicesTurn m) c),
      let R := (torusHalf (.whole 1) m).refield rfl hs hc
      (∀ (X : TwistedSpace) i k T, L.IsUnion R X i k T → X.IsConnected) →
      ∀ (X : TwistedSpace) i k T, L.IsUnion R X i k T →
        ∀ (l : List (Place L.toPiece)) (p : Place R.toPiece) (l' : List (Place X.toPiece))
          (p' : Place X.toPiece), (∀ q ∈ l, q.region ⊆ {x | L.neckTime x < 1}) →
          p.region ⊆ {x | R.neckTime x < 1} → List.Forall₂ (Place.IsImage i) l l' →
          Place.IsImage k p p' → IsSeparated (l' ++ [p']) → n X (l' ++ [p']) = 0) :
    VanishesOnTori n := by
  intro X j hX hj p l hl hp hlj
  let mk := torusPiece.mk 0 isLocalFrameOn_planeFrame
  let B := torusBase 0 isLocalFrameOn_planeFrame
  have hB : ContMDiff (𝓡 4) (𝓘(ℝ, ℂ).prod (𝓡 2)) ∞ B := RootData.contMDiff_base
  have hBmk (z v) : (B (mk (z, v))).1 = z :=
    congrArg Prod.fst (torusPiece.base_mk 0 isLocalFrameOn_planeFrame (z, v))
  -- the surface is in a bounded tube
  have h1 : IsCompact (j ⁻¹' p.zeros) :=
    (hj.isOpenEmbedding.isInducing.isCompact_preimage_iff fun x hx => hp hx.1).2 p.isCompact
  obtain ⟨b, hb⟩ := (h1.image (continuous_norm.comp (continuous_fst.comp hB.continuous))).bddAbove
  let ρ := 2 * |b| + 1
  have hρ : 0 < ρ := by positivity
  obtain ⟨s, hs, hsj⟩ := X.exists_isComplexField_tube hj (4 * ρ)
  obtain ⟨m, φ, T, hφ, hT, hT1, hφj⟩ := exists_isTurn_tube hj hρ
  let X₁ := X.refield hs
  let s₁ (x : (torusHalf (.whole 1) m).toPiece) : ℍ[ℝ] := s (φ x)
  have hs₁ : Piece.IsField s₁ := ⟨hs.contMDiff.comp hφ.contMDiff, fun x => hs.mul_self _, fun g x =>
    (congrArg s (hφ.map_smul g x)).trans (hs.smul g _)⟩
  have hc (t : ℝ) (y) (ht : 0 < t) : s₁ ((torusHalf (.whole 1) m).neck (t, y)) =
      s₁ ((torusHalf (.whole 1) m).neck (1, y)) := by
    obtain ⟨ζ, x, rfl⟩ := isTorusUnion_slicePoint.exists_eq y
    simp only [s₁]
    rw [neck_torusHalf_whole m ζ ht, neck_torusHalf_whole m ζ one_pos, hφj, hφj,
      hsj _ _ (norm_squareMap_le hρ _), hsj _ _ (norm_squareMap_le hρ _)]
  let R := (torusHalf (.whole 1) m).refield rfl hs₁ hc
  have hH : IsUnitHomotopy (X := R.toPiece) (fun _ => 1) (fun _ => 1) :=
    ⟨contMDiff_const, fun _ => norm_one, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨L, l₁, hL⟩ := X₁.exists_isComplement R rfl (φ := φ) hφ (U := T) hT
    (H := fun _ => 1) (K := fun _ => 1)
    (by rwa [show T.left = fun _ => 1 from funext fun x => (hT1 x).1])
    (by rwa [show T.right = fun _ => 1 from funext fun x => (hT1 x).2]) fun x => by
      rw [(hT1 x).1, star_one, one_mul, mul_one]
      rfl
  -- the other surfaces are off the tube
  have h2 : closure (range φ) ⊆ range j := by
    refine (closure_minimal (t := j '' (B ⁻¹' (Metric.closedBall 0 (4 * ρ) ×ˢ univ))) ?_
      ((RootData.isCompact_preimage_base ((isCompact_closedBall _ _).prod isCompact_univ)).image
        hj.contMDiff.continuous).isClosed).trans (image_subset_range _ _)
    rintro _ ⟨x, rfl⟩
    obtain ⟨ζ, q, rfl⟩ := (isTorusAtlas_sheetCoordinates m).exists_eq x
    refine ⟨_, ⟨?_, trivial⟩, (hφj ζ q).symm⟩
    rw [mem_closedBall_zero_iff, hBmk]
    exact norm_squareMap_le hρ _
  have h3 : p.zeros ⊆ φ '' {x | R.neckTime x < 1 / 2} := fun y hy => by
    obtain ⟨x, rfl⟩ := hp hy.1
    obtain ⟨⟨w, v⟩, rfl⟩ := torusPiece.exists_mk_eq 0 isLocalFrameOn_planeFrame x
    have h4 := hb (mem_image_of_mem _ (show mk (w, v) ∈ j ⁻¹' p.zeros from hy))
    rw [Function.comp_apply, Function.comp_apply, hBmk] at h4
    obtain ⟨z, hz, hz3⟩ := exists_squareMap_eq hρ (w := w) (by linarith [le_abs_self b])
    refine ⟨sheetCoordinates m 1 (v, z), ?_, (hφj _ _).trans ?_⟩
    · show (torusHalf (.whole 1) m).neckTime _ < 1 / 2
      rw [neckTime_sheetCoordinates, PuncturedPlane.outerTime_of_le hz3]
      norm_num
    · simp [hz]
  have h4 : X₁.IsConnected := hX
  obtain ⟨X', i, k, hu, hX', l', p₁, a', p', h5, h6, h7, h8, h9, ε, h10⟩ :=
    hL.exists_number hn h4 hφ le_rfl (fun q hq => (hlj q hq).mono_right h2) h3 hl
  have h11 := h m _ s₁ hs₁ hc L (fun X'' i k T h => hu.isConnected h hX') X' i k 1 hu l' p₁ a' p' h5
    h6 h7 h8 h9
  have h12 (i : Fin 4) (x : X) : X.frame i x =
      ∑ j, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j • X.frame j x := by simp [Matrix.one_apply]
  obtain ⟨δ, hδ⟩ := hn.part (X := X₁) (Y := X) (f := id) h4 (Piece.IsPart.id (X := X.toPiece))
    Function.surjective_id ⟨∅, isCompact_empty, fun x _ => ⟨1, one_mem _, fun i =>
      (congrArg (fun B => B (X.frame i x)) (mfderiv_id (M := X))).trans (h12 i x)⟩⟩
  rw [hδ (p :: l) (p :: l) hl (List.forall₂_same.2 fun q _ => ⟨(image_id _).symm, fun _ _ => rfl⟩),
    h10, h11, mul_zero, mul_zero]

end FurtherProofs.PropertyP
