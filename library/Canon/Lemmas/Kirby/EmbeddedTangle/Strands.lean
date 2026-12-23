/-
Strands below and above Kirby tangles in the cube, and horizontal shears.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PartMoves
import Canon.Lemmas.Kirby.EmbeddedTangle.Plain
import Canon.Lemmas.Kirby.EmbeddedTangle.PlainMoves

/-!
# Strands and horizontal shears

Strands that are drawn by an identity may be put below or above a Kirby tangle, and a horizontal
shear that does nothing near the bottom and the top moves a Kirby tangle by an isotopy.

## Main results

* `Kirby.CubeTangle.IsStack.isIsotopic_of_id_above`,
  `Kirby.CubeTangle.IsStack.isIsotopic_of_id_below`: strands are units of the juxtaposition.
* `Kirby.CubeTangle.isIsotopic_of_xShear`: horizontal shears.
-/

open CategoryTheory Function Set TangleB FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open scoped ContDiff

/-- The derivative of a horizontal shear. -/
theorem TangleB.fderiv_xShearMap {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (xShearMap χ) p v = xShearVec χ p v := by
  have h := hasDerivAt_xShearMap hχ (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have h' := ((contDiff_xShearMap hχ contDiff_id).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  simpa using h'.unique h

noncomputable section

namespace Kirby.CubeTangle

variable {X Y X' Y' : Finset ℝ} {n : ℕ} {A B : Undotted} {T : A ⟶ B} {K K' : CubeTangle X Y}
  {χ : ℝ × ℝ → ℝ}

theorem IsIsotopic.twoEquivalent (h : K.IsIsotopic K') : K.TwoEquivalent K' :=
  .rel _ _ (Or.inl h)

/-- The numbers of the ends of a plain Kirby tangle. -/
theorem IsPlain.card_eq (h : K.IsPlain T) : X.card = A.rank ∧ Y.card = B.rank := by
  constructor
  · rw [← K.source_eq, K.toKirbyTangle.card_source, h.2.length_botWord]
  · rw [← K.target_eq, K.toKirbyTangle.card_target, h.2.length_topWord]

/-- **Strands above** a Kirby tangle, which are drawn by an identity, do not change its isotopy
class. -/
theorem IsStack.isIsotopic_of_id_above {S : CubeTangle Y Y} (h : K.IsStack S K')
    (hS : S.IsPlain (𝟙 (bundle n))) : K.IsIsotopic K' := by
  obtain ⟨V, hV, hu⟩ := exists_isPlain_strands
    (fun x hx => S.fst_mem_Ioo ((S.mem_source_iff x).1 hx)) hS.card_eq.1
  obtain ⟨K'', h'⟩ := exists_isStack K V
  exact (h'.isIsotopic_of_strands_above hu hV.1).trans (h'.isIsotopic_of_upper h (hV.isIsotopic hS))

/-- **Strands below** a Kirby tangle, which are drawn by an identity, do not change its isotopy
class. -/
theorem IsStack.isIsotopic_of_id_below {S : CubeTangle X X} (h : S.IsStack K K')
    (hS : S.IsPlain (𝟙 (bundle n))) : K.IsIsotopic K' := by
  obtain ⟨V, hV, hu⟩ := exists_isPlain_strands
    (fun x hx => S.fst_mem_Ioo ((S.mem_source_iff x).1 hx)) hS.card_eq.1
  obtain ⟨K'', h'⟩ := exists_isStack V K
  exact (h'.isIsotopic_of_strands_below hu hV.1).trans (h'.isIsotopic_of_lower h (hV.isIsotopic hS))

/-! ### Horizontal shears -/

/-- The image of a plain Kirby tangle under a horizontal shear is drawn by the same undotted
tangle. -/
theorem IsPlain.xShear {L : CubeTangle X' Y'} (h : K.IsPlain T) (hχ : IsXShear χ 1)
    (hu : L.undotted = xShearMap χ '' K.undotted) (hd : L.disks = (xShearMap χ '' ·) '' K.disks) :
    L.IsPlain T := by
  have hχ' : IsXShear χ K.toKirbyTangle.width := K.width_eq.symm ▸ hχ
  refine ⟨by rw [hd, h.1, image_empty], (h.2.of_freeEndIsotopic
    (K.toKirbyTangle.freeEndIsotopic_xShear hχ')).of_carrier_eq ⟨fun i t ht => ?_, fun j t => ?_⟩
      L.toKirbyTangle.isBlackboard (K.width_eq.trans L.width_eq.symm)
        (K.height_eq.trans L.height_eq.symm) ?_⟩
  · rw [FramedTangleB.xShear_arcFrame, K.toKirbyTangle.isBlackboard.1 i t ht,
      xShearVec_zero_neg_one_zero]
  · rw [FramedTangleB.xShear_circleFrame, K.toKirbyTangle.isBlackboard.2 j t,
      xShearVec_zero_neg_one_zero]
  · refine Eq.trans ?_ hu.symm
    rw [undotted, ← image_fst_orientedCarrier, ← image_fst_orientedCarrier]
    exact (congrArg (Prod.fst '' ·) (K.toKirbyTangle.toTangleB.orientedCarrier_xShear hχ')).trans
      (by rw [image_image, image_image])

/-- **Horizontal shears** that are the identity near the bottom and the top carry a Kirby tangle to
an isotopic one. -/
theorem isIsotopic_of_xShear (hχ : IsXShear χ 1) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x, ∀ z ∉ Icc δ (1 - δ), χ (x, z) = x) (hu : K'.undotted = xShearMap χ '' K.undotted)
    (hd : K'.disks = (xShearMap χ '' ·) '' K.disks) : K.IsIsotopic K' := by
  let f : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun s => xShearMap fun p => p.1 + s * (χ p - p.1)
  have hs := fun s (hs : s ∈ Icc (0 : ℝ) 1) => hχ.lerp_id hs.1 hs.2
  have hf1 : f 1 = xShearMap χ := by simp [f]
  refine isIsotopic_of_family (f := f) ?_ (fun p => by simp [f, xShearMap]) hδ
    (fun s p hp => by simp [f, xShearMap, h _ _ hp]) (fun s h => (hs s h).xShearMap_injective.injOn)
    (fun s h' p _ => ?_) (fun s h' p => (hs s h').xShearMap_mem_openBox) (hf1 ▸ hu) (hf1 ▸ hd)
    fun p _ => ⟨1, one_pos, by rw [hf1, fderiv_xShearMap hχ.contDiff, xShearVec_zero_neg_one_zero,
      one_smul]⟩
  · exact (contDiff_snd.fst.add (contDiff_fst.mul ((hχ.contDiff.comp
      (contDiff_snd.fst.prodMk contDiff_snd.snd.snd)).sub contDiff_snd.fst))).prodMk
        (contDiff_snd.snd.fst.prodMk contDiff_snd.snd.snd)
  · have hi : Injective (fderiv ℝ (f s) p) := (injective_iff_map_eq_zero _).2 fun v hv =>
      (hs s h').xShearVec_eq_zero ((fderiv_xShearMap (hs s h').contDiff p v).symm.trans hv)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩

end Kirby.CubeTangle

end
