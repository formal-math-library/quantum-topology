/-
Links through the cylinder over a surface with rings round the strands of the banded points.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.FramedBands
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingLinks

/-!
# Links with pictures and rings at all points

A 3-manifold with a tangle, the cylinder over a surface with banded points and a test are glued.
In the cylinder every point carries one of several flat pictures and some rings round its strands,
and further closed bands lie off the points.  The links of the closed manifold for all choices of
the pictures and rings are compared in coordinates round one point.

## Main results

* `FurtherNotions.PointAction.exists_splitLinks`
-/

noncomputable section

open BordismB Function Set Bundle
open Canon.BHMVPlanar (slabMap framed_image_planarLift)
open Canon.Skein (IsPositiveEmbedding vertical)
open Canon.Skein.BoxAlgebra (IsPlanarOver flatPt mem_planarLift_iff)
open Canon.Skein.Encircling (meridianAt planarLift)
open Canon.Skein.LineKink (Space framed)
open GilmerMasbaum
open WRT (BandedPoints IsSwept PointFilling)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- The ring round a banded point at the level `t`, of the half width `η`. -/
def ringAt {S : ClosedOrientedManifold 2} (e : EuclideanSpace ℝ (Fin 2) → S.carrier)
    (g : ℝ → ℝ) (η t : ℝ) : Set (cylinder S).carrier :=
  ringChart e g '' {q | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1 - t| ≤ η}

section Links

variable {S : ExtendedSurface} {P : BandedPoints S} {θ : ℝ → ℝ} (hθ : IsPictureLevels θ 1)
  (hθτ : ∀ v ∈ Icc (-22 : ℝ) 22, θ v = Real.sigmoid (7 / 2 - v))
  {E : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
  (hEs : ∀ i, ContMDiff (𝓡 2) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
  (hEo : ∀ i, (Manifold.Orientation.euclidean 2).Preserves S.surface.orientation (E i))
  (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j)))
  (hE : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, E i !₂[t, 0] = P.interval i t)
  {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg' : ∀ y, 0 < deriv g y)
  (hgl : ∀ y, |y| ≤ 1 → g y = 7 / 2 + 11 / 2 * y) (hgb : ∀ y, |g y| < 11)
  {ι : Fin P.count → Type*} {N M : ∀ l, ι l → ℕ} {b : ∀ l s, Fin (N l s) → ℝ × ℝ → ℝ × ℝ}
  {a : ∀ l s, Fin (M l s) → ℝ × ℝ → ℝ × ℝ} {W : ∀ l, ι l → Set (ℝ × ℝ)}
  (hpic : ∀ l s, IsFlatPicture (P.colour l) (P.colour l) (stickSet (P.colour l) (W l s)) (b l s)
    (a l s))
  (hW : ∀ l s, ∀ w ∈ W l s, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1)
  {τ : ∀ l, ι l → Finset ℝ} {η : ℝ} (hη : 0 < η)
  (hτ : ∀ l s, ∀ t ∈ τ l s, ∀ t' ∈ τ l s, t ≠ t' → 2 * η < |t - t'|)
  {Z : Set (cylinder S.surface).carrier}
  {Q : Set (TangentBundle (𝓡∂ (2 + 1)) (cylinder S.surface).carrier)}
  (hZ : IsFramedBands (𝓡∂ (2 + 1)) Z Q)
  (hZE : ∀ w ∈ Z, ∀ i, (cylinderDiffeomorph S.surface w).2 ∉ range (E i))
  (F : PointFilling P) (t : PointFilling.Test P) (WZ : ExtendedBordismB F.1.1 S)
  {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
  {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
  {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
  {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
  (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
    WZ j₁ j₂) (hX : WZ.IsGluing t.2.1 X g₁ g₂)
include hθ hθτ hEs hEi hEo hEd hE hg hg' hgl hgb hpic hW hη hτ hZ hZE hj hX

/-- **Links with pictures and rings at all points.** -/
theorem exists_splitLinks :
    ∃ (ψ : Fin P.count → Space → X.toBordismB.toOther.carrier)
      (L : (∀ l, ι l) → Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      (∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
        (ψ i)) ∧
      (∀ σ, IsSwept X (L σ) (g₁ '' (j₁ '' F.2.2.1 ∪
        j₂ '' ((Z ∪ ⋃ l, ⋃ t ∈ τ l (σ l), ringAt (E l) g η t) ∪ ⋃ l, pictureChart P θ l ''
          (Skein.bandSet (b l (σ l)) ∪ Skein.arcSet (a l (σ l))))) ∪ g₂ '' t.2.2.1)) ∧
      (∀ i σ, τ i (σ i) = ∅ →
        IsPlanarOver (ψ i) (L σ) (ringPlane g ⁻¹' stickSet (P.colour i) (W i (σ i)))) ∧
      (∀ i σ σ', (∀ l ≠ i, σ l = σ' l) → W i (σ i) = W i (σ' i) → τ i (σ i) = ∅ →
        (L σ').support = (L σ).support ∪
          framed (Canon.collarModel 2) (ψ i) '' ⋃ t ∈ τ i (σ' i), meridianAt t) ∧
      ∀ i σ σ', (∀ l ≠ i, σ l = σ' l) → τ i (σ i) = ∅ → τ i (σ' i) = ∅ →
        {z ∈ (L σ).support | z.proj ∉ range (ψ i)} =
          {z ∈ (L σ').support | z.proj ∉ range (ψ i)} := by
  classical
  have hΦ := fun l => isPositiveEmbedding_spotMap (hEs l) (hEi l) (hEo l)
  have hφ : ∀ l, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ (spotMap (E l) ∘ slabMap id)) := fun l =>
    Canon.BHMVPlanar.isPositiveEmbedding_slabMap_id.comp (hΦ l).2.1 (hΦ l).1.injective
      (hΦ l).isOrientationPreserving
  obtain ⟨O, V, hO, hV, hlink⟩ := exists_throughLinks P (θ := fun _ => θ) (fun _ => hθ) hφ
    (fun l l' h => (disjoint_range_spotMap (hEd h)).mono (range_comp_subset_range _ _)
      (range_comp_subset_range _ _))
    (fun l p => isInteriorPoint_spotMap _) (fun l z hz => spotMap_flatPt hθ hθτ (hE l) hz)
    P.colour P.colour F t WZ hj hX
  set Ψ : (cylinder S.surface).carrier → X.toBordismB.toOther.carrier :=
    X.toBordismB.toOtherDiffeomorph ∘ g₁ ∘ j₂
  have hΨi : Injective Ψ := X.toBordismB.toOtherDiffeomorph.injective.comp
    (hX.1.injective_left.comp hj.1.injective_right)
  have hΨs : ContMDiff (𝓡∂ (2 + 1)) (Canon.collarModel 2) ∞ Ψ :=
    X.toBordismB.toOtherDiffeomorph.contMDiff.comp
      (hX.1.contMDiff_left.comp hj.1.contMDiff_right)
  have hΨp : ∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
      (Ψ ∘ spotMap (E i)) := fun i =>
    (isPositiveEmbedding_through hj.1 hX.1 (hΦ i) fun p => isInteriorPoint_spotMap p).2
  have hH : ContDiff ℝ ∞ (ringPlane g) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hg.comp contDiff_snd)
  let ψ : Fin P.count → Space → X.toBordismB.toOther.carrier := fun i => Ψ ∘ ringChart (E i) g
  have hψ : ∀ i, IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
      (ψ i) := fun i =>
    (isPositiveEmbedding_ringPlane hg hg').comp (hΨp i).2.1 (hΨp i).1.injective
      (hΨp i).isOrientationPreserving
  -- the framed point over a point of the window
  let gr : Fin P.count → ℝ × ℝ →
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier :=
    fun l w => ⟨Ψ (pictureChart P θ l w), V (Ψ (pictureChart P θ l w))⟩
  have key : ∀ i q, ringPlane g q ∈ pictureWindow →
      framed (Canon.collarModel 2) (ψ i) (flatPt q, vertical) = gr i (ringPlane g q) :=
    fun i q hq => by
      obtain ⟨h1, h2⟩ := abs_lt.1 (hgb q.2)
      have hz : ringPlane g q ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2) :=
        ⟨hq.1, by show -(43 / 2) ≤ g q.2; linarith, by show g q.2 ≤ 43 / 2; linarith⟩
      have hz' : ringPlane g q ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22 :=
        ⟨hq.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      have e : framed (Canon.collarModel 2) (ψ i) (flatPt q, vertical) =
          framed (Canon.collarModel 2) ((Ψ ∘ spotMap (E i)) ∘ slabMap id)
            (flatPt (ringPlane g q), vertical) :=
        (tangentMap_comp_at (f := slabMap (ringPlane g)) _
          ((hΨp i).2.1.mdifferentiableAt (by simp))
          ((Canon.BHMVPlanar.contDiff_slabMap hH).contMDiff.mdifferentiableAt (n := ∞)
            (by simp))).trans
          ((congrArg (tangentMap (𝓡 3) (Canon.collarModel 2) (Ψ ∘ spotMap (E i)))
            (framed_slabMap_flatPt hH q)).trans
            (tangentMap_comp_at (f := slabMap id) _ ((hΨp i).2.1.mdifferentiableAt (by simp))
              ((Canon.BHMVPlanar.contDiff_slabMap contDiff_id).contMDiff.mdifferentiableAt (n := ∞)
                (by simp))).symm)
      have hs := spotMap_flatPt hθ hθτ (hE i) hz'
      refine e.trans (TotalSpace.ext (congrArg Ψ hs) (heq_of_eq ?_))
      exact (hV i _ hz).symm.trans (congrArg (fun x => V (Ψ x)) hs)
  have hst : ∀ l v, stickSet (P.colour l) (W l v) ⊆ pictureWindow := fun l v w hw =>
    (hpic l v).subset_window ((hpic l v).core_subset hw)
  have hgr : ∀ s : Fin P.count → Set (ℝ × ℝ), (fun z => (⟨z, V z⟩ :
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier)) ''
        (Ψ '' ⋃ l, pictureChart P θ l '' s l) = ⋃ l, gr l '' s l := fun s => by
    simp only [image_iUnion, image_image]
    rfl
  -- the rings
  have hsm : ∀ l, ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (ringChart (E l) g) := fun l =>
    (contMDiff_spotMap (hEs l)).comp (Canon.BHMVPlanar.contDiff_slabMap hH).contMDiff
  have himm : ∀ l p, Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (ringChart (E l) g) p) := fun l p => by
    rw [ringChart, mfderiv_comp p ((contMDiff_spotMap (hEs l)).mdifferentiableAt (by simp))
      ((Canon.BHMVPlanar.contDiff_slabMap hH).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    exact (preserves_spotMap (hEs l) (hEo l) _).bijective_mfderiv.injective.comp
      ((isPositiveEmbedding_ringPlane hg hg').bijective_mfderiv p).injective
  have hinj : ∀ l, Injective (ringChart (E l) g) := fun l =>
    (injective_spotMap (hEi l)).comp (isPositiveEmbedding_ringPlane hg hg').1.injective
  have hrg : ∀ l t, ringAt (E l) g η t ⊆ range (spotMap (E l)) := fun l t => by
    rintro _ ⟨q, -, rfl⟩
    exact ⟨_, rfl⟩
  have hring : ∀ σ : ∀ l, ι l, IsFramedBands (𝓡∂ (2 + 1))
      (Z ∪ ⋃ l, ⋃ t ∈ τ l (σ l), ringAt (E l) g η t)
      (Q ∪ ⋃ l, ⋃ t ∈ τ l (σ l), framed (𝓡∂ (2 + 1)) (ringChart (E l) g) '' meridianAt t) := by
    refine fun σ => hZ.union (.iUnion (fun l => .biUnion (fun t _ =>
      isFramedBands_ring (hsm l) (hinj l) (himm l) (fun p => isInteriorPoint_spotMap _) hη) ?_) ?_)
      ?_
    · intro t ht t' ht' h
      rw [Function.onFun, disjoint_left]
      rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ ⟨q', ⟨-, hq'⟩, e⟩
      obtain rfl := hinj l e
      have := hτ l (σ l) t ht t' ht' h
      have := abs_sub_le t (q' 1) t'
      rw [abs_sub_comm] at hq
      linarith
    · exact fun l l' h => disjoint_iUnion₂_left.2 fun t _ => disjoint_iUnion₂_right.2 fun t' _ =>
        (disjoint_range_spotMap (hEd h)).mono (hrg l t) (hrg l' t')
    · refine disjoint_iUnion_right.2 fun l => disjoint_iUnion₂_right.2 fun t _ =>
        disjoint_left.2 fun x hx hx' => hZE x hx l ?_
      obtain ⟨p, rfl⟩ := hrg l t hx'
      exact ⟨_, (cylinderDiffeomorph_spotMap p).2.symm⟩
  -- the links
  have hL : ∀ σ : ∀ l, ι l,
      ∃ L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
        IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪
          j₂ '' ((Z ∪ ⋃ l, ⋃ t ∈ τ l (σ l), ringAt (E l) g η t) ∪ ⋃ l, pictureChart P θ l ''
            (Skein.bandSet (b l (σ l)) ∪ Skein.arcSet (a l (σ l))))) ∪ g₂ '' t.2.2.1) ∧
        L.support = O ∪ (⋃ l, gr l '' stickSet (P.colour l) (W l (σ l))) ∪
          (tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ '' Q ∪
            ⋃ l, ⋃ t ∈ τ l (σ l), framed (Canon.collarModel 2) (ψ l) '' meridianAt t) := fun σ => by
    obtain ⟨k, b₀, W₀, hb, hB, hW₀, hQ⟩ := hring σ
    have hdis : ∀ l, Disjoint (Skein.bandSet b₀) (pictureChart P θ l ''
        (Skein.bandSet (b l (σ l)) ∪ Skein.arcSet (a l (σ l)))) := fun l => by
      rw [hB, disjoint_left]
      rintro _ hx ⟨z, hz, rfl⟩
      have hz' := (hpic l _).subset_window hz
      rcases hx with hx | hx
      · refine hZE _ hx l ?_
        rw [(pictureChart_coords (P := P) hθ l hz'.2).2, ← hE l _ (window_arg_mem hz'.1)]
        exact mem_range_self _
      · obtain ⟨l', hx⟩ := mem_iUnion.1 hx
        obtain ⟨t, ht, q, ⟨hq, -⟩, e⟩ := mem_iUnion₂.1 hx
        obtain ⟨-, h1, h2, -⟩ := eq_of_spotMap_eq hθ hEi hEd hE hz' e
        have h1' : 3 + 24 * q 0 = z.1 := h1
        have h2' : 1 / 2 + 2 * q 2 = 1 / 2 := h2
        have h5 := hz'.1.1
        have h6 := hz'.1.2
        nlinarith
    obtain ⟨L, h1, h2⟩ := hlink (fun l => hpic l (σ l)) (fun l => edge_stick (hW l (σ l))) hb
      hb.2.2.2.2 hW₀ hdis
    refine ⟨L, hB ▸ h1, h2.trans ?_⟩
    rw [hgr, hQ, image_union]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl ?_)
    simp only [image_iUnion, image_image]
    refine iUnion_congr fun l => iUnion₂_congr fun t _ => image_congr fun q _ => ?_
    exact (tangentMap_comp_at (f := ringChart (E l) g) _ (hΨs.mdifferentiableAt (by simp))
      ((hsm l).mdifferentiableAt (by simp))).symm
  choose L hLs hLsupp using hL
  have hrgψ : ∀ {i x}, Ψ x ∈ range (ψ i) → x ∈ range (spotMap (E i)) := by
    rintro i x ⟨p, hp⟩
    obtain rfl := hΨi hp
    exact ⟨_, rfl⟩
  -- the closed bands lie off the coordinates
  have hclosed : ∀ i (σ : ∀ l, ι l), τ i (σ i) = ∅ →
      ∀ z ∈ tangentMap (𝓡∂ (2 + 1)) (Canon.collarModel 2) Ψ '' Q ∪
        ⋃ l, ⋃ t ∈ τ l (σ l), framed (Canon.collarModel 2) (ψ l) '' meridianAt t,
      z.proj ∉ range (ψ i) := by
    rintro i σ h0 z (⟨w, hw, rfl⟩ | hz) hr
    · obtain ⟨p, hp⟩ := hrgψ hr
      exact hZE _ (hZ.proj_mem hw) i ⟨_, hp ▸ (cylinderDiffeomorph_spotMap p).2.symm⟩
    · obtain ⟨l, hz⟩ := mem_iUnion.1 hz
      obtain ⟨t, ht, q, -, rfl⟩ := mem_iUnion₂.1 hz
      have hl : l ≠ i := by
        rintro rfl
        simp [h0] at ht
      exact (disjoint_range_spotMap (hEd hl)).notMem_of_mem_left ⟨_, rfl⟩ (hrgψ hr)
  refine ⟨ψ, L, hψ, hLs, fun i σ h0 => ?_, fun i σ σ' h hi h0 => ?_, ?_⟩
  · rw [IsPlanarOver]
    ext z
    constructor
    · rintro ⟨hz, hr⟩
      rw [hLsupp] at hz
      obtain ⟨p, hp⟩ := hr
      rcases hz with (hz | hz) | hz
      · exact absurd hp.symm (hO _ ⟨z, hz, rfl⟩ _ (isInteriorPoint_spotMap _))
      · obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hz
        obtain ⟨rfl, h1, -, h3⟩ := eq_of_spotMap_eq hθ hEi hEd hE (hst l _ hw) (hΨi hp)
        obtain ⟨l, u⟩ := abs_lt.1 (hgb (p 1))
        have hw2 : ringPlane g (p 0, p 1) = w := Prod.ext h1 (hθ.bounds.2.2.1.injOn
          ⟨by show -24 ≤ g (p 1); linarith, by show g (p 1) ≤ 24; linarith⟩ (hst _ _ hw).2
          ((hθτ (g (p 1)) ⟨by linarith, by linarith⟩).trans h3.symm))
        subst hw2
        exact ⟨_, mem_planarLift_iff.2 ⟨_, hw, rfl⟩, key _ _ (hst _ _ hw)⟩
      · exact absurd ⟨p, hp⟩ (hclosed i σ h0 z hz)
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      refine ⟨?_, mem_range_self _⟩
      rw [key i w (hst _ _ hw), hLsupp]
      exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩))
  · have hWσ : ∀ l, W l (σ l) = W l (σ' l) := fun l => by
      by_cases hl : l = i
      · exact hl ▸ hi
      · rw [h l hl]
    have hu : (⋃ l, ⋃ t ∈ τ l (σ' l), framed (Canon.collarModel 2) (ψ l) '' meridianAt t) =
        (⋃ l, ⋃ t ∈ τ l (σ l), framed (Canon.collarModel 2) (ψ l) '' meridianAt t) ∪
          framed (Canon.collarModel 2) (ψ i) '' ⋃ t ∈ τ i (σ' i), meridianAt t := by
      rw [image_iUnion₂]
      refine Subset.antisymm (iUnion_subset fun l => ?_) (union_subset (iUnion_subset fun l => ?_)
        (subset_iUnion (fun l => ⋃ t ∈ τ l (σ' l), framed (Canon.collarModel 2) (ψ l) ''
          meridianAt t) i))
      · by_cases hl : l = i
        · subst hl
          exact subset_union_right
        · rw [← h l hl]
          exact (subset_iUnion (fun l => ⋃ t ∈ τ l (σ l), framed (Canon.collarModel 2) (ψ l) ''
            meridianAt t) l).trans subset_union_left
      · by_cases hl : l = i
        · subst hl
          simp [h0]
        · rw [h l hl]
          exact subset_iUnion (fun l => ⋃ t ∈ τ l (σ' l), framed (Canon.collarModel 2) (ψ l) ''
            meridianAt t) l
    rw [hLsupp, hLsupp, hu]
    simp only [hWσ, union_assoc]
  · have hsub : ∀ i (σ σ' : ∀ l, ι l), (∀ l ≠ i, σ l = σ' l) → τ i (σ i) = ∅ →
        {z ∈ (L σ).support | z.proj ∉ range (ψ i)} ⊆
          {z ∈ (L σ').support | z.proj ∉ range (ψ i)} := by
      rintro i σ σ' h h0 z ⟨hz, hr⟩
      refine ⟨?_, hr⟩
      rw [hLsupp] at hz ⊢
      rcases hz with (hz | hz) | hz | hz
      · exact Or.inl (Or.inl hz)
      · refine Or.inl (Or.inr ?_)
        obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hz
        refine mem_iUnion.2 ⟨l, w, ?_, rfl⟩
        by_cases hl : l = i
        · subst hl
          have hr' : w ∉ range (ringPlane g) := by
            rintro ⟨q, rfl⟩
            exact hr ⟨flatPt q, congrArg TotalSpace.proj (key _ q (hst _ _ hw))⟩
          exact ((stickSet_off hgl (hW l (σ' l))).ge ((stickSet_off hgl (hW l (σ l))).le
            ⟨hw, hr'⟩)).1
        · rwa [← h l hl]
      · exact Or.inr (Or.inl hz)
      · refine Or.inr (Or.inr ?_)
        obtain ⟨l, hz⟩ := mem_iUnion.1 hz
        refine mem_iUnion.2 ⟨l, ?_⟩
        by_cases hl : l = i
        · subst hl
          simp [h0] at hz
        · rwa [← h l hl]
    exact fun i σ σ' h h0 h0' => Subset.antisymm (hsub i σ σ' h h0)
      (hsub i σ' σ (fun l hl => (h l hl).symm) h0')

end Links

end FurtherNotions.PointAction

end
