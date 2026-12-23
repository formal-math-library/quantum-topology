/-
Links through the cylinder over a surface with a ring round the strands of one banded point.
-/
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingBand
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingChart
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.RingPlane

/-!
# Links with a ring round the strands of a point

A 3-manifold with a tangle, the cylinder over a surface with banded points and a test are glued.
In coordinates of the closed manifold the strands of one point are a narrow row of lines.  The
links with the sticks of the matchings in the place of these strands are the flat tangles of the
matchings there, and the link with a ring round the strands has one more component, the loop round
the row.

## Main results

* `FurtherNotions.PointAction.exists_ringLinks`
-/

noncomputable section

open BordismB Function Set Bundle
open Canon (PlanarMatching)
open Canon.BHMVPlanar (slabMap stripRow framed_image_planarLift)
open Canon.Skein (IsPlanarTangle IsPositiveEmbedding vertical)
open Canon.Skein.BoxAlgebra (IsPlanarOver CarriesMatching offBox flatPt coreSet mem_planarLift_iff)
open Canon.Skein.Encircling (HoldsInBox loopedRow meridianAt planarLift rowLines)
open Canon.Skein.LineKink (Space framed)
open GilmerMasbaum
open WRT (BandedPoints IsSwept PointFilling cableRow)
open scoped Manifold ContDiff

namespace FurtherNotions.PointAction

/-- A map of the plane on space frames a flat point like the identity over its image. -/
theorem framed_slabMap_flatPt {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ ∞ G) (q : ℝ × ℝ) :
    framed (𝓡 3) (slabMap G) (flatPt q, vertical) =
      framed (𝓡 3) (slabMap id) (flatPt (G q), vertical) := by
  have hs : ∀ w, planarLift {w} = {(flatPt w, vertical)} := fun w => by
    ext z
    simp [mem_planarLift_iff]
  have h := framed_image_planarLift hG {q}
  rw [image_singleton, hs, hs, image_singleton, image_singleton] at h
  exact singleton_injective h

/-- Coordinates of a 3-manifold in which the strands of a banded point are a narrow row: those of
the cylinder given by coordinates `e` of the surface, wide round the strands. -/
def ringChart {S : ClosedOrientedManifold 2} (e : EuclideanSpace ℝ (Fin 2) → S.carrier)
    (g : ℝ → ℝ) : Space → (cylinder S).carrier :=
  spotMap e ∘ slabMap (ringPlane g)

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
  {N M : ∀ l, PlanarMatching (P.colour l) (P.colour l) → ℕ}
  {b : ∀ l v, Fin (N l v) → ℝ × ℝ → ℝ × ℝ} {a : ∀ l v, Fin (M l v) → ℝ × ℝ → ℝ × ℝ}
  {W : ∀ l, PlanarMatching (P.colour l) (P.colour l) → Set (ℝ × ℝ)}
  (hpic : ∀ l v, IsFlatPicture (P.colour l) (P.colour l) (stickSet (P.colour l) (W l v)) (b l v)
    (a l v))
  (hW : ∀ l v, ∀ w ∈ W l v, |w.1| < 1 ∧ w.2 ∈ Icc (-1 : ℝ) 1) (i : Fin P.count)
  (hT : ∀ v, IsPlanarTangle (stripRow (cableRow (3 / 2) (P.colour i)))
    (stripRow (cableRow (3 / 2) (P.colour i))) (-1) 1 (W i v) v 0)
  (hid : stickSet (P.colour i) (W i (PlanarMatching.id _)) =
    strandLines (P.colour i) (Icc (-24) 24))
  (F : PointFilling P) (t : PointFilling.Test P) (WZ : ExtendedBordismB F.1.1 S)
  {j₁ : F.2.1.toBordismB.carrier → WZ.toBordismB.carrier}
  {j₂ : (cylinder S.surface).carrier → WZ.toBordismB.carrier}
  {X : ExtendedBordismB F.1.1 t.1.1} {g₁ : WZ.toBordismB.carrier → X.toBordismB.carrier}
  {g₂ : t.2.1.toBordismB.carrier → X.toBordismB.carrier}
  (hj : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
    WZ j₁ j₂) (hX : WZ.IsGluing t.2.1 X g₁ g₂)
include hθ hθτ hEs hEi hEo hEd hE hg hg' hgl hgb hpic hW hT hid hj hX

/-- **Links with a ring round the strands of a point.** -/
theorem exists_ringLinks :
    ∃ (ψ : Space → X.toBordismB.toOther.carrier)
      (L : PlanarMatching (P.colour i) (P.colour i) →
        Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier)
      (L' : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier),
      IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ψ ∧
      IsPlanarOver ψ (L (PlanarMatching.id _)) (rowLines (ringRow (P.colour i))) ∧
      (∀ D, CarriesMatching ψ (L (PlanarMatching.id _)) (ringRow (P.colour i)) D 0 (L D)) ∧
      HoldsInBox ψ (offBox ψ (L (PlanarMatching.id _))) (loopedRow (ringRow (P.colour i)) {0}) L' ∧
      (∀ D, IsSwept X (L D) (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' ⋃ l, pictureChart P θ l ''
        (Skein.bandSet (b l (update (fun l => PlanarMatching.id (P.colour l)) i D l)) ∪
          Skein.arcSet (a l (update (fun l => PlanarMatching.id (P.colour l)) i D l)))) ∪
            g₂ '' t.2.2.1)) ∧
      IsSwept X L' (g₁ '' (j₁ '' F.2.2.1 ∪
        j₂ '' (Skein.bandSet (ringBand (ringChart (E i) g) (2 / 11)) ∪ ⋃ l, pictureChart P θ l ''
          (Skein.bandSet (b l (PlanarMatching.id _)) ∪
            Skein.arcSet (a l (PlanarMatching.id _))))) ∪ g₂ '' t.2.2.1) := by
  classical
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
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
  have hΨp : IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation
      (Ψ ∘ spotMap (E i)) :=
    (isPositiveEmbedding_through hj.1 hX.1 (hΦ i) fun p => isInteriorPoint_spotMap p).2
  have hH : ContDiff ℝ ∞ (ringPlane g) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk (hg.comp contDiff_snd)
  let ψ : Space → X.toBordismB.toOther.carrier := Ψ ∘ ringChart (E i) g
  have hψ : IsPositiveEmbedding (I := Canon.collarModel 2) X.toBordismB.toOther.orientation ψ :=
    (isPositiveEmbedding_ringPlane hg hg').comp hΨp.2.1 hΨp.1.injective
      hΨp.isOrientationPreserving
  -- the framed point over a point of the window
  let gr : Fin P.count → ℝ × ℝ →
      TangentBundle (Canon.collarModel 2) X.toBordismB.toOther.carrier :=
    fun l w => ⟨Ψ (pictureChart P θ l w), V (Ψ (pictureChart P θ l w))⟩
  have key : ∀ q, ringPlane g q ∈ pictureWindow →
      framed (Canon.collarModel 2) ψ (flatPt q, vertical) = gr i (ringPlane g q) := fun q hq => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hgb q.2)
    have hz : ringPlane g q ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-(43 / 2) : ℝ) (43 / 2) :=
      ⟨hq.1, by show -(43 / 2) ≤ g q.2; linarith, by show g q.2 ≤ 43 / 2; linarith⟩
    have hz' : ringPlane g q ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22 :=
      ⟨hq.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have e : framed (Canon.collarModel 2) ψ (flatPt q, vertical) =
        framed (Canon.collarModel 2) ((Ψ ∘ spotMap (E i)) ∘ slabMap id)
          (flatPt (ringPlane g q), vertical) :=
      (tangentMap_comp_at (f := slabMap (ringPlane g)) _ (hΨp.2.1.mdifferentiableAt (by simp))
        ((Canon.BHMVPlanar.contDiff_slabMap hH).contMDiff.mdifferentiableAt (n := ∞)
          (by simp))).trans
        ((congrArg (tangentMap (𝓡 3) (Canon.collarModel 2) (Ψ ∘ spotMap (E i)))
          (framed_slabMap_flatPt hH q)).trans
          (tangentMap_comp_at (f := slabMap id) _ (hΨp.2.1.mdifferentiableAt (by simp))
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
  -- the links with sticks
  have h0 : Skein.bandSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) =
      ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  have h0' : coreSet (fun j : Fin 0 => (j.elim0 : ℝ × ℝ → (cylinder S.surface).carrier)) = ∅ :=
    eq_empty_iff_forall_notMem.2 fun x ⟨j, _⟩ => j.elim0
  have hL : ∀ v : ∀ l, PlanarMatching (P.colour l) (P.colour l),
      ∃ L : Canon.FramedLink (Canon.collarModel 2) X.toBordismB.toOther.carrier,
        IsSwept X L (g₁ '' (j₁ '' F.2.2.1 ∪ j₂ '' ⋃ l, pictureChart P θ l ''
          (Skein.bandSet (b l (v l)) ∪ Skein.arcSet (a l (v l)))) ∪ g₂ '' t.2.2.1) ∧
        L.support = O ∪ ⋃ l, gr l '' stickSet (P.colour l) (W l (v l)) := fun v => by
    obtain ⟨L, h1, h2⟩ := hlink (fun l => hpic l (v l)) (fun l => edge_stick (hW l (v l))) (k := 0)
      (b₀ := fun j => j.elim0) (W₀ := fun _ => 0)
      ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩
      (fun j => j.elim0) (fun j => j.elim0) (fun l => by rw [h0]; exact empty_disjoint _)
    rw [h0, empty_union] at h1
    refine ⟨L, h1, h2.trans ?_⟩
    rw [h0', image_empty, image_empty, union_empty, hgr]
  choose L hLs hLsupp using hL
  -- inside the coordinates
  have hin : ∀ v, IsPlanarOver ψ (L v)
      (ringPlane g ⁻¹' stickSet (P.colour i) (W i (v i))) := fun v => by
    rw [IsPlanarOver]
    ext z
    constructor
    · rintro ⟨hz, p, hp⟩
      rw [hLsupp] at hz
      rcases hz with hz | hz
      · exact absurd hp.symm (hO _ ⟨z, hz, rfl⟩ _ (isInteriorPoint_spotMap _))
      · obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hz
        obtain ⟨rfl, h1, -, h3⟩ := eq_of_spotMap_eq hθ hEi hEd hE (hst l _ hw) (hΨi hp)
        obtain ⟨l, u⟩ := abs_lt.1 (hgb (p 1))
        have hw2 : ringPlane g (p 0, p 1) = w := Prod.ext h1 (hθ.bounds.2.2.1.injOn
          ⟨by show -24 ≤ g (p 1); linarith, by show g (p 1) ≤ 24; linarith⟩ (hst _ _ hw).2
          ((hθτ (g (p 1)) ⟨by linarith, by linarith⟩).trans h3.symm))
        subst hw2
        exact ⟨_, mem_planarLift_iff.2 ⟨_, hw, rfl⟩, key _ (hst _ _ hw)⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      refine ⟨?_, mem_range_self _⟩
      rw [key w (hst _ _ hw), hLsupp]
      exact Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hw⟩)
  -- outside the coordinates
  have hsub : ∀ v v' : ∀ l, PlanarMatching (P.colour l) (P.colour l), (∀ l ≠ i, v l = v' l) →
      {z ∈ (L v).support | z.proj ∉ range ψ} ⊆ {z ∈ (L v').support | z.proj ∉ range ψ} := by
    rintro v v' h z ⟨hz, hr⟩
    refine ⟨?_, hr⟩
    rw [hLsupp] at hz ⊢
    refine hz.imp id fun hz => ?_
    obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hz
    refine mem_iUnion.2 ⟨l, w, ?_, rfl⟩
    by_cases hl : l = i
    · subst hl
      have hr' : w ∉ range (ringPlane g) := by
        rintro ⟨q, rfl⟩
        exact hr ⟨flatPt q, congrArg TotalSpace.proj (key q (hst _ _ hw))⟩
      exact ((stickSet_off hgl (hW l (v' l))).ge ((stickSet_off hgl (hW l (v l))).le ⟨hw, hr'⟩)).1
    · rwa [← h l hl]
  -- the link with the ring
  let vid : ∀ l, PlanarMatching (P.colour l) (P.colour l) := fun l => PlanarMatching.id (P.colour l)
  have hrow : IsPlanarOver ψ (L vid) (rowLines (ringRow (P.colour i))) := by
    have h := hin vid
    rwa [show stickSet (P.colour i) (W i (vid i)) = _ from hid, preimage_strandLines hgb] at h
  have hsm : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ (ringChart (E i) g) :=
    (contMDiff_spotMap (hEs i)).comp (Canon.BHMVPlanar.contDiff_slabMap hH).contMDiff
  have himm : ∀ p, Injective (mfderiv (𝓡 3) (𝓡∂ (2 + 1)) (ringChart (E i) g) p) := fun p => by
    rw [ringChart, mfderiv_comp p ((contMDiff_spotMap (hEs i)).mdifferentiableAt (by simp))
      ((Canon.BHMVPlanar.contDiff_slabMap hH).contMDiff.mdifferentiableAt (n := ∞) (by simp))]
    exact (preserves_spotMap (hEs i) (hEo i) _).bijective_mfderiv.injective.comp
      ((isPositiveEmbedding_ringPlane hg hg').bijective_mfderiv p).injective
  have hinj : Injective (ringChart (E i) g) :=
    (injective_spotMap (hEi i)).comp (isPositiveEmbedding_ringPlane hg hg').1.injective
  have hη : (0 : ℝ) < 2 / 11 := by norm_num
  obtain ⟨W₀, hW₀, hcore⟩ := exists_ringField (I := 𝓡∂ (2 + 1)) hsm hinj himm hη
  obtain ⟨L', hL's, hL'⟩ := hlink (fun l => hpic l (vid l)) (fun l => edge_stick (hW l (vid l)))
    (b₀ := ringBand (ringChart (E i) g) (2 / 11)) (W₀ := W₀)
    (isBandFamily_ringBand hsm hinj himm (fun p => isInteriorPoint_spotMap _) hη)
    (fun j u t _ => isInteriorPoint_spotMap _) hW₀ (fun l => by
      rw [disjoint_left]
      rintro _ ⟨j, s, w, hw, rfl⟩ ⟨z, hz, e⟩
      have hz' := (hpic l _).subset_window hz
      obtain ⟨-, h1, h2, -⟩ := eq_of_spotMap_eq hθ hEi hEd hE hz' e.symm
      have h1' : 3 + 24 * (3 / 4 * Real.cos (2 * Real.pi * s)) = z.1 := h1
      have h2' : 1 / 2 + 2 * -(3 / 4 * Real.sin (2 * Real.pi * s)) = 1 / 2 := h2
      have h3 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
      have h4 : Real.sin (2 * Real.pi * s) = 0 := by linarith
      rw [h4] at h3
      have h5 := hz'.1.1
      have h6 := hz'.1.2
      nlinarith)
  have hL'2 : L'.support = (L vid).support ∪ ∅ ∪
      framed (Canon.collarModel 2) ψ '' ⋃ τ ∈ ({0} : Finset ℝ), meridianAt τ := by
    rw [hL', hgr, hcore, hLsupp, union_empty, Finset.set_biUnion_singleton, image_image]
    exact congrArg _ (image_congr fun q _ => (tangentMap_comp_at (f := ringChart (E i) g) _
      (hΨs.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))).symm)
  have hvid : update vid i (PlanarMatching.id _) = vid := update_eq_self i vid
  refine ⟨ψ, fun D => L (update vid i D), L', hψ, ?_, fun D => ?_, ?_, fun D => hLs _, hL's⟩
  · beta_reduce
    rwa [hvid]
  · refine ⟨_, isPlanarTangle_ringRow (hT D), ?_, ?_, ?_⟩
    · rintro _ ⟨u, hu, rfl⟩
      have := (hW i D u hu).1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      linarith [abs_nonneg u.1]
    · rw [← preimage_stickSet hgm hgl hgb (hW i D)]
      have h := hin (update vid i D)
      rwa [update_self] at h
    · beta_reduce
      rw [hvid]
      exact Subset.antisymm (hsub _ _ fun l hl => update_of_ne hl _ _)
        (hsub _ _ fun l hl => (update_of_ne hl _ _).symm)
  · beta_reduce
    rw [hvid]
    have h := (hrow.holdsInBox hψ.1.injective).add (D := ∅)
      (P := ⋃ τ ∈ ({0} : Finset ℝ), meridianAt τ) (by simp) (fun q hq => ?_) hL'2
    · rwa [union_empty, ← Canon.Skein.Encircling.loopedRow_eq] at h
    · rw [Finset.set_biUnion_singleton] at hq
      exact Canon.Skein.Encircling.mem_modelBox_of_mem_meridianAt (by simp) hq

end Links

end FurtherNotions.PointAction

end
