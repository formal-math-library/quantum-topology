/-
Extensions of maps of levels preserve the orientations.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Defs
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap

/-!
# Orientations of extensions

A diffeomorphism of connected four-manifolds which carries the lower side of a node onto that of
another, and its oriented level to the other by an orientation preserving map, preserves the
orientations.

## Main results

* `HandleCalculus.preserves_of_levelMap`
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
  {M' : Type} [TopologicalSpace M'] [ChartedSpace E4 M'] [IsManifold (𝓡 4) ∞ M']
  {N : Cerf.Node M} {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
  {j : Y.carrier → M} {N' : Cerf.Node M'} {o' : Manifold.Orientation (𝓡 4) M'}
  {Y' : ClosedOrientedManifold 3} {j' : Y'.carrier → M'}

/-- A map of the four-manifolds which carries the oriented levels and the lower sides preserves
the orientations at the points of the level. -/
theorem preservesAt_of_levelMap (hN : N.IsRegular) (hN' : N'.IsRegular)
    (hj : IsLevelCopy N o Y j) (hj' : IsLevelCopy N' o' Y' j')
    {φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier}
    (hφ : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) φ)
    {G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M'} (hlow : G '' N.low = N'.low) (hGj : ∀ y, G (j y) = j' (φ y))
    (y : Y.carrier) : o.PreservesAt o' G (j y) := by
  obtain ⟨B, hB, hBo⟩ := hφ y
  let B' : E3 ≃ₗ[ℝ] E3 := B
  let A : E4 ≃ₗ[ℝ] E4 := (G.mfderivToContinuousLinearEquiv (by simp) (j y)).toLinearEquiv
  refine ⟨A, fun _ => rfl, ?_⟩
  obtain ⟨hrk, hor⟩ := hj.2.2.2.2
  obtain ⟨hrk', hor'⟩ := hj'.2.2.2.2
  have : Nonempty (Fin (finrank ℝ E3)) := ⟨⟨0, by simp⟩⟩
  let ro : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
    (Manifold.Orientation.ofOther Y.orientation).toFun y
  let b : Basis (Fin (finrank ℝ E3)) ℝ E3 := (finBasis ℝ E3).adjustToOrientation ro
  have hb : b.orientation = ro := Basis.orientation_adjustToOrientation _ _
  let Dj : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j y
  let Dj' : E3 →L[ℝ] E4 := mfderiv (𝓡 3) (𝓡 4) j' (φ y)
  let Dh : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N.cut (j y)
  let Dh' : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) N'.cut (G (j y))
  let Dg : E4 →L[ℝ] ℝ := mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (N'.cut ∘ G) (j y)
  have hDg : ∀ v, Dg v = Dh' (A v) := fun v => by
    show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (N'.cut ∘ G) (j y) v = _
    rw [mfderiv_comp (j y) (hN'.contMDiff_cut.mdifferentiableAt (by simp))
      (G.contMDiff.mdifferentiableAt (by simp))]
    rfl
  have hd : ∀ u, Dj' (B' u) = A (Dj u) := fun u => by
    have hc := mfderiv_comp y (hj'.1.mdifferentiableAt (by simp) (x := φ y))
      (φ.contMDiff.mdifferentiableAt (by simp))
    rw [show (j' ∘ φ) = G ∘ j from funext fun z => (hGj z).symm,
      mfderiv_comp y (G.contMDiff.mdifferentiableAt (by simp))
        (hj.1.mdifferentiableAt (by simp))] at hc
    exact (congrArg Dj' (hB u)).trans (DFunLike.congr_fun hc u).symm
  have hy : j y ∈ N.level := hj.2.2.1 ▸ mem_range_self y
  have hlevel : ∀ a, Dh (Dj a) = 0 := fun a => by
    have hc := mfderiv_comp y (hN.contMDiff_cut.mdifferentiableAt (by simp) (x := j y))
      (hj.1.mdifferentiableAt (by simp))
    rw [show N.cut ∘ j = fun _ => (0 : ℝ) from
      funext fun z => (hj.2.2.1 ▸ mem_range_self z : j z ∈ N.level), mfderiv_const] at hc
    exact (congrArg (fun L : E3 →L[ℝ] ℝ => L a) hc).symm
  have hGlevel : ∀ z, N'.cut (G (j z)) = 0 := fun z => by
    rw [hGj]
    exact (hj'.2.2.1 ▸ mem_range_self (φ z) : j' (φ z) ∈ N'.level)
  have hlevel' : ∀ a, Dg (Dj a) = 0 := fun a => by
    have hc := mfderiv_comp y
      ((hN'.contMDiff_cut.comp G.contMDiff).mdifferentiableAt (by simp) (x := j y))
      (hj.1.mdifferentiableAt (by simp))
    rw [show (N'.cut ∘ G) ∘ j = fun _ => (0 : ℝ) from funext hGlevel, mfderiv_const] at hc
    exact (congrArg (fun L : E3 →L[ℝ] ℝ => L a) hc).symm
  -- a frame that starts upwards
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero (f := Dh.toLinearMap) (fun h0 =>
    hN.mfderiv_ne_zero (j y) hy (ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 v)) 1
  have hv' : Dh v = 1 := hv
  let w : Fin (finrank ℝ E3 + 1) → E4 := Fin.cons v fun i => Dj (b i)
  have hw : LinearIndependent ℝ w := by
    rw [linearIndependent_finCons]
    refine ⟨b.linearIndependent.map' Dj.toLinearMap (LinearMap.ker_eq_bot.2 (hj.2.2.2.1 y)),
      fun hm => ?_⟩
    have hle : Submodule.span ℝ (range fun i => Dj (b i)) ≤ LinearMap.ker Dh.toLinearMap :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => hlevel _)
    have h0 : Dh v = 0 := hle hm
    exact one_ne_zero (hv'.symm.trans h0)
  let c : Basis (Fin (finrank ℝ E4)) ℝ E4 :=
    (basisOfLinearIndependentOfCardEqFinrank hw (by simp)).reindex (finCongr hrk)
  have hc : ∀ k, c (Fin.cast hrk k) = w k := fun k => by simp [c, finCongr]
  have hc0 : 0 < Dh (c (Fin.cast hrk 0)) := by
    rw [hc, show w 0 = v from rfl, hv']
    exact one_pos
  have hcs : ∀ i : Fin (finrank ℝ E3), c (Fin.cast hrk i.succ) = Dj (b i) := fun i => hc i.succ
  -- the image of the first vector points upwards
  have hpos : 0 < Dg v := by
    have hle : Dg (-v) ≤ 0 := mfderiv_nonpos_of_neg_subset (g := N'.cut ∘ G)
      (hN.contMDiff_cut.mdifferentiableAt (by simp))
      ((hN'.contMDiff_cut.comp G.contMDiff).mdifferentiableAt (by simp))
      (fun x hx => (hlow ▸ mem_image_of_mem G (hx : x ∈ N.low) : G x ∈ N'.low)) hy (hGlevel y)
      (v := -v) (show Dh (-v) < 0 by rw [map_neg, hv']; norm_num)
    refine lt_of_le_of_ne (by rw [map_neg] at hle; linarith) fun heq => ?_
    refine hN'.mfderiv_ne_zero (G (j y)) (hGlevel y) ?_
    refine ContinuousLinearMap.ext fun u => ?_
    obtain ⟨u, rfl⟩ := A.surjective u
    refine (hDg u).symm.trans ?_
    have h0 : Dg.toLinearMap = 0 := c.ext fun i => by
      obtain ⟨l, rfl⟩ : ∃ l, i = Fin.cast hrk l := ⟨Fin.cast hrk.symm i, Fin.ext rfl⟩
      show Dg (c (Fin.cast hrk l)) = 0
      induction l using Fin.cases with
      | zero => rw [hc]; exact heq.symm
      | succ i => rw [hcs]; exact hlevel' _
    exact LinearMap.congr_fun h0 u
  have ho := (hor y b c hc0 hcs).1 hb
  have hb' := hor' (φ y) (b.map B')
  rw [← hGj y] at hb'
  have hres := hb' (c.map A)
    (show 0 < Dh' (A (c (Fin.cast hrk' 0))) by rw [← hDg, hc]; exact hpos)
    fun i => (congrArg A (hcs i)).trans (hd (b i)).symm
  have hBo' : (b.map B').orientation =
      (Manifold.Orientation.ofOther Y'.orientation).toFun (φ y) := by
    rw [Basis.orientation_map, hb, ← hBo]
    show _ = _root_.Orientation.reindex ℝ E3 (finCongr (rfl : finrank ℝ E3 = finrank ℝ E3))
      (_root_.Orientation.map _ B' ro)
    simp
  have hA := hres.1 hBo'
  show _root_.Orientation.reindex ℝ E4 (finCongr A.finrank_eq)
    (_root_.Orientation.map _ A (o.toFun (j y))) = _
  rw [← ho, ← hA]
  show _root_.Orientation.reindex ℝ E4 (finCongr (rfl : finrank ℝ E4 = finrank ℝ E4))
    (_root_.Orientation.map _ A c.orientation) = (c.map A).orientation
  rw [Basis.orientation_map]
  simp

/-- **An extension of an orientation preserving map of the levels which carries the lower side
onto the lower side preserves the orientations.** -/
theorem preserves_of_levelMap [PreconnectedSpace M] [Nonempty Y.carrier] (hN : N.IsRegular)
    (hN' : N'.IsRegular) (hj : IsLevelCopy N o Y j) (hj' : IsLevelCopy N' o' Y' j')
    {φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier}
    (hφ : (Manifold.Orientation.ofOther Y.orientation).Preserves
      (Manifold.Orientation.ofOther Y'.orientation) φ)
    {G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M'} (hlow : G '' N.low = N'.low) (hGj : ∀ y, G (j y) = j' (φ y)) :
    o.Preserves o' G := fun x =>
  (preservesAt_of_levelMap hN hN' hj hj' hφ hlow hGj
    (Classical.arbitrary Y.carrier)).of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun z _ => G.isLocalDiffeomorph z) (mem_univ _) (mem_univ x)

end HandleCalculus

end
