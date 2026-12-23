/-
A flat isotopy cut off near the cocores.
-/
import Canon.Lemmas.Lasagna.FramesIsotopy
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.Unique.StageField
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Manifold.SmallFamily
import Canon.Lemmas.Lasagna.TwoHandle.StandardPush

/-!
# Cutting a flat isotopy off

If the stages of an isotopy are flat near the cocores then for a short time interval the
displacement may be multiplied by a cut-off which vanishes near the cocores: the images of the
surface do not change, as the stages all agree in the tubes.  So the first stage is carried to
the last by an isotopy supported away from the cocores, with framings homotopic there.

## Main definitions

* `Lasagna.CarriedStage`: carried within a set, for the data of one stage.

## Main results

* `Lasagna.HandleChart.IsFlatIsotopy.exists_isCarriedWithin`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W]

/-- An isotopy supported in `C` carries ball maps `b`, points `X`, bases `P` to `b'`, `X'`, `P'`,
and the field `N` to `N'` up to a homotopy of nowhere tangent fields supported in `C` which does
not move the vectors on the balls. -/
def CarriedStage {ι : Type} (C : Set W) (b b' : ι → EuclideanSpace ℝ (Fin 4) → W) (X X' : Set W)
    (P P' : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W))
    (N N' : W → TangentBundle (𝓡∂ 4) W) : Prop :=
  ∃ (θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (M : ℝ → W → TangentBundle (𝓡∂ 4) W),
    IsFixingBoundary θ ∧ (∀ u, ∀ x ∉ C, θ u x = x) ∧
    (∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, θ 1 (b j p) = b' j p) ∧
    θ 1 '' X = X' ∧
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) '' P = P' ∧
    ContinuousOn (uncurry M) (Icc (0 : ℝ) 1 ×ˢ X) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, (M u x).proj = x ∧
      (x ∉ C ∨ (∃ j, x ∈ b j '' closedBall 0 1) → M u x = M 0 x)) ∧
    (∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ P,
      ((M u p.1.proj).snd : EuclideanSpace ℝ (Fin 4)) ∉
        Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4)))) ∧
    ∀ x ∈ X, M 0 x = N x ∧ tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) (M 1 x) = N' (θ 1 x)

omit [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] in
/-- A differential which is linear and injective keeps a vector out of the span of two others. -/
theorem tangentMap_notMem_span (f : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    {v a b : TangentBundle (𝓡∂ 4) W} (ha : a.proj = v.proj) (hb : b.proj = v.proj)
    (h : (v.snd : EuclideanSpace ℝ (Fin 4)) ∉
      Submodule.span ℝ ({a.snd, b.snd} : Set (EuclideanSpace ℝ (Fin 4)))) :
    ((tangentMap (𝓡∂ 4) (𝓡∂ 4) f v).snd : EuclideanSpace ℝ (Fin 4)) ∉ Submodule.span ℝ
      ({(tangentMap (𝓡∂ 4) (𝓡∂ 4) f a).snd, (tangentMap (𝓡∂ 4) (𝓡∂ 4) f b).snd} :
        Set (EuclideanSpace ℝ (Fin 4))) := by
  obtain ⟨x, v⟩ := v
  obtain ⟨x₁, a⟩ := a
  obtain ⟨x₂, b⟩ := b
  change x₁ = x at ha
  change x₂ = x at hb
  subst x₁ x₂
  let D : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    mfderiv (𝓡∂ 4) (𝓡∂ 4) f x
  have hD : Injective D :=
    ((f.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).injective
  show D v ∉ Submodule.span ℝ ({D a, D b} : Set (EuclideanSpace ℝ (Fin 4)))
  intro hm
  obtain ⟨α, β, he⟩ := Submodule.mem_span_pair.1 hm
  refine h ((Submodule.mem_span_pair (R := ℝ) (M := EuclideanSpace ℝ (Fin 4))).2 ⟨α, β, hD ?_⟩)
  exact ((D.map_add _ _).trans (congrArg₂ (· + ·) (D.map_smul α _) (D.map_smul β _))).trans he

namespace CarriedStage

variable {ι : Type} {C : Set W} {b b' b'' : ι → EuclideanSpace ℝ (Fin 4) → W} {X X' X'' : Set W}
  {P P' P'' : Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W)}
  {N N' N'' : W → TangentBundle (𝓡∂ 4) W}

omit [T2Space W] in
/-- A stage is carried to itself. -/
theorem refl (hN : ContinuousOn N X) (hNp : ∀ x ∈ X, (N x).proj = x)
    (hNt : ∀ p ∈ P, ((N p.1.proj).snd : EuclideanSpace ℝ (Fin 4)) ∉
      Submodule.span ℝ ({p.1.snd, p.2.snd} : Set (EuclideanSpace ℝ (Fin 4)))) :
    CarriedStage C b b X X P P N N := by
  refine ⟨fun _ => Diffeomorph.refl (𝓡∂ 4) W ∞, fun _ x => N x,
    ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    image_id _, ?_, hN.comp continuous_snd.continuousOn fun q hq => hq.2,
    fun u _ x hx => ⟨hNp x hx, fun _ => rfl⟩, fun u _ p hp => hNt p hp, fun x _ => ⟨rfl, ?_⟩⟩
  · simp [Diffeomorph.coe_refl, tangentMap_id, Prod.map]
  · simp [Diffeomorph.coe_refl, tangentMap_id]

omit [T2Space W] in
/-- Carrying can be reversed, the bases lying over the points. -/
theorem symm (h : CarriedStage C b b' X X' P P' N N')
    (hP : ∀ p ∈ P, p.1.proj ∈ X ∧ p.2.proj = p.1.proj) :
    CarriedStage C b' b X' X P' P N' N := by
  obtain ⟨θ, M, ⟨hs, h0, hb⟩, hC, hball, hX, hPP, hMc, hM, hMt, hN⟩ := h
  have hsymm : ∀ x ∉ C, (θ 1).symm x = x := fun x hx => 
    (θ 1).toEquiv.symm_apply_eq.2 (hC 1 x hx).symm
  have hone : ∀ x, Filling.backwards θ 1 x = (θ 1).symm x := fun x => by
    simp [Filling.backwards, h0]
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.backwards θ 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1).symm := by
    rw [show ⇑(Filling.backwards θ 1) = ⇑(θ 1).symm from funext hone]
  have hmem : ∀ y ∈ X', (θ 1).symm y ∈ X := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hX.symm.subset hy
    rwa [Diffeomorph.symm_apply_apply]
  refine ⟨Filling.backwards θ, fun s y => tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) (M (1 - s) ((θ 1).symm y)),
    ⟨hs.comp ((contMDiff_const.sub contMDiff_fst).prodMk
      ((θ 1).symm.contMDiff.comp contMDiff_snd)), fun x => by simp [Filling.backwards],
      fun u x hx => ?_⟩, fun u x hx => ?_, fun j p hp => ?_, ?_, ?_, ?_, fun u hu y hy => ?_,
    fun u hu p hp => ?_, fun y hy => ?_⟩
  · have : (θ 1).symm x = x :=
      (θ 1).toEquiv.symm_apply_eq.2 (hb 1 x hx).symm
    simp [Filling.backwards, this, hb _ x hx]
  · simp [Filling.backwards, hsymm x hx, hC _ x hx]
  · rw [hone, ← hball j p hp, Diffeomorph.symm_apply_apply]
  · rw [← hX, image_image]
    simp [hone]
  · rw [hd, ← hPP, image_image]
    simp [Prod.map, tangentMap_symm_tangentMap]
  · refine ((θ 1).contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
      (hMc.comp ((continuous_const.sub continuous_fst).prodMk
        ((θ 1).symm.continuous.comp continuous_snd)).continuousOn fun q hq => ?_)
    exact ⟨⟨sub_nonneg.2 hq.1.2, sub_le_self _ hq.1.1⟩, hmem _ hq.2⟩
  · have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨?_, fun hy' => ?_⟩
    · show θ 1 (M (1 - u) ((θ 1).symm y)).proj = y
      rw [(hM _ hu' _ (hmem y hy)).1, Diffeomorph.apply_symm_apply]
    · have hx' : (θ 1).symm y ∉ C ∨ ∃ j, (θ 1).symm y ∈ b j '' closedBall 0 1 := hy'.imp
        (fun h => by rwa [hsymm y h]) fun ⟨j, p, hp, he⟩ => ⟨j, p, hp, by
          rw [← he, ← hball j p hp, Diffeomorph.symm_apply_apply]⟩
      simp only [sub_zero]
      rw [(hM _ hu' _ (hmem y hy)).2 hx', (hM 1 ⟨zero_le_one, le_rfl⟩ _ (hmem y hy)).2 hx']
  · obtain ⟨q, hq, rfl⟩ := hPP.symm.subset hp
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    obtain ⟨hqX, hq2⟩ := hP q hq
    show ((tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)
      (M (1 - u) ((θ 1).symm (θ 1 q.1.proj)))).snd : EuclideanSpace ℝ (Fin 4)) ∉ _
    rw [Diffeomorph.symm_apply_apply]
    exact tangentMap_notMem_span _ ((hM _ hu' _ hqX).1).symm
      (hq2.trans (hM _ hu' _ hqX).1.symm) (hMt _ hu' q hq)
  · have hx := hmem y hy
    simp only [sub_zero, sub_self]
    rw [(hN _ hx).2, Diffeomorph.apply_symm_apply, hd, tangentMap_symm_tangentMap, hone]
    exact ⟨rfl, (hN _ hx).1⟩

omit [T2Space W] in
/-- Carrying composes. -/
theorem trans (h : CarriedStage C b b' X X' P P' N N')
    (h' : CarriedStage C b' b'' X' X'' P' P'' N' N'')
    (hP : ∀ p ∈ P, p.1.proj ∈ X ∧ p.2.proj = p.1.proj) :
    CarriedStage C b b'' X X'' P P'' N N'' := by
  obtain ⟨θ, M, ⟨hs, h0, hb⟩, hC, hball, hX, hPP, hMc, hM, hMt, hN⟩ := h
  obtain ⟨θ', M', ⟨hs', h0', hb'⟩, hC', hball', hX', hPP', hMc', hM', hMt', hN'⟩ := h'
  obtain ⟨hχ, hχ0, hχb⟩ := HandleChart.thenIsotopy_spec hs h0 hb hs' h0' hb'
  have h1 : ⇑(Filling.thenIsotopy θ θ' 1) = θ' 1 ∘ θ 1 := HandleChart.thenIsotopy_one θ θ'
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (Filling.thenIsotopy θ θ' 1) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) := by
    rw [h1]
    exact tangentMap_comp ((θ' 1).mdifferentiable (by simp)) ((θ 1).mdifferentiable (by simp))
  have hmem : ∀ x ∈ X, θ 1 x ∈ X' := fun x hx => hX ▸ mem_image_of_mem _ hx
  let back : TangentBundle (𝓡∂ 4) W → TangentBundle (𝓡∂ 4) W :=
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1).symm
  let A : ℝ → W → TangentBundle (𝓡∂ 4) W := fun s x => M (min 1 (2 * s)) x
  let B : ℝ → W → TangentBundle (𝓡∂ 4) W := fun s x => back (M' (max 0 (2 * s - 1)) (θ 1 x))
  have hAr : ∀ s ∈ Icc (0 : ℝ) 1, min 1 (2 * s) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_min zero_le_one (by linarith [hs.1]), min_le_left _ _⟩
  have hBr : ∀ s ∈ Icc (0 : ℝ) 1, max 0 (2 * s - 1) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hs.2])⟩
  have hmid : ∀ x ∈ X, back (M' 0 (θ 1 x)) = M 1 x := fun x hx => by
    rw [(hN' _ (hmem x hx)).1, ← (hN x hx).2]
    exact tangentMap_symm_tangentMap _ _
  have hAp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, (A s x).proj = x := fun s hs x hx =>
    (hM _ (hAr s hs) x hx).1
  have hBp : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ X, (B s x).proj = x := fun s hs x hx => by
    show (θ 1).symm (M' _ (θ 1 x)).proj = x
    rw [(hM' _ (hBr s hs) _ (hmem x hx)).1, Diffeomorph.symm_apply_apply]
  refine ⟨Filling.thenIsotopy θ θ', fun s x => if s ≤ 1 / 2 then A s x else B s x,
    ⟨hχ, hχ0, hχb⟩, fun u x hx => ?_, fun j p hp => ?_, ?_, ?_, ?_, fun u hu x hx => ⟨?_, ?_⟩,
    fun u hu p hp => ?_, fun x hx => ⟨?_, ?_⟩⟩
  · simp [Filling.thenIsotopy, hC _ x hx, hC' _ x hx]
  · rw [h1, comp_apply, hball j p hp, hball' j p hp]
  · rw [h1, image_comp, hX, hX']
  · rw [hd, show Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1))
        (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ' 1) ∘ tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) =
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ' 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ' 1)) ∘
        Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) from rfl,
      image_comp, hPP, hPP']
  · have hA : ContinuousOn (uncurry A) (Icc (0 : ℝ) 1 ×ˢ X) :=
      hMc.comp (((continuous_const.min (continuous_const.mul continuous_fst)).prodMk
        continuous_snd).continuousOn) fun q hq => ⟨hAr _ hq.1, hq.2⟩
    have hB : ContinuousOn (uncurry B) (Icc (0 : ℝ) 1 ×ˢ X) :=
      ((θ 1).symm.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn
        (hMc'.comp (((continuous_const.max
          ((continuous_const.mul continuous_fst).sub continuous_const)).prodMk
            ((θ 1).continuous.comp continuous_snd)).continuousOn)
          fun q hq => ⟨hBr _ hq.1, hmem _ hq.2⟩)
    refine ContinuousOn.if (fun q hq => ?_) (hA.mono inter_subset_left)
      (hB.mono inter_subset_left)
    have h2 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq.2
    show A q.1 q.2 = B q.1 q.2
    simp only [A, B, h2]
    norm_num
    exact (hmid q.2 hq.1.2).symm
  · dsimp only
    split_ifs
    · exact hAp u hu x hx
    · exact hBp u hu x hx
  · intro hxC
    have hθx : θ 1 x ∉ C ∨ ∃ j, θ 1 x ∈ b' j '' closedBall 0 1 := hxC.imp
      (fun h => by rwa [hC 1 x h]) fun ⟨j, p, hp, he⟩ => ⟨j, p, hp, by rw [← he, hball j p hp]⟩
    have e0 : (if (0 : ℝ) ≤ 1 / 2 then A 0 x else B 0 x) = M 0 x := by simp [A]
    simp only [e0]
    split_ifs
    · exact (hM _ (hAr u hu) x hx).2 hxC
    · show back (M' _ (θ 1 x)) = M 0 x
      rw [(hM' _ (hBr u hu) _ (hmem x hx)).2 hθx, hmid x hx,
        (hM 1 ⟨zero_le_one, le_rfl⟩ x hx).2 hxC]
  · obtain ⟨hpX, hp2⟩ := hP p hp
    dsimp only
    by_cases h : u ≤ 1 / 2
    · rw [if_pos h]
      exact hMt _ (hAr u hu) p hp
    · rw [if_neg h]
      have hq : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1)) p ∈ P' :=
        hPP ▸ mem_image_of_mem _ hp
      have hproj : (M' (max 0 (2 * u - 1)) (θ 1 p.1.proj)).proj = θ 1 p.1.proj :=
        (hM' _ (hBr u hu) _ (hmem _ hpX)).1
      have h2 := hMt' _ (hBr u hu) _ hq
      simp only [Prod.map_fst, Prod.map_snd, tangentMap_proj] at h2
      have key := tangentMap_notMem_span (θ 1).symm
        (v := M' (max 0 (2 * u - 1)) (θ 1 p.1.proj))
        (a := tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) p.1) (b := tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) p.2)
        hproj.symm (show θ 1 p.2.proj = _ by rw [hp2, hproj]) h2
      rwa [tangentMap_symm_tangentMap, tangentMap_symm_tangentMap] at key
  · simp only [show (0 : ℝ) ≤ 1 / 2 by norm_num, if_true]
    simpa [A] using (hN x hx).1
  · simp only [show ¬ (1 : ℝ) ≤ 1 / 2 by norm_num, if_false]
    rw [hd, comp_apply, h1, comp_apply]
    simp only [B, back]
    norm_num
    rw [show ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1).symm v) = v from
      fun v => tangentMap_symm_tangentMap (θ 1).symm v]
    exact (hN' _ (hmem x hx)).2

end CarriedStage

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable {H : HandleChart o g η T} {ι : Type} [Finite ι]
  {Ls : ι → SphereLink} {k : (Fin m → ℕ) × (Fin m → ℕ)} {δ : ℝ}
  {φ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **Cutting off.**  The first filling of a flat isotopy is carried to the last within a compact
set of interior points that avoids closed tubes around the cocores. -/
theorem IsFlatIsotopy.exists_isCarriedWithin (hm : IsHandleMaps o T g η)
    (h : H.IsFlatIsotopy k δ φ F G) :
    ∃ (C : Set W) (δ' : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ IsCompact C ∧
      (∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) ∧
      (∀ i (w x : ℂ), ‖w‖ ≤ δ' → ‖x‖ < 1 → H i (w, x) ∉ C) ∧ F.IsCarriedWithin C G := by
  classical
  have : CompactSpace W := hm.compactSpace
  obtain ⟨hφ, hF, -, hB, hst⟩ := id h
  obtain ⟨hs, h0, hb, hball, hc, hf, hn⟩ := id hφ
  have hδ : δ ≤ 1 := hF.le_one
  have hδ0 : 0 < δ := hF.pos
  obtain ⟨K₀, hK₀, hK₀i, hSK, hBK⟩ := F.exists_compact_interior
  set K : Set W := (fun q : ℝ × W => φ q.1 q.2) '' (Icc (0 : ℝ) 1 ×ˢ K₀) with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod hK₀).image hs.continuous
  have hKi : ∀ x ∈ K, (𝓡∂ 4).IsInteriorPoint x := by
    rintro _ ⟨⟨u, x⟩, ⟨-, hx⟩, rfl⟩
    rcases (𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint (φ u x) with hi | hi
    · exact hi
    · have e : φ u x = x := (φ u).injective (hb u _ hi)
      rw [e] at hi
      exact absurd (hK₀i x hx) (((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).1 hi)
  set X : ℝ → Set W := fun u => φ u '' F.surface.carrier
  have hXK : ∀ u ∈ Icc (0 : ℝ) 1, X u ⊆ K := by
    rintro u hu _ ⟨x, hx, rfl⟩
    exact ⟨(u, x), ⟨hu, hSK hx⟩, rfl⟩
  have hmono : ∀ r s : ℝ, r ≤ s → H.tubes r ⊆ H.tubes s := fun r s hrs =>
    iUnion_mono fun i => image_mono (prod_mono (ball_subset_ball hrs) Subset.rfl)
  have hmono' : ∀ r s : ℝ, r ≤ s → H.outsideTubes s ⊆ H.outsideTubes r := fun r s hrs =>
    union_subset_union Subset.rfl (iUnion_mono fun i => image_mono fun q hq =>
      ⟨hq.1, hrs.trans_lt hq.2⟩)
  set K₁ := K \ H.tubes (δ / 3)
  have hK₁ : IsCompact K₁ := hK.diff (H.isOpen_tubes (by linarith))
  have hK₁U : K₁ ⊆ H.outsideTubes (δ / 4) := fun x hx =>
    ((H.mem_tubes_or_mem_outsideTubes (by linarith : δ / 4 < δ / 3) (hKi x hx.1)).resolve_left
      hx.2)
  obtain ⟨K₁', hK₁', hKK', hK₁'U⟩ :=
    exists_compact_between hK₁ (H.isOpen_outsideTubes hm _) hK₁U
  obtain ⟨C, hC, hK₁C, hCU⟩ :=
    exists_compact_between hK₁' (H.isOpen_outsideTubes hm _) hK₁'U
  have hCi : ∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x := fun x hx =>
    H.isInteriorPoint_of_mem_outsideTubes hm (hCU hx)
  obtain ⟨lam, hlam, hlr, hls, hl1⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) (𝓡∂ 4)
    isOpen_interior hK₁'.isClosed hK₁C
  have hlC : ∀ x ∉ C, lam x = 0 := fun x hx => by
    by_contra hne
    exact hx (interior_subset (hls ▸ (hne : x ∈ support lam)))
  have hlIcc : ∀ x, lam x ∈ Icc (0 : ℝ) 1 := fun x => hlr (mem_range_self x)
  set K₂ := K \ H.outsideTubes (δ / 2)
  have hK₂ : IsCompact K₂ := hK.diff (H.isOpen_outsideTubes hm _)
  have hK₂T : K₂ ⊆ H.tubes δ := fun x hx =>
    (H.mem_tubes_or_mem_outsideTubes (by linarith : δ / 2 < δ) (hKi x hx.1)).resolve_right hx.2
  have hK₁K₂ : ∀ x ∈ K, x ∉ K₁ → x ∈ K₂ := fun x hx hx1 => by
    have hT : x ∈ H.tubes (δ / 2) := hmono _ _ (by linarith) (not_not.1 fun h => hx1 ⟨hx, h⟩)
    exact ⟨hx, fun hO => disjoint_left.1 (H.disjoint_tubes_outsideTubes (by linarith)) hT hO⟩
  obtain ⟨N, hNc, hNp, hNt, hN0, hN1, hNφ, hNK⟩ :=
    h.exists_stageField hK₂ hK₂T fun x hx => hK₀i x (hSK hx)
  -- the stages agree over the tubes
  have hflat : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, ∀ y ∈ H.tubes δ, y ∈ X u → y ∈ X v := by
    rintro u hu v hv _ hy hyu
    obtain ⟨i, ⟨w, x⟩, ⟨hw, hx⟩, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨ν, hν, -⟩ := hst u hu
    obtain ⟨ν', hν', -⟩ := hst v hv
    exact (hν'.carrier_iff i w hw x (mem_ball_zero_iff.1 hx)).2
      ((hν.carrier_iff i w hw x (mem_ball_zero_iff.1 hx)).1 hyu)
  set b : ℝ → ι → EuclideanSpace ℝ (Fin 4) → W := fun u j p => φ u ((F.ball j).toFun p)
  set P : ℝ → Set (TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W) := fun u =>
    Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u)) '' F.surface.frames
  have hP : ∀ u, ∀ p ∈ P u, p.1.proj ∈ X u ∧ p.2.proj = p.1.proj := by
    rintro u _ ⟨p, hp, rfl⟩
    exact ⟨mem_image_of_mem _ (F.surface.proj_mem_carrier_of_mem_frames hp).1,
      congrArg (φ u) (F.surface.proj_eq_of_mem_frames hp)⟩
  let R : ℝ → ℝ → Prop := fun u v => CarriedStage C (b u) (b v) (X u) (X v) (P u) (P v) (N u) (N v)
  -- one short step
  have step : ∀ u ∈ Icc (0 : ℝ) 1, ∃ ε > (0 : ℝ), ∀ v ∈ Icc (0 : ℝ) 1, |v - u| < ε → R u v := by
    intro u hu
    let Q : ℝ → W → W := fun t x => φ (u + t) ((φ u).symm x)
    have hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => Q q.1 q.2 :=
      hs.comp ((contMDiff_const.add contMDiff_fst).prodMk
        ((φ u).symm.contMDiff.comp contMDiff_snd))
    have hQ0 : ∀ x, Q 0 x = x := fun x => by simp [Q]
    let Φ : ℝ → W → W := fun t x => Q (t * lam x) x
    have hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => Φ q.1 q.2 :=
      hQ.comp ((contMDiff_fst.mul (hlam.comp contMDiff_snd)).prodMk contMDiff_snd)
    have hΦ0 : ∀ x, Φ 0 x = x := fun x => by simp [Φ, hQ0]
    have hΦC : ∀ t, ∀ x ∉ C, Φ t x = x := fun t x hx => by simp [Φ, hlC x hx, hQ0]
    obtain ⟨ε₁, hε₁, hdiff⟩ := Manifold.exists_forall_diffeomorph_of_family hΦ hΦ0 hC hCi hΦC
    have hdiff' : ∀ t, ∃ F : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W, |t| < ε₁ → ⇑F = Φ t := fun t =>
      if ht : |t| < ε₁ then (hdiff t ht).imp fun F hF _ => hF
      else ⟨Diffeomorph.refl (𝓡∂ 4) W ∞, fun h => absurd h ht⟩
    choose f hf' using hdiff'
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K₂, Q t x ∈ H.tubes δ := by
      refine hK₂.eventually_forall_of_forall_eventually fun x hx => ?_
      exact hQ.continuous.continuousAt.preimage_mem_nhds
        ((H.isOpen_tubes hδ).mem_nhds (by rw [hQ0]; exact hK₂T hx))
    obtain ⟨ε₂, hε₂, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun v hv hvu => ?_⟩
    set d := v - u with hd_def
    set τ : ℝ → ℝ := fun s => Real.smoothTransition s * d
    have hτ : ∀ s, |τ s| ≤ |d| := fun s => by
      rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg s)]
      exact mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one s)
    have hτI : ∀ s, ∀ l ∈ Icc (0 : ℝ) 1, u + τ s * l ∈ Icc (0 : ℝ) 1 := fun s l hl => by
      set c := Real.smoothTransition s * l
      have hc0 : 0 ≤ c := mul_nonneg (Real.smoothTransition.nonneg s) hl.1
      have hc1 : c ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one s) hl.1 hl.2
      rw [show u + τ s * l = (1 - c) • u + c • v by
        simp only [τ, hd_def, c, smul_eq_mul]; ring]
      exact convex_Icc _ _ hu hv (by linarith) hc0 (by ring)
    have hτI' : ∀ s, u + τ s ∈ Icc (0 : ℝ) 1 := fun s => by
      simpa using hτI s 1 ⟨zero_le_one, le_rfl⟩
    have hτε : ∀ s l, l ∈ Icc (0 : ℝ) 1 → |τ s * l| < ε₂ := fun s l hl => by
      rw [abs_mul, abs_of_nonneg hl.1]
      exact ((mul_le_of_le_one_right (abs_nonneg _) hl.2).trans (hτ s)).trans_lt
        (hvu.trans_le (min_le_right _ _))
    let θ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun s => f (τ s)
    have hθ : ∀ s x, θ s x = Φ (τ s) x := fun s x =>
      congrFun (hf' _ ((hτ s).trans_lt (hvu.trans_le (min_le_left _ _)))) x
    have hθs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => θ q.1 q.2 := by
      refine (hΦ.comp (((Real.smoothTransition.contDiff.mul contDiff_const).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)).congr fun q => hθ q.1 q.2
    have hθC : ∀ s, ∀ x ∉ C, θ s x = x := fun s x hx => by rw [hθ, hΦC _ x hx]
    have hθ0 : ∀ x, θ 0 x = x := fun x => by
      rw [hθ]
      simp [τ, Real.smoothTransition.zero_of_nonpos, hΦ0]
    -- the images
    have hX : ∀ s, θ s '' X u = X (u + τ s) := by
      intro s
      have hmaps : ∀ x ∈ X u, ∀ t, Q t x ∈ X (u + t) := by
        rintro _ ⟨z, hz, rfl⟩ t
        simp only [Q, Diffeomorph.symm_apply_apply]
        exact mem_image_of_mem _ hz
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨x, hx, rfl⟩
        rw [hθ]
        by_cases h1 : x ∈ K₁
        · simp only [Φ, (hl1 x).1 (interior_subset (hKK' h1)), mul_one]
          exact hmaps x hx _
        · have hy := hsmall (y := τ s * lam x) (by simpa using hτε s _ (hlIcc x)) x
            (hK₁K₂ x (hXK u hu hx) h1)
          exact hflat _ (hτI s _ (hlIcc x)) _ (hτI' s) _ hy (hmaps x hx _)
      · obtain ⟨z, hz, rfl⟩ := hy
        set x₀ := φ u z with hx₀
        have hx₀X : x₀ ∈ X u := mem_image_of_mem _ hz
        have hQx : Q (τ s) x₀ = φ (u + τ s) z := by simp [Q, hx₀]
        by_cases h1 : x₀ ∈ K₁
        · refine ⟨x₀, hx₀X, ?_⟩
          rw [hθ, ← hQx]
          simp only [Φ, (hl1 x₀).1 (interior_subset (hKK' h1)), mul_one]
        · have hy : φ (u + τ s) z ∈ H.tubes δ := hQx ▸
            hsmall (y := τ s) (by simpa using hτε s 1 ⟨zero_le_one, le_rfl⟩) x₀
              (hK₁K₂ x₀ (hXK u hu hx₀X) h1)
          obtain ⟨x, hx⟩ := (θ s).surjective (φ (u + τ s) z)
          refine ⟨x, ?_, hx⟩
          obtain ⟨z', hz', he⟩ := hflat _ (hτI' s) _ (hτI s _ (hlIcc x)) _ hy
            (mem_image_of_mem _ hz)
          change θ s x = _ at hx
          rw [hθ] at hx
          have e : (φ u).symm x = z' := (φ (u + τ s * lam x)).injective (hx.trans he.symm)
          exact ⟨z', hz', by rw [← e, Diffeomorph.apply_symm_apply]⟩
    -- the bases
    have hP1 : ∀ s, Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ s)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ s)) ''
        P u = P (u + τ s) := fun s => by
      have key := F.surface.image_frames_eq_of_isotopies (α := fun s => (φ u).trans (θ s))
        (β := fun s => φ (u + τ s))
        (hθs.comp (contMDiff_fst.prodMk ((φ u).contMDiff.comp contMDiff_snd)))
        (hs.comp (((contDiff_const.add
          (Real.smoothTransition.contDiff.mul contDiff_const)).contMDiff.comp
            contMDiff_fst).prodMk contMDiff_snd))
        (fun x hx => hK₀i x (hSK hx))
        (fun x => by simp [hθ0, τ, Real.smoothTransition.zero_of_nonpos])
        (fun t => by
          show (θ t ∘ φ u) '' _ = _
          rw [image_comp]
          exact hX t) s
      simp only [P]
      rw [image_image, ← key]
      refine image_congr fun p _ => ?_
      simp only [Prod.map, Diffeomorph.coe_trans,
        tangentMap_comp ((θ s).mdifferentiable (by simp)) ((φ u).mdifferentiable (by simp)),
        comp_apply]
    have h01 : τ 1 = d := by simp [τ, Real.smoothTransition.one_of_one_le]
    have huv : u + τ 1 = v := by rw [h01, hd_def]; ring
    let M : ℝ → W → TangentBundle (𝓡∂ 4) W := fun s x =>
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ s).symm (N (u + τ s) (θ s x))
    have hθM : ∀ s x, tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ s) (M s x) = N (u + τ s) (θ s x) := fun s x => by
      exact tangentMap_symm_tangentMap (θ s).symm (N (u + τ s) (θ s x))
    have hθX : ∀ s, ∀ x ∈ X u, θ s x ∈ X (u + τ s) := fun s x hx => hX s ▸ mem_image_of_mem _ hx
    have hMp : ∀ s, ∀ x ∈ X u, (M s x).proj = x := fun s x hx => by
      show (θ s).symm (N _ _).proj = x
      rw [hNp _ (hτI' s) _ (hθX s x hx), Diffeomorph.symm_apply_apply]
    refine ⟨θ, M, ⟨hθs, hθ0, fun s x hx => hθC s x fun hxC =>
      ((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint x).1 hx (hCi x hxC)⟩, hθC,
      fun j p hp => ?_, huv ▸ hX 1, huv ▸ hP1 1, ?_, fun s _ x hx => ⟨hMp s x hx, fun hx' => ?_⟩,
      fun s _ p hp => ?_, fun x hx => ⟨?_, by rw [hθM, huv]⟩⟩
    · have hy : b u j p ∈ K₁ := by
        refine ⟨⟨(u, _), ⟨hu, hBK j (mem_image_of_mem _ hp)⟩, rfl⟩, fun hT => ?_⟩
        obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 (hmono _ _ (by linarith : δ / 3 ≤ δ) hT)
        exact hB u hu j i q hq (he ▸ mem_image_of_mem _ (mem_image_of_mem _ hp))
      rw [hθ]
      simp only [Φ, (hl1 _).1 (interior_subset (hKK' hy)), mul_one, Q, b, Diffeomorph.symm_apply_apply, huv]
    · intro q hq
      refine Manifold.continuousWithinAt_of_tangentMap_family hθs (τ := Prod.fst)
        (F := fun q : ℝ × W => N (u + τ q.1) (θ q.1 q.2)) (fun q' _ => hθM q'.1 q'.2)
        continuousWithinAt_fst ?_ ?_
      · exact continuousWithinAt_snd.congr (fun q' hq' => hMp _ _ hq'.2) (hMp _ _ hq.2)
      · exact (hNc.comp ((continuous_const.add
          (((Real.smoothTransition.contDiff (n := 0)).continuous.mul
            continuous_const).comp continuous_fst)).prodMk hθs.continuous).continuousOn
          (fun q' hq' => ⟨hτI' q'.1, hθX q'.1 q'.2 hq'.2⟩)) q hq
    · rcases hx' with hxC | ⟨j, p, hp, rfl⟩
      swap
      · -- near the balls the stages are those of `φ`
        set z := (F.ball j).toFun p
        have hy : φ u z ∈ K₁ := by
          refine ⟨⟨(u, _), ⟨hu, hBK j (mem_image_of_mem _ hp)⟩, rfl⟩, fun hT => ?_⟩
          obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 (hmono _ _ (by linarith : δ / 3 ≤ δ) hT)
          exact hB u hu j i q hq (he ▸ mem_image_of_mem _ (mem_image_of_mem _ hp))
        have hzX : z ∈ F.surface.carrier := by
          obtain ⟨z', hz', he⟩ := hx
          have e : z' = z := (φ u).injective he
          rwa [← e]
        have htub : ∀ t ∈ Icc (0 : ℝ) 1, φ t z ∉ H.tubes δ := fun t ht hT => by
          obtain ⟨i, q, hq, he⟩ := mem_iUnion.1 hT
          exact hB t ht j i q hq (he ▸ mem_image_of_mem _ (mem_image_of_mem _ hp))
        have key : ∀ t, M t (φ u z) = tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) (N 0 z) := fun t => by
          have he : ⇑(θ t) =ᶠ[𝓝 (φ u z)] φ (u + τ t) ∘ (φ u).symm := by
            filter_upwards [isOpen_interior.mem_nhds (hKK' hy)] with y hy'
            rw [hθ]
            simp only [Φ, (hl1 y).1 (interior_subset hy'), mul_one]
            rfl
          have hθz : θ t (φ u z) = φ (u + τ t) z := by
            rw [he.eq_of_nhds, comp_apply, Diffeomorph.symm_apply_apply]
          have hproj : (tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ u) (N 0 z)).proj = φ u z := by
            rw [tangentMap_proj, hNp 0 ⟨le_rfl, zero_le_one⟩ z ⟨z, hzX, h0 z⟩]
          show tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ t).symm (N (u + τ t) (θ t (φ u z))) = _
          rw [hθz, hNφ _ (hτI' t) z hzX (htub _ (hτI' t))]
          refine Eq.trans (congrArg _ ?_) (tangentMap_symm_tangentMap (θ t) _)
          have hθd : ∀ v : TangentBundle (𝓡∂ 4) W, v.proj = φ u z →
              tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ t) v =
                tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ (u + τ t) ∘ (φ u).symm) v := by
            rintro ⟨y, w⟩ (rfl : y = φ u z)
            simp only [tangentMap]
            exact Bundle.TotalSpace.ext he.eq_of_nhds (heq_of_eq (by rw [he.mfderiv_eq]; rfl))
          rw [hθd _ hproj, tangentMap_comp ((φ (u + τ t)).mdifferentiable (by simp))
            ((φ u).symm.mdifferentiable (by simp)), comp_apply, tangentMap_symm_tangentMap]
        rw [key, key]
      have hx1 : x ∉ K₁ := fun h1 => hxC (interior_subset (hK₁C (interior_subset (hKK' h1))))
      have hN' : ∀ t, M t x = N (u + τ t) x := fun t => by
        have he : ⇑(θ t).symm =ᶠ[𝓝 x] _root_.id := by
          filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hxC] with y hy
          exact (θ t).toEquiv.symm_apply_eq.2 (hθC t y hy).symm
        have hp : (N (u + τ t) x).proj = x := hNp _ (hτI' t) x (by
          have := hθX t x hx
          rwa [hθC t x hxC] at this)
        show tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ t).symm (N (u + τ t) (θ t x)) = _
        rw [hθC t x hxC]
        exact tangentMap_eq_self_of_eventuallyEq (by rw [hp]; exact he)
      rw [hN', hN']
      exact hNK _ (hτI' s) _ (hτI' 0) x (hK₁K₂ x (hXK u hu hx) hx1)
    · obtain ⟨hpX, hp2⟩ := hP u p hp
      obtain ⟨p', hp', he⟩ := (hP1 s).subset (mem_image_of_mem _ hp)
      have he1 : φ (u + τ s) p'.1.proj = θ s p.1.proj :=
        congrArg (fun z : TangentBundle (𝓡∂ 4) W × TangentBundle (𝓡∂ 4) W => z.1.proj) he
      have h2 := hNt _ (hτI' s) p' hp'
      rw [show tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ (u + τ s)) p'.1 = _ from congrArg Prod.fst he,
        show tangentMap (𝓡∂ 4) (𝓡∂ 4) (φ (u + τ s)) p'.2 = _ from congrArg Prod.snd he, he1] at h2
      have hproj : (N (u + τ s) (θ s p.1.proj)).proj = θ s p.1.proj :=
        hNp _ (hτI' s) _ (hθX s _ hpX)
      have key := tangentMap_notMem_span (θ s).symm (v := N (u + τ s) (θ s p.1.proj))
        (a := tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ s) p.1) (b := tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ s) p.2)
        hproj.symm (show θ s p.2.proj = _ by rw [hp2, hproj]) h2
      rwa [tangentMap_symm_tangentMap, tangentMap_symm_tangentMap] at key
    · have hu0 : u + τ 0 = u := by simp [τ, Real.smoothTransition.zero_of_nonpos]
      show tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 0).symm (N (u + τ 0) (θ 0 x)) = N u x
      rw [hθ0, hu0]
      refine tangentMap_eq_self_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      exact (θ 0).toEquiv.symm_apply_eq.2 (hθ0 y).symm
  -- along the interval
  have hall : R 0 1 := by
    let S : Set (Icc (0 : ℝ) 1) := {v | R 0 v}
    have h00 : R 0 0 := CarriedStage.refl
      (hNc.comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
      (hNp 0 ⟨le_rfl, zero_le_one⟩) (by
        rintro _ ⟨p, hp, rfl⟩
        exact hNt 0 ⟨le_rfl, zero_le_one⟩ p hp)
    have hnhds : ∀ v : Icc (0 : ℝ) 1, ∀ᶠ v' : Icc (0 : ℝ) 1 in 𝓝 v, R v v' := fun v => by
      obtain ⟨ε, hε, h⟩ := step v v.2
      filter_upwards [Metric.ball_mem_nhds v hε] with v' hv'
      exact h v' v'.2 hv'
    have hS : IsClopen S := by
      refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun v hv => ?_),
        isOpen_iff_mem_nhds.2 fun v hv => ?_⟩
      · filter_upwards [hnhds v] with v' h' hv'
        exact hv (CarriedStage.trans hv' (h'.symm (hP v)) (hP 0))
      · filter_upwards [hnhds v] with v' h'
        exact CarriedStage.trans hv h' (hP 0)
    have := hS.eq_univ ⟨⟨0, le_rfl, zero_le_one⟩, h00⟩
    exact (this.ge (mem_univ ⟨1, zero_le_one, le_rfl⟩) : _)
  obtain ⟨θ, M, hθ, hθC, hθb, hθX, hθP, hMc, hM, hMt, hMN⟩ := hall
  have hid : ⇑(φ 0) = _root_.id := funext h0
  have hX0 : X 0 = F.surface.carrier := by simp [X, hid]
  have hP0 : P 0 = F.surface.frames := by simp [P, hid, tangentMap_id]
  refine ⟨C, δ / 4, by linarith, by linarith, hC, hCi, fun i w x hw hx hxC => ?_, θ, M, hθ, hθC,
    fun j p hp => ?_, ?_, ?_, hX0 ▸ hMc, fun s hs x hx => ⟨(hM s hs x (hX0.ge hx)).1, fun hx' => ?_⟩, hP0 ▸ hMt, ?_, ?_⟩
  · have hdom : (w, x) ∈ handleDomain :=
      ⟨mem_ball_zero_iff.2 (by linarith : ‖w‖ < 2), mem_ball_zero_iff.2 hx⟩
    exact hw.not_gt ((H.apply_mem_outsideTubes_iff hdom (by linarith : ‖w‖ ≤ 1)).1 (hCU hxC))
  · have := hθb j p hp
    simp only [b, h0] at this
    rw [this, hball j p hp]
  · rw [← hX0, hθX]
    exact hc
  · rw [← hP0, hθP]
    exact hf
  · refine (hM s hs x (hX0.ge hx)).2 (hx'.imp_right fun hxb => ?_)
    rw [F.boundary_eq', OrientedFramedLink.carrier_empty, empty_union] at hxb
    obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 hxb
    exact ⟨j, p, sphere_subset_closedBall p.2, h0 _⟩
  · rw [hN0]
    exact image_congr fun x hx => ((hMN x (hX0.ge hx)).1).symm
  · rw [hN1, ← hc, show φ 1 '' F.surface.carrier = θ 1 '' F.surface.carrier from
      hθX.symm.trans (congrArg _ hX0), image_image, image_image]
    exact image_congr fun x hx => ((hMN x (hX0.ge hx)).2).symm

end HandleChart

end Lasagna

end
