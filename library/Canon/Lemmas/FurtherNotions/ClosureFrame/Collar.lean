/-
Coframes of a 3-manifold, changed in a shell of the tube of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Glued
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Knot.PolarChart
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Pushforward

/-!
# Coframes of the exterior of a knot

A continuous coframe of a 3-manifold is replaced, in the shell of radii between `1` and `2` of the
tube of a knot, by a field that agrees with it near the radius `2`.  This gives a coframe of the
exterior of the closed tube of radius `1`.

## Main result

* `FurtherNotions.ClosureFrame.exists_exterior_coframe`
-/

open Set Filter Function Metric
open scoped Manifold Topology ContDiff Real

noncomputable section

namespace FurtherNotions.ClosureFrame

open GaugeAnalysis.KnotClosure FurtherProofs.SurgeryFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1}

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The differentials of a tube at two parameters of a point agree. -/
theorem mfderiv_tube_eq (T : Knot.Tube K) {p q : ℝ × ℂ} (h : T 0 p = T 0 q) (v : ℝ × ℂ) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v : EuclideanSpace ℝ (Fin 3)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q v := by
  obtain ⟨-, hw, m, hm⟩ := T.injective (s := p.1) (w := p.2) (t := q.1) (w' := q.2) h
  have h1 : p = q + (m * (2 * π), 0) := Prod.ext (by simp; linarith) (by simp [hw])
  have h2 : ∀ x : ℝ × ℂ, T 0 (x + (m * (2 * π), 0)) = T 0 x := fun x =>
    T.apply_eq_iff.2 ⟨rfl, by simp, m, by simp⟩
  rw [h1]
  exact DFunLike.congr_fun (Knot.Tube.mfderiv_add_const_of_periodic h2
    ((T.contMDiff_self 0).mdifferentiable (by simp) _)) v

/-- **Changing a coframe in a shell.** -/
theorem exists_exterior_coframe (T : Knot.Tube K) {Ω : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ}
    (hΩ : ∀ y, Injective (Ω y)) (hΩc : Continuous fun u : TangentBundle (𝓡 3) M => Ω u.proj u.2)
    {G : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℝ × ℂ} (hG : ContinuousOn G {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2})
    (hGi : ∀ p : ℝ × ℂ, 1 < ‖p.2‖ → ‖p.2‖ < 2 → Injective (G p))
    (hGp : ∀ t w, G (t + 2 * π, w) = G (t, w)) {a : ℝ} (ha : a < 2)
    (hGΩ : ∀ p : ℝ × ℂ, a < ‖p.2‖ → 1 < ‖p.2‖ → ‖p.2‖ < 2 → ∀ v,
      G p v = Ω (T 0 p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v)) :
    ∃ A : exteriorInterior T → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ, (∀ x, Injective (A x)) ∧
      (Continuous fun u : TangentBundle (𝓡 3) (exteriorInterior T) => A u.proj u.2) ∧
      ∀ (x : exteriorInterior T) (p : ℝ × ℂ), T 0 p = x → ‖p.2‖ < 2 → ∀ v,
        A x (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v) = G p v := by
  classical
  have hM : IsManifold (𝓡 3) 1 M := .of_le (n := ∞) (by simp)
  set O : Set (ℝ × ℂ) := {p | 1 < ‖p.2‖ ∧ ‖p.2‖ < 2} with hO
  have hOo : IsOpen O := (isOpen_lt continuous_const continuous_snd.norm).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hd := fun p => T.isLocalDiffeomorphAt_self 0 p
  have hGc : ∀ u : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), u.proj ∈ O →
      ContinuousAt (fun u : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) => G u.proj u.2) u := fun u hu => by
    have h1 : ContinuousAt (fun u : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) => G u.proj) u :=
      (hG.continuousAt (hOo.mem_nhds hu)).comp (FiberBundle.continuous_proj _ _).continuousAt
    exact h1.clm_apply (continuous_snd.comp
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).continuous).continuousAt
  have hcomp : ∀ p ∈ O, ∀ q ∈ O, T 0 p = T 0 q → ∀ v w : ℝ × ℂ,
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) p v : EuclideanSpace ℝ (Fin 3)) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q w → G p v = G q w := fun p _ q _ hpq v w hvw => by
    obtain ⟨-, hw, m, hm⟩ := T.injective (s := p.1) (w := p.2) (t := q.1) (w' := q.2) hpq
    have h1 : G p = G q := by
      have h2 := (show Periodic (fun t => G (t, q.2)) (2 * π) from fun t => hGp t q.2).int_mul m q.1
      rw [← Prod.mk.eta (p := p), show p.1 = q.1 + m * (2 * π) by linarith, hw]
      exact h2
    rw [h1, T.mfderiv_self_injective 0 q ((mfderiv_tube_eq T hpq v).symm.trans hvw)]
  obtain ⟨P, hP, hPc⟩ := exists_pushforward (O := O) (n := ∞) (f := T 0) (B := G)
    (fun p _ => hd p) (by simp) hOo hGc hcomp
  have hPΩ : ∀ p ∈ O, a < ‖p.2‖ → P (T 0 p) = Ω (T 0 p) := fun p hp hpa =>
    ContinuousLinearMap.ext fun u => by
      obtain ⟨v, hv⟩ := (T.mfderiv_self_bijective 0 p).2 u
      rw [← hv]
      exact (hP p hp v).trans (hGΩ p hpa hp.1 hp.2 v)
  set B : Set M := T 0 '' (univ ×ˢ ball 0 2) with hB
  have hBo : IsOpen B := (T.isOpenMap 0) _ (isOpen_univ.prod isOpen_ball)
  let A : M → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := fun y => if y ∈ B then P y else Ω y
  have hAP : ∀ y ∈ B, A y = P y := fun y hy => if_pos hy
  have hAΩ : ∀ y ∉ B, A y = Ω y := fun y hy => if_neg hy
  have hAc : ∀ u : TangentBundle (𝓡 3) M, u.proj ∈ exteriorInterior T →
      ContinuousAt (fun u : TangentBundle (𝓡 3) M => A u.proj u.2) u := by
    intro u hu
    by_cases hB' : u.proj ∈ B
    · obtain ⟨p, ⟨-, hp⟩, hpu⟩ := id hB'
      have hpO : p ∈ O := ⟨(apply_mem_exteriorInterior_iff T p.1 p.2).1 (by rwa [← hpu] at hu),
        mem_ball_zero_iff.1 hp⟩
      refine (hPc u ⟨p, hpO, hpu⟩).congr ?_
      filter_upwards [(hBo.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hB'] with w hw
      rw [hAP _ hw]
    · have hC : IsClosed (T 0 '' (univ ×ˢ closedBall 0 (max a 1))) :=
        (T.isCompact_image_closedBall 0 _).isClosed
      refine (hΩc.continuousAt (x := u)).congr ?_
      filter_upwards [(hC.isOpen_compl.preimage (FiberBundle.continuous_proj _ _)).mem_nhds
        fun h => hB' (image_mono (prod_mono_right
          (closedBall_subset_ball (max_lt ha one_lt_two))) h)] with w hw
      by_cases hwB : w.proj ∈ B
      swap
      · rw [hAΩ _ hwB]
      obtain ⟨p, ⟨-, hp⟩, hpw⟩ := id hwB
      have hp1 : max a 1 < ‖p.2‖ := not_le.1 fun h => hw ⟨p, ⟨trivial, by simpa using h⟩, hpw⟩
      obtain ⟨hpa, hp1⟩ := max_lt_iff.1 hp1
      have h1 := hPΩ p ⟨hp1, mem_ball_zero_iff.1 hp⟩ hpa
      rw [hpw] at h1
      rw [hAP _ hwB, h1]
  refine ⟨fun x => A x.1, fun x => ?_, ?_, fun x p hp hp2 v => ?_⟩
  · show Injective (A x.1)
    by_cases hx : x.1 ∈ B
    · obtain ⟨p, ⟨-, hp⟩, hpx⟩ := id hx
      rw [hAP _ hx, ← hpx]
      have hp1 := (apply_mem_exteriorInterior_iff T p.1 p.2).1 (hpx ▸ x.2)
      have hp2 := mem_ball_zero_iff.1 hp
      refine Injective.of_comp_right (fun v w hvw => hGi p hp1 hp2 ?_)
        (T.mfderiv_self_bijective 0 p).2
      exact (hP p ⟨hp1, hp2⟩ v).symm.trans (hvw.trans (hP p ⟨hp1, hp2⟩ w))
    · rw [hAΩ _ hx]
      exact hΩ _
  · have h1 : ContinuousOn (fun u : TangentBundle (𝓡 3) M => A u.proj u.2)
        {u | u.proj ∈ exteriorInterior T} := fun u hu => (hAc u hu).continuousWithinAt
    have h2 := h1.comp_continuous ((contMDiff_subtype_val (I := 𝓡 3) (n := 1)
      (U := exteriorInterior T)).continuous_tangentMap le_rfl) fun u => u.proj.2
    refine h2.congr fun u => congrArg (A u.proj.1) ?_
    exact DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val (I := 𝓡 3) _ u.proj) u.2
  · have hp1 := (apply_mem_exteriorInterior_iff T p.1 p.2).1 (hp ▸ x.2)
    show A x.1 _ = _
    rw [← hp, hAP _ ⟨p, ⟨trivial, mem_ball_zero_iff.2 hp2⟩, rfl⟩]
    exact hP p ⟨hp1, hp2⟩ v

end FurtherNotions.ClosureFrame

end
