/-
Ambient isotopies of fillings and of transverse fillings.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Moves

/-!
# Stretches of transverse isotopies

Every stretch of an isotopy through fillings transverse to the cocores is a transverse isotopy
between the fillings at its ends, and transversely isotopic fillings have the same values.

## Main results

* `Lasagna.HandleChart.TransverseIsotopic.isTransverse`: both ends are transverse.
* `Lasagna.HandleChart.transverseIsotopic_of_stages`: a stretch of an isotopy.
* `Lasagna.HandleChart.HasValue.of_transverseIsotopic`: transversely isotopic fillings have the
  same values.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {o : Manifold.Orientation (𝓡∂ 4) W} {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A diffeomorphism after an inverse one, on tangent vectors. -/
theorem tangentMap_trans_apply (f g : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (v : TangentBundle (𝓡∂ 4) W) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (f.trans g) v =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) g (tangentMap (𝓡∂ 4) (𝓡∂ 4) f v) := by
  rw [Diffeomorph.coe_trans]
  exact tangentMap_comp_at v (g.mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A diffeomorphism after an inverse one, at a point of the image. -/
theorem symm_trans_apply (f g : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) (x : W) :
    (f.symm.trans g) (f x) = g x := by
  simp

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A diffeomorphism after an inverse one, at an image of a tangent vector. -/
theorem tangentMap_symm_trans_apply (f g : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W)
    (v : TangentBundle (𝓡∂ 4) W) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (f.symm.trans g) (tangentMap (𝓡∂ 4) (𝓡∂ 4) f v) =
      tangentMap (𝓡∂ 4) (𝓡∂ 4) g v := by
  rw [tangentMap_trans_apply, tangentMap_symm_tangentMap]

variable [T2Space W] {ι : Type} [Finite ι] {Ls : ι → SphereLink}
  {F F' F'' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

namespace HandleChart

variable {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

/-- Both ends of a transverse isotopy are transverse. -/
theorem TransverseIsotopic.isTransverse (h : H.TransverseIsotopic F F') :
    H.IsTransverse (fun j => (F.ball j).image) F.surface.frames ∧
      H.IsTransverse (fun j => (F'.ball j).image) F'.surface.frames := by
  obtain ⟨ψ, hψ, ht⟩ := h
  refine ⟨?_, ?_⟩
  · have hid : ψ 0 = Diffeomorph.refl (𝓡∂ 4) W ∞ := Diffeomorph.ext hψ.2.1
    have h0 := ht 0 (left_mem_Icc.2 zero_le_one)
    simpa only [hid, Diffeomorph.coe_refl, tangentMap_id, Prod.map_id, image_id] using h0
  · have h1 := ht 1 (right_mem_Icc.2 zero_le_one)
    rw [hψ.2.2.2.2.2.1] at h1
    simpa only [image_image_ball hψ] using h1

/-- **A stretch of an isotopy through transverse fillings**: if all stages between `a` and `b`
of an isotopy of `F` are transverse, the fillings at `a` and `b` are transversely isotopic. -/
theorem transverseIsotopic_of_stages
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun q : ℝ × W => ψ q.1 q.2)
    (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x) {a b : ℝ} (hab : a ≤ b)
    {Fa Fb : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    (hFa : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ a ((F.ball j).toFun p) = (Fa.ball j).toFun p)
    (hFac : ψ a '' F.surface.carrier = Fa.surface.carrier)
    (hFaf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ a)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ a)) ''
      F.surface.frames = Fa.surface.frames)
    (hFan : tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ a) '' F.surface.normal = Fa.surface.normal)
    (hFb : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      ψ b ((F.ball j).toFun p) = (Fb.ball j).toFun p)
    (hFbc : ψ b '' F.surface.carrier = Fb.surface.carrier)
    (hFbf : Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ b)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ b)) ''
      F.surface.frames = Fb.surface.frames)
    (hFbn : tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ b) '' F.surface.normal = Fb.surface.normal)
    (ht : ∀ u ∈ Icc a b, H.IsTransverse (fun j => ψ u '' (F.ball j).image)
      (Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ u)) ''
        F.surface.frames)) :
    H.TransverseIsotopic Fa Fb := by
  have himg : ∀ j, ψ a '' (F.ball j).image = (Fa.ball j).image := fun j => by
    rw [Ball.image, Ball.image, image_image]
    exact image_congr fun p hp => hFa j p hp
  have e1 : (ψ a).symm.trans (ψ (a + 1 * (b - a))) = (ψ a).symm.trans (ψ b) := by
    rw [one_mul, add_sub_cancel]
  refine ⟨fun u => (ψ a).symm.trans (ψ (a + u * (b - a))),
    ⟨?_, fun x => by simp, fun u x hx => ?_, fun j p hp => ?_, ?_, ?_, ?_⟩, fun u hu => ?_⟩
  · exact hψ.comp ((((contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff).comp
      contMDiff_fst).prodMk ((ψ a).symm.contMDiff.comp contMDiff_snd))
  · have e : (ψ a).symm x = x := by
      conv_lhs => rw [← hb a x hx]
      exact (ψ a).symm_apply_apply x
    rw [Diffeomorph.coe_trans, Function.comp_apply, e, hb _ x hx]
  · simp only [e1]
    rw [← hFa j p hp, symm_trans_apply, hFb j p hp]
  · simp only [e1]
    rw [← hFac, image_image]
    simpa only [symm_trans_apply] using hFbc
  · simp only [e1]
    rw [← hFaf, image_image]
    simpa only [Prod.map_def, tangentMap_symm_trans_apply] using hFbf
  · simp only [e1]
    rw [← hFan, image_image]
    simpa only [tangentMap_symm_trans_apply] using hFbn
  · have hm : a + u * (b - a) ∈ Icc a b :=
      ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
    simpa only [← himg, ← hFaf, image_image, Prod.map_def, tangentMap_symm_trans_apply,
      symm_trans_apply] using ht _ hm

/-- Transversely isotopic fillings have the same values. -/
theorem HasValue.of_transverseIsotopic [Fintype ι] [LinearOrder ι] {A : Theory.{v} R N} {d : ι → ℤ × ℤ}
    {v : ∀ j, A.space (Ls j) (d j)} {x} (h : H.HasValue A F d v x)
    (h' : H.TransverseIsotopic F' F) : H.HasValue A F' d v x := by
  obtain ⟨k, r, D, G, hG, hD, rfl⟩ := h
  exact ⟨k, r, D, G, h'.trans hG, hD, rfl⟩

end HandleChart

end Lasagna

end
