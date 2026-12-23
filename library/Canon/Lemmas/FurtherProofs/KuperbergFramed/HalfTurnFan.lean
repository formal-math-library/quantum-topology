/-
Fans for the half turn of a frame field.
-/
import Canon.Kuperberg.Presentation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.HalfTurn

/-!
# Fans for the half turn of a frame field

A fan fills one of the two handlebodies of a framed Heegaard diagram. After a half turn of the frame
about its first vector, and of the half space about its first axis, it is a fan on the other side of
the surface, for the diagram whose handlebodies have changed places.

## Main results

* `isFan_turnFrame`: a fan for the frame `(b₁, -b₂, -b₃)` and the other sign.
-/

open Kuperberg Set Filter IsPresentedFraming
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

/-- The half turn exchanges the two half spaces near a point of their boundary. -/
theorem tendsto_halfTurn (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Tendsto halfTurn (𝓝[{v | 0 < -ε * v 2}] x) (𝓝[{v | 0 < ε * v 2}] (halfTurn x)) :=
  halfTurn.continuous.continuousWithinAt.tendsto_nhdsWithin fun v hv => by
    simpa using hv

/-- The half turn exchanges the two half spaces. -/
theorem image_halfTurn (ε : ℝ) : halfTurn '' {v | 0 < -ε * v 2} = {v | 0 < ε * v 2} :=
  Subset.antisymm (image_subset_iff.2 fun v hv => by simpa using hv) fun v hv =>
    ⟨halfTurn v, by simpa using hv, halfTurn_halfTurn v⟩

/-- The inversion commutes with the half turn. -/
theorem fanInversion_halfTurn (v : EuclideanSpace ℝ (Fin 3)) :
    fanInversion (halfTurn v) = halfTurn (fanInversion v) := by
  rw [fanInversion, fanInversion, halfTurn.norm_map, map_smul]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The half turn of the plane about the first axis. -/
def planeFlip : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearIsometryEquiv.piLpCongrRight 2 ![.refl ℝ ℝ, .neg ℝ]

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}

/-- The gradient of a function in the turned frame. -/
theorem toLp_frameGradient_turnFrame (g : M → ℝ) (p : M) :
    WithLp.toLp 2 (frameGradient (turnFrame F) g p) =
      halfTurn (WithLp.toLp 2 (frameGradient F g p)) := by
  have h : frameGradient (turnFrame F) g p = _ :=
    (congrArg (frameGradient (turnFrame F) · p) (funext fun q => (neg_neg (g q)).symm)).trans
      (frameGradient_turnFrame F (fun q => -g q) p)
  rw [h, halfTurn_apply]
  simp only [frameGradient_neg, neg_neg]

/-- The vertical lines of the half space run the other way after the half turn. -/
theorem fanVelocity_turnFrame (Θ : EuclideanSpace ℝ (Fin 3) → M) (v : EuclideanSpace ℝ (Fin 3)) :
    fanVelocity (turnFrame F) (Θ ∘ halfTurn) v = -halfTurn (fanVelocity F Θ (halfTurn v)) := by
  rw [fanVelocity, turnFrame_symm_mfderiv Θ rfl, halfTurn_single_two, ← map_neg]
  let L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (F (Θ (halfTurn v))).symm.toLinearMap ∘ₗ (mfderiv (𝓡 3) I Θ (halfTurn v)).toLinearMap
  exact congrArg halfTurn (L.map_neg _)

/-- The condition on a fan near the base point of a circle, for the other side. -/
theorem isFanNear_turnFrame {D S : Set M} {ε : ℝ} {Θ : EuclideanSpace ℝ (Fin 3) → M} {p : M}
    (h : IsFanNear F D S ε Θ p) : IsFanNear (turnFrame F) D S (-ε) (Θ ∘ halfTurn) p := by
  obtain ⟨f, hf, hf', h1, h2⟩ := h
  refine ⟨f, hf, hf', by rwa [image_comp, image_halfTurn], fun x hx hxp => ?_⟩
  filter_upwards [(tendsto_halfTurn ε x).eventually (h2 (halfTurn x) (by simp [hx]) hxp)]
    with v ⟨h3, h4⟩
  rw [fanVelocity_turnFrame, toLp_frameGradient_turnFrame]
  refine ⟨?_, fun a b ha hb h5 => h4 a b ha hb (halfTurn.injective ?_)⟩
  · rw [inner_neg_right, halfTurn.inner_map_map, neg_mul_neg]
    exact h3
  · rw [halfTurn_single_zero, ← h5, map_add, map_smul, map_smul, mul_neg, neg_smul_neg]
    rfl

/-- On the boundary plane the half turn is that of the plane. -/
theorem planeFlip_apply (x : EuclideanSpace ℝ (Fin 3)) :
    planeFlip !₂[x 0, x 1] = !₂[halfTurn x 0, halfTurn x 1] := by
  ext i
  fin_cases i <;> simp [planeFlip]

/-- The boundary map of a turned fan. -/
theorem comp_halfTurn_plane {M : Type*} (Θ : EuclideanSpace ℝ (Fin 3) → M) :
    (fun p : EuclideanSpace ℝ (Fin 2) => (Θ ∘ halfTurn) !₂[p 0, p 1, 0]) =
      (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0]) ∘ planeFlip := by
  funext p
  refine congrArg Θ ?_
  ext i
  fin_cases i <;> simp [planeFlip]

/-- The velocity of the boundary map of a turned fan. -/
theorem planeVelocity_turnFrame {Θ : EuclideanSpace ℝ (Fin 3) → M} {x : EuclideanSpace ℝ (Fin 3)}
    (h : MDifferentiableAt (𝓡 2) I (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0])
      !₂[halfTurn x 0, halfTurn x 1]) (w : EuclideanSpace ℝ (Fin 2)) :
    planeVelocity (turnFrame F) (Θ ∘ halfTurn) x w =
      halfTurn (planeVelocity F Θ (halfTurn x) (planeFlip w)) := by
  have hd : (mfderiv (𝓡 2) I (fun p : EuclideanSpace ℝ (Fin 2) => (Θ ∘ halfTurn) !₂[p 0, p 1, 0])
      !₂[x 0, x 1] w : EuclideanSpace ℝ (Fin 3)) =
      mfderiv (𝓡 2) I (fun p : EuclideanSpace ℝ (Fin 2) => Θ !₂[p 0, p 1, 0])
        !₂[halfTurn x 0, halfTurn x 1] (planeFlip w) := by
    rw [← planeFlip_apply] at h ⊢
    rw [comp_halfTurn_plane]
    exact congrArg (· w) (h.hasMFDerivAt.comp !₂[x 0, x 1]
      planeFlip.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt).mfderiv
  exact (turnFrame_symm_apply F _ _).trans
    (congrArg (fun u => halfTurn ((F (Θ (halfTurn x))).symm u)) hd)

/-- **A fan for the other side.** -/
theorem isFan_turnFrame {D S : Set M} {g : ℕ} {γ : Fin g → Circle → M} {ε : ℝ}
    {e Θ : EuclideanSpace ℝ (Fin 3) → M} (h : IsFan F D S γ ε e Θ) :
    IsFan (turnFrame F) D S γ (-ε) (e ∘ halfTurn) (Θ ∘ halfTurn) := by
  obtain ⟨h1, h2, h3, h4, ⟨d, hd, hd', h5, h6⟩, h7, h8, h9, h10⟩ := h
  have hm : MapsTo halfTurn {v | 0 < -ε * v 2} {v | 0 < ε * v 2} := fun v hv => by simpa using hv
  refine ⟨h1.comp halfTurn.continuous.continuousOn fun v hv => by simpa using hv,
    h2.comp contMDiff_halfTurn.contMDiffOn hm, h3.comp halfTurn.injective.injOn hm, fun v hv => ?_,
    ⟨d, hd, hd', by rwa [image_comp, image_halfTurn], ?_⟩, fun v hv hv2 => ?_, fun v hv => ?_,
    fun x hx hxγ => ?_, fun j => isFanNear_turnFrame (h10 j)⟩
  · have := (h4 _ (hm hv)).comp halfTurn.bijective
    convert! this using 1
    exact funext fun w => mfderiv_comp_halfTurn Θ v w
  · rw [image_comp]
    refine (image_mono ?_).trans h6
    exact image_subset_iff.2 fun v hv => by simpa using hv
  · rw [Function.comp_apply, h7 _ (by simpa using hv) (by rwa [halfTurn.norm_map]),
      Function.comp_apply, fanInversion_halfTurn]
  · rw [fanVelocity_turnFrame, norm_neg, halfTurn.norm_map]
    simpa using h8 _ (hm hv)
  · obtain ⟨ν, h11, h12, h13, h14⟩ := h9 (halfTurn x) (by simp [hx]) hxγ
    refine ⟨-halfTurn ν, ?_, by simpa using h12, fun c hc hcB hcx => ?_, fun hxS => ?_⟩
    · refine (((halfTurn.continuous.neg.tendsto ν).comp h11).comp (tendsto_halfTurn ε x)).congr
        fun v => ?_
      rw [fanVelocity_turnFrame, norm_neg, halfTurn.norm_map, smul_neg, ← map_smul]
      rfl
    · refine (congrArg (inner ℝ (-halfTurn ν)) (turnFrame_symm_apply F _ _)).trans ?_
      rw [inner_neg_left, halfTurn.inner_map_map, neg_eq_zero]
      exact h13 c hc hcB hcx
    · obtain ⟨h15, h16⟩ := h14 hxS
      refine ⟨?_, fun w r hw => planeFlip.map_eq_zero_iff.1 (h16 _ (-r) (halfTurn.injective ?_))⟩
      · rw [comp_halfTurn_plane]
        exact ContMDiffAt.comp _ ((planeFlip_apply x).symm ▸ h15)
          planeFlip.contDiff.contMDiff.contMDiffAt
      · rw [← planeVelocity_turnFrame (h15.mdifferentiableAt one_ne_zero), hw, smul_neg, map_smul,
          neg_smul]

end FurtherProofs.KuperbergFramed
