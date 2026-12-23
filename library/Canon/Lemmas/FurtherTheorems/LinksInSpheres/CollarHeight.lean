/-
Positive bases of the surface of a link cobordism at its incoming end.
-/
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.EndDirection
import Canon.Lemmas.FurtherTheorems.LinksInSpheres.SlabSurface

/-!
# Bases at the incoming end

In product coordinates of a thickened 3-sphere that are the identity at an end, the height moves
away from that of the end along the collar.  So the surface of a cobordism from a link of `ℝ³` is
oriented there by the side on which the 4-manifold lies.

## Main results

* `FurtherTheorems.LinksInSpheres.exists_frame_end`: a positive basis at the incoming end.
-/

open scoped Manifold ContDiff EuclideanSpace
open Set Function Metric Manifold Lasagna

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- At the incoming end of a cobordism from a link of `ℝ³` some positive basis of the surface is
made of a vector along the collar and the velocity of the link; so it orients the product surface
by the sign `s` with which the height moves away from that of the end. -/
theorem exists_frame_end {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (i : Fin n)
    {K : SphereLink} (hK : IsVerticalLink K L) {Y : LinkInSphere}
    {C : OrientedCobordism ⟨standardSphere, ⟨Diffeomorph.refl _ _ _⟩, K⟩ Y}
    {e : C.space.carrier ≃ₘ^∞⟮𝓡∂ (3 + 1), (𝓡∂ 1).prod (𝓡 3)⟯
      (Icc (0 : ℝ) 1 × standardSphere.carrier)} {s : ℝ} (hs : s ≠ 0)
    {a : Icc (0 : ℝ) 1} (ha : ∀ t : Icc (0 : ℝ) 1, 0 ≤ s * ((t : ℝ) - a))
    (h0 : ∀ x, e (C.space.inCollar (halfLineMk 0, x)) = (a, x)) :
    ∃ p ∈ C.surface.frames, ∃ q q' : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot e) p.1 = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv q ∧
      tangentMap (𝓡∂ (3 + 1)) (𝓡 3) (foot e) p.2 = tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv q' ∧
      0 < s * Knot.wedge ((Knot.LinkCobordism.cylinder L).coframe (q.proj, height e p.1.proj))
        (q'.2, mvfderiv (𝓡∂ (3 + 1)) (height e) p.2.proj p.2.2)
        (q.2, mvfderiv (𝓡∂ (3 + 1)) (height e) p.1.proj p.1.2) := by
  obtain ⟨ε, hε, h⟩ := C.incoming'
  have hv : tangentMap (𝓡 3) (𝓡 3) Knot.stereoInv ⟨L i 0, deriv (L i) 0⟩ ∈ K.tangents := by
    rw [hK.1]
    refine ⟨i, 0, 1, one_pos, ?_⟩
    rw [toSphere_velocity, one_smul]
    rfl
  have hf := (h (halfLineMk 0) ((halfLineCoord_mk_of_nonneg le_rfl).trans_lt hε)).2 _ hv
  have hc := C.space.isLocalDiffeomorph_inCollar
  obtain ⟨η, hη⟩ := (Knot.mfderiv_stereoInv_bijective (L i 0)).2
    (mfderiv (𝓡∂ (3 + 1)) (𝓡 3) (foot e) (C.space.inCollar (halfLineMk 0, Knot.stereoInv (L i 0)))
      (mfderiv ((𝓡∂ 1).prod (𝓡 3)) (𝓡∂ (3 + 1)) C.space.inCollar (halfLineMk 0,
        Knot.stereoInv (L i 0)) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
          (0 : EuclideanSpace ℝ (Fin 3)))))
  have h1 := pos_mvfderiv_height_collar (Diffeomorph.refl _ _ _) hs ha hc h0
    (Knot.stereoInv (L i 0))
  have h2 := tangent_end hc h0 (Knot.stereoInv (L i 0))
    (mfderiv (𝓡 3) (𝓡 3) Knot.stereoInv (L i 0) (deriv (L i) 0))
  refine ⟨_, hf, ⟨L i 0, η⟩, ⟨L i 0, deriv (L i) 0⟩, ?_, h2.2, ?_⟩
  · have key : ∀ (y y' : standardSphere.carrier) (D D' : EuclideanSpace ℝ (Fin 3)), y = y' →
        D = D' → (⟨y, D⟩ : TangentBundle (𝓡 3) standardSphere.carrier) = ⟨y', D'⟩ := by
      rintro _ _ _ _ rfl rfl
      rfl
    exact key _ _ _ _ (congrArg Prod.snd (h0 _)) hη.symm
  · have h3 : 0 < ‖deriv (L i) 0‖ ^ 2 := pow_pos (norm_pos_iff.2 (L.deriv_ne_zero i 0)) 2
    have h4 := mul_pos h3 h1
    have key : ∀ (ζ : EuclideanSpace ℝ (Fin 3)) (α β : ℝ), β = 0 →
        0 < ‖deriv (L i) 0‖ ^ 2 * (s * α) →
        0 < s * Knot.wedge (Knot.collarCoframe (L.velocityAt (L i 0))) (deriv (L i) 0, β)
          (ζ, α) := by
      rintro ζ α _ rfl h
      rw [L.velocityAt_apply]
      simp only [Knot.wedge, Knot.collarCoframe]
      simp
      linarith
    exact key _ _ _ h2.1 h4

end FurtherTheorems.LinksInSpheres

end
