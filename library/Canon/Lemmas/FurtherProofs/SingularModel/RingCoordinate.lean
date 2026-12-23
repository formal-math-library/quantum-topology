/-
Solid tori round the end of an arc whose coordinate is a given equation of the link.
-/
import Canon.Lemmas.Manifold.EquationSystem.TwoSystems
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.FurtherProofs.SingularModel.RingImage

/-!
# Solid tori with a given coordinate

A solid torus round the component of a link on which an arc ends is moved by an isotopy which keeps
the points of the link and of the arc.  Then its coordinate in the plane is a given equation of the
link, up to a factor and a conjugation.

## Main results

* `FurtherProofs.SingularModel.IsRingTube.exists_isConformalAt`
-/

open Function Manifold Metric Set SingularInstanton
open scoped ContDiff Manifold Quaternion

namespace FurtherProofs.SingularModel

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ : ℍ[ℝ] → ℂ × ℂ}
  {τ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A solid torus whose coordinate is a given equation** of the link, up to factors and
conjugation. -/
theorem IsRingTube.exists_isConformalAt (hτ : IsRingTube Γ Ψ τ)
    {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} (hf : IsEquation (𝓡 3) Γ.link.carrier f) :
    ∃ Ψ' τ', IsRingTube Γ Ψ' τ' ∧ range τ' = range τ ∧
      ∀ x, IsConformalAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (f ∘ τ') Prod.snd x := by
  let θ := invFunOn τ univ
  have hθ (x) : θ (τ x) = x := hτ.injective.injOn.leftInvOn_invFunOn (mem_univ x)
  have hθ' (x) : IsLocalDiffeomorphAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ θ (τ x) :=
    isLocalDiffeomorphAt_invFunOn isOpen_univ hτ.injective.injOn (mem_univ x)
      (hτ.isLocalDiffeomorph x)
  have ho : IsOpen (range τ) := hτ.isLocalDiffeomorph.isOpenMap.isOpen_range
  have hv : IsEquationSystem (𝓡 3) Γ.link.carrier (fun _ : Unit => range τ)
      fun _ => Prod.snd ∘ θ := by
    refine ⟨fun _ => ho, fun _ => ?_, fun {_ y} hy => ?_, fun {_ y} hy hyZ => ?_,
      fun _ _ => .refl _ _⟩
    · rintro _ ⟨x, rfl⟩
      exact (contMDiffAt_snd.comp (τ x) (hθ' x).contMDiffAt).contMDiffWithinAt
    · obtain ⟨x, rfl⟩ := hy
      rw [comp_apply, hθ, hτ.mem_carrier_iff]
    · obtain ⟨x, rfl⟩ := hy
      rw [mfderiv_comp (I' := (𝓡 1).prod 𝓘(ℝ, ℂ)) _ mdifferentiableAt_snd
        ((hθ' x).contMDiffAt.mdifferentiableAt (by simp)), mfderiv_snd]
      exact Prod.snd_surjective.comp
        ((hθ' x).mfderivToContinuousLinearEquiv (by simp)).surjective
  have hK : IsCompact (τ '' (univ ×ˢ closedBall 0 1)) := (isCompact_univ.prod
    (isCompact_closedBall 0 1)).image hτ.isLocalDiffeomorph.contMDiff.continuous
  obtain ⟨ψ, hψ, hψK, h⟩ := hv.exists_isotopy_of_isClosed (A := ∅) (w := Γ.arc '' Icc 0 1)
    (hf.isEquationSystem (U := fun _ : Unit => univ) fun _ => isOpen_univ) hf.isClosed
    ho.isClosed_compl (fun x hx => mem_iUnion.2 ⟨(), not_not.1 hx.2⟩)
    (fun x _ => mem_iUnion.2 ⟨(), trivial⟩) isOpen_empty hK
    (disjoint_compl_right.mono_left (image_subset_range _ _))
    (by
      rintro x ⟨⟨hx, hx'⟩, hxK⟩
      obtain ⟨y, rfl⟩ := not_not.1 hx'
      refine hxK (mem_interior.2 ⟨τ '' (univ ×ˢ ball 0 1), image_mono
        (prod_mono subset_rfl ball_subset_closedBall), hτ.isLocalDiffeomorph.isOpenMap _
          (isOpen_univ.prod isOpen_ball), mem_image_of_mem τ ⟨trivial, ?_⟩⟩)
      rw [(hτ.mem_carrier_iff y).1 hx]
      exact mem_ball_self one_pos) (fun _ _ _ h => h.elim) fun x hx => by
    have hx' := image_subset_range _ _ (interior_subset hx.2)
    refine ⟨Prod.snd ∘ θ, ?_, hv.surjective (i := ()) hx' hx.1⟩
    filter_upwards [ho.mem_nhds hx'] with y hy
    refine ⟨(hv.contMDiffOn ()).contMDiffAt (ho.mem_nhds hy), hv.eq_zero_iff (i := ()) hy,
      fun hya => ?_⟩
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨-, r, -, hr⟩ := (hτ.mem_arc_iff z).1 hya
    rw [comp_apply, hθ, hr, Complex.ofReal_im]
  have hψs {s : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hs : ∀ x ∈ s,
      x ∉ τ '' (univ ×ˢ closedBall 0 1) ∨ x ∈ Γ.link.carrier ∪ Γ.arc '' Icc 0 1) : ψ 1 '' s = s :=
    (image_congr fun x hx => hψK 1 x (hs x hx)).trans (image_id' s)
  obtain ⟨Ψ', hΨ'⟩ := hτ.exists_comp (Φ := ψ 1)
    ((sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ.1 hψ.2.1 1)
    (hψs fun x hx => .inr (.inl hx)) (hψs fun x hx => .inr (.inr hx))
  refine ⟨Ψ', ψ 1 ∘ τ, hΨ', ?_, fun x => ?_⟩
  · rw [range_comp]
    exact compl_injective ((image_compl_eq (ψ 1).bijective).symm.trans
      (hψs fun x hx => .inl fun h => hx (image_subset_range _ _ h)))
  · exact ((h () () (τ x) (not_not.2 ⟨x, rfl⟩) ⟨x, rfl⟩ trivial).comp
      hτ.isLocalDiffeomorph.contMDiff).congr .rfl
        (.of_forall fun y => (congrArg Prod.snd (hθ y)).symm)

end FurtherProofs.SingularModel
