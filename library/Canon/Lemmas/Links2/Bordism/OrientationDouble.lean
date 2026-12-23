/-
Recognising the orientation double cover of a bordism.
-/
import Canon.Bordism.Cylinder
import Canon.Bordism.Unoriented.Cylinder
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Published2.Bordism.OrientationDouble

/-!
# Recognising the orientation double cover of a bordism

An oriented bordism `V` between the orientation double covers of `M` and `N` with a two-sheeted
projection to a bordism `W` from `M` to `N` is equivalent to the orientation double cover of `W`
when the projection is compatible with the collars and its fibres are exchanged by an involution
that reverses orientation.

## Main results

* `Published2.Bordism.equiv_bordismDouble`: the criterion.
* `Published2.Bordism.bordismDouble_congr`: equivalent bordisms have equivalent double covers.
* `Published2.Bordism.bordismDouble_cylinder`: the double cover of a cylinder is a cylinder.
-/

open Manifold Manifold.TwistedIBundle
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Bordism

open OrientationCover

variable {m : ℕ} {M N : Unoriented.BordismB.ClosedManifold m}

/-- An oriented bordism `V` between the double covers of `M` and `N` with a local diffeomorphism
`p` to `W` whose lift is bijective and which is compatible with the collars near the boundary is
equivalent to the double cover of `W`. -/
theorem equiv_bordismDouble {W : Unoriented.BordismB M N}
    {V : BordismB (manifoldDouble M) (manifoldDouble N)} (p : V.carrier → W.carrier)
    (hp : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ p)
    (hbij : Function.Bijective (lift V.orientation p hp))
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × (manifoldDouble M).carrier, q.1.1 0 < ε →
      p (V.inCollar q) = W.inCollar (q.1, Cover.proj q.2))
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × (manifoldDouble N).carrier,
      q.1.1 0 < ε → p (V.outCollar q) = W.outCollar (q.1, Cover.proj q.2)) :
    V.Equiv (bordismDouble W) := by
  have hl : MDifferentiable (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) (lift V.orientation p hp) :=
    (isLocalDiffeomorph_lift V.orientation p hp).mdifferentiable (by simp)
  refine ⟨(isLocalDiffeomorph_lift V.orientation p hp).diffeomorphOfBijective hbij,
    preserves_lift V.orientation p hp, ?_, ?_⟩
  · obtain ⟨ε, hε, h⟩ := hin
    refine ⟨ε, hε, fun q hq => eq_collarLift_apply (M := M.carrier) BordismB.halfLine
      W.isLocalDiffeomorph_inCollar (g := lift V.orientation p hp ∘ V.inCollar) ?_ ?_ ?_⟩
    · exact (hl _).comp q (V.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) q)
    · filter_upwards [(continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
        (gt_mem_nhds hq)] with r hr
      exact h r hr
    · exact Orientation.PreservesAt.comp (preserves_lift V.orientation p hp _)
        (V.preserves_inCollar q) (hl _) (V.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) q)
  · obtain ⟨ε, hε, h⟩ := hout
    refine ⟨ε, hε, fun q hq => eq_collarLift_apply (M := N.carrier) (-BordismB.halfLine)
      W.isLocalDiffeomorph_outCollar (g := lift V.orientation p hp ∘ V.outCollar) ?_ ?_ ?_⟩
    · exact (hl _).comp q (V.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) q)
    · filter_upwards [(continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually
        (gt_mem_nhds hq)] with r hr
      exact h r hr
    · rw [Orientation.neg_prod]
      exact Orientation.preservesAt_neg_left_iff.2 (Orientation.PreservesAt.comp
        (Orientation.preservesAt_neg_neg_iff.2 (preserves_lift V.orientation p hp _))
        (V.reverses_outCollar q) (hl _)
        (V.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) q))

/-- Equivalent bordisms have equivalent orientation double covers. -/
theorem bordismDouble_congr {W W' : Unoriented.BordismB M N} (h : W.Equiv W') :
    (bordismDouble W).Equiv (bordismDouble W') := by
  obtain ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩ := h
  have hp : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞
      fun ξ : Cover (𝓡∂ (m + 1)) W.carrier => ψ (Cover.proj ξ) := fun ξ =>
    IsLocalDiffeomorphAt.comp _ _ (Cover.isLocalDiffeomorph_proj ξ) (ψ.isLocalDiffeomorph _)
  refine equiv_bordismDouble (V := bordismDouble W) _ hp ?_ ⟨ε, hε, fun q hq => hin _ hq⟩
    ⟨δ, hδ, fun q hq => hout _ hq⟩
  exact bijective_lift (X := Cover (𝓡∂ (m + 1)) W.carrier) Cover.orientation _ hp
    ((Cover.contMDiff_deck (n := 1)).mdifferentiable one_ne_zero) Cover.reverses_deck
    (fun _ => rfl) (fun ξ η h => Cover.eq_or_eq_deck_of_proj_eq (ψ.injective h))
    (ψ.surjective.comp Cover.surjective_proj)

/-- The orientation double cover of the cylinder over `M` is equivalent to the cylinder over the
orientation double cover of `M`. -/
theorem bordismDouble_cylinder (M : Unoriented.BordismB.ClosedManifold m) :
    (BordismB.cylinder (manifoldDouble M)).Equiv
      (bordismDouble (Unoriented.BordismB.cylinder M)) := by
  set Φ := BordismB.cylinderDiffeomorph (manifoldDouble M)
  set Ψ := Unoriented.BordismB.cylinderDiffeomorph M
  -- the projection and the deck involution
  let π : Set.Icc (0 : ℝ) 1 × (manifoldDouble M).carrier → Set.Icc (0 : ℝ) 1 × M.carrier :=
    Prod.map id Cover.proj
  let δ : Set.Icc (0 : ℝ) 1 × (manifoldDouble M).carrier →
    Set.Icc (0 : ℝ) 1 × (manifoldDouble M).carrier := Prod.map id Cover.deck
  have hπ : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ π :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (Set.Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph
      Cover.isLocalDiffeomorph_proj
  have hp : IsLocalDiffeomorph (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (Ψ.symm ∘ π ∘ Φ) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (Φ.isLocalDiffeomorph v) (hπ _))
      (Ψ.symm.isLocalDiffeomorph _)
  refine equiv_bordismDouble (Ψ.symm ∘ π ∘ Φ) hp ?_ ⟨1, one_pos, fun q _ => rfl⟩
    ⟨1, one_pos, fun q _ => rfl⟩
  have hδ : MDifferentiable ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) δ :=
    mdifferentiable_id.prodMap ((Cover.contMDiff_deck (n := 1)).mdifferentiable one_ne_zero)
  have hδo : ((Orientation.icc 0 1).prod (manifoldDouble M).orientation).Reverses
      ((Orientation.icc 0 1).prod (manifoldDouble M).orientation) δ := by
    have h := Orientation.Preserves.prodMap (fun x => (Orientation.icc 0 1).preservesAt_id x)
      (Cover.reverses_deck (I := 𝓡 m) (S := M.carrier)) mdifferentiable_id
      ((Cover.contMDiff_deck (n := 1)).mdifferentiable one_ne_zero)
    rw [Orientation.prod_neg] at h
    exact h
  refine bijective_lift _ _ hp (D := Φ.symm ∘ δ ∘ Φ) ?_ ?_ ?_ ?_ ?_
  · exact (Φ.symm.mdifferentiable (by simp)).comp (hδ.comp (Φ.mdifferentiable (by simp)))
  · intro v
    have h1 := Orientation.PreservesAt.comp (hδo (Φ v))
      (BordismB.preserves_cylinderDiffeomorph (manifoldDouble M) v) (hδ _)
      (Φ.mdifferentiable (by simp) v)
    exact Orientation.PreservesAt.comp (Orientation.preservesAt_neg_neg_iff.2
      (BordismB.preserves_cylinderDiffeomorph_symm (manifoldDouble M) _)) h1
      (Φ.symm.mdifferentiable (by simp) _) ((hδ _).comp v (Φ.mdifferentiable (by simp) v))
  · intro v
    show Ψ.symm (π (Φ (Φ.symm (δ (Φ v))))) = _
    rw [Φ.apply_symm_apply]
    rfl
  · intro v w h
    have h1 : π (Φ v) = π (Φ w) := Ψ.symm.injective h
    rcases Cover.eq_or_eq_deck_of_proj_eq (Prod.mk.inj h1).2 with h2 | h2
    · exact Or.inl (Φ.injective (Prod.ext (Prod.mk.inj h1).1 h2))
    · exact Or.inr ((Φ.symm_apply_apply v).symm.trans
        (congrArg Φ.symm (Prod.ext (Prod.mk.inj h1).1 h2)))
  · exact Ψ.symm.surjective.comp ((Function.surjective_id.prodMap Cover.surjective_proj).comp
      Φ.surjective)

end Published2.Bordism

end
