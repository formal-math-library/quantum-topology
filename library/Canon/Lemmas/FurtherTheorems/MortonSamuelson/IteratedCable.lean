/-
The neighbourhoods of iterated cables in space and the cabling maps.
-/
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.SpaceSkein
import Canon.FurtherTheorems.MortonSamuelson.IteratedCable

/-!
# Neighbourhoods of iterated cables

The neighbourhood of an iterated cable of the unknot is embedded in space through the
neighbourhoods of the cables before it.  So it induces on skeins the composite of the cabling maps,
followed by the inclusion of the neighbourhood of the unknot.

## Main results

* `FurtherTheorems.MortonSamuelson.IsIteratedCable.exists_map_eq`: the induced map.
* `FurtherTheorems.MortonSamuelson.IsHomflyptInvariant.exists_eq`: the cabling formula for `J^H`.
* `FurtherTheorems.MortonSamuelson.exists_isHomflyptInvariant`: the existence of `J^H`.
-/

noncomputable section

namespace FurtherTheorems.MortonSamuelson

open scoped Manifold ContDiff
open Skein Homfly Homfly.FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The neighbourhood of an iterated cable is an oriented embedding, and it induces the composite
of the cabling maps of the slopes, followed by the inclusion of the neighbourhood of the unknot. -/
theorem IsIteratedCable.exists_map_eq {xs : List (ℤ × ℤ)}
    {j : (Circle × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3)} (h : IsIteratedCable xs j) :
    ∃ (hj : ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
      (hinj : Function.Injective j)
      (ho : (thickenedOrientation annulusOrientation).Preserves
        (Manifold.Orientation.euclidean 3) j)
      (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)),
      γs.map (fun γ => (γ 0 0, γ 1 0)) = xs ∧ ∀ Q : AnnulusAlgebra v s,
        FramedSkein.map _ _ _ hj hinj ho Q =
          FramedSkein.map _ _ _ contMDiff_unknotTube injective_unknotTube preserves_unknotTube
            (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  induction h with
  | unknot => exact ⟨_, _, _, [], rfl, fun _ => rfl⟩
  | cable _ hx ih =>
    obtain ⟨hj, hinj, ho, γs, rfl, hmap⟩ := ih
    obtain ⟨γ, rfl, rfl⟩ := hx
    have ho' : (thickenedOrientation annulusOrientation).Preserves
        (Manifold.Orientation.euclidean 3) (_ ∘ cableInclusion γ) := fun p =>
      (ho (cableInclusion γ p)).comp (preserves_cableInclusion γ p) (hj.mdifferentiableAt (by simp))
        ((contMDiff_cableInclusion γ).mdifferentiableAt (by simp))
    refine ⟨hj.comp (contMDiff_cableInclusion γ), hinj.comp (injective_cableInclusion γ), ho',
      γs ++ [γ], by simp, fun Q => ?_⟩
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, ← hmap, cableMap, LinearMap.copy_eq]
    exact LinearMap.congr_fun (g := (FramedSkein.map _ _ _ hj hinj ho).comp
      (FramedSkein.map _ _ _ (contMDiff_cableInclusion γ) (injective_cableInclusion γ)
        (preserves_cableInclusion γ)))
      (FramedSkein.hom_ext fun n b hb => (FramedSkein.map_mk _ _ _ _ _ ho' b hb).trans
        ((congrArg (FramedSkein.map _ _ _ hj hinj ho) (FramedSkein.map_mk _ _ _ _ _ _ b hb)).trans
          (FramedSkein.map_mk _ _ _ hj hinj ho _ _)).symm) Q

/-- The invariant `J^H` is the evaluation at the unknot of the composed cabling maps. -/
theorem IsHomflyptInvariant.exists_eq {xs : List (ℤ × ℤ)} {μ : YoungDiagram} {J : K}
    (h : IsHomflyptInvariant v s xs μ J) {ev : AnnulusAlgebra v s →ₗ[K] K}
    (hev : IsUnknotEvaluation v s ev) :
    ∃ (γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ)) (Q : AnnulusAlgebra v s),
      γs.map (fun γ => (γ 0 0, γ 1 0)) = xs ∧ IsIdempotentClosure v s μ Q ∧
        J = ev (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  obtain ⟨-, j, hj, hinj, ho, Q, hxs, hQ, hJ⟩ := h
  obtain ⟨-, e, he, rfl⟩ := hev
  obtain ⟨_, _, _, γs, hγs, hmap⟩ := hxs.exists_map_eq (v := v) (s := s)
  refine ⟨γs, Q, hγs, hQ, ?_⟩
  rw [LinearMap.comp_apply, ← hmap, hJ, map_smul, he, smul_eq_mul, mul_one]

/-- For coprime pairs and a colour with an element `Q_μ` there is an invariant `J^H`. -/
theorem exists_isHomflyptInvariant (hs : (s : K) - ↑s⁻¹ ≠ 0) {xs : List (ℤ × ℤ)}
    (hxs : ∀ x ∈ xs, IsCoprime x.1 x.2) {μ : YoungDiagram} {Q : AnnulusAlgebra v s}
    (hQ : IsIdempotentClosure v s μ Q) : ∃ J, IsHomflyptInvariant v s xs μ J := by
  have hcable : ∃ j, IsIteratedCable xs j := by
    clear hQ
    induction xs using List.reverseRecOn with
    | nil => exact ⟨_, .unknot⟩
    | append_singleton xs x ih =>
      obtain ⟨j, hj⟩ := ih fun y hy => hxs y (List.mem_append_left _ hy)
      obtain ⟨γ, h₀, h₁⟩ := (hxs x (by simp)).exists_SL2_col 0
      exact ⟨_, hj.cable ⟨γ, Prod.ext h₀ h₁, rfl⟩⟩
  obtain ⟨j, hj⟩ := hcable
  obtain ⟨hj', hinj, ho, -⟩ := hj.exists_map_eq (v := v) (s := s)
  obtain ⟨J, hJ⟩ := SkeinStructure.UnknotEvaluation.exists_eq_smul_mk_empty (v⁻¹).isUnit
    (FramedSkein.map _ ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) hj' hinj ho Q)
  exact ⟨J, hs, j, hj', hinj, ho, Q, hj, hQ, hJ⟩

end FurtherTheorems.MortonSamuelson

end
