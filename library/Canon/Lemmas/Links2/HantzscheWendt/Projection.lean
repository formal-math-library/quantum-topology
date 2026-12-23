import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Manifold3.HantzscheWendt
import Canon.Published2.HantzscheWendt

/-!
# The universal covering projection of the Hantzsche–Wendt manifold

## Main results

* `Published2.HantzscheWendt.isLocalDiffeomorph_proj`: the projection is a local diffeomorphism.
* `Published2.HantzscheWendt.proj_eq_proj_iff`: its fibres are the orbits of the Hantzsche–Wendt
  group.
* `Published2.HantzscheWendt.existsUnique_orientation`: the orientation of `ℝ³` descends.
-/

open Manifold
open scoped Manifold

namespace Published2.HantzscheWendt

attribute [local instance] torusAction

/-- The Hantzsche–Wendt manifold is a manifold of every class of differentiability. -/
instance (n : WithTop ℕ∞) : IsManifold (𝓡 3) n Space := isManifold_quotient n

/-- The universal covering projection is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj (n : WithTop ℕ∞) : IsLocalDiffeomorph (𝓡 3) (𝓡 3) n proj :=
  fun x => (FlatTorus.isLocalDiffeomorph_proj n x).comp (𝓡 3) Space
    (isLocalDiffeomorph_mk n (FlatTorus.proj x))

/-- Every point of the Hantzsche–Wendt manifold is the image of a point of `ℝ³`. -/
theorem proj_surjective : Function.Surjective proj :=
  Quotient.mk_surjective.comp FlatTorus.proj_surjective

/-- Two points of `ℝ³` have the same image exactly when an element of the Hantzsche–Wendt group
takes the one to the other. -/
theorem proj_eq_proj_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    proj x = proj y ↔ ∃ A ∈ deckGroup, A x = y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := Quotient.exact h.symm
    obtain ⟨A, hA, hAg⟩ := exists_vadd_proj g
    choose n hn using FlatTorus.proj_eq_proj_iff.1 ((hAg x).symm.trans hg)
    exact ⟨_, mul_mem (Subgroup.subset_closure (.inr ⟨n, rfl⟩)) hA, by ext i; simp [← hn]⟩
  · rintro ⟨A, hA, rfl⟩
    suffices h : ∀ x, proj (A x) = proj x from (h x).symm
    clear x
    induction hA using Subgroup.closure_induction with
    | mem A hA =>
      intro x
      obtain ⟨i, rfl⟩ | ⟨n, rfl⟩ := hA
      · have h := vadd_proj x
        fin_cases i
        · exact Quotient.sound ⟨_, h.1⟩
        · exact Quotient.sound ⟨_, h.2.1⟩
        · exact Quotient.sound ⟨_, h.2.2⟩
      · exact congrArg (Quotient.mk _) (FlatTorus.proj_eq_proj_iff.2 fun i => ⟨-n i, by simp⟩)
    | one => exact fun x => rfl
    | mul A B _ _ hA hB => exact fun x => (hA (B x)).trans (hB x)
    | inv A _ hA => exact fun x => (hA (A⁻¹ x)).symm.trans (congrArg proj (A.apply_symm_apply x))

/-- Two points of `ℝ³` have the same image exactly when they are related by the screw motions and
translations in the definition of the Hantzsche–Wendt manifold as a topological space. -/
theorem proj_toLp_eq_iff {x y : Fin 3 → ℝ} :
    proj (WithLp.toLp 2 x) = proj (WithLp.toLp 2 y) ↔ Manifold3.hantzscheWendtRel x y := by
  have h (a : Fin 3 → ℝ) : FlatTorus.proj (WithLp.toLp 2 a) = FlatTorus.proj (WithLp.toLp 2 y) ↔
      ∃ n : Fin 3 → ℤ, y = ![a 0 + n 0, a 1 + n 1, a 2 + n 2] := by
    refine FlatTorus.proj_eq_proj_iff.trans (Classical.skolem.trans (exists_congr fun n => ?_))
    simp [funext_iff, Fin.forall_fin_succ, sub_eq_iff_eq_add']
  obtain ⟨h0, h1, h2⟩ := vadd_proj (WithLp.toLp 2 x)
  rw [screw_apply] at h0 h1 h2
  refine eq_comm.trans (Quotient.eq.trans (Iff.trans ?_ (exists_or.trans (or_congr_right
    (exists_or.trans (or_congr_right exists_or)))).symm))
  constructor
  · rintro ⟨⟨a, b⟩, hg⟩
    fin_cases a <;> fin_cases b
    · exact .inl ((h _).1 ((zero_vadd _ _).symm.trans hg))
    · exact .inr (.inr (.inl ((h _).1 (h1.symm.trans hg))))
    · exact .inr (.inl ((h _).1 (h0.symm.trans hg)))
    · exact .inr (.inr (.inr ((h _).1 (h2.symm.trans hg))))
  · rintro (hn | hn | hn | hn)
    · exact ⟨0, (zero_vadd _ _).trans ((h _).2 hn)⟩
    · exact ⟨(1, 0), h0.trans ((h _).2 hn)⟩
    · exact ⟨(0, 1), h1.trans ((h _).2 hn)⟩
    · exact ⟨(1, 1), h2.trans ((h _).2 hn)⟩

/-- There is exactly one orientation of the Hantzsche–Wendt manifold for which the projection from
`ℝ³` preserves orientations. -/
theorem existsUnique_orientation :
    ∃! o : Orientation (𝓡 3) Space, (Orientation.euclidean 3).Preserves o proj :=
  (Orientation.euclidean 3).existsUnique_preserves_of_isLocalDiffeomorph le_rfl
    (isLocalDiffeomorph_proj 1) proj_surjective fun x y h => by
      obtain ⟨A, hA, rfl⟩ := proj_eq_proj_iff.1 h
      exact ⟨A, rfl, .of_forall fun z => (proj_eq_proj_iff.2 ⟨A, hA, rfl⟩).symm,
        A.toAffineIsometry.toContinuousAffineMap.contDiff.contMDiff.mdifferentiable one_ne_zero x,
        preserves_euclidean hA x⟩

end Published2.HantzscheWendt
