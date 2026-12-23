/-
The points, balls and gluing maps of a stabilisation do not matter.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.LocallyTrisected
import Canon.Lemmas.HandleCalculus.AdaptedBall.Moves

/-!
# The choices in a connected sum of trisections

A sum can be moved by a diffeomorphism of the second summand as well as of the first.  As any two
positive charts at the connected surface are matched on a ball by a piece move, two sums of the
same triples, along any charts and by any maps, are carried to each other piece by piece.

## Main results

* `HandleCalculus.IsSumData.mapRight`: moving the second summand.
* `HandleCalculus.IsSumData.exists_diffeomorph_of_locallyTrisected`: the choices do not matter.
-/

open Set Function Metric Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

namespace IsSumData

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
  [IsManifold (𝓡 4) ∞ N] {o : Manifold.Orientation (𝓡 4) M}
  {oN : Manifold.Orientation (𝓡 4) N} {T T' T'' : Fin 3 → Set M} {T₀ : Fin 3 → Set N}
  {φ φ' : EuclideanSpace ℝ (Fin 4) → M} {ψ ψ' : EuclideanSpace ℝ (Fin 4) → N} {j j' : M → M}
  {j₀ j₀' : N → M}

/-- Sum data move along a diffeomorphism of the second summand that preserves its orientation and
the opposite one. -/
theorem mapRight (h : IsSumData o oN T T₀ T' φ ψ j j₀) {F : N ≃ₘ⟮𝓡 4, 𝓡 4⟯ N}
    (hF : oN.Preserves oN F) (hF' : (-oN).Preserves (-oN) F) :
    IsSumData o oN T (fun c => F '' T₀ c) T' φ (F ∘ ψ) j (j₀ ∘ F.symm) := by
  have hsymm : oN.Preserves oN F.symm :=
    hF.of_inverse F.apply_symm_apply (F.contMDiff.mdifferentiable (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp))
  have hne : ∀ {y : N}, y ≠ F (ψ 0) → F.symm y ≠ ψ 0 := fun {y} hy e =>
    hy (by rw [← e, F.apply_symm_apply])
  have hset : F.symm '' {F (ψ 0)}ᶜ = {ψ 0}ᶜ := by
    ext y
    refine ⟨fun ⟨z, hz, e⟩ => e ▸ hne hz, fun hy => ⟨F y, ?_, F.symm_apply_apply y⟩⟩
    exact fun e => hy (F.injective e)
  refine ⟨h.left, ⟨F.toHomeomorph.isOpenEmbedding.comp h.right.1,
      fun x => IsLocalDiffeomorphAt.comp _ _ (h.right.2.1 x) (F.isLocalDiffeomorph _),
      fun c => by ext x; exact (F.injective.mem_set_image).trans (Set.ext_iff.1 (h.right.2.2 c) x)⟩,
    ?_, h.smooth, h.injOn,
    fun y => IsLocalDiffeomorphAt.comp _ _ (F.symm.isLocalDiffeomorph y.1)
      (h.smooth₀ ⟨_, hne y.2⟩),
    fun a ha b hb e => F.symm.injective (h.injOn₀ (hne ha) (hne hb) e), h.preserves,
    fun y hy => (h.preserves₀ _ (hne hy)).comp (hsymm y)
      ((h.smooth₀ ⟨_, hne hy⟩).contMDiffAt.mdifferentiableAt (by simp))
      (F.symm.contMDiff.mdifferentiable (by simp) y),
    ?_, ?_, fun x hx => ?_, fun c => ?_⟩
  · obtain ⟨oE, h1, h2⟩ := h.exists_orientation
    exact ⟨oE, h1, hF'.comp h2 (F.contMDiff.mdifferentiable (by simp))
      (h.right.2.1.contMDiff.mdifferentiable (by simp))⟩
  · rw [image_comp j₀ F.symm, comp_apply, hset, h.cover]
  · rw [image_comp j₀ F.symm, comp_apply, hset, h.overlap]
  · simp [F.symm_apply_apply, h.glue x hx]
  · rw [h.pieces c, image_comp j₀ F.symm]
    congr 2
    ext y
    constructor
    · rintro ⟨hy, hy0⟩
      exact ⟨F y, ⟨mem_image_of_mem _ hy, fun e => hy0 (F.injective e)⟩, F.symm_apply_apply y⟩
    · rintro ⟨_, ⟨⟨z, hz, rfl⟩, hz0⟩, rfl⟩
      rw [F.symm_apply_apply]
      exact ⟨hz, fun e => hz0 (congrArg F e)⟩

/-- **The choices in a sum do not matter.**  Two sums of the same locally trisected triples are
carried to each other, piece to piece, by an orientation-preserving diffeomorphism, whatever the
points, charts and maps. -/
theorem exists_diffeomorph_of_locallyTrisected [T2Space M] [T2Space N]
    (hT : IsLocallyTrisected T) (hT₀ : IsLocallyTrisected T₀)
    (h : IsSumData o oN T T₀ T' φ ψ j j₀) (h' : IsSumData o oN T T₀ T'' φ' ψ' j' j₀') :
    ∃ F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M, o.Preserves o F ∧ ∀ c, F '' T' c = T'' c := by
  obtain ⟨oE, h1, h2⟩ := h.exists_orientation
  obtain ⟨φ₁, ψ₁, h₁, h1', h2'⟩ := h'.exists_positive oE
  obtain ⟨G, hG, hGe⟩ := exists_isPieceMove_eqOn hT.exists_chart hT.isConnected.isPreconnected
    h.left h₁.left h1 h1' 2
  obtain ⟨G₀, hG₀, hG₀e⟩ := exists_isPieceMove_eqOn (o := -oN) hT₀.exists_chart
    hT₀.isConnected.isPreconnected h.right h₁.right h2 h2' 2
  have hd := (h.map (hG.preserves o)).mapRight (hG₀.preserves oN) (hG₀.preserves _)
  rw [show (fun c => G '' T c) = T from funext hG.image_eq,
    show (fun c => G₀ '' T₀ c) = T₀ from funext hG₀.image_eq] at hd
  exact hd.exists_diffeomorph h₁ (hGe.mono ball_subset_closedBall)
    (hG₀e.mono ball_subset_closedBall)

end IsSumData

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {T T' : Fin 3 → Set M}

omit [T2Space M] in
/-- An orientation-preserving diffeomorphism carries a stabilisation to a stabilisation of the
same triple. -/
theorem IsStabilisation.image_target (h : IsStabilisation o T T') {F : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M}
    (hF : o.Preserves o F) : IsStabilisation o T fun c => F '' T' c := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h₀, hd⟩ := isStabilisation_iff.1 h
  exact isStabilisation_iff.2 ⟨i, T₀, φ, ψ, _, _, h₀, hd.mapTarget hF⟩

end HandleCalculus

end
