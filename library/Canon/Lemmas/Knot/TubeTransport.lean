/-
Diffeomorphisms supported in a solid torus, carried from one tube to another.
-/
import Canon.Lemmas.Knot.TubeOpenEmbedding
import Canon.Lemmas.Links3.Manifold3.SolidToriLink
import Canon.Lemmas.Manifold.ImplantTransport
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph

/-!
# Diffeomorphisms carried from tube to tube

A tube of a knot identifies a neighbourhood of the knot with `S¹ × ℂ`.  A diffeomorphism that is the
identity outside a compact part of such a neighbourhood gives one of every other 3-manifold with a
tube.

## Main results

* `Knot.Tube.exists_diffeomorph_transport`
-/

open Set Metric Function
open scoped Manifold ContDiff

namespace Knot.Tube

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- **Transport from tube to tube.**  Let `A` and `B` be tubes of knots in two 3-manifolds, the
second one connected, and let `g` be a diffeomorphism of the first one that is the identity outside
a compact solid torus of `A`.  Some diffeomorphism of the second one, preserving every orientation,
does in the coordinates of `B` what `g` does in those of `A`. -/
theorem exists_diffeomorph_transport [T2Space M] [T2Space N] [PreconnectedSpace N]
    {J : Link (𝓡 3) M 1} {K : Link (𝓡 3) N 1} (A : Tube J) (B : Tube K)
    (g : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) {R : ℝ}
    (hg : ∀ x ∉ A 0 '' (univ ×ˢ closedBall (0 : ℂ) R), g x = x) :
    ∃ h : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N, (∀ o : Manifold.Orientation (𝓡 3) N, o.Preserves o h) ∧
      ∀ p q, g (A 0 p) = A 0 q → h (B 0 p) = B 0 q := by
  let α : Circle × ℂ → M := fun z => A 0 (Complex.arg (z.1 : ℂ), z.2)
  let β : Circle × ℂ → N := fun z => B 0 (Complex.arg (z.1 : ℂ), z.2)
  have hα : ∀ a w, α (Circle.exp a, w) = A 0 (a, w) := A.apply_arg_exp 0
  have hβ : ∀ a w, β (Circle.exp a, w) = B 0 (a, w) := B.apply_arg_exp 0
  have hαi : Injective α := A.isOpenEmbedding_apply_arg.injective
  have hαl := A.isLocalDiffeomorph_of_apply_exp hα
  set K₀ : Set M := A 0 '' (univ ×ˢ closedBall (0 : ℂ) R)
  have hr : ∀ x ∈ K₀, ∃ z, α z = x := by
    rintro _ ⟨p, -, rfl⟩
    exact ⟨_, hα p.1 p.2⟩
  have hmem : ∀ x, g x ∈ K₀ ↔ x ∈ K₀ := fun x => by
    refine ⟨fun h => by_contra fun hx => hx (hg x hx ▸ h), fun h => by_contra fun hx => ?_⟩
    have h1 : g x = x := g.injective (hg _ hx)
    exact hx (by rwa [h1])
  choose φ hφ using fun z => show ∃ z', α z' = g (α z) by
    by_cases hz : α z ∈ K₀
    · exact hr _ ((hmem _).2 hz)
    · exact ⟨z, (hg _ hz).symm⟩
  have hφi : Injective φ := fun y z h => hαi (g.injective
    (show g (α y) = g (α z) by rw [← hφ, ← hφ, h]))
  have hφs : Surjective φ := fun z => by
    by_cases hz : α z ∈ K₀
    · obtain ⟨y, hy⟩ := hr _ ((hmem (g.symm (α z))).1 (by rwa [g.apply_symm_apply]))
      exact ⟨y, hαi (by rw [hφ, hy, g.apply_symm_apply])⟩
    · exact ⟨z, hαi (by rw [hφ, hg _ hz])⟩
  have hφl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ φ := fun z => by
    refine Manifold.isLocalDiffeomorphAt_of_comp_left hαi (hαl (φ z)) ?_
    rw [show α ∘ φ = g ∘ α from funext hφ]
    exact IsLocalDiffeomorphAt.comp (𝓡 3) M (hαl z) (g.isLocalDiffeomorph _)
  have hβi : Injective β := B.isOpenEmbedding_apply_arg.injective
  have hC : IsCompact (univ ×ˢ closedBall 0 R : Set (Circle × ℂ)) :=
    isCompact_univ.prod (isCompact_closedBall _ _)
  have hfix : ∀ z ∉ (univ ×ˢ closedBall 0 R : Set (Circle × ℂ)), φ z = z := fun z hz =>
    hαi ((hφ z).trans (hg _ fun ⟨p, hp, h⟩ => hz ⟨mem_univ _, (A.injective h).2.1 ▸ hp.2⟩))
  obtain ⟨h, hh, hoff⟩ := Manifold.exists_diffeomorph_comp_eq hβi
    (B.isLocalDiffeomorph_of_apply_exp hβ) hC (hφl.diffeomorphOfBijective ⟨hφi, hφs⟩) hfix
  refine ⟨h, fun o => ?_, fun p q hpq => ?_⟩
  · refine o.preserves_diffeomorph_of_eq_off (by simp) h isPreconnected_univ
      (hC.image B.isOpenEmbedding_apply_arg.continuous).isClosed (subset_univ _) (fun x hx => ?_)
      (mem_univ (β (1, (|R| + 1 : ℝ)))) ?_
    · by_cases hxr : x ∈ range β
      · obtain ⟨z, rfl⟩ := hxr
        exact (hh z).trans (congrArg β (hfix z fun hz => hx ⟨z, hz, rfl⟩))
      · exact hoff x hxr
    · rintro ⟨z, hz, h1⟩
      have h2 := hz.2
      rw [hβi h1, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        at h2
      linarith [le_abs_self R]
  · have h1 := (hφ (Circle.exp p.1, p.2)).trans
      ((congrArg g (hα _ _)).trans (hpq.trans (hα _ _).symm))
    rw [← hβ, ← hβ]
    exact (hh _).trans (congrArg β (hαi h1))

end Knot.Tube
