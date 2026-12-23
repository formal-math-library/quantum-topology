/-
The isometries of the Hermitian lines of isomorphic fields.
-/
import Canon.Lemmas.ChernSimons.LinePushforward
import Canon.FurtherNotions.ClassicalLine

/-!
# Isometries of Chern–Simons lines

The norm of an element of the Hermitian line of a field is the modulus of any of its values. An
isomorphism of fields has exactly one map of lines, and this map is an isometry.

## Main results

* `FurtherNotions.ClassicalLine.finrank_hermitianLine`: the line has dimension one.
* `FurtherNotions.ClassicalLine.norm_hermitianLine`: the norm.
* `FurtherNotions.ClassicalLine.exists_pushforwardIsometry`: the isometry of an isomorphism of fields.
-/

open ChernSimons
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherNotions.ClassicalLine

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} (D : UniversalData I G ξ lam)
  {S' S : SurfaceField I G}

/-- The Chern–Simons line of a field has dimension one. -/
theorem finrank_hermitianLine (S : SurfaceField I G) :
    Module.finrank ℂ (hermitianLine D S) = 1 := by
  obtain ⟨u, hu, hspan⟩ := exists_isUnitVector D S
  obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
  refine finrank_eq_one (show hermitianLine D S from u) (fun h => ?_) fun s =>
    (hspan s).imp fun c hc => hc.symm
  have h1 := hu F y
  rw [show u.1 F y = 0 from congrFun (congrFun (congrArg Subtype.val h) F) y] at h1
  simp at h1

/-- The norm of an element of the Hermitian line is the modulus of any of its values. -/
theorem norm_hermitianLine (σ : hermitianLine D S) (F y) : ‖σ‖ = ‖σ.1 F y‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  have h : inner ℂ σ σ = conj (σ.1 F y) * σ.1 F y := lineInner_eq D S σ σ F y
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_norm_sq]
  exact Complex.ofReal_re _

/-- **The isometry of an isomorphism of fields** is the one map of lines that belongs to it. -/
theorem exists_pushforwardIsometry (h : S'.Iso S) :
    ∃ Ψ : hermitianLine D S' ≃ₗᵢ[ℂ] hermitianLine D S,
      ∀ Φ : hermitianLine D S' →ₗ[ℂ] hermitianLine D S,
        IsPushforwardOf D h Φ ↔ Φ = Ψ.toLinearEquiv := by
  obtain ⟨Ψ, hΨ⟩ := D.exists_isPushforward (o := S.surface.orientation) h.mem_connectionMaps
    h.preserves h.proj_map
  have := Module.finite_of_finrank_eq_succ (finrank_hermitianLine D S')
  have := Module.finite_of_finrank_eq_succ (finrank_hermitianLine D S)
  let f : hermitianLine D S' →ₗᵢ[ℂ] hermitianLine D S := ⟨Ψ, fun s => by
    obtain ⟨⟨F⟩, ⟨y⟩⟩ := exists_classifying_cycle D S
    obtain ⟨y', -, hy⟩ := y.exists_eq_push h.base h.preserves
    rw [norm_hermitianLine D _ F y, norm_hermitianLine D s _ y']
    exact congrArg norm (hΨ.apply_eq h.mem_connectionMaps s F hy)⟩
  refine ⟨f.toLinearIsometryEquiv
    ((finrank_hermitianLine D S').trans (finrank_hermitianLine D S).symm), fun Φ => ⟨fun hΦ => ?_,
      fun hΦ => ?_⟩⟩
  · exact hΦ.unique hΨ h.mem_connectionMaps h.preserves
  · rw [hΦ]
    exact hΨ

end FurtherNotions.ClassicalLine

end
