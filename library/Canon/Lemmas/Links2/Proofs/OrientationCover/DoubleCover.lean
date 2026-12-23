import Canon.CobordismLow.Structured.Proofs.One.Open.DoubleCover
import Canon.Lemmas.Links2.Proofs.OrientationCover.UnitTangents

/-!
# The orientation double cover of a family of bordisms of dimension one

A proof about field theories of dimension one needs the orientation double cover of a family of
bordisms, again as a family of bordisms in `ℝ^∞ × ℝ`. It takes the unit tangent vectors, coded in
more coordinates, with their tautological framing. The members of this family are the official
orientation coverings of the members of the given one, and the framing is their canonical
orientation.

## Main definitions

* `Published2.Links.OrientationCover.code N ι`: the orientation covering of a member in more
  coordinates.

## Main results

* `Published2.Links.OrientationCover.isSmoothEmbedding_code`: it is a smooth embedding.
* `Published2.Links.OrientationCover.memberAt_doubleCover`: its image is the member of the double
  cover.
* `Published2.Links.OrientationCover.orientation_eq_iff_coverFraming`: the canonical orientation is
  the framing.
-/

open Set Module Manifold CobordismLow.DimensionOne Canon.Bordism
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.OrientationCover

variable {W : Type*} [TopologicalSpace W] [ChartedSpace Line W] [IsManifold (𝓡 1) ∞ W] {N : ℕ}
  {ι : W → CoordSpace N}

/-- The orientation covering of a curve in `N` coordinates as a curve in `2 N + 1` coordinates: its
points are the unit tangent vectors, in the code of the proof. -/
def code (N : ℕ) (ι : W → CoordSpace N) (ξ : OrientationCover (𝓡 1) W) :
    CoordSpace (N + (N + 1)) :=
  tangentCode N (unitTangent ι ξ)

/-- The differential of the code. -/
theorem mfderiv_code (hι : IsImmersion (𝓡 1) 𝓘(ℝ, CoordSpace N) ∞ ι)
    (ξ : OrientationCover (𝓡 1) W) (u : Line) :
    mfderiv (𝓡 1) 𝓘(ℝ, CoordSpace (N + (N + 1))) (code N ι) ξ u =
      tangentCode N (mfderiv (𝓡 1) 𝓘(ℝ, CoordSpace N × CoordSpace N) (unitTangent ι) ξ u) := by
  have h := mfderiv_comp ξ (tangentCode N).mdifferentiableAt
    ((contMDiff_unitTangent hι).mdifferentiableAt (by simp))
  rw [ContinuousLinearEquiv.mfderiv_eq] at h
  exact DFunLike.congr_fun h u

/-- The orientation covering of a curve is embedded smoothly by the code. -/
theorem isSmoothEmbedding_code (hι : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, CoordSpace N) ∞ ι) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, CoordSpace (N + (N + 1))) ∞ (code (W := W) N ι) := by
  have h := isSmoothEmbedding_unitTangent hι
  refine ⟨isImmersion_of_injective_mfderiv (by simp)
    ((tangentCode N).contDiff.contMDiff.comp h.contMDiff) fun ξ u v he => ?_,
    (tangentCode N).toHomeomorph.isEmbedding.comp h.isEmbedding⟩
  refine h.isImmersion.injective_mfderiv (by simp) ξ ((tangentCode N).injective ?_)
  exact (mfderiv_code hι.isImmersion ξ u).symm.trans (he.trans (mfderiv_code hι.isImmersion ξ v))

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory} {σ : BordismFamily 1 m k a.len}
  (hN : ∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0)
  (hS : IsFibrewiseSubmanifold 1 (inclPoint N ⁻¹' σ.total)) {s : Canon.TopologicalSimplex a.len}

/-- **The double cover.** Let a manifold `W` of dimension one be embedded with image the member at
`s` of a family of bordisms. Then the member at `s` of the double cover of the proof is the image of
the official orientation covering of `W`. -/
theorem memberAt_doubleCover (hι : IsImmersion (𝓡 1) 𝓘(ℝ, CoordSpace N) ∞ ι)
    (hr : range ι = {e | inclPoint N (e, s) ∈ σ.total}) :
    memberAt (doubleCover hN hS) s = range fun ξ => inclLinear 1 (N + (N + 1)) (code N ι ξ) := by
  ext e
  constructor
  · intro h
    obtain ⟨⟨z, t⟩, hz, h⟩ := (doubleCover_total hN hS).subset h
    obtain rfl : t = s := congrArg Prod.snd h
    obtain ⟨ξ, rfl⟩ := (range_unitTangent hS hι hr).superset hz
    exact ⟨ξ, congrArg Prod.fst h⟩
  · rintro ⟨ξ, rfl⟩
    exact (doubleCover_total hN hS).superset ⟨(unitTangent ι ξ, s), unitTangent_mem hι hr ξ, rfl⟩

/-- **The framing.** A basis of the tangent line of the official orientation covering has the
canonical orientation exactly when its vector goes to a positive multiple of the framing of the
proof. -/
theorem orientation_eq_iff_coverFraming (hι : IsImmersion (𝓡 1) 𝓘(ℝ, CoordSpace N) ∞ ι)
    (hr : range ι = {e | inclPoint N (e, s) ∈ σ.total}) (ξ : OrientationCover (𝓡 1) W)
    (hξ : (inclLinear 1 (N + (N + 1)) (code N ι ξ), s) ∈ (doubleCover hN hS).total)
    (b : Basis (Fin (finrank ℝ Line)) ℝ (TangentSpace (𝓡 1) ξ)) (i) :
    b.orientation = OrientationCover.orientation.toFun ξ ↔ ∃ c : ℝ, 0 < c ∧
      inclLinear 1 (N + (N + 1)) (mfderiv (𝓡 1) 𝓘(ℝ, CoordSpace (N + (N + 1))) (code N ι) ξ (b i)) =
        c • (coverFraming hN hS).vec ⟨_, hξ⟩ 0 := by
  refine (orientation_eq_iff_tangentLift hS hι hr ξ b i).trans
    (exists_congr fun c => and_congr_right fun _ => ?_)
  have hv : (coverFraming hN hS).vec ⟨_, hξ⟩ 0 = inclLinear 1 (N + (N + 1)) (tangentCode N
      (tangentLift (inclPoint N ⁻¹' σ.total) (unitTangent ι ξ, s))) :=
    congrArg (fun r => inclLinear 1 _ (tangentCode N (tangentLift (inclPoint N ⁻¹' σ.total) r)))
      (coverBack_coverPoint (unitTangent ι ξ, s))
  let L := (inclLinear 1 (N + (N + 1))).comp (tangentCode N).toContinuousLinearMap
  have hL : ∀ z z', L z = c • L z' ↔ z = c • z' := fun z z' => by
    rw [← map_smul]
    exact ((Function.LeftInverse.injective (projLinear_inclLinear (n := 1))).comp
      (tangentCode N).injective).eq_iff
  exact (hL _ _).symm.trans (Eq.congr (congrArg (inclLinear 1 _) (mfderiv_code hι ξ (b i)).symm)
    (congrArg (c • ·) hv.symm))

end Published2.Links.OrientationCover
