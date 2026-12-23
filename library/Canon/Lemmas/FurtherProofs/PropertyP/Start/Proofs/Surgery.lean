/-
Surgeries on a non-trivial knot as surgeries along the tube of a Seifert surface.
-/
import Canon.Bridge.Proofs.Knot.GenusZeroUnknot
import Canon.Bridge.Proofs.Knot.SphereUnknot
import Canon.DehnSurgery.Knot
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.TubeFlipOrientation
import Canon.Lemmas.Manifold3.SlamDunk.Basic
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumUnknot
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.SurfaceTube
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.Exterior
import Canon.Bridge.Proofs.Knot.Genus
import Canon.KnotFloer.Proofs.Fibred.ExteriorPiece

/-!
# Surgery along the tube of a Seifert surface

Surgery on a knot of the 3-sphere does not depend on the zero-framed tube, on the direction of the
knot, or on the knot within its isotopy class.  So every surgery on a non-trivial knot is one along
the tube of a surface exterior whose surface has the least genus, and this genus is positive.

## Main results

* `FurtherProofs.PropertyP.isOrientedDehnSurgery_rev`
* `FurtherProofs.PropertyP.exists_isSurfaceExterior_isKnotFilling`
-/

open Module Set Topology Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

section Reversal

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- Surgery does not depend on the directions of the components. -/
theorem isOrientedDehnSurgery_rev (h : IsOrientedDehnSurgery oY T p q oM) :
    IsOrientedDehnSurgery oY T.rev p q oM := by
  obtain ⟨hM, hT, e, g, r, s, he, hes, hoe, hgs, hgo, hcov, hdet, hglue⟩ := h
  have key : ∀ U : TopologicalSpace.Opens Y, U = L.complement → ∃ e' : U → M,
      IsOpenEmbedding e' ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ e' ∧
      (∃ oU : Manifold.Orientation (𝓡 3) U, oU.Preserves oY Subtype.val ∧ oU.Preserves oM e') ∧
      range e' = range e ∧ ∀ (y : U) (hy : (y : Y) ∈ L.complement), e' y = e ⟨y, hy⟩ := by
    rintro _ rfl
    exact ⟨e, he, hes, hoe, rfl, fun _ _ => rfl⟩
  have hL : L.reverse.complement = L.complement := by
    ext x
    simp [Knot.Link.complement]
  obtain ⟨e', he', hes', hoe', hr, hee⟩ := key _ hL
  refine ⟨hM, hT.rev, e', fun i x => g i (Knot.Tube.halfTurn x), r, s, he', hes', hoe',
    fun i => (hgs i).comp Knot.Tube.halfTurn.contDiff.contMDiff, fun i x =>
      (hgo i (Knot.Tube.halfTurn x)).comp (Knot.Tube.preservesAt_halfTurn x)
        ((hgs i).mdifferentiableAt (by simp))
        Knot.Tube.halfTurn.differentiableAt.mdifferentiableAt, ?_, hdet, ?_⟩
  · rw [hr, ← hcov]
    congr 1
    exact iUnion_congr fun i => Knot.Tube.halfTurn.surjective.range_comp (g i)
  · intro i y t u θ hy
    have hconj : ∀ v w : ℝ, (starRingEnd ℂ) (Complex.exp ((v : ℂ) + (w : ℂ) * Complex.I)) =
        Complex.exp ((v : ℂ) + ((-w : ℝ) : ℂ) * Complex.I) := fun v w => by
      rw [← Complex.exp_conj]
      simp
    rw [hee y (hL ▸ y.2)]
    refine (hglue i ⟨y, hL ▸ y.2⟩ (-t) u (-θ) (hy.trans ?_)).trans ?_
    · rw [Knot.Tube.rev_apply, hconj]
      congr 4 <;> push_cast <;> ring
    · exact congrArg (g i) (Prod.ext rfl (hconj u θ).symm)

end Reversal

open Canon Canon.Sutured

/-- **Every surgery on a non-trivial knot is a surgery along the tube of a Seifert surface of
least genus**, and this genus is positive. -/
theorem exists_isSurfaceExterior_isKnotFilling {K : Knot.Link (𝓡 3) SphereThree 1}
    (hK : ¬ K.IsotopicB Knot.unknot.toSphere) {T : Knot.Tube K} {p q : ℤ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : DehnSurgery.IsKnotFilling T p q M) :
    ∃ (k : Canon.Knot) (F : SeifertSurface k.1) (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3))
      (E : Piece SphereThree) (φ : SphereThree → ℂ) (L : Knot.Link (𝓡 3) SphereThree 1)
      (T' : Knot.Tube L) (g : ℕ), IsSurfaceExterior F τ E φ ∧
      (∀ t w, T' 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) ∧ k.1.HasSeifertGenus g ∧
      F.HasGenus g ∧ 0 < g ∧ DehnSurgery.IsKnotFilling T' p q M := by
  obtain ⟨k, hk, hk'⟩ := K.exists_knot_areAmbientIsotopic_carrier
  have hg : k.toPeriodOneKnot.1.HasSeifertGenus (Knot.genus K) :=
    (Knot.Link.hasSeifertGenus_iff_genus_of_isotopicB hk).2 rfl
  obtain ⟨F, hF⟩ := hg.1
  obtain ⟨τ, E, φ, hX⟩ := exists_isSurfaceExterior F
  obtain ⟨L, T', hL, hT', h0, ho⟩ := exists_tube_of_isSurfaceExterior hX
  refine ⟨_, F, τ, E, φ, L, T', _, hX, hT', hg, hF, Nat.pos_of_ne_zero fun hg0 =>
    hK (Knot.isotopicB_unknot_toSphere_of_genus_eq_zero K hg0), h0, ?_⟩
  obtain ⟨hT, oM, hs⟩ := hM
  refine ⟨oM, ?_⟩
  rw [← hL] at hk'
  rcases Knot.Link.isotopicB_or_reverse_of_ambientIsotopic_carrier
    (Knot.ambientIsotopic_of_areAmbientIsotopic hk') with h | h
  · obtain ⟨T₁, hT₁, h₁⟩ := hs.exists_of_isotopicB hT h
    exact h₁.of_isZeroFramed_sphere hT₁ h0 ho
  · obtain ⟨T₁, hT₁, h₁⟩ := (isOrientedDehnSurgery_rev hs).exists_of_isotopicB
      (T.isZeroFramed_rev_iff.2 hT) h
    exact h₁.of_isZeroFramed_sphere hT₁ h0 ho

end FurtherProofs.PropertyP

end
