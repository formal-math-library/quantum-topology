import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Knot.SphereFramingLinking

/-!
# The framing of a twisted tube

A tube `T` of a link in the 3-sphere pushes each component off itself to its parallel
`t ↦ T i (t, 1)`; the pair of the component and its parallel is `Knot.Tube.corePair`, and its
linking number is the framing that the tube gives to the component.  Twisting the tube,
`(t, w) ↦ T i (t, e^{i κ_i t} w)`, changes the parallel and adds `κ i` to this linking number.
Hence exactly one twist of a given tube has prescribed framings; in particular every choice of
integers is the family of framings of a tube
(`FurtherProofs.DInvariant.Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq` in
`Canon/Lemmas/Kirby/TubeTrace.lean`).

## Main results

* `FurtherProofs.DInvariant.Knot.Tube.meridianPair_twist`: a tube and its twists have the same
  meridians.
* `FurtherProofs.DInvariant.Knot.Tube.sphereLinkingNumber_corePair_twist`: the linking number of a
  component with its parallel in the twisted tube is the one in the tube plus `κ i` times the
  linking number of the component with the meridian, which is `1` or `-1`.
* `FurtherProofs.DInvariant.Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation`:
  for a tube that preserves the orientation the twist adds `κ i`. -/

open scoped Manifold ContDiff unitInterval EuclideanSpace

open Metric Set Module

noncomputable section

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

open FurtherProofs.DInvariant

namespace Tube

open _root_.Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The twist of a tube has the same meridians: the pair of a component and the meridian
`θ ↦ T i (0, e^{iθ})` is the same for a tube and for its twists. -/
theorem meridianPair_twist (T : Tube L) (κ : Fin n → ℤ) (i : Fin n) :
    (T.twist κ).meridianPair i = T.meridianPair i := by
  refine Link.ext fun j t => ?_
  fin_cases j
  · rfl
  · show T.twist κ i (0, Complex.exp (t * Complex.I)) = T i (0, Complex.exp (t * Complex.I))
    rw [twist_apply_zero]

open _root_.FundamentalGroup in
/-- **Twisting a tube changes the linking number with the parallel.**  Let `T` be a tube of a
link in the 3-sphere and let `T.twist κ` be the tube `(t, w) ↦ T i (t, e^{i κ_i t} w)`.  The
linking number of the `i`-th component with its parallel `t ↦ T i (t, e^{i κ_i t})` in the
twisted tube is its linking number with the parallel `t ↦ T i (t, 1)` of `T` plus `κ i` times its
linking number with the meridian `θ ↦ T i (0, e^{iθ})`, which is `1` or `-1`. -/
theorem sphereLinkingNumber_corePair_twist (T : Tube L) (κ : Fin n → ℤ) (i : Fin n) :
    ((T.twist κ).corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 +
        (T.meridianPair i).sphereLinkingNumber 0 1 * κ i := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨ε, hε, -, hm, h⟩ := T.exists_sign_frameDet_sphereLinkingNumber i
  obtain ⟨ε', -, -, hm', h'⟩ := (T.twist κ).exists_sign_frameDet_sphereLinkingNumber i
  have hεε : ε' = ε := by rw [← hm', ← hm, meridianPair_twist]
  rw [hεε] at h'
  let b : ↥(Set.range (L i))ᶜ := ⟨T i (0, 1), T.apply_mem_compl_range i 0 one_ne_zero⟩
  have hb : (b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T i (0, 1) := rfl
  have hb' : (b : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = T.twist κ i (0, 1) := by
    rw [twist_apply_zero]
  -- the parallel and the meridian of `T`, and the parallel of the twist
  set l := T.framingLoop i hb 1 0 with hl
  set μ := T.framingLoop i hb 0 1 with hμ
  set l' := (T.twist κ).framingLoop i hb' 1 0 with hl'
  have hlp : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (2 * Real.pi * s, 1) := T.framingLoop_one_zero_apply i hb
  have hμp : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := T.framingLoop_zero_one_apply i hb
  have hlp' : ∀ s : I, (l' s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.twist κ i (2 * Real.pi * s, 1) := (T.twist κ).framingLoop_one_zero_apply i hb'
  have hμp' : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.twist κ i (0, Complex.exp (2 * Real.pi * s * Complex.I)) := by
    intro s
    rw [hμp, twist_apply_zero]
  obtain ⟨a, ha⟩ := T.exists_abelianization_eq_meridian_zpow i μ hμp
    (Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l)))
  have h1 : (T.corePair i).sphereLinkingNumber 0 1 = ε * a := (h l μ hlp hμp a).1 ha
  have h2 : Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l')) =
      Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ (a + κ i) := by
    rw [T.abelianization_parallel_twist κ i l μ l' hlp hμp hlp', ha, zpow_add]
  have h3 : ((T.twist κ).corePair i).sphereLinkingNumber 0 1 = ε * (a + κ i) :=
    (h' l' μ hlp' hμp' (a + κ i)).1 h2
  rw [h3, h1, hm]
  ring

/-- **Twisting an oriented tube adds the twist to the linking number with the parallel.**  For a
tube `T` of a link in the 3-sphere that preserves the standard orientation, the linking number of
the `i`-th component with its parallel in the twisted tube `(t, w) ↦ T i (t, e^{i κ_i t} w)` is
its linking number with its parallel in `T` plus `κ i`. -/
theorem sphereLinkingNumber_corePair_twist_of_preservesOrientation {T : Tube L}
    (h : T.PreservesOrientation (Manifold.sphereOrientation 3)) (κ : Fin n → ℤ) (i : Fin n) :
    ((T.twist κ).corePair i).sphereLinkingNumber 0 1 =
      (T.corePair i).sphereLinkingNumber 0 1 + κ i := by
  rw [sphereLinkingNumber_corePair_twist,
    (preservesOrientation_sphere_iff_sphereLinkingNumber_meridianPair T).1 h i, one_mul]

end Tube

end FurtherProofs.DInvariant.Knot
