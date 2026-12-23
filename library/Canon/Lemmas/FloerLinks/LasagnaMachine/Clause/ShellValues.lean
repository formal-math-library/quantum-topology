/-
The lasagna machine without quantum degrees: values of shells
(Clause, ShellValues).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.BallProduct
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.ShellSphere
import Canon.Lemmas.FloerLinks.LasagnaMachine.SpaceTheory
import Canon.Lemmas.Lasagna.GlTwo.Clause.ShellValues

/-!
# Without quantum degrees: values of shells

The products here are not asked to keep quantum degrees, so that the machine serves theories
whose cobordisms raise the degree by a multiple of the Euler characteristic, as those of
`gl_N` homology do by `(1 - N) χ`.  The declarations have the meanings of their namesakes in
`Canon.Lemmas.Lasagna.GlTwo.Clause.ShellValues`,
whose other lemmas are used as they are.

## Main definitions and results

* `exists_value_of_isShellOf`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

open Lasagna Lasagna.GlTwo

namespace FloerLinks.LasagnaMachine

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)
  (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **The reading of the mirror of a cobordism in a shell has the map of the cobordism for value**,
read in space, up to one sign. -/
theorem exists_value_of_isShellOf (hA : A.SignBlind) {K K' : SphereLink}
    {E : Lasagna.Diagram (fun _ : Unit => K) K'} {L M : SpaceLink}
    {S : Knot.LinkCobordism L.2 M.2} (hK : IsVerticalMirror K L.2) (hK' : IsVerticalMirror K' M.2)
    (hE : E.IsShellOf S)
    (hL : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound K) L.inSphere)
    (hM : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound K') M.inSphere) :
    ∃ s : k, (s = 1 ∨ s = -1) ∧ ∀ (p : P) (h : ℤ) (x : B.space (mirrorRound K) h),
      B.chart M h (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ hM h
          (Reading.sphereValue ((isShellOver_of_isShellOf hE).reading P) B Bp p (d := fun _ => h)
            (Fintype.sum_unique _) fun _ => x)) =
        s • A.map S h (B.chart L h
          (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ hL h x)) := by
  have hs := isShellOver_of_isShellOf hE
  obtain ⟨s, hsign, -, hval⟩ := IsShellOver.exists_sphereValue_eq hs (P := P)
    (isSkyImage_of_isVerticalMirror hK) (isSkyImage_of_isVerticalMirror hK') B Bp hA
  have hback : ∀ {X Y : RoundLink} (i : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) X Y)
      (j : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) Y X) (n : ℤ) (y : B.space Y n),
      B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) X Y i n
        (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) Y X j n y) = y := by
    intro X Y i j n y
    have hr : RoundLink.IsImage
        ((Diffeomorph.refl (𝓡 3) S3 ∞).trans (Diffeomorph.refl (𝓡 3) S3 ∞)) Y Y :=
      RoundLink.isImage_refl (fun _ => rfl) Y
    rw [← B.transport_trans' _ _ _ _ (Manifold.Orientation.preserves_diffeomorph_refl _) Y X Y j i
      hr]
    exact (B.transport_congr (g' := Diffeomorph.refl (𝓡 3) S3 ∞) (fun _ => rfl) n y).trans
      (B.transport_refl' (Manifold.Orientation.preserves_diffeomorph_refl _) Y
        (RoundLink.isImage_refl (fun _ => rfl) Y) n y)
  refine ⟨s, hsign, fun p h x => ?_⟩
  rw [hval p (Fintype.sum_unique _) fun _ => x, SpaceTheory.castDeg_rfl, map_smul, map_smul]
  refine congrArg (s • ·) ?_
  refine ((congrArg (B.chart M h) (hback hM (hs.isImage_refl_outer
    (isSkyImage_of_isVerticalMirror hK')) h _)).trans (LinearEquiv.apply_symm_apply _ _)).trans ?_
  refine congrArg (A.map S h) (congrArg (B.chart L h) ?_)
  rw [LinearEquiv.symm_apply_eq]
  exact (hback (hs.isImage_refl_inner (isSkyImage_of_isVerticalMirror hK)) hL h x).symm

end FloerLinks.LasagnaMachine

end
