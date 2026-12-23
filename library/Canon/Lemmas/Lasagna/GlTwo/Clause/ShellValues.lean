/-
The readings of shells of cobordisms between mirrored links, read in space.
-/
import Canon.Lemmas.Lasagna.GlTwo.Clause.ShellReading
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere

/-!
# Values of shells of mirrored cobordisms

A diagram that is the mirror of a cobordism put in the shell `1/2 ≤ ‖v‖ ≤ 1` is read as a shell
over the cobordism, and a framed link that is the vertical mirror of a link of space runs along
its image.  So the value of that reading, read in space, is the map of the cobordism up to one
sign.

## Main results

* `Lasagna.GlTwo.isShellOver_of_isShellOf`, `Lasagna.GlTwo.isSkyImage_of_isVerticalMirror`.
* `Lasagna.GlTwo.exists_value_of_isShellOf`: the value of the reading, read in space.
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The mirror of a cobordism in a shell is a shell over it of inner radius `1/2`. -/
theorem isShellOver_of_isShellOf {K K' : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) K'}
    {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2} (h : E.IsShellOf S) :
    IsShellOver E (1 / 2) S := by
  refine ⟨by norm_num, by norm_num, h.1, h.2.trans (image_congr fun z _ => ?_)⟩
  rw [shellPoint, skyPoint]
  congr 1
  ring

/-- A framed link that is the vertical mirror of a link of space runs along its image. -/
theorem isSkyImage_of_isVerticalMirror {n : ℕ} {K : SphereLink} {L : Knot.Link (𝓡 3) R3 n}
    (h : IsVerticalMirror K L) : IsSkyImage K ⟨n, L⟩ := by
  intro i t
  have e : L.mirror.toSphere i = fun u => skyPoint (L i u) := funext fun u => by
    rw [Knot.Link.toSphere_apply]
    rfl
  refine ⟨1, one_pos, ?_⟩
  rw [h.1]
  refine ⟨i, t, 1, one_pos, ?_⟩
  rw [e]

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
          (((isShellOver_of_isShellOf hE).reading P).sphereValue B Bp p (d := fun _ => h)
            (Fintype.sum_unique _) fun _ => x)) =
        s • A.map S h (B.chart L h
          (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ hL h x)) := by
  have hs := isShellOver_of_isShellOf hE
  obtain ⟨s, hsign, -, hval⟩ := hs.exists_sphereValue_eq (P := P)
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

end Lasagna.GlTwo

end
