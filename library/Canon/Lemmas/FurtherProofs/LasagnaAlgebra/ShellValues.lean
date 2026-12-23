/-
Standard values of radial diagrams and of unmirrored oriented shells.
-/
import Canon.FoamCategories.Lasagna.LasagnaAlgebra
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.ShellStandard
import Canon.Lemmas.FloerLinks.LasagnaMachine.Reading.StandardCarry
import Canon.Lemmas.Lasagna.GlTwo.Clause.ShellValues
import Canon.Lemmas.Lasagna.GlTwo.Reading.RadialValue
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.ShellMaps

/-!
# Standard values of shells

A radial diagram has the identity for standard value, whatever the signs of the theory do.  A
cobordism put in a shell with its orientation, without mirroring, is an oriented shell over its
mirror image, so its standard value is, read in space, the map of the mirror image.

## Main results

* `FurtherProofs.LasagnaAlgebra.standardValue_radial`.
* `FurtherProofs.LasagnaAlgebra.standardValue_orientedShell`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Knot Lasagna Lasagna.GlTwo FloerLinks

noncomputable section

namespace FurtherProofs.LasagnaAlgebra

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : LasagnaMachine.BallProduct A)

/-- **The standard value of a radial diagram is the identity.** -/
theorem standardValue_radial {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K)
    (hD : D.IsRadial) (h : ℤ) (x : B.space (mirrorRound K) h) :
    LasagnaMachine.standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) =
      x := by
  obtain ⟨q, hq, -⟩ := exists_notMem_carrier_of_finite K finite_empty
  obtain ⟨K', D', f, hD', hK, hf⟩ := exists_carries_radial hD q
  set i := isImage_mirrorRound hK
  set τ := B.transport (mirrorConj (Pole.sphereTurn q))
    (preserves_mirrorConj (Pole.preserves_sphereTurn q)) _ _ i h
  have key := LasagnaMachine.standardValue_carries B Bp hf (fun _ => i) i
    (h' := fun _ => h) (Fintype.sum_unique _) (Fintype.sum_unique _) (fun _ => x) (fun _ => τ x)
    fun _ => rfl
  simp only [koszulSign_refl, Units.val_one, one_smul] at key
  refine τ.injective (key.symm.trans ?_)
  have hpole : Pole.pole ∉ K'.carrier := fun hm => by
    rw [OrientedFramedLink.carrier_eq_image hK] at hm
    obtain ⟨y, hy, e⟩ := hm
    exact hq (((Pole.sphereTurn q).injective (e.trans (Pole.sphereTurn_self q).symm)) ▸ hy)
  have hrad := hD'
  obtain ⟨r, h0, h1, hb, hc, -⟩ := hrad
  obtain ⟨L, hL, hcar⟩ := exists_isSkyImage hpole
  have hE := isShellOver_cylinder h0 h1 hb hc hcar
  rw [← LasagnaMachine.IsShellOver.sphereValue_reading hE B Bp ℝ (0 : ℝ),
    sphereValue_eq_map hE (Or.inl fun _ _ => Iff.rfl) hL hL B Bp, SpaceTheory.castDeg_rfl,
    A.map_cylinder']
  simp

variable {K K' : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) K'} {m m' : ℕ}
  {L : Link (𝓡 3) R3 m} {L' : Link (𝓡 3) R3 m'} {S : LinkCobordism L L'}

/-- A link with the vertical framing is the vertical mirror of its mirror. -/
theorem isVerticalMirror_mirror (h : IsVerticalLink K L) : IsVerticalMirror K L.mirror := by
  rw [IsVerticalMirror, mirror_mirror]
  exact h

/-- A cobordism in a shell, seen as a shell over its mirror image. -/
theorem isShellOver_mirror (h : E.IsShellOver S) :
    Lasagna.GlTwo.IsShellOver (L := ⟨m, L.mirror⟩) (M := ⟨m', L'.mirror⟩) E (1 / 2)
      (mirrorCobordism S) := by
  refine ⟨by norm_num, by norm_num, h.1, h.2.trans (Set.ext fun x => ?_)⟩
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(mirrorMap q.1, q.2), ⟨?_, hq.2⟩, ?_⟩
    · rw [mem_mirrorCobordism, mirrorMap_mirrorMap]
      exact hq.1
    · show ((1 - q.2) * (1 / 2) + q.2) • (skyPoint (mirrorMap q.1) : EuclideanSpace ℝ (Fin 4)) = _
      rw [skyPoint, mirrorMap_mirrorMap, radialPoint]
      congr 1
      ring
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(mirrorMap q.1, q.2), ⟨hq.1, hq.2⟩, ?_⟩
    simp only [radialPoint, skyPoint]
    congr 1
    ring

/-- The point of the shell of the mirrored point. -/
theorem radialPoint_eq_shellPlace :
    Lasagna.radialPoint = shellPlace (1 / 2) ∘ heightMirror := funext fun q => by
  rw [Function.comp_apply, heightMirror_apply]
  simp only [shellPlace, skyPoint, mirrorMap_mirrorMap, radialPoint]
  congr 1
  ring

/-- An oriented shell is oriented over the mirror image. -/
theorem orientsOver_mirror (h : FoamCat.OrientsShell E.surface.frames S) :
    OrientsOver (L := ⟨m, L.mirror⟩) (M := ⟨m', L'.mirror⟩) E (1 / 2) (mirrorCobordism S) := by
  intro q hq p hp hpq u v hu hv
  have hd : ∀ w, fderiv ℝ Lasagna.radialPoint (heightMirror q) w =
      fderiv ℝ (shellPlace (1 / 2)) q (heightMirror w) := fun w => by
    rw [radialPoint_eq_shellPlace, fderiv_comp _
      ((contDiff_shellPlace _).differentiable (by simp) _) heightMirror.differentiableAt,
      heightMirror.fderiv, heightMirror_heightMirror]
    rfl
  have hx : Lasagna.radialPoint (heightMirror q) = p.1.proj := by
    rw [radialPoint_eq_shellPlace, Function.comp_apply, heightMirror_heightMirror, hpq]
  refine h (heightMirror q) ⟨hq.1, hq.2⟩ (heightMirror u) (heightMirror v) ?_
  rw [hd, hd, heightMirror_heightMirror, heightMirror_heightMirror, hu, hv, hx]
  obtain ⟨⟨x, a⟩, ⟨y, b⟩⟩ := p
  obtain rfl : y = x := proj_eq_of_mem_frames E.surface hp
  exact hp

/-- **The standard value of an oriented shell, read in space, is the map of the mirror image.** -/
theorem standardValue_orientedShell (hK : IsVerticalLink K L) (hK' : IsVerticalLink K' L')
    (hE : FoamCat.IsOrientedShellOver E S)
    (hL : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound K)
      (SpaceLink.inSphere ⟨m, L.mirror⟩))
    (hM : RoundLink.IsImage (Diffeomorph.refl (𝓡 3) S3 ∞) (mirrorRound K')
      (SpaceLink.inSphere ⟨m', L'.mirror⟩))
    (h : ℤ) (x : B.space (mirrorRound K) h) :
    B.chart ⟨m', L'.mirror⟩ h
        (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ hM h
          (LasagnaMachine.standardValue E B Bp (Fintype.sum_unique fun _ : Unit => h) fun _ => x)) =
      A.map (L := ⟨m, L.mirror⟩) (M := ⟨m', L'.mirror⟩) (mirrorCobordism S) h
        (B.chart ⟨m, L.mirror⟩ h
          (B.transport _ (Manifold.Orientation.preserves_diffeomorph_refl _) _ _ hL h x)) := by
  have hs := isShellOver_mirror hE.1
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
  have kK := isSkyImage_of_isVerticalMirror (isVerticalMirror_mirror hK)
  have kK' := isSkyImage_of_isVerticalMirror (isVerticalMirror_mirror hK')
  rw [← LasagnaMachine.IsShellOver.sphereValue_reading hs B Bp ℝ (0 : ℝ),
    sphereValue_eq_map hs (Or.inr (orientsOver_mirror hE.2)) kK kK' B Bp,
    SpaceTheory.castDeg_rfl]
  refine ((congrArg (B.chart ⟨m', L'.mirror⟩ h) (hback hM (hs.isImage_refl_outer kK') h _)).trans
    (LinearEquiv.apply_symm_apply _ _)).trans ?_
  refine congrArg _ (congrArg (B.chart ⟨m, L.mirror⟩ h) ?_)
  rw [LinearEquiv.symm_apply_eq]
  exact (hback (hs.isImage_refl_inner kK) hL h x).symm

end FurtherProofs.LasagnaAlgebra

end
