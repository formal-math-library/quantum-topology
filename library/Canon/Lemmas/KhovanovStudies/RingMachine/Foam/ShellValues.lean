/-
The lasagna machine over a commutative ring: shell values (foam homology).
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.ShellValues
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.ShellStandard
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.StandardCarry
import Canon.Lemmas.KhovanovStudies.RingMachine.Foam.ShellMaps

/-!
# Over a commutative ring: shell values

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.ShellValues`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `standardValue_radial`: **The standard value of a radial diagram is the identity.**
* `standardValue_orientedShell`: **The standard value of an oriented shell, read in space, is the
  map of the mirror image.**
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Knot Lasagna Lasagna.GlTwo FloerLinks

noncomputable section

open FloerLinks.Ball FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

variable {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)
  (Bp : BallProduct A)

/-- **The standard value of a radial diagram is the identity.** -/
theorem standardValue_radial {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K)
    (hD : D.IsRadial) (h : ℤ) (x : B.space (mirrorRound K) h) :
    standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) =
      x := by
  obtain ⟨q, hq, -⟩ := exists_notMem_carrier_of_finite K finite_empty
  obtain ⟨K', D', f, hD', hK, hf⟩ := exists_carries_radial hD q
  set i := isImage_mirrorRound hK
  set τ := B.transport (mirrorConj (Pole.sphereTurn q))
    (preserves_mirrorConj (Pole.preserves_sphereTurn q)) _ _ i h
  have key := standardValue_carries B Bp hf (fun _ => i) i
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
  rw [← IsShellOver.sphereValue_reading hE B Bp ℝ (0 : ℝ),
    sphereValue_eq_map hE (Or.inl fun _ _ => Iff.rfl) hL hL B Bp, SpaceTheory.castDeg_rfl,
    A.map_cylinder']
  simp

variable {K K' : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) K'} {m m' : ℕ}
  {L : Link (𝓡 3) R3 m} {L' : Link (𝓡 3) R3 m'} {S : LinkCobordism L L'}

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
          (standardValue E B Bp (Fintype.sum_unique fun _ : Unit => h) fun _ => x)) =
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
  rw [← IsShellOver.sphereValue_reading hs B Bp ℝ (0 : ℝ),
    sphereValue_eq_map hs (Or.inr (orientsOver_mirror hE.2)) kK kK' B Bp,
    SpaceTheory.castDeg_rfl]
  refine ((congrArg (B.chart ⟨m', L'.mirror⟩ h) (hback hM (hs.isImage_refl_outer kK') h _)).trans
    (LinearEquiv.apply_symm_apply _ _)).trans ?_
  refine congrArg _ (congrArg (B.chart ⟨m, L.mirror⟩ h) ?_)
  rw [LinearEquiv.symm_apply_eq]
  exact (hback (hs.isImage_refl_inner kK) hL h x).symm

end KhovanovStudies.RingMachine

end
