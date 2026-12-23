import Canon.Bridge.Proofs.Surface.DehnLickorish.SubSystem
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Wajnryb.Proofs.Relations.LeftTwists

/-!
# Left-handed twists along positive bands of the standard surface

In the orientation of the collar, the twist by minus one turn along a positive band is the
left-handed twist about its middle line.

## Main definitions

* `FurtherProofs.DInvariant.Canon.StandardSurface.toHomeo`: an orientation-preserving
  diffeomorphism as an element of the group of homeomorphisms.
* `FurtherProofs.DInvariant.Canon.StandardSurface.bandTwist`: the twist along a band as a
  diffeomorphism.

## Main result

* `FurtherProofs.DInvariant.Canon.StandardSurface.isLeftDehnTwist_bandTwist`
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.Canon.StandardSurface

open _root_.Canon _root_.Canon.StandardSurface

open HandlebodyProfile RegularFunction

open Canon.Skein.Torus (planeManifoldOrientation)

variable {g : ℕ}

/-- An orientation-preserving diffeomorphism is in the group of diffeomorphisms. -/
theorem mem_diffeoGroup (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (h : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) φ) :
    φ.toHomeomorph ∈ _root_.Surface.diffeoGroup (leftOrientation g) (∅ : Set (Surface g)) :=
  (_root_.Surface.mem_diffeoGroup_iff_other _ _).2 ⟨⟨φ.contMDiff, φ.symm.contMDiff⟩,
    by rw [toOther_leftOrientation]; exact h, image_empty _⟩

/-- An orientation-preserving diffeomorphism as an element of the group of homeomorphisms. -/
def toHomeo (φ : Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g)
    (h : IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g) φ) :
    _root_.Surface.homeoGroup (leftOrientation g) (∅ : Set (Surface g)) :=
  ⟨φ.toHomeomorph, _root_.Surface.diffeoGroup_le_homeoGroup ∅ (mem_diffeoGroup φ h)⟩

/-- The twist along a band as a diffeomorphism. -/
def bandTwist {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface g where
  toEquiv := (Band.twistHomeomorph he n).toEquiv
  contMDiff_toFun := Band.contMDiff_twist he n
  contMDiff_invFun := Band.contMDiff_twist he (-n)

/-- The twist along a band preserves the orientation. -/
theorem isOrientationPreserving_bandTwist {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e)
    (n : ℤ) :
    IsOrientationPreserving (StandardCollar.orientation g) (StandardCollar.orientation g)
      (bandTwist he n) :=
  Band.isOrientationPreserving_twist _ he n

/-- **Positive bands twist to the left.** The twist by minus one turn along a positive band is a
left-handed Dehn twist about its middle line. -/
theorem isLeftDehnTwist_bandTwist {e : ℝ × ℝ → Surface g} (he : IsAnnularBand (𝓡 2) e)
    (hpos : IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g) e) :
    _root_.Surface.IsLeftDehnTwist (leftOrientation g) (range fun x : ℝ => e (x, 0))
      (QuotientGroup.mk (toHomeo (bandTwist he (-1))
        (isOrientationPreserving_bandTwist he (-1)))) := by
  obtain ⟨φ, hφ⟩ := _root_.Surface.exists_isDehnTwist_of_band (leftOrientation g)
    (P := (∅ : Set (Surface g))) he (by rw [toOther_leftOrientation]; exact hpos) (disjoint_empty _)
  obtain ⟨e', he', hpos', -, -, hcore, f, hf, hfφ⟩ :=
    _root_.Surface.exists_band_of_isDehnTwist hφ isOpen_univ (subset_univ _)
  rw [toOther_leftOrientation] at hpos'
  -- the twists along the two bands have one class
  set b : _root_.Surface.diffeoGroup (leftOrientation g) (∅ : Set (Surface g)) :=
    ⟨(bandTwist he 1).toHomeomorph,
      mem_diffeoGroup _ (isOrientationPreserving_bandTwist he 1)⟩
  have hcls : ∀ O : ManifoldOrientation (𝓡 2) (Surface g), O = StandardCollar.orientation g →
      Band.twistClass O he 1 = Band.twistClass O he' 1 := fun O hO => by
    subst hO
    exact _root_.Surface.DehnLickorish.twistClass_eq_of_range_core
      (S := StandardCollar.surface g) he he' hpos hpos' hcore.symm 1
  have hbf : (QuotientGroup.mk b : _root_.Surface.Mod (leftOrientation g) (∅ : Set (Surface g))) =
      φ := by
    rw [← hfφ]
    refine (_root_.Surface.modEquivOther (leftOrientation g)).injective ?_
    rw [_root_.Surface.modEquivOther_mk, _root_.Surface.modEquivOther_mk]
    refine (hcls _ (toOther_leftOrientation g)).trans ?_
    exact congrArg (MappingClassGroup.mk _ ∅) (Subtype.ext (Homeomorph.ext fun p => (hf p).symm))
  have hpd : _root_.Surface.IsPositiveDehnTwist (leftOrientation g) ∅
      (range fun x : ℝ => e (x, 0)) (QuotientGroup.mk b⁻¹) := by
    rw [_root_.Surface.IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv, hbf]
    exact hφ
  refine ⟨1, toHomeo (bandTwist he (-1)) (isOrientationPreserving_bandTwist he (-1)), b⁻¹, _,
    ?_, hpd, image_id _, by simp⟩
  exact Homeomorph.ext fun p => rfl

end FurtherProofs.DInvariant.Canon.StandardSurface

end
