/-
Equivalence of collared oriented bordisms: the proofs' version and the official one.
-/
import Canon.Bridge.Proofs.Bordism.Unoriented.Congr
import Canon.Lemmas.Links3.Proofs.Bordism.Translation

/-!
# Equivalence of oriented bordisms

`Canon.Bordism.IsEquivalent` asks an orientation-preserving diffeomorphism to agree with the collars
near every point of the two ends; the official `BordismB.Equiv` asks it to agree with them on a
strip `{t < ε}`.  The ends are compact, so the two conditions are the same, in every dimension.

## Main results

* `Published3.Links.OrientedBordism.isEquivalent_iff_equiv`: two bordisms of the proofs are
  equivalent exactly when the official bordisms on the same points are.
* `Published3.Links.OrientedBordism.equiv_official_ofOfficial`: every official bordism is, up to
  equivalence, one of the proofs, so that the two notions have the same classes.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Published3.Links.OrientedBordism

open BordismB (ClosedOrientedManifold halfLine)

variable {d : ℕ} {X Y : Canon.ClosedOrientedManifold d}

/-- A diffeomorphism between two bordisms of the proofs, between the same official bordisms. -/
def conj {W W' : Canon.Bordism X Y}
    (φ : W.carrier ≃ₘ^∞⟮Canon.collarModel d, Canon.collarModel d⟯ W'.carrier) :
    (official W).carrier ≃ₘ^∞⟮𝓡∂ (d + 1), 𝓡∂ (d + 1)⟯ (official W').carrier :=
  ((officialDiffeomorph W).symm.trans φ).trans (officialDiffeomorph W')

/-- It preserves the official orientations exactly when it preserves those of the proofs. -/
theorem preserves_conj_iff {W W' : Canon.Bordism X Y}
    (φ : W.carrier ≃ₘ^∞⟮Canon.collarModel d, Canon.collarModel d⟯ W'.carrier) :
    (official W).orientation.Preserves (official W').orientation (conj φ) ↔
      Canon.IsOrientationPreserving W.orientation W'.orientation φ := by
  rw [← Manifold.Orientation.preserves_ofOther_iff]
  refine ⟨fun h => (preserves_twist_twist_iff d).1 ?_, fun h => ?_⟩
  · exact ((preserves_officialDiffeomorph W).diffeomorph_trans h).diffeomorph_trans
      (preserves_officialDiffeomorph W').diffeomorph_symm
  · exact ((preserves_officialDiffeomorph W).diffeomorph_symm.diffeomorph_trans
      ((preserves_twist_twist_iff d).2 h)).diffeomorph_trans (preserves_officialDiffeomorph W')

/-- Agreement with two collars near every point of an end is agreement on a strip along the end. -/
theorem forall_eventuallyEq_iff_exists_strip {Z : Canon.ClosedOrientedManifold d} {P : Type}
    {c c' : Z.Collar → P} :
    (∀ z, c =ᶠ[𝓝 (z, 0)] c') ↔ ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × Z.carrier,
      p.1.1 0 < ε → c p.swap = c' p.swap :=
  ⟨fun h => Unoriented.BordismB.exists_strip_of_eventually (m := d) h,
    fun ⟨_, hε, h⟩ => Unoriented.BordismB.eventually_of_strip hε h⟩

/-- **Equivalence of oriented bordisms.**  Two bordisms of the proofs, of any dimension, are
equivalent exactly when the official bordisms on the same points are equivalent. -/
theorem isEquivalent_iff_equiv (W W' : Canon.Bordism X Y) :
    W.IsEquivalent W' ↔ (official W).Equiv (official W') := by
  constructor
  · rintro ⟨φ, hφ, hin, hout⟩
    exact ⟨conj φ, (preserves_conj_iff φ).2 hφ, forall_eventuallyEq_iff_exists_strip.1 hin,
      forall_eventuallyEq_iff_exists_strip.1 hout⟩
  · rintro ⟨ψ, hψ, hin, hout⟩
    refine ⟨((officialDiffeomorph W).trans ψ).trans (officialDiffeomorph W').symm,
      (preserves_conj_iff _).1 hψ, forall_eventuallyEq_iff_exists_strip.2 hin,
      forall_eventuallyEq_iff_exists_strip.2 hout⟩

variable {M N : ClosedOrientedManifold d}

/-- **No class is missing.**  An official bordism is equivalent to the official bordism of the
bordism of the proofs on the same points. -/
theorem equiv_official_ofOfficial (V : BordismB M N) :
    V.Equiv (official (ofOfficial V)) := by
  refine ⟨(ofOfficialDiffeomorph V).trans (officialDiffeomorph (ofOfficial V)), ?_,
    ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩
  have h := ((preserves_twist_twist_iff d).2
    (preserves_ofOfficialDiffeomorph V)).diffeomorph_trans
      (preserves_officialDiffeomorph (ofOfficial V))
  rwa [twist_twist] at h

/-- Two official bordisms are equivalent exactly when the bordisms of the proofs on the same points
are equivalent. -/
theorem equiv_iff_isEquivalent (V V' : BordismB M N) :
    V.Equiv V' ↔ (ofOfficial V).IsEquivalent (ofOfficial V') := by
  rw [isEquivalent_iff_equiv]
  exact ⟨fun h => ((equiv_official_ofOfficial V).symm.trans h).trans (equiv_official_ofOfficial V'),
    fun h => ((equiv_official_ofOfficial V).trans h).trans (equiv_official_ofOfficial V').symm⟩

end Published3.Links.OrientedBordism
