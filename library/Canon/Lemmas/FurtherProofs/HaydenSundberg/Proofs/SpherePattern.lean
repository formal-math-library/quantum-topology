/-
The pattern of a knot with four rings in the 3-sphere.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ExteriorPathConnected
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.PatternTransfer
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingExterior
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingPattern
import Canon.Lemmas.FurtherProofs.HaydenSundberg.TwistSphere

/-!
# The pattern of a knot with four rings in the 3-sphere

Tubes about a knot in space and about the circles of sites are tubes in the 3-sphere.  The pattern
of a knot with four rings holds for the group of every hyperbolic structure of the exterior in the
3-sphere.

## Main results

* `FurtherProofs.HaydenSundberg.IsTwistTubes.toSphere`
* `FurtherProofs.HaydenSundberg.IsTwistTubes.exists_pattern_structure`
-/

noncomputable section

open Set FundamentalGroup Knot Function Hyperbolic
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {r : ℕ} {κ : Fin r → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {T : Tube K} {s : ℝ}

/-- The tubes in the 3-sphere are the images of the tubes in space. -/
theorem twistTubes_toSphere (p : Fin (r + 1) × (Circle × ℂ)) :
    twistTubes (fun i => stereoInv ∘ κ i) (T.toSphere.circleTube 0) s p =
      stereoInv (twistTubes κ (T.circleTube 0) s p) := by
  obtain ⟨i, a, w⟩ := p
  obtain ⟨t, rfl⟩ := Circle.exp_surjective a
  refine Fin.cases ?_ (fun i => rfl) i
  exact (T.toSphere.circleTube_exp 0 t w).trans (congrArg stereoInv (T.circleTube_exp 0 t w).symm)

namespace IsTwistTubes

variable (h : IsTwistTubes κ (T.circleTube 0) s)
include h

/-- Tubes in space are tubes in the 3-sphere. -/
theorem toSphere : IsTwistTubes (fun i => stereoInv ∘ κ i) (T.toSphere.circleTube 0) s where
  isTwistSites := h.isTwistSites.toSphere
  nonneg := h.nonneg
  continuous := by
    have e : T.toSphere.circleTube 0 = stereoInv ∘ T.circleTube 0 :=
      funext fun q => twistTubes_toSphere (κ := κ) (s := s) (0, q)
    rw [e]
    exact continuous_stereoInv.comp h.continuous
  injective := by
    rw [funext twistTubes_toSphere]
    exact stereoInv_injective.comp h.injective
  notMem i j hij q := fun hq => by
    rw [image_comp, comp_apply, stereoInv_injective.mem_set_image] at hq
    exact h.notMem i j hij q hq

end IsTwistTubes

/-- **The pattern of a knot with four rings in the 3-sphere.** -/
theorem IsTwistTubes.exists_pattern_structure {κ : Fin 4 → ℂ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsTwistTubes κ (T.circleTube 0) s) (hK : Disjoint K.carrier (twistCircles κ))
    (hU : ∀ i, (h.ringTube hK).coreFrameDet i < 0) {a : ℝ}
    (hw : HasCrossings κ (K 0) a (a + 2 * Real.pi) ringedWord)
    [ChartedSpace (EuclideanHalfSpace 3)
      (twistExterior (fun i => stereoInv ∘ κ i) (T.toSphere.circleTube 0) s)]
    [IsManifold (𝓡∂ 3) ∞
      (twistExterior (fun i => stereoInv ∘ κ i) (T.toSphere.circleTube 0) s)]
    (B : Manifold3.BoundaryTori
      (twistExterior (fun i => stereoInv ∘ κ i) (T.toSphere.circleTube 0) s) 5)
    (hB : B.torus = h.toSphere.torus) (S : CompleteStructure ((𝓡∂ 3).interior
      (twistExterior (fun i => stereoInv ∘ κ i) (T.toSphere.circleTube 0) s))) :
    ∃ P : Pattern S.Γ, (∀ i, S.Represents Subtype.val (B.curve i 1 0) (P.m i)) ∧
      ∀ i, S.Represents Subtype.val (B.curve i 0 1) (P.l i) := by
  let L := ringLink h.isTwistSites hK
  let U := h.ringTube hK
  have hK' := disjoint_carrier_toSphere hK
  let L' := ringLink h.toSphere.isTwistSites hK'
  have hc : L'.carrier = stereoInv '' L.carrier := by
    rw [← L.carrier_toSphere]
    exact congrArg _ (toSphere_ringLink h.isTwistSites hK).symm
  have hmem : ∀ z, stereoInv z ∈ L'.carrier ↔ z ∈ L.carrier := fun z => by
    rw [hc, stereoInv_injective.mem_set_image]
  have := L'.pathConnectedSpace_complement_sphere
  have : PathConnectedSpace ↥(L'.carrier)ᶜ := this
  let f : C(L.complement, L'.complement) :=
    ⟨fun z => ⟨stereoInv z, fun hz => z.2 ((hmem z).1 hz)⟩,
      (continuous_stereoInv.comp continuous_subtype_val).subtype_mk _⟩
  let y : L.complement := meridianLoop U 0 1
  obtain ⟨P, hm, hl⟩ := h.exists_pattern hK hU hw y
  have hf : Bijective (FundamentalGroup.map f y) :=
    map_bijective_of_coe_eq_stereoInv L'.isClosed_carrier (by
      rw [hc]
      rintro ⟨z, -, hz⟩
      exact (range_stereoInv_eq_compl_pole.subset ⟨z, rfl⟩ : stereoInv z ∈ _) hz) hmem f
      (fun _ => rfl) y
  have := h.toSphere.compactSpace_twistExterior
  have := (h.toSphere.ringTube hK').pathConnectedSpace_exterior
  rw [h.toSphere.exterior_ringTube hK'] at this
  refine P.exists_structure (h.toSphere.bijective_map_inclusion hK' (B.torus 0 (1, 1))) hf hm hl S
    (m' := fun i => ⟨B.curve i 1 0, B.continuous_curve i 1 0⟩)
    (l' := fun i => ⟨B.curve i 0 1, B.continuous_curve i 0 1⟩) (fun i u => ?_) fun i u => ?_
  · refine Subtype.ext ?_
    change (B.torus i (u ^ (1 : ℤ), u ^ (0 : ℤ)) : SphereThree) = stereoInv (U.circleTube i (1, u))
    rw [hB, h.circleTube_ringTube hK, ← twistTubes_toSphere, zpow_one, zpow_zero]
    rfl
  · refine Subtype.ext ?_
    change (B.torus i (u ^ (0 : ℤ), u ^ (1 : ℤ)) : SphereThree) = stereoInv (U.circleTube i (u, 1))
    rw [hB, h.circleTube_ringTube hK, ← twistTubes_toSphere, zpow_one, zpow_zero]
    rfl

end FurtherProofs.HaydenSundberg

end
