/-
The twist between complements.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.LinkFilling
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.FurtherProofs.HaydenSundberg.RingLink

/-!
# The twist between complements

The twist carries the complement of a knot and the circles of sites into the complement of the
twisted knot.  In the 3-sphere every loop of the second complement comes from the first one.

## Main definitions

* `FurtherProofs.HaydenSundberg.twistComplement`: the twist as a map of complements.

## Main results

* `FurtherProofs.HaydenSundberg.surjective_map_twistComplement`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.HaydenSundberg

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {r : ℕ} {κ : Fin r → ℂ × ℝ → N} {K : Knot.Link (𝓡 3) N 1} (hκ : IsTwistSites (𝓡 3) κ)
  (hK : Disjoint K.carrier (twistCircles κ)) (n : Fin r → ℤ)

/-- The twisted knot avoids the circles. -/
theorem disjoint_carrier_twistedLink :
    Disjoint (twistedLink hκ hK n).carrier (twistCircles κ) := by
  rw [carrier_twistedLink]
  refine disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩ h
  exact disjoint_left.1 hK hx ((hκ.twist_mem_twistCircles_iff n).1 h)

variable [T2Space N]

/-- The points off the knot and the circles. -/
theorem mem_complement_ringLink {x : N} :
    x ∈ (ringLink hκ hK).complement ↔ x ∉ K.carrier ∧ x ∉ twistCircles κ := by
  show x ∉ (ringLink hκ hK).carrier ↔ _
  rw [carrier_ringLink, mem_union, not_or]

/-- The twist carries the complement of the knot and the circles to that of the twisted knot and
the circles. -/
theorem twist_mem_complement_iff {x : N} :
    twist κ n x ∈ (ringLink hκ (disjoint_carrier_twistedLink hκ hK n)).complement ↔
      x ∈ (ringLink hκ hK).complement := by
  rw [mem_complement_ringLink, mem_complement_ringLink, hκ.twist_mem_twistCircles_iff,
    carrier_twistedLink, (hκ.injective_twist n).mem_set_image]

/-- The twist is continuous off the circles. -/
theorem continuous_twist_complement :
    Continuous fun x : (ringLink hκ hK).complement => twist κ n x :=
  continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (g := twist κ n) (f := Subtype.val)
    (hκ.contMDiffAt_twist n ((mem_complement_ringLink hκ hK).1 x.2).2).continuousAt
    continuous_subtype_val.continuousAt

/-- The twist as a homeomorphism between complements. -/
def twistHomeomorph : (ringLink hκ hK).complement ≃ₜ
    (ringLink hκ (disjoint_carrier_twistedLink hκ hK n)).complement where
  toFun x := ⟨twist κ n x, (twist_mem_complement_iff hκ hK n).2 x.2⟩
  invFun y := ⟨twist κ (-n) y, (twist_mem_complement_iff hκ hK n).1 (by
    rw [hκ.twist_twist, add_neg_cancel, hκ.twist_zero]
    exact y.2)⟩
  left_inv x := Subtype.ext (hκ.twist_neg_twist n x)
  right_inv y := Subtype.ext (by
    show twist κ n (twist κ (-n) y) = y
    rw [hκ.twist_twist, add_neg_cancel, hκ.twist_zero])
  continuous_toFun := (continuous_twist_complement hκ hK n).subtype_mk _
  continuous_invFun := (continuous_twist_complement hκ _ (-n)).subtype_mk _

/-- **The twist between complements**, from the complement of the knot and the circles to that of
the twisted knot. -/
def twistComplement : C((ringLink hκ hK).complement, (twistedLink hκ hK n).complement) where
  toFun x := ⟨twist κ n x, ((mem_complement_ringLink hκ _).1
    ((twist_mem_complement_iff hκ hK n).2 x.2)).1⟩
  continuous_toFun := (continuous_twist_complement hκ hK n).subtype_mk _

@[simp] theorem coe_twistComplement (x : (ringLink hκ hK).complement) :
    (twistComplement hκ hK n x : N) = twist κ n x := rfl

/-- **Every loop off the twisted knot comes from the complement of the knot and the circles.** -/
theorem surjective_map_twistComplement [PathConnectedSpace N]
    (T : Knot.Tube (ringLink hκ (disjoint_carrier_twistedLink hκ hK n)))
    (x : (ringLink hκ hK).complement) :
    Surjective (FundamentalGroup.map (twistComplement hκ hK n) x) := by
  set L := ringLink hκ (disjoint_carrier_twistedLink hκ hK n)
  let a : (ringLink hκ hK).complement ≃ₜ L.complementOf Finset.univ :=
    (twistHomeomorph hκ hK n).trans (Homeomorph.setCongr (by rw [L.complementOf_univ]))
  let b : L.complementOf {0} ≃ₜ (twistedLink hκ hK n).complement := Homeomorph.setCongr (by
    ext y
    show y ∈ L.complementOf {0} ↔ y ∈ (twistedLink hκ hK n).complement
    rw [L.mem_complementOf, Knot.Link.mem_complement]
    simp [L])
  intro g
  obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective b
    (L.inclusionOf (Finset.subset_univ {0}) (a x))).2 g
  obtain ⟨g, rfl⟩ := T.map_inclusionOf_surjective (Finset.subset_univ {0}) (a x) g
  obtain ⟨g, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective a x).2 g
  refine ⟨g, ?_⟩
  induction g using Quotient.inductionOn with | _ l => rfl

end FurtherProofs.HaydenSundberg

end
