/-
The diagram whose circles are moved by a static twist.
-/
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Setup

/-!
# The lower diagram

Far down the twist of a diagram does not depend on the height.  The β-circles moved by it form with
the α-curves another diagram on the same surface, the lower diagram.  Its generators are the
generators of the diagram off the support of the twist.

## Main definitions

* `BorderedFloer.Isotopy.TwistedDiagram.lower`: the lower diagram.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.isGenerator_lower_iff`: its generators.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Isotopy

variable {k : ℕ} {Z : PointedMatchedCircle k}

namespace Twist

variable {H : AnalyticBorderedDiagram Z} (T : Twist H)

theorem injective (z : ℂ) : Function.Injective (T z) :=
  Function.LeftInverse.injective (T.inv_toFun z)

theorem bijective (z : ℂ) : Function.Bijective (T z) :=
  ⟨T.injective z, fun a => ⟨T.inv z a, T.toFun_inv z a⟩⟩

/-- A point that goes off the support is fixed. -/
theorem eq_of_apply_notMem {z : ℂ} {a : H.Surface} (h : T z a ∉ T.support) : T z a = a :=
  T.injective z (T.toFun_of_notMem z _ h)

/-- The points off the support of an image are those of the set. -/
theorem mem_image_iff {z : ℂ} {S : Set H.Surface} {a : H.Surface} (ha : a ∉ T.support) :
    a ∈ T z '' S ↔ a ∈ S := by
  refine ⟨?_, fun h => ⟨a, h, T.toFun_of_notMem z a ha⟩⟩
  rintro ⟨b, hb, rfl⟩
  rwa [T.eq_of_apply_notMem ha]

/-- A twist at one point of the plane as a diffeomorphism. -/
def diffeomorph (z : ℂ) : Diffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) H.Surface H.Surface ∞ where
  toFun := T z
  invFun := T.inv z
  left_inv := T.inv_toFun z
  right_inv := T.toFun_inv z
  contMDiff_toFun := T.contMDiff_apply z
  contMDiff_invFun := T.contMDiff_inv_apply z

/-- Off the support a moved circle has the velocity of the circle. -/
theorem velocity_moved {z : ℂ} {c : Circle → H.Surface} (hc : Continuous c) {t : Circle}
    (h : T z (c t) ∉ T.support) :
    HeegaardFloer.velocity (fun s => T z (c s)) t = HeegaardFloer.velocity c t := by
  have he : T z (c t) = c t := T.eq_of_apply_notMem h
  have hc' : Tendsto (fun θ : ℝ => c (t * Circle.exp θ)) (𝓝 0) (𝓝 (c t)) :=
    (by fun_prop : Continuous fun θ : ℝ => c (t * Circle.exp θ)).tendsto' 0 _ (by simp)
  simp only [HeegaardFloer.velocity, he]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [hc'.eventually (T.isClosed_support.isOpen_compl.mem_nhds (he ▸ h))] with θ hθ
  rw [T.toFun_of_notMem z _ hθ]

end Twist

namespace TwistedDiagram

variable (H : TwistedDiagram Z)

/-- The lower diagram. -/
@[reducible] def lower : AnalyticBorderedDiagram Z where
  Surface := H.Surface
  alphaCount := H.alphaCount
  genus_spec := H.genus_spec
  puncture := H.puncture
  endChart := H.endChart
  endChart_spec := H.endChart_spec
  angle := H.angle
  angle_spec := H.angle_spec
  beta j s := H.twist.bot 0 (H.beta j s)
  alpha := H.alpha
  arc := H.arc
  circle_spec := by
    refine ⟨fun j => ⟨(H.circle_spec.1 j).1.diffeomorph_comp (H.twist.bot.diffeomorph 0), ?_⟩,
      H.circle_spec.2.1, fun i j hij => ?_, H.circle_spec.2.2.2⟩
    · rw [disjoint_left]
      rintro _ ⟨s, rfl⟩ hs
      have hs' := H.twist.bot.eq_of_apply_notMem
        (disjoint_right.1 H.twist.bot.disjoint_support hs)
      exact disjoint_left.1 (H.circle_spec.1 j).2 ⟨s, rfl⟩ (hs' ▸ hs)
    · refine disjoint_left.2 ?_
      rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
      exact disjoint_left.1 (H.circle_spec.2.2.1 hij) ⟨s, rfl⟩
        ⟨t, H.twist.bot.injective 0 ht⟩
  arc_spec := H.arc_spec
  arc_rays := H.arc_rays
  transverse := by
    have hc : ∀ j, Continuous (H.beta j) := fun j => (H.circle_spec.1 j).1.isEmbedding.continuous
    refine ⟨fun i j s t hst => ?_, fun i j s t hst => ?_⟩
    · have hn := H.free_below _ (.inl (.inr (mem_iUnion.2 ⟨i, s, rfl⟩)))
        ⟨H.beta j t, mem_iUnion.2 ⟨j, t, rfl⟩, hst.symm⟩
      rw [hst] at hn
      rw [H.twist.bot.velocity_moved (z := 0) (hc j) hn]
      exact H.transverse.1 i j s t (hst.trans (H.twist.bot.eq_of_apply_notMem hn))
    · have hn := H.free_below _ (.inr (mem_iUnion.2 ⟨i, s, rfl⟩))
        ⟨H.beta j t, mem_iUnion.2 ⟨j, t, rfl⟩, hst.symm⟩
      rw [hst] at hn
      rw [H.twist.bot.velocity_moved (z := 0) (hc j) hn]
      exact H.transverse.2 i j s t (hst.trans (H.twist.bot.eq_of_apply_notMem hn))
  connected := by
    refine ⟨H.connected.1, ?_⟩
    have hp : H.twist.bot 0 H.puncture = H.puncture := H.twist.bot.toFun_of_notMem _ _
      (disjoint_right.1 H.twist.bot.disjoint_support H.endChart_spec.1)
    have he : ({H.puncture} ∪ ⋃ j, range fun s => H.twist.bot 0 (H.beta j s))ᶜ =
        H.twist.bot 0 '' ({H.puncture} ∪ ⋃ j, range (H.beta j))ᶜ := by
      rw [image_compl_eq (H.twist.bot.bijective 0), image_union, image_iUnion, image_singleton, hp]
      exact congrArg (fun s => ({H.puncture} ∪ s)ᶜ) (iUnion_congr fun j => range_comp _ _)
    rw [he]
    exact H.connected.2.image _ (H.twist.bot.diffeomorph 0).continuous.continuousOn

/-- The moved circles. -/
theorem range_beta_lower (j : Fin H.genus) :
    range (H.lower.beta j) = H.twist.bot 0 '' range (H.beta j) :=
  range_comp (H.twist.bot 0) (H.beta j)

/-- Their union. -/
theorem betaSet_lower : H.lower.betaSet = H.twist.bot 0 '' H.betaSet := by
  simp only [AnalyticBorderedDiagram.betaSet, image_iUnion]
  exact iUnion_congr H.range_beta_lower

variable {H}

/-- **The generators of the lower diagram** are those of the diagram off the support. -/
theorem isGenerator_lower_iff {x : Set H.Surface} :
    H.lower.IsGenerator x ↔ H.IsGenerator x ∧ Disjoint x H.twist.support := by
  have key : Disjoint x H.twist.support → (H.lower.IsGenerator x ↔ H.IsGenerator x) := by
    intro hx
    have hb : ∀ a ∈ x, (a ∈ H.lower.betaSet ↔ a ∈ H.betaSet) := fun a ha => by
      rw [betaSet_lower]
      exact H.twist.bot.mem_image_iff (disjoint_left.1 hx ha)
    refine and_congr ⟨fun hs a ha => ⟨(hs ha).1, (hb a ha).1 (hs ha).2⟩,
      fun hs a ha => ⟨(hs ha).1, (hb a ha).2 (hs ha).2⟩⟩ (and_congr_left' ?_)
    refine forall_congr' fun j => existsUnique_congr fun a => and_congr_right fun ha => ?_
    exact (Eq.to_iff (congrArg (a ∈ ·) (H.range_beta_lower j))).trans
      (H.twist.bot.mem_image_iff (disjoint_left.1 hx ha))
  refine ⟨fun hx => ?_, fun hx => (key hx.2).2 hx.1⟩
  have hd : Disjoint x H.twist.support := disjoint_left.2 fun a ha =>
    H.free_below a (hx.1 ha).1.1 (H.betaSet_lower ▸ (hx.1 ha).2)
  exact ⟨(key hd).1 hx, hd⟩

end TwistedDiagram

end BorderedFloer.Isotopy
