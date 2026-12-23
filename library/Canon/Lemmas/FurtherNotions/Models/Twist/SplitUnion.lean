/-
A split union ignores its framing if its two halves do.
-/
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink
import Canon.Lemmas.Lasagna.Twist.Base.SplitComponents
import Canon.Lemmas.Lasagna.Twist.Base.SplitDiagram
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.FurtherNotions.Models.Twist.ForwardRule
import Canon.Models.LasagnaBall.Radial
import Canon.Models.StatementNotions.Shapes.Compose

/-!
# Framings of split unions

The values of a split diagram span the homology of its output link, so by the forward rule this
link ignores its framing when the two input links do.  Two links in the caps `1/2 < x₀` and
`x₀ < -1/2` are, seen from the centres of the balls of a split diagram, two links in the open
hemispheres, so their union is the output of a split diagram.  Links in the open hemispheres are
pushed into the caps by a stretch of the sphere.

## Main results

* `Lasagna.Theory.HasUnlinkValues.ignoresFraming_of_isSplit`: output links of split diagrams.
* `Lasagna.Theory.HasUnlinkValues.ignoresFraming_of_caps`: links in the caps.
* `Lasagna.Theory.HasUnlinkValues.ignoresFraming_of_hemispheres`: links in the two hemispheres.
-/

open scoped Manifold ContDiff RealInnerProductSpace TensorProduct
open Metric Set Bundle

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A cylinder of radius `1/2` over every link. -/
private theorem exists_cylinder_half (L : SphereLink) :
    ∃ D : Diagram (fun _ : Unit => L) L,
      (∀ q ∈ closedBall (0 : E4) 1, (D.ball ()).toFun q = (1 / 2 : ℝ) • q) ∧
        D.surface.carrier = L.cone (1 / 2) := by
  obtain ⟨D, ⟨r, h0, -, hb, hc, -⟩, hball⟩ :=
    Diagram.exists_isRadial L (r := 1 / 2) (by norm_num) (by norm_num)
  have hmem : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ closedBall (0 : E4) 1 := by simp
  have h := congrArg (fun v : E4 => v 0) ((hb _ hmem).symm.trans (hball _ hmem))
  simp at h
  exact ⟨D, hball, by rw [hc, h, ← one_div]; rfl⟩

/-- A point of the cap on the side `b` is seen from that centre in the hemisphere of that side. -/
private theorem inSplitHemisphere_of_cap {b : Bool} {q p : E4} (hp : ‖q - splitCentre b‖⁻¹ •
      (q - splitCentre b) = p) (hq : if b then 1 / 2 < q 0 else q 0 < -(1 / 2)) :
    InSplitHemisphere b p := by
  have hne : q - splitCentre b ≠ 0 := fun e => by
    rw [sub_eq_zero.1 e] at hq
    cases b <;> simp [splitCentre] at hq
  rw [InSplitHemisphere, ← hp, real_inner_smul_right]
  refine mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) ?_
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_splitCentre]
  cases b <;> simp [splitCentre, EuclideanSpace.inner_single_left] at hq ⊢ <;> linarith

namespace Theory.HasUnlinkValues

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- **Split diagrams.**  The output link of a split diagram ignores its framing when the two input
links do. -/
theorem ignoresFraming_of_isSplit (hA : A.HasUnlinkValues) {L : Bool → SphereLink} {T : SphereLink}
    {E : Diagram L T} (hE : E.IsSplit) (hin : ∀ b, A.IgnoresFraming (L b)) :
    A.IgnoresFraming T := by
  intro C hC p x
  have key : ∀ z, A.totalMap C (A.totalEvaluate E z) = A.totalEvaluate E z := fun z => by
    induction z using DirectSum.induction_on with
    | zero => simp only [map_zero]
    | add z w hz hw => rw [map_add, map_add, hz, hw]
    | of d t =>
      induction t using PiTensorProduct.induction_on with
      | smul_tprod c v =>
        have h : A.totalEvaluate E (DirectSum.lof k _ (fun d => ⨂[k] b, A.space (L b) (d b)) d
            (c • PiTensorProduct.tprod k v)) =
            c • DirectSum.of (fun q => A.space T q) (E.surface.degree 2 d) (A.evaluate E d v) := by
          rw [map_smul, map_smul, totalEvaluate, DirectSum.toModule_lof, LinearMap.comp_apply,
            PiTensorProduct.lift.tprod]
          rfl
        rw [← DirectSum.lof_eq_of k, h, map_smul, totalMap_of,
          IgnoresFraming.evaluate_cylinder E hin hE.mem_connectedComponentIn hC]
      | add t u ht hu => rw [map_add, map_add, map_add, ht, hu]
  obtain ⟨z, hz⟩ := (hA.bijective_totalEvaluate hE).2 (DirectSum.of (fun q => A.space T q) p x)
  rw [← totalMap_of, ← hz, key]

/-- **Links in the two caps.**  The union of links in the caps `x₀ < -1/2` and `1/2 < x₀` ignores
its framing when they do. -/
theorem ignoresFraming_of_caps (hA : A.HasUnlinkValues) {K H U : SphereLink}
    (hK : ∀ x ∈ K.carrier, (x : E4) 0 < -(1 / 2)) (hH : ∀ x ∈ H.carrier, 1 / 2 < (x : E4) 0)
    (ht : U.tangents = K.tangents ∪ H.tangents) (hf : U.framing = K.framing ∪ H.framing)
    (hPK : A.IgnoresFraming K) (hPH : A.IgnoresFraming H) : A.IgnoresFraming U := by
  choose h hi hh using fun b => exists_centreShift (norm_lt_one_of_le_half (norm_splitCentre b).le)
  let P : Bool → SphereLink := fun b => bif b then H else K
  choose L hL using fun b => (P b).exists_isMappedTo (h b)
  choose D hball hcar using fun b => exists_cylinder_half (L b)
  have hemi : ∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p := fun b p hp => by
    rw [OrientedFramedLink.carrier_eq_image (hL b)] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    refine inSplitHemisphere_of_cap (hh b q).symm ?_
    cases b
    exacts [hK q hq, hH q hq]
  obtain ⟨E, hE⟩ := exists_isSplit_of_cylinders hh hL hemi D hball hcar (M := U)
    (ht.trans (union_comm _ _)) (hf.trans (union_comm _ _))
  refine hA.ignoresFraming_of_isSplit hE fun b => ?_
  cases b
  exacts [hPK.of_isMappedTo (hi false) (hL false), hPH.of_isMappedTo (hi true) (hL true)]

/-- **Split unions.**  The union of links in the hemispheres `x₀ < 0` and `0 < x₀` ignores its
framing when they do. -/
theorem ignoresFraming_of_hemispheres (hA : A.HasUnlinkValues) {K H U : SphereLink}
    (hK : ∀ x ∈ K.carrier, (x : E4) 0 < 0) (hH : ∀ x ∈ H.carrier, 0 < (x : E4) 0)
    (ht : U.tangents = K.tangents ∪ H.tangents) (hf : U.framing = K.framing ∪ H.framing)
    (hPK : A.IgnoresFraming K) (hPH : A.IgnoresFraming H) : A.IgnoresFraming U := by
  have hcompact : ∀ T : SphereLink, IsCompact T.carrier := fun T => by
    obtain ⟨n, ⟨e⟩⟩ := T.exists_homeomorph_carrier
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have hcont : Continuous fun x : sphere (0 : E4) 1 => |(x : E4) 0| := by fun_prop
  obtain ⟨δ, hδ, hle⟩ := ((hcompact K).union (hcompact H)).exists_forall_le' (a := (0 : ℝ))
    hcont.continuousOn fun x hx => by
      rcases hx with hx | hx
      exacts [abs_pos.2 (hK x hx).ne, abs_pos.2 (hH x hx).ne']
  obtain ⟨g, hg, hcap⟩ := exists_capPush hδ
  obtain ⟨K', hK'⟩ := K.exists_isMappedTo g
  obtain ⟨H', hH'⟩ := H.exists_isMappedTo g
  obtain ⟨U', hU'⟩ := U.exists_isMappedTo g
  refine (ignoresFraming_iff_of_isMappedTo hg hU').2
    (hA.ignoresFraming_of_caps (K := K') (H := H') (fun x hx => ?_) (fun x hx => ?_)
      ?_ ?_ (hPK.of_isMappedTo hg hK') (hPH.of_isMappedTo hg hH'))
  · rw [OrientedFramedLink.carrier_eq_image hK'] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hle y (Or.inl hy)
    rw [abs_of_neg (hK y hy)] at this
    exact (hcap y).2 (le_neg_of_le_neg this)
  · rw [OrientedFramedLink.carrier_eq_image hH'] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := hle y (Or.inr hy)
    rw [abs_of_pos (hH y hy)] at this
    exact (hcap y).1 this
  · rw [← hU'.1, ht, image_union, hK'.1, hH'.1]
  · rw [← hU'.2, hf, image_union, hK'.2, hH'.2]

end Theory.HasUnlinkValues

end Lasagna

end
