/-
Coloured framed links as ribbon graphs of space.
-/
import Canon.Bridge.Proofs.Export.CGP.SpaceUnion
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Bridge.Proofs.Surgery.VectorFramed
import Canon.Lemmas.Links2.Proofs.RibbonGraph.Picture
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic

/-!
# Coloured framed links as ribbon graphs of space

A framed link with coloured components is a ribbon graph without coupons.  For curves with a vector
field in the band this graph is `Canon.FramedLink.toRibbonGraph`; for curves with a field normal to
the band it is the union of the empty graph with the link, `Export.IsUnionWithLink`.  Both describe
the same ribbon graphs.

## Main definitions and results

* `Published2.Links.RibbonGraph.IsNormalTo`: the field of a framed link is normal to the bands of
  another one.
* `Published2.Links.RibbonGraph.hasPicture_union`: a union with a coloured framed link.
* `Published2.Links.RibbonGraph.hasPicture_toRibbonGraph_iff`: the coloured framed links.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.RibbonGraph

open Canon (CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPicture)
open RibbonGraphB (InManifold det3 sigma_tangent_ext)
open RibbonSkein.OtherBridge
open _root_.Skein (ofCoords3)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

/-- The field of `N` is **normal to the bands** of `L`: both links have the same curves, run by `N`
in the time `2π`, and at every point velocity, band vector and field vector are a positive frame. -/
structure IsNormalTo (L : Canon.FramedLink (𝓡 3) Space)
    (N : Knot.FramedLink Space L.numComponents) : Prop where
  apply_eq : ∀ i t, N.toFun i (2 * π * t) = L.curve i t
  isPositiveFrame : ∀ i t, IsPositiveFrame (o₃.toFun (L.curve i t)) (frame3 (x := L.curve i t)
    (deriv (N.toFun i) (2 * π * t) : Space) (L.band i t).2 (N.framing i (2 * π * t)))

/-- All of space as a chart of space. -/
private def spaceChart : SpaceChart o₃ where
  nhd := univ
  chart := ofCoords3
  isOpen_nhd := isOpen_univ
  contMDiffOn := (contMDiff_iff_contDiff.2 ofCoords3.contDiff).contMDiffOn
  injOn := RibbonGraphB.injective_ofCoords3.injOn
  preservesAt p _ := RibbonGraphB.preserves_ofCoords3 p

private theorem push_spaceChart (p a : ℝ × ℝ × ℝ) : spaceChart.push p a = ofCoords3 a := by
  show mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ofCoords3 p a = _
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

private theorem mem_image_spaceChart (x : Space) : x ∈ spaceChart.image :=
  ⟨Knot.coords3 x, mem_univ _, by simp [spaceChart]⟩

private theorem ofCoords3_pull (x v : Space) : ofCoords3 (spaceChart.pull x v) = v := by
  rw [← push_spaceChart (spaceChart.inv x), spaceChart.push_pull (mem_image_spaceChart x)]

/-- A frame stays positive when the first vector is multiplied by a positive number and the last
one by a positive number and moved along the first. -/
private theorem isPositiveFrame_combination {x u v n : Space}
    (h : IsPositiveFrame (o₃.toFun x) (frame3 (x := x) u v n)) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (c : ℝ) :
    IsPositiveFrame (o₃.toFun x) (frame3 (x := x) (a • u) v (b • n + c • u)) := by
  have hx := mem_image_spaceChart x
  rw [spaceChart.isPositiveFrame_iff hx] at h ⊢
  rw [map_add, map_smul, map_smul, map_smul, det3_smul_left_add]
  positivity

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {L : Canon.FramedLink (𝓡 3) Space} {N : Knot.FramedLink Space L.numComponents}
  {c : Fin L.numComponents → V}

/-- The velocity of a coloured framed link as a graph. -/
private theorem velocity_eq (i : Fin L.numComponents) (t : ℝ) :
    (L.toRibbonGraph (Coupon := CouponColour V) c).1.velocity (Sum.inl i) t =
      deriv (L.curve i) t := by
  rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, ← mfderivWithin_univ]
  rfl

/-- The velocities of the two links. -/
private theorem IsNormalTo.deriv_eq (h : IsNormalTo L N) (i : Fin L.numComponents) (t : ℝ) :
    deriv (L.curve i) t = (2 * π) • deriv (N.toFun i) (2 * π * t) := by
  rw [← Knot.Link.deriv_curve_comp_const_mul, funext (h.apply_eq i)]

private theorem combination_eq {F : Type*} [AddCommGroup F] [Module ℝ F] {n f v : F} {b w : ℝ}
    (h : n = b • f + w • v) (a c r : ℝ) :
    a • n + c • r • v = (a * b) • f + (a * w + c * r) • v := by
  subst h
  module

/-- **A union with a coloured framed link** has the ribbons and coupons of the graph and those of
the link. -/
theorem hasPicture_union (h : IsNormalTo L N) {T U : InManifold V o₃}
    {P : RibbonPicture V (CouponColour V) (𝓡 3) Space} (hT : HasPicture T P)
    (hU : Export.IsUnionWithLink T N c U) :
    HasPicture U (P.union (RibbonPicture.ofGraph (L.toRibbonGraph c).1)) := by
  have hπ : 0 < 2 * π := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hU.2.1, hT.coupons_eq]
    refine Set.ext fun w => exists_congr fun k => and_congr_left fun _ => ?_
    refine (or_iff_left ?_).symm
    rintro ⟨k, -⟩
    exact k.elim0
  · rw [hU.2.2]
    rintro z (hz | ⟨i, t, x, hx, y, hy, w, rfl⟩)
    · obtain ⟨d, hd, h'⟩ := hT.exists_ribbon z hz
      exact ⟨d, .inl hd, h'⟩
    · obtain ⟨s, rfl⟩ : ∃ s, 2 * π * s = t := ⟨t / (2 * π), mul_div_cancel₀ t hπ.ne'⟩
      refine ⟨_, .inr ⟨.inl i, s, mem_univ s, x / (2 * π), by positivity, rfl⟩, ?_, rfl, ?_⟩
      · refine Bundle.TotalSpace.ext (h.apply_eq i s).symm (heq_of_eq ?_)
        exact (congrArg ((x / (2 * π)) • ·) ((velocity_eq i s).trans (h.deriv_eq i s))).trans
          ((smul_smul _ _ _).trans (congrArg (· • _) (div_mul_cancel₀ x hπ.ne')))
      · exact isPositiveFrame_combination (h.isPositiveFrame i s) hx hy w
  · rintro d (hd | ⟨i | i, s, -, r, hr, rfl⟩)
    · obtain ⟨n, hn⟩ := hT.exists_strand d hd
      exact ⟨n, hU.2.2 ▸ .inl hn⟩
    · refine ⟨N.framing i (2 * π * s), hU.2.2 ▸ .inr ⟨i, 2 * π * s, r * (2 * π), by positivity, 1,
        one_pos, 0, ?_⟩⟩
      refine sigma_tangent_ext (h.apply_eq i s).symm (Prod.ext ?_ (Prod.ext ?_ rfl))
      · exact (congrArg (r • ·) ((velocity_eq i s).trans (h.deriv_eq i s))).trans
          (smul_smul _ _ _)
      · show N.framing i (2 * π * s) =
          (1 : ℝ) • N.framing i (2 * π * s) + (0 : ℝ) • deriv (N.toFun i) (2 * π * s)
        rw [one_smul, zero_smul, add_zero]
    · exact i.elim0

/-- **The coloured framed links.**  A ribbon graph of space has the picture of the framed link `L`
with the colours `c` exactly when it is the union of the empty graph with a framed link with these
colours whose field is normal to the bands of `L`. -/
theorem hasPicture_toRibbonGraph_iff {U : InManifold V o₃} :
    HasPicture U (RibbonPicture.ofGraph (L.toRibbonGraph c).1) ↔
      ∃ N, IsNormalTo L N ∧ Export.IsUnionWithLink (InManifold.void o₃) N c U := by
  constructor
  · intro hU
    have hP := hasPicture_ofGraph_iff.1 hU
    set G := L.toRibbonGraph (Coupon := CouponColour V) c
    have hi : G.1.image ⊆ spaceChart.image := fun x _ => mem_image_spaceChart x
    obtain ⟨K⟩ := exists_lift (φ := spaceChart) hi
    let ν : Fin L.numComponents → ℝ → ℝ × ℝ × ℝ := fun i => hP.normal spaceChart (Sum.inl i)
    have hpull : ∀ x a, spaceChart.pull x (ofCoords3 a) = a := fun x a =>
      RibbonGraphB.injective_ofCoords3 (ofCoords3_pull x _)
    have hν : ∀ i t, ∃ n : Space, (⟨L.curve i t, G.1.velocity (Sum.inl i) t, n, c i⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ U.strands ∧
        det3 (spaceChart.pull (L.curve i t) (G.1.velocity (Sum.inl i) t))
          (spaceChart.pull (L.curve i t) (L.band i t).2) (ν i t) = 1 ∧
        ∃ b > (0 : ℝ), ∃ w : ℝ, n = b • ofCoords3 (ν i t) + w • G.1.velocity (Sum.inl i) t := by
      intro i t
      obtain ⟨n, hn⟩ := hP.exists_normal (Sum.inl i) (mem_univ t)
      have hpos := hP.det3_pos hi K (Sum.inl i) (mem_univ t) one_pos (by rwa [one_smul])
      have he : ν i t = _ := hP.normal_eq (φ := spaceChart) (Sum.inl i) (mem_univ t) hn
      obtain ⟨b, hb, w, hw⟩ := RibbonGraphB.exists_combination_unitNormal hpos
      refine ⟨n, hn, he ▸ RibbonGraphB.det3_unitNormal hpos, b, hb, w, ?_⟩
      have := congrArg ofCoords3 hw
      rwa [map_add, map_smul, map_smul, ofCoords3_pull, ofCoords3_pull, ← he] at this
    have hper : ∀ i, Function.Periodic (ν i) 1 := fun i => hP.normal_periodic hi K i
    have hsm : ∀ i, ContDiff ℝ ∞ (ν i) := fun i =>
      contDiffOn_univ.1 (hP.contDiffOn_normal (φ := spaceChart) hi (Sum.inl i))
    let N : Knot.FramedLink Space L.numComponents :=
      { toLink := Knot.Link.ofPeriodOne (Canon.Skein.WritheForm.toSpatial L).toLink (Equiv.refl _)
        framing := fun i t => ofCoords3 (ν i ((2 * π)⁻¹ * t))
        contDiff_framing' := fun i =>
          ofCoords3.contDiff.comp ((hsm i).comp (contDiff_const.mul contDiff_id))
        periodic_framing' := fun i t => by
          simp only [mul_add, inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0), hper i _]
        not_tangent' := fun i t r h => by
          obtain ⟨-, -, h1, -⟩ := hν i ((2 * π)⁻¹ * t)
          have hd : deriv (fun t => L.curve i ((2 * π)⁻¹ * t)) t =
              (2 * π)⁻¹ • deriv (L.curve i) ((2 * π)⁻¹ * t) :=
            Knot.Link.deriv_curve_comp_const_mul _ _ _
          have h2 : ν i ((2 * π)⁻¹ * t) = (r * (2 * π)⁻¹) • spaceChart.pull
              (L.curve i ((2 * π)⁻¹ * t)) (deriv (L.curve i) ((2 * π)⁻¹ * t)) := by
            rw [← map_smul, mul_smul, ← hd, ← hpull (L.curve i ((2 * π)⁻¹ * t)) (ν i _)]
            exact congrArg _ h
          rw [velocity_eq, h2, RibbonGraphB.det3_smul_right, RibbonGraphB.det3_self_outer,
            mul_zero] at h1
          exact zero_ne_one h1 }
    have hf : ∀ i t, N.framing i (2 * π * t) = ofCoords3 (ν i t) := fun i t =>
      congrArg (fun s => ofCoords3 (ν i s)) (inv_mul_cancel_left₀ (by positivity) t)
    have hN : IsNormalTo L N := by
      refine ⟨fun i t => congrArg (L.curve i) (inv_mul_cancel_left₀ (by positivity) t),
        fun i t => (spaceChart.isPositiveFrame_iff (mem_image_spaceChart _) _ _ _).2 ?_⟩
      have ht : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
      have hd : deriv (N.toFun i) (2 * π * t) = (2 * π)⁻¹ • deriv (L.curve i) t := by
        conv_rhs => rw [← ht]
        exact Knot.Link.deriv_curve_comp_const_mul (L.curve i) (2 * π)⁻¹ (2 * π * t)
      obtain ⟨-, -, h1, -⟩ := hν i t
      have h2 := det3_smul_left_add (spaceChart.pull (L.curve i t) (deriv (L.curve i) t))
        (spaceChart.pull (L.curve i t) (L.band i t).2) (ν i t) (2 * π)⁻¹ 1 0
      rw [velocity_eq] at h1
      rw [hd, hf i t, hpull, map_smul]
      rw [one_smul, zero_smul, add_zero, h1] at h2
      rw [h2]
      positivity
    refine ⟨N, hN, fun i t => ?_, ?_, ?_⟩
    · rw [InManifold.void_support]
      exact notMem_empty _
    · rw [hP.coupons_eq]
      exact eq_empty_of_forall_notMem fun w ⟨k, _⟩ => k.elim0
    · have hπ : 0 < 2 * π := by positivity
      have hvel : ∀ i t (r : ℝ), (r • G.1.velocity (Sum.inl i) t : Space) =
          (r * (2 * π)) • deriv (N.toFun i) (2 * π * t) := fun i t r =>
        (congrArg (r • ·) ((velocity_eq i t).trans (hN.deriv_eq i t))).trans (smul_smul _ _ _)
      refine (Set.ext fun z => ⟨fun hz => ?_, ?_⟩).trans (empty_union _).symm
      · obtain ⟨i | i, t, -, r, hr, hx, hτ, hX, -⟩ := hP.exists_strand z hz
        · obtain ⟨n₀, hn₀, -, b₀, hb₀, w₀, hw₀⟩ := hν i t
          obtain ⟨x, τ, n, X⟩ := z
          simp only at hx hτ hX
          subst hx hτ hX
          obtain ⟨b, hb, w, hw⟩ := exists_framing_eq (U.smul_tangent_mem_strands hn₀ hr) hz
          refine ⟨i, 2 * π * t, r * (2 * π), by positivity, b * b₀, mul_pos hb hb₀,
            (b * w₀ + w * r) * (2 * π), sigma_tangent_ext (hN.apply_eq i t).symm
              (Prod.ext (hvel i t r) (Prod.ext ?_ rfl))⟩
          exact (hw.trans (combination_eq hw₀ b w r)).trans (congrArg₂ (fun u v : Space => u + v)
            (congrArg ((b * b₀) • ·) (hf i t).symm) (hvel i t _))
        · exact i.elim0
      · rintro ⟨i, t, x, hx, y, hy, w, rfl⟩
        obtain ⟨s, rfl⟩ : ∃ s, 2 * π * s = t := ⟨t / (2 * π), mul_div_cancel₀ t hπ.ne'⟩
        obtain ⟨n₀, hn₀, -, b₀, hb₀, w₀, hw₀⟩ := hν i s
        have h := U.smul_tangent_mem_strands (U.add_framing_mem_strands hn₀ (div_pos hy hb₀)
          (w / (2 * π) - y / b₀ * w₀)) (div_pos hx hπ)
        refine Eq.mp (congrArg (· ∈ U.strands) ?_) h
        refine sigma_tangent_ext (hN.apply_eq i s).symm (Prod.ext ?_ (Prod.ext ?_ rfl))
        · exact (hvel i s _).trans (congrArg (· • _) (div_mul_cancel₀ x hπ.ne'))
        · have e := combination_eq hw₀ (y / b₀) (w / (2 * π) - y / b₀ * w₀) 1
          rw [one_smul, div_mul_cancel₀ _ hb₀.ne', mul_one, add_sub_cancel] at e
          exact e.trans (congrArg₂ (fun u v : Space => u + v) (congrArg (y • ·) (hf i s).symm)
            ((hvel i s _).trans (congrArg (· • _) (div_mul_cancel₀ w hπ.ne'))))
  · rintro ⟨N, hN, hU⟩
    have h0 : HasPicture (InManifold.void o₃ : InManifold V o₃) (∅, ∅) := by
      refine ⟨Eq.symm (eq_empty_of_forall_notMem ?_), fun z hz => hz.elim, fun d hd => hd.elim⟩
      rintro w ⟨k, hk, -⟩
      exact hk
    have h := hasPicture_union hN h0 hU
    rwa [RibbonPicture.union, empty_union, empty_union] at h

end Published2.Links.RibbonGraph

end
