/-
The twisted product of genus two, with a framed neck on the covering of its bundle.
-/
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.LabelCircle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.RotationProduct
import Canon.Lemmas.FurtherProofs.PropertyP.End.OrientedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.PushedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SewnTori

/-!
# A framed neck over the twisted product of genus two

The product of the circle and a closed surface of genus two has two maps to the circle, which come
from the circle and from a label of the surface.  The bundle is dual to the curve on which both are
`1`, and the covering on which both have square roots is a framed neck.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFramedNeck_of_isTorusLabel`: the neck.
* `FurtherProofs.InstantonKnot.Marked.exists_isTwistedProduct_isFramedNeck`: the product.
-/

open scoped ContDiff Manifold Topology
open Set Function Real Filter
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The framed neck** over the product of the circle and a double torus: the functions are the
coordinate of the circle and a label of the surface, up to sign. -/
theorem exists_isFramedNeck_of_isTorusLabel {R Y : Type} [TopologicalSpace R]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R] [IsManifold (𝓡 2) ∞ R] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {up low : ℂ → R}
    {α : Fin 2 → R → Circle} (h : IsDoubleTorus (𝓡 2) up low) (hα : IsTorusLabel (𝓡 2) up low α)
    (Ψ : (Circle × R) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 2), 𝓡 3⟯ Y) {a : RootData (Fin 2) Y}
    (ha : ∀ i z, a.toFun i (Ψ z) = -(![z.1, α 1 z.2] i : Circle)) :
    ∃ (f : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (d d' : Fin 3 → Fin 2 → ℤˣ)
      (p q : ℝ × ℂ → a.Cover), IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ ∧
      IsFramedNeck (𝓡 3) (a.liftFrame f) pairTwist d d' p q ∧
      (∀ x ∈ sheet, a.toFun 0 (a.proj (p x)) = Circle.exp (2 * π * x.1)) ∧
      ∀ x : ℝ × ℂ, x.2 ∈ widePlane → a.toFun 1 (a.proj (p x)) = -1 := by
  let b : RootData (Fin 2) (Circle × R) := ⟨fun i z => a.toFun i (Ψ z),
    fun i => (a.continuous_toFun i).comp Ψ.continuous, fun _ _ => a.ne_zero _ _⟩
  have hb (i : Fin 2) (z : Circle × R) :
      a.toFun i (Ψ z) = (1 : Fin 2 → Circle × R → ℂ) i z ^ 2 * b.toFun i z := by simp [b]
  have hσ : ContMDiff (𝓡 2) (𝓡 1) ∞ fun _ : R => (-1 : Circle) := contMDiff_const
  obtain ⟨β, hβ⟩ := h.exists_isTorusAngle (γ := fun z => turns z.im)
    (contDiff_turns.comp Complex.imCLM.contDiff) (hα.apply_low 1) (hα.apply_up 1)
    (fun z _ n => turns_add_int z.im n) fun w hw hw' => turns_ringInversion hw hw' 1
  obtain ⟨p, q, hN, hp, -⟩ := h.exists_isGenusTwoNeck hσ (a := b) (m := ![1, 0]) (k := ![0, 1])
    (S := fun i _ => ![1, Complex.I] i) (fun _ => continuous_const)
    (fun i ζ x => (ha i _).trans (by fin_cases i <;> simp)) hβ
  obtain ⟨f, hf, hfp⟩ := h.exists_frame hσ
  have h0 : pairTwist 1 = 1 := by simp [pairTwist]
  have h1 : IsFramedNeck ((𝓡 1).prod (𝓡 2)) (b.liftFrame f) pairTwist _ _ p q :=
    ⟨hN, ⟨.inl h0, .inl h0, .inl h0, by simp [pairTwist, unitJ_mul_unitI]⟩, b.isTwist _,
      fun i x hx => (RootData.liftFrame_eq_mfderiv hN.isSheet_up hp (widePlane_subset hx)
        (hfp i x hx)).symm⟩
  have h2 (i : Fin 2) {x : ℝ × ℂ} (hx : x ∈ sheet) :
      a.toFun i (Ψ (b.proj (p x))) = -(![-Circle.exp (2 * π * x.1), α 1 (up x.2)] i : Circle) := by
    rw [ha, hp x hx, productSheet, mul_neg_one]
  refine ⟨_, _, _, _, _, Manifold.isLocalFrameOn_pushFrame Ψ hf, h1.pushFrame Ψ hb,
    fun x hx => (h2 0 hx).trans (by simp), fun x hx => (h2 1 (widePlane_subset hx)).trans ?_⟩
  simp [hα.apply_up 1 _ hx]

/-- **The twisted product of genus two**, with a framed neck on the covering of its bundle. -/
theorem Marked.exists_isTwistedProduct_isFramedNeck :
    ∃ (A : Marked) (e : OrientedFrame A.orientation) (a : RootData (Fin 2) A.Y)
      (d d' : Fin 3 → Fin 2 → ℤˣ) (up low : ℝ × ℂ → a.Cover), A.IsTwistedProduct 2 ∧
      (∀ k, IsCircleMap (a.toFun k)) ∧ A.curve = {m | ∀ k, a.toFun k m = 1} ∧
      (∀ m ∈ A.curve, ∃ s : (Fin 2 → ℝ) → A.Y, s 0 = m ∧ ∀ᶠ v in 𝓝 0, ContinuousAt s v ∧
        ∀ k, a.toFun k (s v) = Circle.exp (2 * π * v k)) ∧
      IsFramedNeck (𝓡 3) (a.liftFrame e.toFun) pairTwist d d' up low ∧
      (∀ x ∈ sheet, a.toFun 0 (a.proj (up x)) = Circle.exp (2 * π * x.1)) ∧
      ∀ x : ℝ × ℂ, x.2 ∈ widePlane → a.toFun 1 (a.proj (up x)) = -1 := by
  obtain ⟨R, _, _, _, ⟨Φ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, ℂ)
    Complex.finrank_real_complex ∞ SewnTori
  have hR : Surface.IsOfType R 2 0 0 := isOfType_sewnTori.of_homeomorph Φ.toHomeomorph
  have : T2Space R := Φ.toHomeomorph.t2Space
  have : CompactSpace R := Φ.toHomeomorph.compactSpace
  have := hR.connectedSpace
  have h := isDoubleTorus_sewnTori.comp_diffeomorph Φ
  obtain ⟨α, hα⟩ := h.exists_isTorusLabel
  obtain ⟨f, c, hf, hc, hfc, ⟨x, hx, hfx⟩, hcon, hreg, hct, -⟩ :=
    exists_map_with_section h.isHoledTorus_low.swap
  obtain ⟨Y, _, _, _, ⟨Ψ⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace ((𝓡 1).prod (𝓡 2))
    (n := 3) (by simp) ∞ (Circle × R)
  have : T2Space Y := Ψ.toHomeomorph.t2Space
  have : CompactSpace Y := Ψ.toHomeomorph.compactSpace
  have : ConnectedSpace Y := Ψ.surjective.connectedSpace Ψ.continuous
  have h1 := isTwistedRotation_of_diffeomorph hR Ψ hf hc hfc hx
    (hfx.trans_ne neg_one_ne_one_circle) hcon hreg
  -- the functions
  have hi : ∀ k, ContMDiff (𝓡 3) (𝓡 1) ∞ fun y => ![(Ψ.symm y).1, α 1 (Ψ.symm y).2] k :=
    Fin.forall_fin_two.2 ⟨contMDiff_fst.comp Ψ.symm.contMDiff,
      (hα.contMDiff 1).comp (contMDiff_snd.comp Ψ.symm.contMDiff)⟩
  have ha (k : Fin 2) : IsCircleMap fun y : Y => -(![(Ψ.symm y).1, α 1 (Ψ.symm y).2] k : ℂ) :=
    ⟨(Manifold.contMDiff_circle_coe.comp (hi k)).neg, fun y => by rw [norm_neg, Circle.norm_coe]⟩
  let a : RootData (Fin 2) Y := ⟨fun k y => -(![(Ψ.symm y).1, α 1 (Ψ.symm y).2] k : ℂ),
    fun k => (ha k).contMDiff.continuous, fun _ _ => neg_ne_zero.2 (Circle.coe_ne_zero _)⟩
  obtain ⟨_, d, d', up, low, he, hN, h2, h3⟩ :=
    exists_isFramedNeck_of_isTorusLabel h hα Ψ (a := a) fun i z => by simp [a]
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  -- the curve
  have hc1 (t : ℝ) : c (Circle.exp (2 * π * (t + 1 / 2))) = (Φ ∘ lowerTorus) ⟨t, 1 / 2⟩ := by
    rw [hct, add_sub_cancel_right]
  have hc2 : range c = {x | α 1 x = -1} := by
    rw [hα.setOf_eq_neg_one h]
    refine Subset.antisymm (range_subset_iff.2 fun ζ => ?_) (range_subset_iff.2 fun t => ⟨_, hc1 t⟩)
    obtain ⟨t, rfl⟩ := exp_two_pi_mul_surjective ζ
    exact ⟨t - 1 / 2, by simp only [← hc1, sub_add_cancel]⟩
  refine ⟨h1.isOddSurface_div.marked o, e, a, d, d', up, low, h1.isTwistedProduct_div o, ha,
    Subset.antisymm (range_subset_iff.2 fun ζ => ?_) fun y hy => ?_, ?_, hN, h2, h3⟩
  · have h4 : α 1 (c ζ) = -1 := hc2.subset ⟨ζ, rfl⟩
    exact Fin.forall_fin_two.2 ⟨by simp [a], by simp [a, h4]⟩
  · have h4 : (Ψ.symm y).1 = -1 := Circle.ext (by simpa [a, neg_eq_iff_eq_neg] using hy 0)
    obtain ⟨ζ, h5⟩ : (Ψ.symm y).2 ∈ range c :=
      hc2.superset (Circle.ext (by simpa [a, neg_eq_iff_eq_neg] using hy 1))
    exact ⟨ζ, Ψ.symm.injective (by simp [← h4, h5])⟩
  · rintro _ ⟨ζ, rfl⟩
    obtain ⟨t, ht⟩ := (hc2.trans (hα.setOf_eq_neg_one h)).subset ⟨ζ, rfl⟩
    obtain ⟨s, hs, hs'⟩ := hα.exists_section h t
    refine ⟨fun v => Ψ (-1 * Circle.exp (2 * π * v 0), s (v 1)),
      congrArg Ψ (Prod.ext (by simp) (hs.trans ht)), ?_⟩
    filter_upwards [((continuous_apply 1).tendsto' (0 : Fin 2 → ℝ) 0 rfl).eventually hs'] with v hv
    have h4 : Continuous fun v : Fin 2 → ℝ => -1 * Circle.exp (2 * π * v 0) :=
      continuous_const.mul (Circle.exp.continuous.comp (by fun_prop))
    exact ⟨Ψ.continuous.continuousAt.comp (h4.continuousAt.prodMk
      (hv.1.comp (f := fun v : Fin 2 → ℝ => v 1) (continuous_apply 1).continuousAt)),
      Fin.forall_fin_two.2 ⟨by simp [a], by simp [a, hv.2]⟩⟩

end FurtherProofs.InstantonKnot
