/-
Drawings with free ends and ribbon graphs in bordisms.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading

/-!
# Drawings with free ends and ribbon graphs in bordisms

A ribbon graph in a bordism of decorated surfaces, `CGP.CobordismGraph`, is a drawing in the cube
with an embedding of its inner part, which near the faces is a product with the collars over the
marked points.  `RibbonGraphB.Diagram.Realisation.ended` puts a drawing in normal form, moves it by
an embedding and lets each free end run along a given framed curve.  If these curves are the
segments of the collars over the marked points, the outcome is the ribbon graph of the bordism, for
every ribbon graph whose embedding is given and every normal form of its drawing.

## Main results

* `Published2.Links.EndedGraph.image_ended`: both have the same points.
* `Published2.Links.EndedGraph.isFollowedBy_ended`: both have the same ribbons and coupons.
* `Published2.Links.EndedGraph.exists_ended`: every ribbon graph with an embedding arises.
-/

open scoped Manifold ContDiff Topology
open BordismB CGP RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set

noncomputable section

namespace Published2.Links.EndedGraph

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo] {S S' : DecoratedSurface r}
  {W : BordismB S.surface S'.surface} (T : CobordismGraph (S := S) (S' := S') W)
  (h : T.nhd.Nonempty) (R : T.diagram.Realisation)
  (F : ∀ b, T.diagram.graph.IsFree b →
    T.diagram.EndFlow (Canon.collarModel 2) (T.otherChart h) T.nhd b)
  (hF : ∀ b hb, (F b hb).flow = CobordismGraph.markFlow W (T.endEquiv ⟨b, hb⟩))
  (hout : ∀ b hb, ((F b hb).flow 0).proj ∉ T.otherChart h '' T.nhd)
  (hinj : ∀ b hb b' hb', ((F b hb).flow 0).proj = ((F b' hb').flow 0).proj → b = b')

include hF in
/-- **The points.**  The drawing of a ribbon graph of a bordism, in normal form and with its free
ends on the collars over the marked points, has the points of the ribbon graph. -/
theorem image_ended :
    (R.ended (weightLabelling T.diagram.colouring) T.endIndex F (T.isEmbeddingOn_comp h)
      T.support_subset_nhd hout hinj).image = W.toOtherDiffeomorph '' T.support :=
  (T.isOtherGraph_ended h R F hF hout hinj).image_eq

omit [r.AtLeastTwo] in
/-- The differential of the embedding into the copy of the bordism. -/
private theorem mfderiv_otherChart {p : ℝ × ℝ × ℝ} (hp : p ∈ T.nhd) (v : ℝ × ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Canon.collarModel 2) (T.otherChart h) p v :
      EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      mfderiv (𝓡∂ (2 + 1)) (Canon.collarModel 2) W.toOtherDiffeomorph (T.chart h p)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) p v) :=
  DFunLike.congr_fun (mfderiv_comp p (W.toOtherDiffeomorph.mdifferentiable (by simp) _)
    (((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
      (by simp))) v

include hF in
/-- **The ribbons and the coupons.**  Off the free ends the framed curves of the drawing in normal
form are the ribbons of the ribbon graph of the bordism, with their colours and directions and with
bands on the side of the drawn normals, and the squares are its coupons, up to parametrisation,
with their colours. -/
theorem isFollowedBy_ended :
    T.IsFollowedBy (R.ended (weightLabelling T.diagram.colouring) T.endIndex F
      (T.isEmbeddingOn_comp h) T.support_subset_nhd hout hinj) W.toOtherDiffeomorph where
  strand e t ht := by
    obtain ⟨_, ρ, σ, hcol, -, -, hσ⟩ := (T.isOtherGraph_ended h R F hF hout hinj).exists_ribbon e
    refine (hσ t ht).imp_right fun ⟨_, hs, hcube, hN, hc, ⟨k, hk, hv⟩, w, hw, hb⟩ =>
      ⟨_, T.mem_figure_fst h ρ hs hcube, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h)
        (T.diagram.strand ρ (σ t)) w, k, hk, hc, hcol,
        hv.trans (congrArg (k • ·) (mfderiv_otherChart T h hN _)),
        hb.trans (mfderiv_otherChart T h hN _), T.chart h, _, _, _, _, rfl,
        ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hN)).mdifferentiableAt
          (by simp), T.preservesAt_chart h _ hN, rfl, rfl, rfl, hw⟩
  strand_surj z hz := by
    rw [T.figure_fst, mem_iUnion] at hz
    obtain ⟨_, z₀, ⟨⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, hcube⟩, rfl⟩ := hz
    obtain ⟨e, -, he⟩ := (T.isOtherGraph_ended h R F hF hout hinj).exists_strand h ρ s hs hcube
    exact ⟨e, he⟩
  coupon c := by
    have hsq : Icc (0 : ℝ × ℝ) 1 = unitSquare := Icc_prod_eq 0 1
    have hg := R.isSquareShear.contDiff c
    refine ⟨(T.chart h ∘ unitSquare.domRestrict (T.diagram.plaque c),
        CategoryTheory.Arrow.mk (T.diagram.colouring.coupon c)),
      by rw [T.figure_snd]; exact mem_iUnion.2 ⟨h, c, rfl⟩,
      ⟨shear (R.g c), ⟨contDiff_shear hg, hsq ▸ bijOn_shear hg (R.isSquareShear.side c)
        (R.isSquareShear.pos c), fun q _ => rfl, ?_, fun q hq => ?_⟩, fun q hq _ =>
        R.endedCoupon_eq (T.isEmbeddingOn_comp h) T.support_subset_nhd c (hsq ▸ hq)⟩,
      T.diagram.graph.baseEnds T.diagram.colouring.ribbon c false,
      T.diagram.graph.baseEnds T.diagram.colouring.ribbon c true,
      T.diagram.graph.baseColour_eq _ _ _, T.diagram.graph.baseColour_eq _ _ _, rfl⟩
    · rintro ⟨u, v⟩ - (rfl | rfl)
      · exact Prod.ext (R.isSquareShear.side c v).1 rfl
      · exact Prod.ext (R.isSquareShear.side c v).2 rfl
    · rw [fderiv_shear_apply hg]
      exact R.isSquareShear.pos c q (hsq ▸ hq)
  coupon_surj w hw := by
    rw [T.figure_snd, mem_iUnion] at hw
    obtain ⟨_, c, rfl⟩ := hw
    refine ⟨c, ?_⟩
    rw [show Icc (0 : ℝ × ℝ) 1 = unitSquare from Icc_prod_eq 0 1, range_comp (T.chart h),
      Set.range_domRestrict, image_image]
    refine (image_congr fun q hq =>
      R.endedCoupon_eq (T.isEmbeddingOn_comp h) T.support_subset_nhd c hq).trans ?_
    conv_rhs => rw [← (bijOn_shear (R.isSquareShear.contDiff c) (R.isSquareShear.side c)
      (R.isSquareShear.pos c)).image_eq]
    simp only [image_image]
    rfl

/-- **Every ribbon graph of a bordism whose embedding is given is a drawing with free ends** in the
sense of the proofs: its drawing has a normal form, and the free ends run along the collars. -/
theorem exists_ended (h : T.nhd.Nonempty) : ∃ (R : T.diagram.Realisation)
    (F : ∀ b, T.diagram.graph.IsFree b →
      T.diagram.EndFlow (Canon.collarModel 2) (T.otherChart h) T.nhd b) (hout : _) (hinj : _),
    (R.ended (weightLabelling T.diagram.colouring) T.endIndex F (T.isEmbeddingOn_comp h)
      T.support_subset_nhd hout hinj).image = W.toOtherDiffeomorph '' T.support ∧
    T.IsFollowedBy (R.ended (weightLabelling T.diagram.colouring) T.endIndex F
      (T.isEmbeddingOn_comp h) T.support_subset_nhd hout hinj) W.toOtherDiffeomorph := by
  obtain ⟨R⟩ := T.diagram.exists_realisation
  choose F hF using T.exists_endFlow h
  have hout : ∀ b hb, ((F b hb).flow 0).proj ∉ T.otherChart h '' T.nhd := fun b hb => by
    rw [hF b hb]
    exact (T.markFlow_proj_zero h _).1
  have hinj : ∀ b hb b' hb', ((F b hb).flow 0).proj = ((F b' hb').flow 0).proj → b = b' :=
    fun b hb b' hb' e => by
      rw [hF b hb, hF b' hb'] at e
      exact congrArg Subtype.val (T.endEquiv.injective ((T.markFlow_proj_zero h _).2 _ e))
  exact ⟨R, F, hout, hinj, image_ended T h R F hF hout hinj,
    isFollowedBy_ended T h R F hF hout hinj⟩

end Published2.Links.EndedGraph
