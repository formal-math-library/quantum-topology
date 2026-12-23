/-
Metrics and fields on the bifold of a twisted link that are flat near two tori.
-/
import Canon.Lemmas.FurtherProofs.Excision.CutBoxes
import Canon.Lemmas.FurtherProofs.Excision.Matched
import Canon.Lemmas.FurtherProofs.Excision.ShapeMetric

/-!
# Flat shapes

Functions that make a metric on the bifold of a twisted link, with a field without zeros, give a
field of length one.  If the metric and the field are standard in the collars of two tori, this
field is flat near the tori.  Functions and fields on the two sides of an excision that the
identification of the complements carries into each other give metrics and fields that it carries
into each other.

## Main definitions

* `FarTopology.Excision.FlatShape`: the functions and the field.
* `FarTopology.Excision.FlatShape.unitField`: the field of length one.

## Main results

* `FarTopology.Excision.FlatShape.isFlatNear`, `FarTopology.Excision.FlatShape.isCovered`.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.TwistedLinkAtlas

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink} {ι : Type} [Fintype ι]

/-- A shape of metric and a field on a twisted link that are flat near two tori. -/
structure FlatShape (X : TwistedLink) (c : Fin 2 → TorusLine → X.Y) (f g : X.Y → ℝ) (ι : Type)
    [Fintype ι] extends MetricShape X.link f g ι where
  /-- The boxes cover. -/
  covered : ∀ p, ∃ i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link,
    ∃ x ∈ boxDomain i, boxChart i x = p
  /-- The field. -/
  field : (y : X.Y) → TangentSpace (𝓡 3) y
  /-- It is smooth. -/
  smooth_field : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, field y⟩ : TangentBundle (𝓡 3) X.Y)
  /-- It has no zeros. -/
  field_ne_zero : ∀ y, field y ≠ 0
  /-- Near the link it kills the two functions. -/
  tangent : ∀ p ∈ X.link, ∀ᶠ y in 𝓝 p,
    mfderiv (𝓡 3) 𝓘(ℝ) f y (field y) = 0 ∧ mfderiv (𝓡 3) 𝓘(ℝ) g y (field y) = 0
  /-- The weight vanishes near the tori. -/
  weight_collar : ∀ k q, |q 2| ≤ 1 → weight (c k (torusCoord q)) = 0
  /-- The metric is flat there. -/
  length_collar : ∀ k q, |q 2| ≤ 1 → ∀ w,
    ∑ a, fderiv ℝ (toFun a ∘ c k ∘ torusCoord) q w ^ 2 = ‖w‖ ^ 2
  /-- The field is the direction of the height there. -/
  field_collar : ∀ k q, |q 2| ≤ 1 → field (c k (torusCoord q)) =
    mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q (EuclideanSpace.single 2 (1 : ℝ))

section Unit

variable {c : Fin 2 → TorusLine → X.Y} {f g : X.Y → ℝ} (S : FlatShape X c f g ι)

/-- The field of length one. -/
def FlatShape.unitField : OrbifoldField (S.metric S.covered) :=
  normalisedField (A := linkAtlas S.covered) (S.metric S.covered) (boxField S.field)
    (fun i => contDiffOn_boxField i S.smooth_left S.smooth_right S.smooth_field S.tangent)
    (fun i _ hx => boxField_ne_zero i S.field_ne_zero hx)
    (fun _ _ _ _ h _ hr => fderiv_lift_boxField S.smooth_left S.smooth_right S.smooth_field
      S.tangent S.covered h hr)

theorem FlatShape.unitField_toFun
    (i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link) (x : Coord 3) :
    S.unitField.toFun i x = (√(∑ μ, ∑ ν, S.gram i x μ ν * boxField S.field i x μ *
      boxField S.field i x ν))⁻¹ • boxField S.field i x :=
  rfl

/-- The field is flat near the tori. -/
theorem FlatShape.isFlatNear {F : Finset (Circle × Circle)} (hc : IsCollarPair X F c) :
    IsFlatNear c S.unitField := by
  intro (i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link) x
    (hx : x ∈ boxDomain i) k q hq (hxq : boxChart i x = c k (torusCoord q))
  have hfree : IsFree (boxAxes i) x := by
    by_contra h
    have := (boxChart_mem_iff i hx).2 h
    rw [hxq] at this
    exact disjoint_left.1 (hc.1 k).2.2.2.1 ⟨_, rfl⟩ this
  have hlen : ∀ v w : Coord 3, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (boxChart i) x v =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q w →
      ∑ μ, ∑ ν, S.gram i x μ ν * v μ * v ν = ‖w‖ ^ 2 := by
    intro v w hvw
    have hd : ∀ a, fderiv ℝ (S.toFun a ∘ boxChart i) x v =
        fderiv ℝ (S.toFun a ∘ c k ∘ torusCoord) q w := fun a => by
      have h1 := mfderiv_comp (g := S.toFun a) (f := c k ∘ torusCoord) q
        ((S.smooth a).mdifferentiableAt (by simp))
        (((hc.1 k).2.1.comp isLocalDiffeomorph_torusCoord.contMDiff).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h1
      rw [fderiv_comp_boxChart (S.smooth a) i hx, hvw, h1]
      exact congrArg (fun y => (mfderiv (𝓡 3) 𝓘(ℝ) (S.toFun a) y : Coord 3 →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q w)) hxq
    have hG : S.gram i x = (diffRows (fun a => S.toFun a ∘ boxChart i) x)ᵀ *
        diffRows (fun a => S.toFun a ∘ boxChart i) x := by
      rw [MetricShape.gram, hxq, S.weight_collar k q hq, zero_smul, add_zero]
    rw [hG, sum_gram_eq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      diffRows_mulVec, ← S.length_collar k q hq w]
    exact Finset.sum_congr rfl fun a _ => (by rw [hd, sq] : fderiv ℝ _ x v * fderiv ℝ _ x v = _)
  refine ⟨hlen, ?_⟩
  have hfield : mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (boxChart i) x (boxField S.field i x) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q (EuclideanSpace.single 2 (1 : ℝ)) := by
    refine (mfderiv_boxChart_boxField (V := S.field) i hx hfree).trans ?_
    rw [hxq]
    exact S.field_collar k q hq
  have hunit : S.unitField.toFun i x = boxField S.field i x := by
    rw [S.unitField_toFun i x, hlen _ _ hfield]
    simp
  exact (congrArg (mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (boxChart i) x) hunit).trans hfield

end Unit

/-- Shapes and fields that the identification of the complements carries into each other give
fields that are covered. -/
theorem FlatShape.isCovered (D : TorusExcision X X') {f g : X.Y → ℝ} {f' g' : X'.Y → ℝ}
    (S : FlatShape X D.collar f g ι) (S' : FlatShape X' D.collar' f' g' ι)
    (h : ∀ y ∉ D.tori, S.AgreeAt S'.toMetricShape y (D.cut y))
    (hV : ∀ y ∉ D.tori, mfderiv (𝓡 3) (𝓡 3) D.cut y (S.field y) = S'.field (D.cut y)) :
    IsCovered D.cut D.tori S.unitField S'.unitField := by
  intro (i : LinkBox X.orientation X.link f g ⊕ FreeBox X.orientation X.link)
    (j : LinkBox X'.orientation X'.link f' g' ⊕ FreeBox X'.orientation X'.link) x
    (hx : x ∈ boxDomain i) x' (hx' : x' ∈ boxDomain j) (hT : boxChart i x ∉ D.tori)
    (he : boxChart j x' = D.cut (boxChart i x))
  obtain ⟨U, ψ, hU, hxU, hUi, hψx, hψ, hψs, hψe⟩ := D.exists_cutLift S.covered
    (fun y hy => (h y hy).left) (fun y hy => (h y hy).right) i j hx hx' hT he
  have hagree : ∀ r ∈ U, S.AgreeAt S'.toMetricShape (boxChart i r) (boxChart j (ψ r)) :=
    fun r hr => by
      rw [(hψe r hr).2]
      exact h _ (hψe r hr).1
  have hiso := fun r hr =>
    S.transpose_mul_gram_mul S'.toMetricShape hU hUi hψ hψs hagree (r := r) hr
  refine ⟨U, ψ, hU, hxU, hUi, hψx, hψ, hψs, fun r hr => ⟨(hψe r hr).2, hiso r hr, ?_⟩⟩
  have hbox : fderiv ℝ ψ r (boxField S.field i r) = boxField S'.field j (ψ r) :=
    fderiv_boxField_of_over
      (contDiffOn_boxField i S.smooth_left S.smooth_right S.smooth_field S.tangent)
      (contDiffOn_boxField j S'.smooth_left S'.smooth_right S'.smooth_field S'.tangent) hU hUi hψ
      hψs (fun q hq => (hψe q hq).2) (fun q hq => (D.cut_mem_link_iff (hψe q hq).1).1)
      (fun q hq => (D.contMDiffOn_cut.mdifferentiableOn (by simp)).mdifferentiableAt
        ((isClosed_tori D).isOpen_compl.mem_nhds (hψe q hq).1)) (fun q hq => hV _ (hψe q hq).1) hr
  have hlen := sum_gram_fderiv (hiso r hr) (boxField S.field i r)
  rw [hbox] at hlen
  have h1 := S.unitField_toFun i r
  have h2 := S'.unitField_toFun j (ψ r)
  rw [hlen] at h2
  exact (congrArg (fderiv ℝ ψ r) h1).trans ((map_smul _ _ _).trans
    ((congrArg _ hbox).trans h2.symm))

end FarTopology.Excision
