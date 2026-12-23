/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Existence
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Erased
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Whole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Push

/-!
# The state sum after a coupon is squeezed

A coupon with one slot of a coloured graph is squeezed into its port.  The triangles on the boundary
of the exterior go to triangles on the boundary of the exterior of the graph without this coupon.
The state sum stays the same.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.erased`: the exterior of the graph without the coupon.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.squeezed`: this with the squeezed triangles.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.isRegular_squeezed`, `sum_squeezed`: it is regular, with
  the same state sum.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  DefectTQFT.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface AlgebraicTopology
open scoped Manifold unitInterval

universe w w' v' v u v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- The triangles of a regular region that is the exterior of a graph cover its boundary. -/
theorem Region.IsRegular.rim_eq {P : Region X x} (hP : P.IsRegular) {Γ : CutGraph P.around}
    (hc : P.carrier = Γ.exterior) :
    P.rim = Γ.exterior ∩ (Γ.body ∪ (𝓡∂ (2 + 1)).boundary P.around.W) := by
  obtain ⟨D⟩ := hP.nonempty_model
  let e : D.cob.W ≃ₜ Γ.exterior :=
    (D.place.continuous.isClosedEmbedding D.injective_place).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (D.range_place.trans hc))
  have hb := TopManifold.image_boundary (n := 3) e
  rw [TopManifold.boundary_eq_modelBoundary (X := D.cob.W)] at hb
  rw [← D.image_boundary]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(e z).2, Γ.mem_boundary_exterior.1 (hb.le (mem_image_of_mem e hz))⟩
  · rintro ⟨hw, h⟩
    obtain ⟨z, hz, he⟩ := hb.ge (Γ.mem_boundary_exterior (x := ⟨w, hw⟩).2 h)
    exact ⟨z, hz, congrArg Subtype.val he⟩

/-- The points off a graph are off the graph without a coupon. -/
def CutGraph.IsErasable.offErase {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons}
    {e : Bool} (h : Γ.IsErasable D e) : C(↥Γ.supportᶜ, ↥h.erase.supportᶜ) :=
  ⟨inclusion (compl_subset_compl.2 h.support_erase_subset), continuous_inclusion _⟩

namespace CutGraph.Squeeze

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} (K : Γ.Squeeze D)
  {e : Bool} (h : Γ.IsErasable D e)

include h in
theorem map_notMem (t : I) {q : W.W} (hq : q ∉ h.erase.support) : K.map t q ∉ h.erase.support :=
  fun hK => hq ((K.map t).injective (K.map_support h t hK) ▸ hK)

/-- The orientation on a part of the manifold is preserved. -/
theorem isLocalCycleAt_restrict (t : I) {A : Set W.W} {q : A}
    (hq : (q : W.W) ∈ (𝓡∂ (2 + 1)).interior W.W) {c : singularChain A 3}
    (hc : Manifold.IsLocalCycleAt W.orientation.toOrientation
      (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q) :
    Manifold.IsLocalCycleAt W.orientation.toOrientation (singularChainPush 3
      ⟨A.domRestrict (K.map t), (K.map t).continuous.continuousOn.domRestrict⟩ c) (K.map t q) := by
  have := K.isLocalCycleAt_map t hq hc
  rwa [← singularChainPush_comp] at this

/-- The motion of the points off the graph without the coupon. -/
def motion : C(I × ↥h.erase.supportᶜ, ↥h.erase.supportᶜ) where
  toFun z := ⟨K.map z.1 z.2, K.map_notMem h z.1 z.2.2⟩
  continuous_toFun := (K.continuous_map.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- **The way of a point** off the graph without the coupon. -/
def way (q : ↥h.erase.supportᶜ) : Path q (K.motion h (1, q)) where
  toFun t := K.motion h (t, q)
  continuous_toFun := (K.motion h).continuous.comp (Continuous.prodMk_left q)
  source' := Subtype.ext (K.map_zero q)
  target' := rfl

end CutGraph.Squeeze

variable {k : Type w} [Field k] {G : Type w'} [Group G] {B : Type u} [Category.{v} B]
  [Preadditive B] [Linear k B] [MonoidalCategory B] {S : BraidedGCrossed k G B}
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredCutGraph

variable (P : ColouredCutGraph S φ) {D : Fin P.graph.coupons} (K : P.graph.Squeeze D) {e : Bool}
  (h : P.graph.IsErasable D e) {T : Type} (f : T → C(stdSimplex ℝ (Fin 3), P.space.W))
  {g : C(↥h.erase.supportᶜ, X)} (η : ∀ q, Path (g q) x)

/-- **The exterior of the graph without a coupon**, with triangles on its sheets and on the boundary
of the manifold. -/
def erased : Region X x where
  around := P.space
  carrier := h.erase.exterior
  graph := h.erase.support
  map := g
  path := η
  Index := h.erase.Cell ⊕ T
  face := Sum.elim h.erase.cellFace f

/-- The squeezed triangles. -/
def squeezedFace (i : P.graph.Cell ⊕ T) : C(stdSimplex ℝ (Fin 3), P.space.W) :=
  (K.map 1 : C(P.space.W, P.space.W)).comp (Sum.elim P.graph.cellFace f i)

/-- The exterior of the graph without a coupon, with the squeezed triangles. -/
abbrev squeezed : Region X x :=
  (P.erased h f η).withTriangles (P.squeezedFace K f)

variable {f} {η₀ : ∀ q, Path (P.map q) x} (hP : (P.region f η₀).IsRegular)

theorem rim_squeezed : (P.squeezed K h f η).rim = K.map 1 '' (P.region f η₀).rim :=
  (iUnion_congr fun i => range_comp (K.map 1) ((P.region f η₀).face i)).trans image_iUnion.symm

include hP in
/-- **The squeezed triangles make a regular region.** -/
theorem isRegular_squeezed : (P.squeezed K h f η).IsRegular := by
  have hr := P.rim_squeezed K h (f := f) η (η₀ := η₀)
  refine CutGraph.isRegular h.erase rfl ?_ ?_ h.erase.support_subset_body fun i l => ?_
  · have hb : K.map 1 '' (𝓡∂ (2 + 1)).boundary P.space.W = (𝓡∂ (2 + 1)).boundary P.space.W :=
      (image_congr fun q hq => K.map_boundary 1 hq).trans (image_id' _)
    refine hr.trans ((congrArg (K.map 1 '' ·) (hP.rim_eq (Γ := P.graph) rfl)).trans
      ((image_inter (K.map 1).injective).trans (congrArg₂ _ (K.image_exterior h) ?_)))
    exact (image_union ..).trans (congrArg₂ _ (K.image_body h) hb)
  · obtain ⟨n, i, positive, mate, hi⟩ := hP.isClosedPattern
    exact ⟨n, i, positive, mate, hi.comp_homeomorph
      (((K.map 1).image (P.region f η₀).rim).trans (Homeomorph.setCongr hr.symm))⟩
  · exact K.map_notMem h 1 fun hs => hP.vertex_notMem i l (h.support_erase_subset hs)

variable (hg : ∀ q, P.map q = g (h.offErase q))
  (hη : ∀ i l, (η₀ ⟨_, hP.vertex_notMem i l⟩).Homotopic
    ((((K.way h (h.offErase ⟨_, hP.vertex_notMem i l⟩)).map g.continuous).trans
      (η _)).cast (hg _) rfl))

/-- The maps off the graphs agree up to the motion. -/
def squeezedHomotopy : ((P.region f η₀).map.comp Region.offInclusion).Homotopy
    (g.comp ((K.motion h).comp ((ContinuousMap.const _ 1).prodMk
      (h.offErase.comp Region.offInclusion)))) where
  toFun z := g (K.motion h (z.1, h.offErase (Region.offInclusion z.2)))
  continuous_toFun := g.continuous.comp ((K.motion h).continuous.comp (continuous_fst.prodMk
    (h.offErase.continuous.comp (Region.offInclusion.continuous.comp continuous_snd))))
  map_zero_left _ := (congrArg g (K.way h _).source).trans (hg _).symm
  map_one_left _ := rfl

/-- The region of the graph in that of the graph without the coupon. -/
def squeezedPart : (P.region f η₀).Part (P.squeezed K h f η) φ :=
  .ofHomotopy (Q := P.region f η₀) (P := P.squeezed K h f η) (K.map 1)
    (K.map 1).continuous.continuousOn (K.map 1).injective.injOn
    (fun q hq => (K.image_exterior h).le (mem_image_of_mem _ hq))
    (fun q hq _ => K.isLocalCycleAt_restrict 1 (hP.inner_subset ⟨q.2, hq⟩))
    (fun q _ hq => K.map_notMem h 1 (h.offErase ⟨q, hq⟩).2)
    (P.squeezedHomotopy K h hg) fun q i l hq => by
      obtain ⟨_, hq'⟩ := q
      subst hq
      refine (hη i l).trans ?_
      exact Eq.subst (motive := Path.Homotopic _) (Path.ext rfl) (.refl _)

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ} [Nonempty R.Label]

include hη in
/-- **The state sum with the squeezed triangles.** -/
theorem sum_squeezed (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (P.space.W → R.Label) → (P.space.W → ℕ) → k} (hΨ : (P.region f η₀).IsWeight R Ψ) :
    (P.squeezed K h f η).sum φ R (fun χ s => Ψ (χ ∘ K.map 1) (s ∘ K.map 1)) =
      (P.region f η₀).sum φ R Ψ :=
  Region.Part.IsWhole.sum_eq (f := P.squeezedPart K h η hP hg hη)
    ⟨(K.image_exterior h).ge, fun i => ⟨i, fun _ => rfl⟩, fun j => ⟨j, fun _ => rfl⟩⟩
    hP (P.isRegular_squeezed K h η hP) hγ hc hΨ

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
