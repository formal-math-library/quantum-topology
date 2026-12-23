import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ClosedCube
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.Drawing
import Canon.Other.Proofs.Skein.RibbonSkeinModule

/-!
# Skein relations between graphs out of which tangles are cut

In the proofs a skein relation of a ribbon category is given by drawings of sliced diagrams in a
cube.  Let closed graphs be the same outside the cube, and let tangles be cut out of them that can
be moved, with fixed free ends, to drawings.  If a combination of the values of these drawings
vanishes, the combination of the classes of the graphs vanishes in the skein module.

## Main definitions

* `Published2.Links.RibbonSkein.IsClosedCutOut φ T G`: the tangle `G` is the part of the closed
  graph `T` in the closed cube.

## Main results

* `Published2.Links.RibbonSkein.IsClosedCutOut.exists_graphAgreesWith`: a graph is isotopic to one
  that shows a drawing in the cube.
* `Published2.Links.RibbonSkein.sum_smul_mk_eq_zero_of_cutOut`: the skein relation.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Published2.Links.RibbonSkein

open Canon Canon.Skein Canon.Skein.RibbonTangle

universe v u w

section

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The tangle `G` is the part of the closed graph `T` in the image of the **closed** cube under
`φ`: it is cut out of `T`, whatever of the strands of `T` is on the boundary of the cube belongs to
`G`, and the coupons of `T` are off the boundary. -/
structure IsClosedCutOut (φ : Space → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (G : Tangle κ Coupon) : Prop extends IsCutOut φ T G where
  closed_covered : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∈ φ '' closedBox →
    ∃ σ, ∃ u ∈ G.domain σ, φ (G.curve σ u) = T.1.curve e t
  coupon_mem_open : ∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' closedBox →
    T.1.coupon c p ∈ φ '' modelBox

namespace IsClosedCutOut

variable {φ : Space → M} {T : ClosedEmbeddedRibbonGraph κ Coupon I M} {G G' : Tangle κ Coupon}
  {δ δ' : ℝ}

/-- On the boundary of the cube the picture of a graph is the image of that of the cut out
tangle. -/
theorem ribbons_boundary_iff (h : IsClosedCutOut φ T G) (hG : IsBoxed G δ) (x : RibbonPoint κ I M) :
    x ∈ (RibbonPicture.ofGraph T.1).ribbons ∧ x.framed.proj ∈ φ '' closedBox ∧
        x.framed.proj ∉ φ '' modelBox ↔
      ∃ d ∈ (RibbonPicture.ofGraph G).ribbons, d.framed.proj ∉ modelBox ∧
        (tangentMap (𝓡 3) I φ d.framed, tangentMap (𝓡 3) I φ d.direction, d.colour) = x := by
  constructor
  · rintro ⟨⟨e, t, ht, r, hr, rfl⟩, hK, hU⟩
    obtain ⟨σ, u, hu, heq⟩ := h.closed_covered e t ht hK
    obtain ⟨d, hd, hb, hc, hv⟩ := h.exists_velocity_eq hu ht heq
    refine ⟨_, ⟨σ, u, hu, r * d⁻¹, by positivity, rfl⟩, ?_, ?_⟩
    · exact fun hm => hU (show T.1.curve e t ∈ _ from ⟨G.curve σ u, hm, heq⟩)
    · refine Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext heq (heq_of_eq ?_)) hc.symm)
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (G.curve σ u)
      show L ((r * d⁻¹) • G.velocity σ u) = r • (T.1.velocity e t : E)
      have hv' : (d • (T.1.velocity e t : E) : E) = L (G.velocity σ u) := hv
      rw [map_smul, ← hv', smul_smul, mul_assoc, inv_mul_cancel₀ hd.ne', mul_one]
  · rintro ⟨_, ⟨σ, u, hu, r, hr, rfl⟩, hn, rfl⟩
    obtain ⟨e, θ, -, -, -, hall⟩ := h.band_eq σ
    obtain ⟨ht, hbe⟩ := hall u hu
    have heq : φ (G.curve σ u) = T.1.curve e (θ u) :=
      (congrArg Bundle.TotalSpace.proj hbe).symm
    obtain ⟨d, hd, hb, hc, hv⟩ := h.exists_velocity_eq hu ht heq
    refine ⟨⟨e, _, ht, r * d, by positivity, ?_⟩, ?_, ?_⟩
    · refine Prod.ext hb.symm (Prod.ext (Bundle.TotalSpace.ext heq (heq_of_eq ?_)) hc.symm)
      let L : Space →L[ℝ] E := mfderiv (𝓡 3) I φ (G.curve σ u)
      show L (r • G.velocity σ u) = (r * d) • (T.1.velocity e (θ u) : E)
      have hv' : (d • (T.1.velocity e (θ u) : E) : E) = L (G.velocity σ u) := hv
      rw [map_smul, ← hv', smul_smul]
    · refine mem_image_of_mem φ fun j => ?_
      obtain ⟨h0, h1, h1', h2⟩ := hG.curve_mem σ hu
      fin_cases j
      exacts [h0.le, abs_le.2 ⟨h1, h1'⟩, h2.le]
    · exact fun hm => hn ((h.injective.mem_set_image).1 hm)

/-- The graph off the open cube together with the inside of an isotopic boxed tangle is the graph
off the closed cube together with all of that tangle. -/
theorem union_eq (h : IsClosedCutOut φ T G) (hG : IsBoxed G δ) (hG' : IsBoxed G' δ')
    (hrel : RelIsotopic G G') :
    ((RibbonPicture.ofGraph T.1).restrict (φ '' modelBox)ᶜ).union
        (((RibbonPicture.ofGraph G').restrict modelBox).map φ) =
      ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).union
        ((RibbonPicture.ofGraph G').map φ) := by
  refine Prod.ext (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro (⟨hx, hn⟩ | ⟨d, ⟨hd, -⟩, rfl⟩)
    · by_cases hK : x.framed.proj ∈ φ '' closedBox
      · obtain ⟨d, hd, hdn, hdx⟩ := (h.ribbons_boundary_iff hG x).1 ⟨hx, hK, hn⟩
        exact .inr ⟨d, (hG.ribbons_notMem_iff hG' hrel d hdn).2 hd, hdx⟩
      · exact .inl ⟨hx, hK⟩
    · exact .inr ⟨d, hd, rfl⟩
  · rintro (⟨hx, hn⟩ | ⟨d, hd, rfl⟩)
    · exact .inl ⟨hx, fun hm => hn (image_mono modelBox_subset_closedBox hm)⟩
    · by_cases hm : d.framed.proj ∈ modelBox
      · exact .inr ⟨d, ⟨hd, hm⟩, rfl⟩
      · obtain ⟨hx, -, hn⟩ := (h.ribbons_boundary_iff hG _).2
          ⟨d, (hG.ribbons_notMem_iff hG' hrel d hm).1 hd, hm, rfl⟩
        exact .inl ⟨hx, hn⟩
  · rintro (⟨⟨c, rfl⟩, p, hp⟩ | ⟨c, ⟨hc, -⟩, rfl⟩)
    · exact .inl ⟨⟨c, rfl⟩, p, fun hm => hp (h.coupon_mem_open c p p.2 hm)⟩
    · exact .inr ⟨c, hc, rfl⟩
  · rintro (⟨hc, p, hp⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
    · exact .inl ⟨hc, p, fun hm => hp (image_mono modelBox_subset_closedBox hm)⟩
    · exact .inr ⟨_, ⟨⟨c, rfl⟩, ⟨(0, 0), le_rfl, zero_le_one⟩,
        (hG'.coupon_mem c _ ⟨le_rfl, zero_le_one⟩).1⟩, rfl⟩

/-- The part of the graph outside the closed cube has no point in it. -/
theorem disjoint_points (h : IsClosedCutOut φ T G) :
    Disjoint ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ).points (φ '' closedBox) := by
  rw [disjoint_left]
  rintro x (⟨d, hd, rfl⟩ | hx)
  · exact hd.2
  simp only [mem_iUnion] at hx
  obtain ⟨_, ⟨⟨c, rfl⟩, p, hp⟩, q, rfl⟩ := hx
  intro hq
  have hq' := h.coupon_mem_open c q q.2 hq
  rcases h.coupon_cases c with ⟨c₀, -, hall⟩ | hall
  · refine hp (image_mono modelBox_subset_closedBox ?_)
    show T.1.coupon c p.1 ∈ _
    rw [hall p.1 p.2]
    exact mem_image_of_mem φ (h.coupon_mem c₀ p.1 p.2)
  · exact hall q.1 q.2 hq'

end IsClosedCutOut

end

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {φ : Space → M} {T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
  {G G' : Tangle V (CouponColour V)} {δ δ' : ℝ}

/-- **A graph with a cut out tangle that can be moved to a drawing** is isotopic to one that shows
the drawing in the cube and is the same outside. -/
theorem IsClosedCutOut.exists_graphAgreesWith (h : IsClosedCutOut φ T G) (hG : IsBoxed G δ)
    (hG' : IsBoxed G' δ') (hrel : RelIsotopic G G') :
    ∃ T' : ClosedEmbeddedRibbonGraph V (CouponColour V) I M, T.IsIsotopic T' ∧
      GraphAgreesWith φ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)ᶜ)
        (RibbonPicture.ofGraph G') T' := by
  obtain ⟨T', hiso, -, hT'⟩ := h.exists_glued hrel
  exact ⟨T', hiso, h.disjoint_points, hT'.trans (h.union_eq hG hG' hrel),
    fun d hd => hG'.transversal hd⟩

variable [FiniteDimensional ℝ E] {o : ManifoldOrientation I M} {R : Type*} [CommRing R]
  [BraidedCategory V] [RibbonCategory V] [Preadditive V] [Linear R V]

/-- **The skein relation of graphs out of which tangles are cut.**  Let closed graphs be the same
outside the cube, and let the tangles cut out of them move, with fixed free ends, to drawings of
sliced diagrams between the same ends.  If a combination of the values of these diagrams vanishes,
so does the combination of the classes of the graphs. -/
theorem sum_smul_mk_eq_zero_of_cutOut (hφ : IsPositiveEmbedding o φ) {n : ℕ}
    {T : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) I M}
    {G G' : Fin n → Tangle V (CouponColour V)} {δ δ' : Fin n → ℝ}
    (h : ∀ i, IsClosedCutOut φ (T i) (G i)) (hG : ∀ i, IsBoxed (G i) (δ i))
    (hG' : ∀ i, IsBoxed (G' i) (δ' i)) (hrel : ∀ i, RelIsotopic (G i) (G' i))
    (hout : ∀ i j, (RibbonPicture.ofGraph (T i).1).restrict (φ '' closedBox)ᶜ =
      (RibbonPicture.ofGraph (T j).1).restrict (φ '' closedBox)ᶜ)
    {s t : List (TangleEnd V)} {d : Fin n → SlicedTangle V (CouponColour V) s t}
    (hd : ∀ i, IsDrawing (RibbonPicture.ofGraph (G' i)) (d i)) {c : Fin n → R}
    (hc : ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0) :
    ∑ i, c i • RibbonSkeinModule.mk o R (T i) = 0 := by
  rcases n with - | n
  · exact Fin.sum_univ_zero _
  choose T' hiso hT' using fun i => (h i).exists_graphAgreesWith (hG i) (hG' i) (hrel i)
  have hmk : ∀ i, RibbonSkeinModule.mk o R (T i) = RibbonSkeinModule.mk o R (T' i) := fun i =>
    congrArg (fun q => Submodule.Quotient.mk (Finsupp.single q 1)) (Quotient.sound (hiso i))
  simp only [hmk]
  simp only [RibbonSkeinModule.mk, ← Submodule.Quotient.mk_smul, Finsupp.smul_single,
    smul_eq_mul, mul_one]
  refine (map_sum (Submodule.mkQ _) _ _).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 ?_)
  exact Submodule.subset_span ⟨φ, _, n + 1, s, t, d, fun i => RibbonPicture.ofGraph (G' i), T', c,
    hφ, fun i => ⟨hd i, hout 0 i ▸ hT' i⟩, hc, rfl⟩

end

end Published2.Links.RibbonSkein
