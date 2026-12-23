/-
Isotopic tangles of a filling have the same vector in the space of a surface with banded points.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.CollaredMoves
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ProductCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ShrunkEnds
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RegionMap
import Canon.Lemmas.Skein.Relative.Transport
import Canon.Lemmas.WRT.PointStateSpace.TangleGluing
import Canon.Lemmas.WRT.PointStateSpace.Vectors

/-!
# Isotopic tangles

Two tangles of a filling of a surface with banded points, which are isotopic through relative framed
links with ends on the cables, have the same vector in the space of the surface.

Near the surface the tangles are products with the height, but the links of the isotopy need not be.
A diffeomorphism of the filling makes the cables so short that each of them lies in one chart, where
the product is a collar (`FurtherTheorems.GraphLikeBasis.isChartCollar_productEnd`).  Then the first
tangle is carried to the second by a diffeomorphism with compact support in the inside of the
filling (`FurtherTheorems.GraphLikeBasis.isMoved_of_isCollaredBelow`), and this does not change the
vector.

## Main results

* `FurtherTheorems.GraphLikeBasis.isMoved_of_isProductBelow`: isotopic links which are products near
  their ends are moved to each other.
* `FurtherTheorems.GraphLikeBasis.mk_eq_mk_of_isMoved`: moved tangles have one vector.
* `FurtherTheorems.GraphLikeBasis.mk_eq_mk_of_relBandIsotopic`: isotopic tangles have one vector.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

section Moves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {o : Manifold.Orientation I W} {O : Set W}

omit [T2Space W] in
/-- Moves of the images under a diffeomorphism which preserves the orientation are moves of the
sets. -/
theorem IsMoved.of_image {T T' : Set W} (D : W ≃ₘ⟮I, I⟯ W) (hD : o.Preserves o D)
    (hO : D ⁻¹' O ⊆ O) (h : IsMoved o O (D '' T) (D '' T')) : IsMoved o O T T' := by
  obtain ⟨K, Θ, hK, hKO, ho, hΘ, he⟩ := h
  have hD' : o.Preserves o D.symm := hD.of_inverse D.apply_symm_apply
    (D.mdifferentiable (by simp)) (D.symm.mdifferentiable (by simp))
  refine ⟨D.symm '' K, (D.trans Θ).trans D.symm, hK.image D.symm.continuous, ?_, fun x => ?_,
    fun x hx => ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hO (by simpa using hKO hx)
  · exact (hD' _).comp ((ho _).comp (hD x) (Θ.mdifferentiable (by simp) _)
      (D.mdifferentiable (by simp) _)) (D.symm.mdifferentiable (by simp) _)
      ((D.trans Θ).mdifferentiable (by simp) _)
  · have h1 : D x ∉ K := fun h => hx ⟨D x, h, D.symm_apply_apply x⟩
    show D.symm (Θ (D x)) = x
    rw [hΘ _ h1, D.symm_apply_apply]
  · show (fun x => D.symm (Θ (D x))) '' T = T'
    rw [show (fun x => D.symm (Θ (D x))) = D.symm ∘ Θ ∘ D from rfl, image_comp, image_comp, he,
      ← image_comp]
    simp

end Moves

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [CompactSpace N]

/-- **Isotopic links which are products near their ends are moved to each other.**  Let `c` be a
collar of the closed surface `N` in a three-manifold.  Of two isotopic relative framed links, which
end at intervals of `N` and are products with the height near `N`, the first is carried to the
second by a diffeomorphism with compact support in the inside of the manifold. -/
theorem isMoved_of_isProductBelow (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I W)
    {c : EuclideanHalfSpace 1 × N → W} (hcl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hc : IsCollarMap I J c) {k : ℕ} {η : Fin k → ℝ → N}
    (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t') {L L' : Set W}
    (hL : Directed.IsRelLink I univ (fun i t => c (halfLineMk 0, η i t)) L)
    (hL' : Directed.IsRelLink I univ (fun i t => c (halfLineMk 0, η i t)) L') {ε : ℝ} (hε : 0 < ε)
    (hP : IsProductBelow c η L ε) (hP' : IsProductBelow c η L' ε)
    (h : Relation.EqvGen
      (Directed.RelBandIsotopic I univ fun i t => c (halfLineMk 0, η i t)) L L') :
    IsMoved o {x | I.IsInteriorPoint x} L L' := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hE]; norm_num)
  -- a diffeomorphism which carries the intervals into charts
  let x₀ : Fin k → W := fun i => c (halfLineMk 0, η i 0)
  obtain ⟨D, hD, hDU⟩ := exists_diffeomorph_shrink hcl hc.injective hη hηd hηi
    (U := fun i => (chartAt H (x₀ i)).source) fun i => chart_source_mem_nhds H (x₀ i)
  have hc' : IsCollarMap I J (D ∘ c) := isCollarMap_comp hc D
  have hcl' : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ (D ∘ c) := fun q =>
    (hcl q).comp I W (D.isLocalDiffeomorph _)
  -- the speed of the products
  have hex : ∀ i, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ ∈ Ioc (0 : ℝ) κ₀, ∀ p ∈ bandRect,
      productEnd (D ∘ c) (η i) κ p ∈ (chartAt H (x₀ i)).source := fun i =>
    exists_forall_productEnd_mem hc'.contMDiff.continuous (hη i).continuousOn
      (chartAt H (x₀ i)).open_source (hDU i)
  choose κ₀ hκ₀ hκs using hex
  obtain ⟨κ, hκ₁, hκ⟩ : ∃ κ : ℝ, (∀ i, κ ≤ κ₀ i) ∧ 0 < κ :=
    ((Filter.eventually_all.2 fun i => nhdsWithin_le_nhds (Iic_mem_nhds (hκ₀ i))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hs : ∀ i, ∀ p ∈ bandRect, productEnd (D ∘ c) (η i) κ p ∈ (chartAt H (x₀ i)).source :=
    fun i => hκs i κ ⟨hκ, hκ₁ i⟩
  let ξ' : Fin k → ℝ → W := fun i t => (D ∘ c) (halfLineMk 0, η i t)
  let G : Fin k → ℝ × ℝ → E := fun i p => extChartAt I (x₀ i) (productEnd (D ∘ c) (η i) κ p)
  have hG : ∀ i, IsChartCollar I ξ' i (x₀ i) (-1) 1 (G i) := fun i =>
    isChartCollar_productEnd hc' hcl' (hη i) (hηd i)
      (fun t ht t' ht' h => (hηi i i t ht t' ht' h).2) hκ (hs i) fun _ _ => rfl
  -- the images have collared ends
  have key : ∀ L : Set W, Directed.IsRelLink I univ (fun i t => c (halfLineMk 0, η i t)) L →
      IsProductBelow c η L ε → ∃ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W) (δ : ℝ),
        0 < δ ∧ IsRelLinkParam I univ ξ' b a ∧ D '' L = bandSet b ∪ arcSet a ∧
          IsCollaredBelow ξ' (fun i => collarMap I (x₀ i) (G i)) k δ m a := by
    rintro L ⟨n, m, b, a, hp, rfl⟩ hP
    obtain ⟨a', δ, hδ, hδ4, hp', hset, h0, hend⟩ :=
      hp.exists_productEnds hc hη hηd hηi hε hP hκ
    refine ⟨n, m, fun i p => D (b i p), fun j p => D (a' j p), δ, hδ,
      hp'.image_diffeomorph D fun _ _ _ => rfl, ?_, fun i _ j e hje s hs' t ht => ?_⟩
    · rw [image_union, bandSet_comp, arcSet_map, hset]
    · have hsR : (s, t) ∈ bandRect := ⟨⟨hs'.1, by linarith [hs'.2]⟩, ht⟩
      have hgerm : ∀ q : ℝ × ℝ, endGerm (fun p => D (a' j p)) e q = D (endGerm (a' j) e q) :=
        fun q => by cases e <;> rfl
      have hje' : ∀ t ∈ Icc (-1 : ℝ) 1, endGerm (a j) e (0, t) = c (halfLineMk 0, η i t) :=
        fun t ht => D.injective (show D (endGerm (a j) e (0, t)) = D (c (halfLineMk 0, η i t)) by
          rw [← h0 j e t ht, ← hgerm]
          exact hje t ht)
      rw [hgerm, hend j e i hje' s hs' t ht]
      exact (collarMap_productEnd (hs i _ hsR)).symm
  obtain ⟨n, m, b, a, δ, hδ, hp, hset, hcol⟩ := key L hL hP
  obtain ⟨n', m', b', a', δ', hδ', hp', hset', hcol'⟩ := key L' hL' hP'
  have hiso : Relation.EqvGen (Directed.RelBandIsotopic I univ ξ') (D '' L) (D '' L') := by
    clear hL hL' hP hP' hset hset'
    induction h with
    | rel _ _ h => exact .rel _ _ (h.image_diffeomorph D fun _ _ _ => rfl)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih ih' => exact .trans _ _ _ ih ih'
  refine IsMoved.of_image D (hD o) (fun x hx => ?_) ?_
  · have h1 := Set.ext_iff.1 (D.preimage_boundary (by simp)) x
    have h2 : ¬ I.IsBoundaryPoint (D x) := fun h =>
      (I.isBoundaryPoint_iff_not_isInteriorPoint _).1 h hx
    by_contra h3
    exact h2 (h1.2 ((I.isBoundaryPoint_iff_not_isInteriorPoint _).2 h3))
  · rw [hset, hset'] at hiso ⊢
    exact isMoved_of_isCollaredBelow hE o (isFramedPoints_collar hc' hη hηd hηi) hG
      (lt_min hδ hδ') hp (fun i hi j e hje => (hcol i hi j e hje).mono le_rfl le_rfl
        (min_le_left _ _)) hp' (fun i hi j e hje => (hcol' i hi j e hje).mono le_rfl le_rfl
        (min_le_right _ _)) hiso

end Products

section Tangles

open BordismB WRT

variable {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
  {H : ExtendedBordismB E S} {p : ℕ} {A : ℂˣ} {T T' : Set H.toBordismB.carrier}

/-- **Moved tangles have one vector.**  Two tangles of a filling of a surface with banded points,
the first of which is carried to the second by a diffeomorphism with compact support in the inside
of the filling, have the same vector. -/
theorem mk_eq_mk_of_isMoved (hu : HasUniqueValues p A) (hT : P.IsTangle H.toBordismB.outCollar T)
    (hT' : P.IsTangle H.toBordismB.outCollar T')
    (hm : IsMoved H.toBordismB.orientation {x | (𝓡∂ (2 + 1)).IsInteriorPoint x} T T') :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨K, Θ, hK, hKO, hΘo, hΘ, rfl⟩ := hm
  have hb : ∀ y, H.toBordismB.outCollar (halfLineMk 0, y) ∉ K := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hKO hy)
      ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2 (by simp))
  obtain ⟨δ, hδ, hout⟩ :=
    FurtherNotions.ColouredCylinder.exists_outCollar_notMem H.toBordismB hK.isClosed hb
  exact hu.mk_eq_mk_of_diffeomorph ⟨⟨E, inferInstance⟩, H, T, hT⟩ Θ hΘo
    ⟨δ, hδ, fun q hq => hΘ _ (hout q hq)⟩ rfl rfl

/-- **Isotopic tangles have one vector.**  Two tangles of a filling of a surface with banded points
which are isotopic with ends on the cables have the same vector. -/
theorem mk_eq_mk_of_relBandIsotopic (hu : HasUniqueValues p A)
    (hT : P.IsTangle H.toBordismB.outCollar T) (hT' : P.IsTangle H.toBordismB.outCollar T')
    (h : Relation.EqvGen (Directed.RelBandIsotopic (𝓡∂ (2 + 1)) univ fun j t =>
      H.toBordismB.outCollar (halfLineMk 0, P.cable j t)) T T') :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T', hT'⟩ := by
  obtain ⟨ε, hε, hP⟩ := hT.2
  obtain ⟨ε', hε', hP'⟩ := hT'.2
  refine mk_eq_mk_of_isMoved hu hT hT' (isMoved_of_isProductBelow (by simp) _
    H.toBordismB.isLocalDiffeomorph_outCollar H.toBordismB.isCollarMap_outCollar
    P.contMDiffOn_cable P.mfderivWithin_cable_ne_zero
    (fun i i' t ht t' ht' h => BandedPoints.cable_eq_cable ht ht' h) hT.isRelLink
    hT'.isRelLink (lt_min hε hε') (fun q hq => hP q (hq.trans_le (min_le_left _ _)))
    (fun q hq => hP' q (hq.trans_le (min_le_right _ _))) h)

end Tangles

end FurtherTheorems.GraphLikeBasis
