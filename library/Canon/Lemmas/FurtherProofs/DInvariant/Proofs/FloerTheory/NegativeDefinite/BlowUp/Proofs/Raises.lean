import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.LineClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.BlowUp.Proofs.Structure
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Raises
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Chern
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.PositiveFrame

/-!
# Blow-ups and raised correction terms

The blow-up of a bordism at an interior point, with the collars of the bordism cut down to miss
the point, collapses smoothly onto the bordism.  A structure of the bordism gives one of the
blow-up with the same restrictions to the ends, whose square is one less, and the second Betti
number is one more.  So when the blow-up raises a family of correction terms the bordism does.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.collapse`: the map onto the bordism.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.IsBlowUp.raises`: raising passes
  down.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp.exists_blowUp`: **the blow-up** at a
  point of a positive chart, with its two charts. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Topology AlgebraicTopology BordismB FurtherProofs.DInvariant.BordismB
  Kirby Kirby.ProjectivePlane

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open FurtherProofs.DInvariant.HandleCalculus.Wall.BlowUp (C2 planeChart collapseAt collapseA
  collapseB)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

open FurtherProofs.DInvariant

/-- Four-space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {A B : BordismB.ClosedOrientedManifold 3} {W W' : BordismB A B} {i : R4 → W.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : reversedPlane.carrier → W'.carrier}

/-- A collar of an end avoids an interior point below some height. -/
theorem exists_forall_collar_ne {P : BordismB.ClosedOrientedManifold 3}
    {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} (hc : Injective c)
    (hbd : ∀ y, c (Manifold.halfLineMk 0, y) ∈ (𝓡∂ 4).boundary W.carrier) {x : W.carrier}
    (hx : (𝓡∂ 4).IsInteriorPoint x) :
    ∃ δ > 0, ∀ p, Manifold.halfLineCoord p.1 < δ → c p ≠ x := by
  by_cases h : x ∈ range c
  · obtain ⟨p₀, hp₀⟩ := h
    refine ⟨_, (Manifold.halfLineCoord_nonneg p₀.1).lt_of_ne fun h0 => ?_,
      fun p hp e => hp.ne (congrArg (fun q => Manifold.halfLineCoord q.1)
        (hc (e.trans hp₀.symm)))⟩
    have e : p₀.1 = Manifold.halfLineMk 0 :=
      Manifold.halfLine_ext (h0.symm.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx ?_
    rw [← hp₀, show p₀ = (Manifold.halfLineMk 0, p₀.2) from Prod.ext e rfl]
    exact hbd _
  · exact ⟨1, one_pos, fun p _ e => h ⟨p, e⟩⟩

namespace IsBlowUp

/-- **A blow-up may have the collars of the bordism**, cut down, as its collars. -/
theorem exists_collared (h : IsBlowUp W W' i j₁ j₂) :
    ∃ (U : BordismB A B) (k₁ : W.carrier → U.carrier) (k₂ : reversedPlane.carrier → U.carrier),
      IsBlowUp W U i k₁ k₂ ∧
      (∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε →
        W.inCollar p ≠ i 0 ∧ U.inCollar p = k₁ (W.inCollar p)) ∧
      ∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε →
        W.outCollar p ≠ i 0 ∧ U.outCollar p = k₁ (W.outCollar p) := by
  have hi := h.isBall.isInteriorPoint 0
  have hin : ∀ y, W.inCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ 4).boundary W.carrier := fun y =>
    W.boundary_eq.ge (Or.inl ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  have hout : ∀ y, W.outCollar (Manifold.halfLineMk 0, y) ∈ (𝓡∂ 4).boundary W.carrier := fun y =>
    W.boundary_eq.ge (Or.inr ⟨_, Manifold.halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)
  obtain ⟨δ₁, hδ₁, hav₁⟩ := exists_forall_collar_ne W.injective_inCollar hin hi
  obtain ⟨δ₂, hδ₂, hav₂⟩ := exists_forall_collar_ne W.injective_outCollar hout hi
  let c₁ := Manifold.shrunkCollar W.inCollar δ₁
  let c₂ := Manifold.shrunkCollar W.outCollar δ₂
  have hc₁ : ∀ p, c₁ p ≠ i 0 := fun p e => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image W.inCollar hδ₁ p
    exact hav₁ q hq (hqe.trans e)
  have hc₂ : ∀ p, c₂ p ≠ i 0 := fun p e => by
    obtain ⟨q, hq, hqe⟩ := Manifold.shrunkCollar_mem_image W.outCollar hδ₂ p
    exact hav₂ q hq (hqe.trans e)
  have hd₁ := Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_inCollar hδ₁
  have hd₂ := Manifold.isLocalDiffeomorph_shrunkCollar W.isLocalDiffeomorph_outCollar hδ₂
  have hj : ∀ x, x ≠ i 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ x := fun x hx =>
    h.smooth₁ ⟨x, hx⟩
  have hz : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht =>
    Manifold.halfLine_ext (Eq.trans ht (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
  have he₁ : ∀ y, j₁ (c₁ (Manifold.halfLineMk 0, y)) = W'.inEnd y := fun y =>
    (congrArg j₁ (Manifold.shrunkCollar_of_lt hδ₁ (show Manifold.halfLineCoord
      (Manifold.halfLineMk 0) < δ₁ / 4 by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; linarith))).trans (h.map_inEnd y)
  have he₂ : ∀ y, j₁ (c₂ (Manifold.halfLineMk 0, y)) = W'.outEnd y := fun y =>
    (congrArg j₁ (Manifold.shrunkCollar_of_lt hδ₂ (show Manifold.halfLineCoord
      (Manifold.halfLineMk 0) < δ₂ / 4 by
        rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; linarith))).trans (h.map_outEnd y)
  let U : BordismB A B :=
    { carrier := W'.carrier
      orientation := W'.orientation
      inCollar := fun p => j₁ (c₁ p)
      outCollar := fun p => j₁ (c₂ p)
      isLocalDiffeomorph_inCollar := fun p => (hd₁ p).comp _ _ (hj _ (hc₁ p))
      injective_inCollar := fun p q e => Manifold.injective_shrunkCollar W.injective_inCollar hδ₁
        (h.injOn₁ (hc₁ p) (hc₁ q) e)
      preserves_inCollar := fun p => Manifold.Orientation.PreservesAt.comp
        (h.preserves₁ _ (hc₁ p)) (Manifold.Orientation.Preserves.shrunkCollar
          W.isLocalDiffeomorph_inCollar W.preserves_inCollar hδ₁ p)
        ((hj _ (hc₁ p)).mdifferentiableAt (by simp)) ((hd₁ p).mdifferentiableAt (by simp))
      isLocalDiffeomorph_outCollar := fun p => (hd₂ p).comp _ _ (hj _ (hc₂ p))
      injective_outCollar := fun p q e => Manifold.injective_shrunkCollar W.injective_outCollar hδ₂
        (h.injOn₁ (hc₂ p) (hc₂ q) e)
      reverses_outCollar := fun p => Manifold.Orientation.PreservesAt.comp
        (Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preserves₁ _ (hc₂ p)))
        (Manifold.Orientation.Preserves.shrunkCollar
          W.isLocalDiffeomorph_outCollar W.reverses_outCollar hδ₂ p)
        ((hj _ (hc₂ p)).mdifferentiableAt (by simp)) ((hd₂ p).mdifferentiableAt (by simp))
      disjoint_range := disjoint_left.2 fun z ⟨p, hp⟩ ⟨q, hq⟩ =>
        disjoint_left.1 W.disjoint_range
          ⟨(Manifold.halfLineMap (SmoothReparam.shrink δ₁) p.1, p.2), rfl⟩
          ⟨(Manifold.halfLineMap (SmoothReparam.shrink δ₂) q.1, q.2),
            h.injOn₁ (hc₂ q) (hc₁ p) (hq.trans hp.symm)⟩
      boundary_eq := by
        refine W'.boundary_eq.trans ?_
        ext z
        constructor
        · rintro (⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
          · exact Or.inl ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
              (he₁ y).trans (by rw [hz t ht]; rfl)⟩
          · exact Or.inr ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
              (he₂ y).trans (by rw [hz t ht]; rfl)⟩
        · rintro (⟨⟨t, y⟩, ht, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩)
          · exact Or.inl ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
              (he₁ y).symm.trans (by rw [hz t ht])⟩
          · exact Or.inr ⟨(Manifold.halfLineMk 0, y), Manifold.halfLineCoord_mk_of_nonneg le_rfl,
              (he₂ y).symm.trans (by rw [hz t ht])⟩ }
  have hk : IsBlowUp W U i j₁ j₂ :=
    ⟨h.left, h.left_inj, h.right, h.right_inj, h.preserves, h.reverses, h.smooth₁, h.injOn₁,
      h.smooth₂, h.injOn₂, h.preserves₁, h.preserves₂, h.cover, h.inter, h.glue,
      fun a => (congrArg j₁ (Manifold.shrunkCollar_of_lt hδ₁ (show Manifold.halfLineCoord
        (Manifold.halfLineMk 0) < δ₁ / 4 by
          rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; linarith))).symm,
      fun b => (congrArg j₁ (Manifold.shrunkCollar_of_lt hδ₂ (show Manifold.halfLineCoord
        (Manifold.halfLineMk 0) < δ₂ / 4 by
          rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]; linarith))).symm⟩
  refine ⟨U, j₁, j₂, hk, ⟨δ₁ / 4, by linarith, fun p hp => ⟨hav₁ p ?_, ?_⟩⟩,
    δ₂ / 4, by linarith, fun p hp => ⟨hav₂ p ?_, ?_⟩⟩
  · exact lt_trans hp (by linarith)
  · exact congrArg j₁ (Manifold.shrunkCollar_of_lt hδ₁ hp)
  · exact lt_trans hp (by linarith)
  · exact congrArg j₁ (Manifold.shrunkCollar_of_lt hδ₂ hp)

/-- The differential of a piece of the boundary moved by the gluing map. -/
theorem mfderiv_left_comp (h : IsBlowUp W W' i j₁ j₂) {P : BordismB.ClosedOrientedManifold 3}
    {j : P.carrier → W.carrier} (hj : IsBoundaryPiece j) (y : P.carrier) (hy : j y ≠ i 0)
    (v : TangentSpace (𝓡 3) y) :
    mfderiv (𝓡 3) (𝓡∂ 4) (j₁ ∘ j) y v =
      mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y v) := by
  rw [mfderiv_comp y ((IsLocalDiffeomorphAt.mdifferentiableAt (h.smooth₁ ⟨j y, hy⟩)) (by simp))
    (hj.1.mdifferentiableAt (by simp))]
  rfl

/-- A pair on the bordism without puncture at the point restricts as the pair on the blow-up. -/
theorem restrictsTo (h : IsBlowUp W W' i j₁ j₂) {S : AlmostComplexPair W.orientation}
    {S' : AlmostComplexPair W'.orientation}
    (hJ : ∀ x ∈ (𝓡∂ 4).boundary W.carrier, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (S.J x v) =
      S'.J (j₁ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x v))
    {P : BordismB.ClosedOrientedManifold 3} {j : P.carrier → W.carrier} (hj : IsBoundaryPiece j)
    {j' : P.carrier → W'.carrier} (hj' : IsBoundaryPiece j') (hjj : j' = j₁ ∘ j)
    {e : ∀ y : P.carrier, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    {E : ∀ y : P.carrier, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}
    (he : IsEndFrame W.orientation P.orientation j e E)
    {t : Manifold.VectorFieldClass (𝓡 3) P.carrier}
    (ht : RestrictsTo P.orientation j S.spinC t) :
    RestrictsTo P.orientation j' S'.spinC t := by
  refine ⟨hj', S', rfl, _, _, ?_, ((he.restrictsTo_iff hj S t).1 ht).symm⟩
  subst hjj
  intro y
  have hy : j y ≠ i 0 := fun e' => ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1
    (h.isBall.isInteriorPoint 0) (e' ▸ hj.2.2.2 y)
  have hinj : Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ (j y)) :=
    (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv (h.smooth₁ ⟨j y, hy⟩) (by simp)).injective
  obtain ⟨htr, hpos⟩ := he.isPositiveNormal_endField hj S y
  simp only [h.mfderiv_left_comp hj y hy, comp_apply]
  refine ⟨fun w hw => htr w (hinj ?_), fun b hb0 hb => hpos b hb0 (hinj ?_)⟩
  · exact (hJ _ (hj.2.2.2 y) _).trans hw
  · exact (hJ _ (hj.2.2.2 y) _).trans hb

/-- **The square of a structure of the blow-up** made from one of the bordism is one less. -/
theorem isChernSquare (h : IsBlowUp W W' i j₁ j₂) {S : AlmostComplexPair W.orientation}
    {S' : AlmostComplexPair W'.orientation}
    {H : ℝ → ∀ x : W.carrier, TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    (hH : IsAlmostComplexFamilyOn W.orientation ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ H)
    (hHh : ∀ x ∈ ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ, j₁ x ∉ S'.punctures ∧ H 0 x = S.J x ∧
      ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (H 1 x v) =
        S'.J (j₁ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x v))
    (hS' : ∀ (k : Fin 3) (q : C2), k ≠ 2 → q.2 = 0 →
      chartMap j₂ k q ∉ S'.punctures ∧ IsComplexAt j₂ S'.J k q)
    {q : ℚ} (hq : IsChernSquare W.orientation S.spinC q) :
    IsChernSquare W'.orientation S'.spinC (q - 1) := by
  obtain ⟨S₀, c, d, hS₀, hc, hd, hcup⟩ := hq
  replace hc := (AlmostComplexPair.isChernClass_iff_of_spinC_eq hS₀ c).1 hc
  obtain ⟨o, μ, a, α, ho, hμ, hα⟩ := exists_isLineClass
  obtain ⟨p₁, p₂, hp⟩ := exists_isCollapsePair h
  obtain ⟨c', hc'⟩ := S'.existsUnique_isChernClass.exists
  obtain ⟨d', hd'⟩ := (existsUnique_isRationalImage c').exists
  obtain ⟨hgen, -⟩ := hα.exists_eq_smul hμ
  obtain ⟨y, k, hyk⟩ := hp.exists_eq_add_smul h.isBall hgen
    (relativeCohomology.forget ℚ W'.carrier ℚ ∅ 2 d')
  set U : Set W.carrier := ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ
  have hfin : ((S.punctures : Set W.carrier) ∪ {i 0}).Finite :=
    S.punctures.finite_toSet.union (finite_singleton _)
  let incl : C(↥U, ↥({i 0}ᶜ : Set W.carrier)) :=
    ⟨fun x => ⟨x.1, fun e => x.2 (Or.inr e)⟩, continuous_subtype_val.subtype_mk _⟩
  have key := AlmostComplexPair.map_isRationalImage_eq (S := S) (S' := S') (h := j₁)
    hfin.isClosed.isOpen_compl (fun x hx => h.smooth₁ ⟨x, fun e => hx (Or.inr e)⟩)
    (fun x hx hP => hx (Or.inl hP)) (fun x hx => (hHh x hx).1) hH (fun x hx => (hHh x hx).2.1)
    (fun x hx => (hHh x hx).2.2) (f := (leftMap h).comp incl) (fun _ => rfl) hc hc' hd hd'
  have hy : y = relativeCohomology.forget ℚ W.carrier ℚ ∅ 2 d := by
    refine injective_restrict_compl_finite (R := ℚ) hfin (Eq.trans ?_ key.symm)
    rw [← singularCohomologyB.map_map, hyk, map_add, map_smul, hp.map_left, hp.map_left_collapse,
      smul_zero, add_zero, singularCohomologyB.map_map]
    rfl
  have hk : k = 1 ∨ k = -1 := by
    refine h.eq_one_or_neg_one S' hS' hc' hd' hμ hα ?_
    rw [exceptional, ← singularCohomologyB.map_map, hyk, map_add, map_smul,
      hp.map_right_collapse, hp.map_right, zero_add, map_smul, singularCohomologyB.map_map]
    rfl
  refine ⟨S', c', d', rfl, hc', hd', ?_⟩
  have hsq := hp.isCupSquare_add_smul hμ ho hα hcup (c' := d') (k := k) (by rw [hyk, hy])
  rcases hk with rfl | rfl <;> simpa using hsq

/-- **Raising correction terms passes down a blow-up** that has the ends of the bordism. -/
theorem raises (h : IsBlowUp W W' i j₁ j₂)
    (hA : Manifold3.IsRationalHomologySphere (𝓡 3) A.carrier)
    (hB : Manifold3.IsRationalHomologySphere (𝓡 3) B.carrier)
    (hin : ∀ x, W'.inCollar (0, x) = j₁ (W.inCollar (0, x)))
    (hout : ∀ x, W'.outCollar (0, x) = j₁ (W.outCollar (0, x)))
    {δ : CorrectionTermFamily} (hR : Raises δ W') : Raises δ W := by
  intro s t t' hs hs' d d' q hd hd' hq
  obtain ⟨S₀, rfl⟩ := Quot.exists_rep s
  have hint : interior ({i 0} : Set W.carrier) = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have hx' : x = i 0 := mem_singleton_iff.1 (interior_subset hx)
    have ho : IsOpen (i ⁻¹' interior {i 0}) := isOpen_interior.preimage h.left.contMDiff.continuous
    have h0 : i ⁻¹' interior {i 0} = {0} := subset_antisymm
      (fun v hv => mem_singleton_iff.2 (h.left_inj (mem_singleton_iff.1 (interior_subset hv))))
      (singleton_subset_iff.2 (show i 0 ∈ interior {i 0} from hx' ▸ hx))
    rw [h0] at ho
    exact not_isOpen_singleton 0 ho
  obtain ⟨S, hS, hSi⟩ := S₀.exists_spinC_eq_disjoint hint
  change RestrictsTo _ _ S₀.spinC t at hs
  change RestrictsTo _ _ S₀.spinC t' at hs'
  change IsChernSquare _ S₀.spinC q at hq
  rw [← hS] at hs hs' hq
  obtain ⟨S', H, hH, hHh, hHout, hS'⟩ := h.exists_pair S fun hc => hSi _ hc rfl
  have hJ : ∀ x ∈ (𝓡∂ 4).boundary W.carrier, ∀ v, mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x (S.J x v) =
      S'.J (j₁ x) (mfderiv (𝓡∂ 4) (𝓡∂ 4) j₁ x v) := fun x hx v => by
    have hb : ¬(𝓡∂ 4).IsInteriorPoint x := fun hi =>
      ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi hx
    have hxr : x ∉ range i := fun ⟨w, hw⟩ => hb (hw ▸ h.isBall.isInteriorPoint w)
    have hxU : x ∈ ((S.punctures : Set W.carrier) ∪ {i 0})ᶜ := fun hc =>
      hc.elim (fun hp => hb (S.isInterior x hp)) fun e => hxr ⟨0, e.symm⟩
    rw [← hHout x hxr 1]
    exact (hHh x hxU).2.2 v
  have : ConnectedSpace A.carrier := hA.2.2.2.2.1
  have : ConnectedSpace B.carrier := hB.2.2.2.2.1
  obtain ⟨eA, heA⟩ := exists_isPositiveFrame A
  obtain ⟨eB, heB⟩ := exists_isPositiveFrame B
  have h₁ := h.restrictsTo hJ (isBoundaryPiece_inEnd W rfl) (isBoundaryPiece_inEnd W' rfl)
    (funext hin) (isEndFrame_inEnd W 0 heA) hs
  have h₂ := h.restrictsTo hJ (isBoundaryPiece_outEnd W rfl) (isBoundaryPiece_outEnd W' rfl)
    (funext hout) (isEndFrame_outEnd W 0 heB) hs'
  have e := hR S'.spinC t t' h₁ h₂ d d' (q - 1) hd hd' (h.isChernSquare hH hHh hS' hq)
  obtain ⟨p₁, p₂, hp⟩ := exists_isCollapsePair h
  rw [hp.finrank_eq hA hB] at e
  push_cast at e
  linarith

end IsBlowUp

open scoped Classical in
/-- The map of a blow-up onto the bordism: the inverse of the gluing map, and the centre on the
exceptional sphere. -/
def collapse (i : R4 → W.carrier) (j₁ : W.carrier → W'.carrier) (p : W'.carrier) : W.carrier :=
  haveI : Nonempty W.carrier := ⟨i 0⟩
  if p ∈ j₁ '' {i 0}ᶜ then invFunOn j₁ {i 0}ᶜ p else i 0

namespace IsBlowUp

/-- The collapse inverts the gluing map. -/
theorem collapse_left (h : IsBlowUp W W' i j₁ j₂) {x : W.carrier} (hx : x ≠ i 0) :
    collapse i j₁ (j₁ x) = x := by
  have : Nonempty W.carrier := ⟨i 0⟩
  exact (if_pos (mem_image_of_mem j₁ (show x ∈ ({i 0}ᶜ : Set W.carrier) from hx))).trans
    (h.injOn₁.leftInvOn_invFunOn hx)

/-- The collapse in a chart. -/
theorem collapse_chartMap (h : IsBlowUp W W' i j₁ j₂) {k : Fin 3} (hk : k ≠ 2) (q : C2) :
    collapse i j₁ (chartMap j₂ k q) = i (toR4 (collapseAt k q)) := by
  by_cases hq : q.2 = 0
  · rw [collapseAt_eq_zero k hq, map_zero]
    exact if_neg (h.notMem_image_left hk hq)
  · rw [h.chartMap_eq hk hq, h.collapse_left (h.ball_ne (collapseAt_ne hk hq))]

/-- The collapse is smooth. -/
theorem contMDiff_collapse (h : IsBlowUp W W' i j₁ j₂) :
    ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (collapse i j₁) := fun p => by
  have : Nonempty W.carrier := ⟨i 0⟩
  rcases h.exists_eq p with ⟨x, hx, rfl⟩ | ⟨k, q, hk, rfl⟩
  · refine (h.mfderiv_invFunOn_left hx).1.congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen_image_left.mem_nhds (mem_image_of_mem j₁
      (show x ∈ ({i 0}ᶜ : Set W.carrier) from hx))] with z hz
    exact if_pos hz
  · have hL := h.isLocalDiffeomorph_chartMap hk q
    have hs : ContMDiff 𝓘(ℝ, C2) (𝓡∂ 4) ∞ fun v : C2 => i (toR4 (collapseAt k v)) :=
      h.left.contMDiff.comp (toR4.contDiff.comp (contDiff_collapseAt k)).contMDiff
    refine (ContMDiffAt.comp (chartMap j₂ k q) (hs _) hL.localInverse_contMDiffAt
      ).congr_of_eventuallyEq ?_
    filter_upwards [hL.localInverse.open_source.mem_nhds hL.localInverse_mem_source] with z hz
    conv_lhs => rw [← hL.localInverse_right_inv hz]
    exact h.collapse_chartMap hk _

/-- Off the exceptional sphere the collapse inverts the gluing map. -/
theorem exists_eq_of_collapse_ne {p : W'.carrier} (hp : collapse i j₁ p ≠ i 0) :
    ∃ x, x ≠ i 0 ∧ j₁ x = p := by
  by_contra! hc
  exact hp (if_neg fun ⟨x, hx, e⟩ => hc x hx e)

/-- The collapse is one-to-one off the exceptional sphere. -/
theorem injOn_collapse (h : IsBlowUp W W' i j₁ j₂) :
    InjOn (collapse i j₁) (collapse i j₁ ⁻¹' {i 0})ᶜ := fun p hp p' hp' e => by
  obtain ⟨x, hx, rfl⟩ := exists_eq_of_collapse_ne hp
  obtain ⟨x', hx', rfl⟩ := exists_eq_of_collapse_ne hp'
  rw [h.collapse_left hx, h.collapse_left hx'] at e
  rw [e]

/-- The collapse is a local diffeomorphism off the exceptional sphere. -/
theorem isLocalDiffeomorphAt_collapse (h : IsBlowUp W W' i j₁ j₂) {p : W'.carrier}
    (hp : collapse i j₁ p ≠ i 0) :
    IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ (collapse i j₁) p := by
  obtain ⟨x, hx, rfl⟩ := exists_eq_of_collapse_ne hp
  have hL : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁ x := h.smooth₁ ⟨x, hx⟩
  refine hL.localInverse_isLocalDiffeomorphAt.congr_of_eventuallyEq ?_
  have hLx : hL.localInverse (j₁ x) = x := hL.localInverse_left_inv hL.localInverse_mem_target
  filter_upwards [hL.localInverse.open_source.mem_nhds hL.localInverse_mem_source,
    hL.localInverse_contMDiffAt.continuousAt.preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds (show hL.localInverse (j₁ x) ≠ i 0 from hLx.symm ▸ hx))]
    with z hz hzc
  conv_lhs => rw [← hL.localInverse_right_inv hz]
  exact h.collapse_left hzc

/-- The collapse is onto. -/
theorem surjective_collapse (h : IsBlowUp W W' i j₁ j₂) : Surjective (collapse i j₁) := fun x => by
  by_cases hx : x = i 0
  · exact ⟨chartMap j₂ 1 0, by
      rw [h.collapse_chartMap (by decide), collapseAt_eq_zero 1 (q := 0) rfl, map_zero, hx]⟩
  · exact ⟨j₁ x, h.collapse_left hx⟩

/-- The charts fill the preimage of the ball. -/
theorem preimage_range (h : IsBlowUp W W' i j₁ j₂) :
    range (chartMap j₂ 0) ∪ range (chartMap j₂ 1) = collapse i j₁ ⁻¹' range i := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩) <;>
      exact ⟨_, (h.collapse_chartMap (by decide) q).symm⟩
  have hplane : ∀ y, y ≠ origin → planeMap j₂ y ∈ range (chartMap j₂ 0) ∪ range (chartMap j₂ 1) :=
    fun y hy => by
      obtain ⟨q, rfl | rfl⟩ := HandleCalculus.Wall.BlowUp.exists_planeChart hy
      · exact Or.inr ⟨q, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
  rcases h.exists_eq p with ⟨x, hx, rfl⟩ | ⟨k, q, hk, rfl⟩
  · rw [mem_preimage, h.collapse_left hx] at hp
    obtain ⟨v, rfl⟩ := hp
    have hv : v ≠ 0 := fun e => hx (by rw [e])
    rw [h.glue v hv]
    exact hplane (chartInv 2 (EuclideanGeometry.inversion 0 1 v)) fun e =>
      hv ((EuclideanGeometry.inversion_eq_center one_ne_zero).1
        ((LeftInverse.injective (chartFun_chartInv 2)) e))
  · exact hplane _ (HandleCalculus.Wall.BlowUp.planeChart_ne hk q)

end IsBlowUp

/-- **The blow-up of a bordism between rational homology spheres** at the centre of a positive
chart by `ℂ × ℂ`: it collapses onto the bordism, over the chart it is covered by two charts in
which the collapse is `(l, u) ↦ (l, l u)` and `(l, u) ↦ (l u, l)`, it is negative definite when
the bordism is, and when it raises correction terms the bordism does. -/
theorem exists_blowUp {M N : BordismB.ClosedOrientedManifold 3} (W : BordismB M N)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hN : Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier) {i : ℂ × ℂ → W.carrier}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ i) (hinj : Injective i)
    (hpos : (Manifold.Orientation.euclidean 4).Preserves W.orientation (i ∘ toR4.symm)) :
    ∃ (U : BordismB M N) (π : U.carrier → W.carrier) (c₁ c₂ : ℂ × ℂ → U.carrier),
      ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ π ∧ Surjective π ∧
      (∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε → π (U.inCollar p) = W.inCollar p) ∧
      (∃ ε > (0 : ℝ), ∀ p, p.1.1 0 < ε → π (U.outCollar p) = W.outCollar p) ∧
      InjOn π (π ⁻¹' {i 0})ᶜ ∧
      (∀ p, π p ≠ i 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ π p) ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c₁ ∧ Injective c₁ ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ c₂ ∧ Injective c₂ ∧
      (∀ l u, π (c₁ (l, u)) = i (l, l * u)) ∧ (∀ l u, π (c₂ (l, u)) = i (l * u, l)) ∧
      range c₁ ∪ range c₂ = π ⁻¹' range i ∧
      (IsNegativeDefinite W.orientation → IsNegativeDefinite U.orientation) ∧
      ∀ δ, Raises δ U → Raises δ W := by
  let f : R4 → W.carrier := i ∘ toR4.symm
  have hf : W.IsBall f := ⟨fun v => IsLocalDiffeomorphAt.comp _ _
    (toR4.symm.toDiffeomorph.isLocalDiffeomorph v) (hi _), hinj.comp toR4.symm.injective, hpos⟩
  obtain ⟨W', j, j', h⟩ := exists_isBlowUp hf
  obtain ⟨U, j₁, j₂, hU, ⟨ε₁, hε₁, hin⟩, ε₂, hε₂, hout⟩ := h.exists_collared
  let σ := (ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toDiffeomorph
  have hfi : ∀ q : ℂ × ℂ, f (toR4 q) = i q := fun q => by simp [f]
  have hchart : ∀ k, k ≠ (2 : Fin 3) →
      IsLocalDiffeomorph 𝓘(ℝ, C2) (𝓡∂ 4) ∞ (chartMap j₂ k ∘ σ) ∧ Injective (chartMap j₂ k ∘ σ) :=
    fun k hk => ⟨fun q => IsLocalDiffeomorphAt.comp _ _ (σ.isLocalDiffeomorph q)
      (hU.isLocalDiffeomorph_chartMap hk _), (hU.injective_chartMap hk).comp σ.injective⟩
  refine ⟨U, collapse f j₁, chartMap j₂ 0 ∘ σ, chartMap j₂ 1 ∘ σ, hU.contMDiff_collapse,
    hU.surjective_collapse, ⟨ε₁, hε₁, fun p hp => ?_⟩, ⟨ε₂, hε₂, fun p hp => ?_⟩, ?_, ?_,
    (hchart 0 (by decide)).1, (hchart 0 (by decide)).2, (hchart 1 (by decide)).1,
    (hchart 1 (by decide)).2, fun l u => ?_, fun l u => ?_, ?_, fun hW => ?_, fun δ hR => ?_⟩
  · obtain ⟨h1, h2⟩ := hin p hp
    rw [h2, hU.collapse_left h1]
  · obtain ⟨h1, h2⟩ := hout p hp
    rw [h2, hU.collapse_left h1]
  · simpa [f] using hU.injOn_collapse
  · intro p hp
    exact hU.isLocalDiffeomorphAt_collapse (by simpa [f] using hp)
  · show collapse f j₁ (chartMap j₂ 0 (u, l)) = _
    rw [hU.collapse_chartMap (by decide), hfi]
    simp [collapseAt, collapseB, mul_comm]
  · show collapse f j₁ (chartMap j₂ 1 (u, l)) = _
    rw [hU.collapse_chartMap (by decide), hfi]
    simp [collapseAt, collapseA, mul_comm]
  · rw [(show Surjective ⇑σ from σ.surjective).range_comp,
      (show Surjective ⇑σ from σ.surjective).range_comp, hU.preimage_range,
      show range f = range i from toR4.symm.surjective.range_comp i]
  · obtain ⟨p₁, p₂, hp⟩ := exists_isCollapsePair hU
    exact hp.isNegativeDefinite hM hN hW
  · exact hU.raises hM hN (fun x => (hin (0, x) hε₁).2) (fun x => (hout (0, x) hε₂).2) hR

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.BlowUp

end
