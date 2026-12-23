/-
Every rooted tree of pairs of pants times the circle and solid tori is a smooth bordered manifold.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Bordism.Bend
import Canon.Bordism.Ends
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.CircleBordism
import Canon.Lemmas.Bordism.CircleSum
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeGroup
import Canon.Lemmas.Surface.TorusMappingClass

/-!
# Smooth bordered manifolds of rooted trees

The pieces of a rooted tree are bordisms of surfaces: the solid torus is one from the empty surface
to the torus, the pair of pants times the circle is one from two tori to one.  The gluings have
determinant `-1` and the circles of the holes run clockwise, so they are gluings of oriented
bordisms.  The composite is a compact connected oriented smooth three-manifold, whose boundary is
the torus.

## Main results

* `GraphManifold.Code.exists_bordered`: every rooted tree is realised by a smooth bordered manifold.
* `GraphManifold.ClosedCode.exists_closedManifold`: every closed tree is realised by a smooth closed
  manifold.
-/

open Manifold3 Metric Set BordismB Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.GraphManifold

/-- A homeomorphism of the plane carries the planar pair of pants of radius one to
`holedAnnulus 1`. -/
private theorem exists_plane :
    ∃ F : ℂ ≃ₜ ℂ, (∀ w : ℂ, ‖w‖ ≤ 1 / 12 → F (-1 / 4 + w) = 3 * w) ∧
      (∀ w : ℂ, ‖w‖ ≤ 1 / 12 → F (1 / 4 + w) = 3 / 4 + 3 * w) ∧
        ∀ z : ℂ, 15 / 16 ≤ ‖z‖ → F z = 2 * z := by
  obtain ⟨D₁, -, hD₁, hD₁'⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation (-1 / 4 : ℂ)
    (c := 3 / 2) (ρ := 1 / 12) (R := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D₂, -, hD₂, hD₂'⟩ := PlaneDiffeo.exists_isOrientedDiffeo_dilation (1 / 4 : ℂ)
    (c := 3 / 2) (ρ := 1 / 12) (R := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T₁, -, hT₁, -, hT₁', -, hT₁''⟩ := PlaneDiffeo.exists_isOrientedDiffeo_translate_re
    (-1 / 4 : ℂ) (1 / 4 : ℂ) (by norm_num) (by norm_num) (r := 1 / 8) (R := 3 / 16) (lo := -1 / 4)
    (hi := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T₂, -, hT₂, hT₂', -, -, hT₂''⟩ := PlaneDiffeo.exists_isOrientedDiffeo_translate_re
    (1 / 4 : ℂ) (1 / 8 : ℂ) (by norm_num) (by norm_num) (r := 1 / 8) (R := 3 / 16) (lo := 1 / 4)
    (hi := 3 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have hn : ∀ v w : ℂ, ‖v‖ - ‖w‖ ≤ ‖v + w‖ := fun v w => by
    simpa only [sub_neg_eq_add, norm_neg] using norm_sub_norm_le v (-w)
  have h32 : ∀ w : ℂ, ‖w‖ ≤ 1 / 12 → ‖(3 / 2 : ℝ) • w‖ ≤ 1 / 8 := fun w hw => by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hre : ∀ w : ℂ, ‖w‖ ≤ 1 / 12 → |((3 / 2 : ℝ) • w).re| ≤ 1 / 8 := fun w hw =>
    (Complex.abs_re_le_norm _).trans (h32 w hw)
  refine ⟨D₁.trans (D₂.trans (T₂.trans (T₁.trans (Homeomorph.mulLeft₀ 2 two_ne_zero)))),
    fun w hw => ?_, fun w hw => ?_, fun z hz => ?_⟩
  · show 2 * T₁ (T₂ (D₂ (D₁ (-1 / 4 + w)))) = _
    rw [hD₁ _ (by rwa [dist_eq_norm, add_sub_cancel_left]), add_sub_cancel_left,
      hD₂' _ ?_, hT₂' _ ?_, hT₁ _ (by rw [add_sub_cancel_left]; exact h32 w hw)]
    · rw [Complex.real_smul]
      push_cast
      ring
    · have h := (abs_le.1 (hre w hw)).2
      rw [Complex.add_re, show ((-1 / 4 : ℂ)).re = -1 / 4 by norm_num]
      linarith
    · have h := hn (-1 / 2) ((3 / 2 : ℝ) • w)
      rw [show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
      rw [dist_eq_norm, show (-1 / 4 + (3 / 2 : ℝ) • w - 1 / 4 : ℂ) = -1 / 2 + (3 / 2 : ℝ) • w by
        ring]
      linarith [h32 w hw]
  · show 2 * T₁ (T₂ (D₂ (D₁ (1 / 4 + w)))) = _
    rw [hD₁' _ ?_, hD₂ _ (by rwa [dist_eq_norm, add_sub_cancel_left]), add_sub_cancel_left,
      hT₂ _ (by rw [add_sub_cancel_left]; exact h32 w hw), hT₁' _ ?_]
    · rw [Complex.real_smul]
      push_cast
      ring
    · have h := (abs_le.1 (hre w hw)).1
      rw [Complex.add_re, Complex.add_re, show ((1 / 4 : ℂ)).re = 1 / 4 by norm_num,
        show ((1 / 8 : ℂ)).re = 1 / 8 by norm_num]
      linarith
    · have h := hn (1 / 2) w
      rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at h
      rw [dist_eq_norm, show (1 / 4 + w - -1 / 4 : ℂ) = 1 / 2 + w by ring]
      linarith
  · show 2 * T₁ (T₂ (D₂ (D₁ z))) = _
    have h : ∀ a : ℂ, ‖a‖ = 1 / 4 → 1 / 4 ≤ dist z a := fun a ha => by
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le z a]
    rw [hD₁' _ (h _ (by norm_num)), hD₂' _ (h _ (by norm_num)), hT₂'' _ (le_trans ?_ hz),
      hT₁'' _ (le_trans ?_ hz)] <;> norm_num

/-- The planar pair of pants is homeomorphic to `holedAnnulus 1`, with the parameters of the
boundary circles. -/
private theorem exists_pants :
    ∃ e : pants.carrier ≃ₜ holedAnnulus 1,
      (∀ u : Circle, e (pants.outEnd u) = boundaryCircle 1 0 u) ∧
      (∀ u : Circle, e (pants.inEnd (.inl u)) = boundaryCircle 1 1 u⁻¹) ∧
        ∀ u : Circle, e (pants.inEnd (.inr u)) = boundaryCircle 1 2 u⁻¹ := by
  obtain ⟨ι, ⟨hι, hs, -, -⟩, hr, hl₁, hl₂, hl₀⟩ := pants_spec
  obtain ⟨F, h₁, h₂, h₀⟩ := exists_plane
  have hb₁ : F ⁻¹' ball 0 (1 / 4) = ball (-1 / 4) (1 / 12) := by
    rw [show (1 / 4 : ℝ) = 3 * (1 / 12) by norm_num, ← PlaneDiffeo.image_ball_of_dilation
      (F := F) (a := -1 / 4) (b := 0) (by norm_num) (fun z hz => ?_) le_rfl, preimage_image_eq _
        F.injective]
    simpa using h₁ _ hz
  have hb₂ : F ⁻¹' ball (3 / 4) (1 / 4) = ball (1 / 4) (1 / 12) := by
    rw [show (1 / 4 : ℝ) = 3 * (1 / 12) by norm_num, ← PlaneDiffeo.image_ball_of_dilation
      (F := F) (a := 1 / 4) (b := 3 / 4) (by norm_num) (fun z hz => ?_) le_rfl, preimage_image_eq _
        F.injective]
    simpa using h₂ _ hz
  have hb₀ : F ⁻¹' closedBall 0 2 = closedBall 0 1 := by
    ext z
    rw [mem_preimage, mem_closedBall_zero_iff, mem_closedBall_zero_iff, ← not_lt, ← not_lt,
      not_iff_not]
    constructor
    · intro h
      have hz : F (F z / 2) = F z := by
        rw [h₀ _ (by rw [norm_div]; norm_num; linarith)]
        ring
      rw [← F.injective hz, norm_div]
      norm_num
      linarith
    · intro h
      rw [h₀ _ (by linarith), norm_mul]
      norm_num
      linarith
  have hF : ∀ z, z ∈ range ι ↔ F z ∈ holedAnnulus 1 := fun z => by
    have h (c : ℂ) (r : ℝ) : r ≤ ‖F z - c‖ ↔ z ∉ F ⁻¹' ball c r := by
      rw [mem_preimage, mem_ball, dist_eq_norm, not_lt]
    rw [hr, mem_pants, h, ← sub_zero (F z), h, sub_zero, ← mem_closedBall_zero_iff, ← mem_preimage,
      hb₀, hb₁, hb₂]
    simp only [mem_ofPred_eq, mem_closedBall_zero_iff, mem_ball, dist_eq_norm, not_lt, neg_div,
      sub_neg_eq_add]
    tauto
  have hc : IsEmbedding ι := (hs.continuous.isClosedEmbedding hι).isEmbedding
  have ht : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  refine ⟨hc.toHomeomorph.trans (F.subtype hF), fun u => Subtype.ext ?_, fun u => Subtype.ext ?_,
    fun u => Subtype.ext ?_⟩
  · refine (congrArg F (hl₀ (Manifold.halfLineMk 0, u))).trans ?_
    rw [ht, Real.arctan_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul,
      h₀ _ (by rw [Circle.norm_coe]; norm_num), boundaryCircle_zero]
  · refine (congrArg F (hl₁ (Manifold.halfLineMk 0, u))).trans ?_
    rw [ht, Real.arctan_zero, zero_div, add_zero, h₁ _ (by simpa using (Circle.norm_coe u).le),
      boundaryCircle_one, inv_inv]
    push_cast
    ring
  · refine (congrArg F (hl₂ (Manifold.halfLineMk 0, u))).trans ?_
    rw [ht, Real.arctan_zero, zero_div, add_zero, h₂ _ (by simpa using (Circle.norm_coe u).le),
      boundaryCircle_two, inv_inv]
    push_cast
    ring

/-- The torus as a closed oriented surface. -/
private abbrev torus : ClosedOrientedManifold 2 where
  carrier := Manifold.FlatTorus 2
  orientation := Manifold.FlatTorus.orientation 2

/-- The point of the torus with given coordinates. -/
private def point : Circle × Circle ≃ₜ torus.carrier :=
  Manifold.FlatTorus.circleProd.symm.toHomeomorph

/-- A gluing followed by the reversal of the first circle preserves the orientation. -/
private theorem exists_diffeomorph (A : Gluing) :
    ∃ e : torus.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ circle.carrier × Circle,
      torus.orientation.Preserves (circle.orientation.prod Surface.circleOrientation) e ∧
        ∀ x, e (point x) = ((Torus.monomialMap A.1 x).1⁻¹, (Torus.monomialMap A.1 x).2) := by
  let B : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![-1, 0; 0, 1] * A.1, by
    rw [Matrix.det_mul, A.2]
    simp⟩
  let U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := Matrix.SpecialLinearGroup.toGL B
  have hU := Torus.monomialHomeo_mem_diffeoGroup
    (Surface.circleOrientation.prod Surface.circleOrientation) U B.2
  let g : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    ⟨(Torus.monomialHomeo U).toEquiv, hU.1.1.1, hU.1.1.2.1⟩
  refine ⟨Manifold.FlatTorus.circleProd.trans g, ?_, fun x => ?_⟩
  · exact Manifold.Orientation.Preserves.diffeomorph_trans (g := g)
      Manifold.FlatTorus.preserves_circleProd hU.1.1.2.2
  · show g (Manifold.FlatTorus.circleProd (Manifold.FlatTorus.circleProd.symm x)) = _
    rw [Diffeomorph.apply_symm_apply]
    show Torus.monomialMap (!![-1, 0; 0, 1] * A.1) x = _
    rw [Torus.monomialMap_mul]
    simp [Torus.monomialMap_apply]

/-- A bordism of surfaces times the circle, with the ends. -/
private theorem exists_prodCircle {M N : ClosedOrientedManifold 1} (Y : BordismB M N)
    {S S' : ClosedOrientedManifold 2} (e : S.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ M.carrier × Circle)
    (he : S.orientation.Preserves (M.orientation.prod Surface.circleOrientation) e)
    (e' : S'.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ N.carrier × Circle)
    (he' : S'.orientation.Preserves (N.orientation.prod Surface.circleOrientation) e') :
    ∃ (P : BordismB S S') (d : P.carrier ≃ₜ Y.carrier × Circle),
      (∀ p, d (P.inEnd p) = (Y.inEnd (e p).1, (e p).2)) ∧
        ∀ q, d (P.outEnd q) = (Y.outEnd (e' q).1, (e' q).2) :=
  ⟨prodCircleBordism Y e he e' he', (CircleBordism.toProd Y).toHomeomorph,
    toProd_inCollar_prodCircleBordism Y e he e' he' _,
    toProd_outCollar_prodCircleBordism Y e he e' he' _⟩

/-- The pair of pants times the circle as a bordism, whose incoming ends are the seam of a node. -/
private theorem exists_pantsBordism (A B : Gluing) :
    ∃ (P : BordismB (torus.sum torus) torus) (e : P.carrier ≃ₜ holedAnnulus 1 × Circle),
      (∀ x, e (P.outEnd (point x)) = pantsTorus 0 x) ∧
        ∀ y, e (P.inEnd (Sum.map point point y)) = nodeSeam A B y := by
  obtain ⟨h, h₀, h₁, h₂⟩ := exists_pants
  obtain ⟨a, ha, ha'⟩ := exists_diffeomorph A
  obtain ⟨b, hb, hb'⟩ := exists_diffeomorph B
  obtain ⟨P, d, hi, ho⟩ := exists_prodCircle (S := torus.sum torus) (S' := torus) pants
    (sumCircleMap (I₃ := 𝓡 2) a b) (preserves_sumCircleMap ha hb)
      Manifold.FlatTorus.circleProd Manifold.FlatTorus.preserves_circleProd
  refine ⟨P, d.trans (h.prodCongr (.refl _)), fun x => ?_, ?_⟩
  · exact (congrArg (Prod.map h id) ((ho _).trans (congrArg (Prod.map pants.outEnd id)
      (Manifold.FlatTorus.circleProd.apply_symm_apply x)))).trans (Prod.ext (h₀ x.1) rfl)
  · rintro (x | x)
    · exact (congrArg (Prod.map h id) ((hi (Sum.inl (point x))).trans
        (congrArg (Prod.map (pants.inEnd ∘ Sum.inl) id) (ha' x)))).trans
          (Prod.ext ((h₁ _).trans (congrArg _ (inv_inv _))) rfl)
    · exact (congrArg (Prod.map h id) ((hi (Sum.inr (point x))).trans
        (congrArg (Prod.map (pants.inEnd ∘ Sum.inr) id) (hb' x)))).trans
          (Prod.ext ((h₂ _).trans (congrArg _ (inv_inv _))) rfl)

/-- The solid torus as a bordism. -/
private theorem exists_solidBordism :
    ∃ W : BordismB (ClosedOrientedManifold.empty 2) torus,
      Code.solid.Realises W.carrier (W.outEnd ∘ point) := by
  obtain ⟨ι, ⟨hι, hs, -, -⟩, hr, hl⟩ := disc_spec
  obtain ⟨W, d, -, ho⟩ := exists_prodCircle (S := ClosedOrientedManifold.empty 2) (S' := torus)
    disc ⟨Equiv.equivOfIsEmpty _ _, fun x => isEmptyElim x, fun x => isEmptyElim x⟩
      (fun x => isEmptyElim x) Manifold.FlatTorus.circleProd Manifold.FlatTorus.preserves_circleProd
  let h : disc.carrier ≃ₜ closedBall (0 : ℂ) 1 :=
    (hs.continuous.isClosedEmbedding hι).isEmbedding.toHomeomorph.trans (.setCongr hr)
  refine ⟨W, (d.trans (h.prodCongr (.refl _))).symm, fun z w => (Homeomorph.eq_symm_apply _).2 ?_⟩
  refine (congrArg (Prod.map h id) ((ho _).trans (congrArg (Prod.map disc.outEnd id)
    (Manifold.FlatTorus.circleProd.apply_symm_apply (z, w))))).trans
      (Prod.ext (Subtype.ext ?_) rfl)
  exact (hl (Manifold.halfLineMk 0, z)).trans (by simp [Manifold.halfLineMk])

/-- Every tree is realised by a bordism from an empty surface to the torus. -/
private theorem exists_bordism (c : Code) :
    ∃ (E : ClosedOrientedManifold 2) (_ : IsEmpty E.carrier) (W : BordismB E torus),
      c.Realises W.carrier (W.outEnd ∘ point) := by
  induction c with
  | solid =>
    obtain ⟨W, hW⟩ := exists_solidBordism
    exact ⟨_, inferInstance, W, hW⟩
  | node A s B t hs ht =>
    obtain ⟨E, hE, W, hW⟩ := hs
    obtain ⟨E', hE', W', hW'⟩ := ht
    obtain ⟨P, e, h₀, h₁⟩ := exists_pantsBordism A B
    have hi : IsClosedEmbedding (glueInl (W.sum W') P) :=
      (continuous_glueInl _ _).isClosedEmbedding (injective_glueInl _ _)
    have hj : IsClosedEmbedding (glueInr (W.sum W') P) :=
      (continuous_glueInr _ _).isClosedEmbedding (injective_glueInr _ _)
    have h : IsGluedAlong (glueInr (W.sum W') P ∘ e.symm) (glueInl (W.sum W') P) (nodeSeam A B)
        (Sum.map (W.outEnd ∘ point) (W'.outEnd ∘ point)) := by
      refine ⟨hj.comp e.symm.isClosedEmbedding, hi, ?_, fun x z => ?_⟩
      · rw [e.symm.surjective.range_comp, union_comm, range_glueInl_union_range_glueInr]
      · refine eq_comm.trans ((glueInl_eq_glueInr_iff _ _ _ _).trans ⟨?_, ?_⟩)
        · rintro ⟨y, rfl, hy⟩
          obtain ⟨y, rfl⟩ := (point.surjective.sumMap point.surjective) y
          exact ⟨y, (e.symm_apply_eq.1 hy).trans (h₁ y), by cases y <;> rfl⟩
        · rintro ⟨y, rfl, rfl⟩
          exact ⟨Sum.map point point y, by cases y <;> rfl, e.symm_apply_eq.2 (h₁ y).symm⟩
    have hφ : (glueInr (W.sum W') P ∘ e.symm) ∘ pantsTorus 0 =
        (glue (W.sum W') P).outEnd ∘ point :=
      funext fun x => congrArg (glueInr (W.sum W') P) (e.symm_apply_eq.2 (h₀ x).symm)
    exact ⟨E.sum E', inferInstanceAs (IsEmpty (E.carrier ⊕ E'.carrier)), glue (W.sum W') P,
      hφ ▸ h.realises_node hW hW'⟩

/-- A tree is realised by a bordism from the torus, with the gluing undone. -/
private theorem exists_bordism_in (A : Gluing) (c : Code) :
    ∃ (E : ClosedOrientedManifold 2) (_ : IsEmpty E.carrier) (W : BordismB torus E),
      c.Realises W.carrier (W.inEnd ∘ point ∘ A.homeo) := by
  obtain ⟨E, hE, W, hW⟩ := exists_bordism c
  let U := A.1.nonsingInvUnit (by rw [A.2]; exact isUnit_one.neg)
  let g : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle) :=
    ⟨(Torus.monomialHomeo U⁻¹).toEquiv, Torus.contMDiff_monomialHomeo _, by
      have h := Torus.contMDiff_monomialHomeo U
      rwa [← inv_inv U, map_inv] at h⟩
  let f : torus.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ torus.carrier :=
    Manifold.FlatTorus.circleProd.trans (g.trans Manifold.FlatTorus.circleProd.symm)
  have hf : ∀ x, f (point (A.homeo x)) = point x := fun x => by
    refine congrArg point (Eq.trans ?_ ((Torus.monomialHomeo U).symm_apply_apply x))
    exact (congrArg (Torus.monomialHomeo U⁻¹)
      (Manifold.FlatTorus.circleProd.apply_symm_apply (A.homeo x))).trans
        (DFunLike.congr_fun (map_inv Torus.monomialHomeo U) _)
  have hr : W.outEnd ∘ f ∘ point ∘ A.homeo = W.outEnd ∘ point := funext fun x => congrArg _ (hf x)
  rw [← hr] at hW
  have : ConnectedSpace torus.carrier := point.surjective.connectedSpace point.continuous
  rcases torus.orientation.preserves_or_neg_of_diffeomorph torus.orientation f with h | h
  · exact ⟨E, hE, W.reverse.relabelIn f h, hW⟩
  · exact ⟨E.reverse, hE, W.mate.relabelIn (M := torus.reverse) f h, hW⟩

/-- A smooth orientation of a three-manifold gives one in local homology. -/
private theorem nonempty_orientation {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : Manifold.Orientation (𝓡∂ 3) M) :
    Nonempty (TopManifold.Orientation 3 M) := by
  let U : TopologicalSpace.Opens M :=
    ⟨(𝓡∂ 3).interior M, (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)⟩
  have hU : TopManifold.manifoldInterior 3 M = U := by
    rw [← compl_compl (U : Set M), show (U : Set M)ᶜ = (𝓡∂ 3).boundary M from
      ModelWithCorners.compl_interior, ← TopManifold.boundary_eq_modelBoundary]
    exact Set.ext fun _ => ⟨fun h => h, fun h _ => h⟩
  have : BoundarylessManifold (𝓡∂ 3) U :=
    ⟨fun x => ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val.2 x.2⟩
  obtain ⟨ρ⟩ := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡∂ 3) (M := U)).1
    ⟨o.restrictOpens U⟩
  rw [finrank_euclideanSpace_fin] at ρ
  obtain ⟨ρ', -⟩ := TopManifold.ROrientation.exists_map_eq (Homeomorph.setCongr hU)
    (Homeomorph.setCongr hU).isOpenEmbedding ρ
  refine BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation (fun x => ?_) ρ'
  rcases hM.exists_chart x.1 with ⟨e, he⟩ | ⟨e, he, h0⟩
  · have : Nonempty ↥(TopManifold.manifoldInterior 3 M) := ⟨x⟩
    have hO : IsOpen (TopManifold.manifoldInterior 3 M) := hU ▸ U.isOpen
    exact ⟨(hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e, trivial, he⟩
  · exact absurd ((TopManifold.mem_boundary_iff_of_mem_source e he).2 h0) x.2

/-- **Every rooted tree is realised by a smooth bordered manifold.** -/
theorem Code.exists_bordered (c : Code) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (_ : IsManifold (𝓡∂ 3) ∞ M) (_ : T2Space M) (φ : Circle × Circle → M),
      Nonempty (Manifold.Orientation (𝓡∂ 3) M) ∧ c.Realises M φ ∧
        BorderedFloer.IsBorderedStructure ((𝓡∂ 3).boundary M) fun x : ℝ × ℝ =>
          φ (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2)) := by
  obtain ⟨E, hE, W, hW⟩ := exists_bordism c
  have := hW.pathConnectedSpace
  have hM : TopManifold.IsTopologicalManifold 3 W.carrier :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have hW₀ := W.isClosedEmbedding_outCollar_zero.injective
  refine ⟨W.carrier, inferInstance, inferInstance, inferInstance, inferInstance,
    W.outEnd ∘ point, ⟨W.orientation⟩, hW, ⟨hM, inferInstance, inferInstance,
      nonempty_orientation hM W.orientation, TopManifold.boundary_eq_modelBoundary,
        by fun_prop, ?_, fun x y => ?_⟩⟩
  · have hs : Function.Surjective fun x : ℝ × ℝ =>
        (Circle.exp (2 * π * x.1), Circle.exp (2 * π * x.2)) := fun ⟨z, w⟩ => by
      obtain ⟨a, rfl⟩ := Circle.exp_surjective z
      obtain ⟨b, rfl⟩ := Circle.exp_surjective w
      exact ⟨(a / (2 * π), b / (2 * π)), by simp [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
    rw [W.boundary_eq, W.image_outCollar_zero, image_eq_empty.2 (eq_empty_of_isEmpty _),
      empty_union]
    exact (hs.range_comp (W.outEnd ∘ point)).trans (point.surjective.range_comp W.outEnd)
  · refine (hW₀.eq_iff.trans point.injective.eq_iff).trans ?_
    rw [Prod.mk.injEq, Circle.exp_eq_exp, Circle.exp_eq_exp]
    constructor
    · rintro ⟨⟨i, hi⟩, k, hk⟩
      refine ⟨i, k, Prod.ext ?_ ?_⟩ <;> simp <;> nlinarith [Real.pi_pos]
    · rintro ⟨i, k, rfl⟩
      exact ⟨⟨i, by simp; ring⟩, k, by simp; ring⟩

/-- **Every closed tree is realised by a smooth closed oriented manifold.** -/
theorem ClosedCode.exists_closedManifold (c : ClosedCode) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y),
      Nonempty (Manifold.Orientation (𝓡 3) Y) ∧ c.Realises Y := by
  obtain ⟨s, A, t⟩ := c
  obtain ⟨E, hE, W, hW⟩ := exists_bordism s
  obtain ⟨E', hE', W', hW'⟩ := exists_bordism_in A t
  have hi : IsClosedEmbedding (glueInl W W') :=
    (continuous_glueInl _ _).isClosedEmbedding (injective_glueInl _ _)
  have hj : IsClosedEmbedding (glueInr W W') :=
    (continuous_glueInr _ _).isClosedEmbedding (injective_glueInr _ _)
  have h : IsGluedAlong (glueInl W W') (glueInr W W') ((W.outEnd ∘ point) ∘ A.homeo)
      (W'.inEnd ∘ point ∘ A.homeo) := by
    refine ⟨hi, hj, range_glueInl_union_range_glueInr _ _, fun x z =>
      (glueInl_eq_glueInr_iff _ _ _ _).trans ⟨?_, ?_⟩⟩
    · rintro ⟨y, rfl, rfl⟩
      obtain ⟨y, rfl⟩ := (A.homeo.trans point).surjective y
      exact ⟨y, rfl, rfl⟩
    · rintro ⟨y, rfl, rfl⟩
      exact ⟨_, rfl, rfl⟩
  have hY := h.realises_closedCode hW hW'
  have := hW.pathConnectedSpace
  have := hW'.pathConnectedSpace
  have : ConnectedSpace (glue W W').carrier := by
    have hc : IsConnected (range (glueInl W W') ∪ range (glueInr W W')) :=
      (isConnected_range hi.continuous).union ⟨_, ⟨_, rfl⟩, _,
        ((h.eq_iff _ _).2 ⟨1, rfl, rfl⟩).symm⟩ (isConnected_range hj.continuous)
    rwa [h.cover, ← connectedSpace_iff_univ] at hc
  let e := Manifold.OverEuclidean.diffeomorph 3 (glue W W').carrier (∞ : WithTop ℕ∞)
  refine ⟨Manifold.OverEuclidean 3 (glue W W').carrier, inferInstance, inferInstance, inferInstance,
    e.toHomeomorph.t2Space, e.toHomeomorph.compactSpace,
    e.surjective.connectedSpace e.continuous,
    ⟨Manifold.OverEuclidean.orientation 3 (glue W W').orientation⟩, hY.congr e.toHomeomorph⟩

end FurtherProofs.GraphManifold
