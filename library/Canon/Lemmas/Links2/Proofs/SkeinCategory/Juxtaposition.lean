import Canon.Lemmas.Links2.Proofs.SkeinCategory.ElementaryGraph
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.Other.Proofs.Lemmas.Analysis.IncreasingFixedOutside
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Juxtaposed
import Canon.RibbonGraph.Monoidal

/-!
# Juxtaposition over the plane and over the square

The proofs put two ribbon diagrams over the plane side by side after squeezing the plane onto its
two halves, `Canon.RibbonIsotopyCategory.juxtaposeHom`.  Officially two diagrams over the square are
put side by side after halving the square, `RibbonGraphB.Diagram.IsTensor`.  In the coordinates of
`Published2.Links.SkeinCategory.HasSlabPicture` the two agree, once the ends slide from the halves
of the square to those of the plane.  So do the functors that put vertical ribbons on the right, and
the unit objects.

## Main definitions and results

* `Published2.Links.SkeinCategory.HasJuxtaposedClass`: a diagram over the square has a given class
  between juxtaposed objects of the plane.
* `Published2.Links.SkeinCategory.hasJuxtaposedClass_of_isTensor`: the juxtaposition of two diagrams
  over the square has the juxtaposed class.
* `Published2.Links.SkeinCategory.exists_hasJuxtaposedClass_whiskerRight`: the same with vertical
  ribbons on the right.
* `Published2.Links.SkeinCategory.hasSlabPicture_noPoints_iff`: the object without points is the
  empty boundary.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (CouponColour SkeinObject SkeinDiagram RibbonIsotopyCategory)
open Canon.Skein (RibbonPicture)
open Canon.Skein.SlabDiagram
open Canon.Skein.PlaneGraphs
open RibbonGraphB (Boundary Diagram Block det3 openSquare)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B A' B' : Boundary V}

/-- The coordinates in the cube over the square are differentiable. -/
theorem differentiable_cubePoint : Differentiable ℝ cubePoint := by
  unfold cubePoint
  fun_prop

/-- The image of a diagram over the square under a block has the image of its picture under a map
that is the block near the points of the diagram. -/
theorem HasSlabPicture.moveBy {F : Diagram A B}
    {P : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)}
    (h : HasSlabPicture F P) (hP : ∀ d ∈ P.ribbons, d.framed.1 = d.direction.1) {m : Block}
    (hdet : 0 < m.det) (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare)
    {f : Plane × ℝ → Plane × ℝ} (hf : MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f)
    (hfm : ∀ z, cubePoint z ∈ F.support →
      cubePoint ∘ f =ᶠ[𝓝 z] Block.tube (fun _ => m) ∘ cubePoint) :
    HasSlabPicture (F.moveBy m hdet hm) (P.map f) := by
  have hc : Differentiable ℝ cubePoint := differentiable_cubePoint
  have hf' : Differentiable ℝ f := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hf
    exact mdifferentiable_iff_differentiable.1 hf
  have hd (z : Plane × ℝ) (hz : cubePoint z ∈ F.support) (w : Plane × ℝ) :
      fderiv ℝ cubePoint (f z) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f z w) =
        m.linTube (fderiv ℝ cubePoint z w) := by
    have e : mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f z = fderiv ℝ f z := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    have h1 := ((hc _).hasFDerivAt.comp z (hf' z).hasFDerivAt).unique
      ((((Block.contDiff_tube_const m).differentiable (by simp) _).hasFDerivAt.comp z
        (hc z).hasFDerivAt).congr_of_eventuallyEq (hfm z hz))
    rw [e, ← Block.fderiv_tube_const m (cubePoint z)]
    exact DFunLike.congr_fun h1 w
  have hfig := F.figure_moveBy m hdet hm
  refine ⟨?_, ?_, ?_⟩
  · refine (congrArg Prod.snd hfig).trans ?_
    show (fun w => (Block.tube (fun _ => m) ∘ w.1, w.2)) '' F.couponFigure = _
    rw [h.coupons_eq, image_image]
    show _ = _ '' ((fun c => (f ∘ c.1, c.2)) '' P.coupons)
    rw [image_image]
    refine image_congr fun c hc => Prod.ext (funext fun q => ?_) rfl
    have hq : _ ∈ F.couponFigure := h.coupons_eq ▸ mem_image_of_mem _ hc
    exact (hfm _ (F.apply_mem_support_of_mem_figure hq q)).eq_of_nhds.symm
  · intro z hz
    rw [show (F.moveBy m hdet hm).strandFigure = _ from congrArg Prod.fst hfig] at hz
    obtain ⟨z, hz, rfl⟩ := hz
    obtain ⟨d, hd', h1, h2, h3, h4⟩ := h.exists_ribbon z hz
    have hs := F.fst_mem_support_of_mem_figure hz
    rw [← h1] at hs
    have hs' : cubePoint d.framed.1 ∈ F.support := (hP d hd').symm ▸ hs
    refine ⟨_, mem_image_of_mem _ hd', ?_, ?_, h3, ?_⟩
    · exact (hfm _ hs).eq_of_nhds.trans (congrArg _ h1)
    · exact (hd _ hs _).trans ((congrArg _ h2).trans (Block.fderiv_tube_const m _ _).symm)
    · refine (mul_pos hdet h4).trans_eq ((Block.det3_linTube m _ _ _).symm.trans ?_)
      exact (congrArg₂ (fun a b => det3 a b _) (Block.fderiv_tube_const m _ _).symm
        (hd _ hs' _).symm).trans (congrArg (det3 _ _) (Block.fderiv_tube_const m _ _).symm)
  · rintro _ ⟨d, hd', rfl⟩
    obtain ⟨n, hn⟩ := h.exists_strand d hd'
    have hs := F.fst_mem_support_of_mem_figure hn
    refine ⟨m.linTube n, ?_⟩
    rw [show (F.moveBy m hdet hm).strandFigure = _ from congrArg Prod.fst hfig]
    refine ⟨_, hn, Prod.ext (hfm _ hs).eq_of_nhds.symm (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · exact (Block.fderiv_tube_const m _ _).trans (hd _ hs _).symm
    · exact Block.fderiv_tube_const m _ _

/-- A diagram that consists of two diagrams has their pictures taken together. -/
theorem HasSlabPicture.union {A'' B'' : Boundary V} {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram A'' B''}
    {P Q : RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)}
    (hF : HasSlabPicture F P) (hG : HasSlabPicture G Q) (h : H.figure = F.figure ⊔ G.figure) :
    HasSlabPicture H (P.union Q) := by
  have h1 : H.strandFigure = F.strandFigure ∪ G.strandFigure := congrArg Prod.fst h
  have h2 : H.couponFigure = F.couponFigure ∪ G.couponFigure := congrArg Prod.snd h
  refine ⟨?_, ?_, ?_⟩
  · rw [h2, hF.coupons_eq, hG.coupons_eq]
    exact (image_union ..).symm
  · rw [h1]
    rintro z (hz | hz)
    · obtain ⟨d, hd, h⟩ := hF.exists_ribbon z hz
      exact ⟨d, .inl hd, h⟩
    · obtain ⟨d, hd, h⟩ := hG.exists_ribbon z hz
      exact ⟨d, .inr hd, h⟩
  · rw [h1]
    rintro d (hd | hd)
    · exact (hF.exists_strand d hd).imp fun _ => .inl
    · exact (hG.exists_strand d hd).imp fun _ => .inr

/-- The two halves of the square in the coordinates of the plane: two summands are placed along the
first coordinate by maps that are halving and a move, up to the distance `δ` from the end. -/
theorem exists_lineConfiguration {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : LineConfiguration 2, (∀ x ≤ 1 - δ, c.line 0 x = (x - 1) / 2) ∧
      ∀ x, δ - 1 ≤ x → c.line 1 x = (x + 1) / 2 := by
  have hf (x : ℝ) : HasDerivAt (fun x : ℝ => (x - 1) / 2) (1 / 2) x :=
    ((hasDerivAt_id x).sub_const 1).div_const 2
  have hg (x : ℝ) : HasDerivAt (fun x : ℝ => -(δ / 4) * Real.exp (-(x - 1)))
      (δ / 4 * Real.exp (-(x - 1))) x := by
    simpa using (((hasDerivAt_id x).sub_const 1).neg.exp.const_mul (-(δ / 4)))
  obtain ⟨h, hh, hd, h0, h1⟩ := Canon.exists_increasing_join (a := 1 - δ) (b := 1)
    (f := fun x => (x - 1) / 2) (g := fun x => -(δ / 4) * Real.exp (-(x - 1))) (by linarith)
    (by fun_prop) (by fun_prop) (fun x => by rw [(hf x).deriv]; norm_num)
    (fun x => by rw [(hg x).deriv]; positivity) (by norm_num; linarith)
  have hneg (x : ℝ) : h x < 0 := by
    refine ((strictMono_of_deriv_pos hd).monotone (le_max_left x 1)).trans_lt ?_
    rw [h1 _ (le_max_right x 1)]
    have := Real.exp_pos (-(max x 1 - 1))
    nlinarith
  have hd' (x : ℝ) : deriv (fun x => -h (-x)) x = deriv h (-x) := by
    rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
  refine ⟨⟨![h, fun x => -h (-x)], Fin.forall_fin_two.2 ⟨hh, (hh.comp contDiff_neg).neg⟩,
    Fin.forall_fin_two.2 ⟨hd, fun x => (hd _).trans_eq (hd' x).symm⟩, ?_⟩, h0, fun x hx => ?_⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd h (lt_irrefl _),
      fun _ x y => (hneg x).trans (neg_pos.2 (hneg _))⟩,
      Fin.forall_fin_two.2 ⟨fun h => absurd h (by decide), fun h => absurd h (lt_irrefl _)⟩⟩
  · show -h (-x) = _
    rw [h0 (-x) (by linarith)]
    ring

/-- Objects are placed by every configuration. -/
theorem exists_isArranged {n : ℕ} (c : LineConfiguration n)
    (X : Fin n → SkeinObject V (𝓡 2) Plane) : ∃ Z, c.IsArranged X Z := by
  let M := LineConfiguration.arrangement (fun _ : ℝ => c) (LineConfiguration.isSmoothFamily_const c)
  refine ⟨SkeinObject.sigma (fun j => M.moveObject 0 j (X j)) fun j k i l h => ?_, fun J => ?_⟩
  · by_contra hjk
    exact M.disjoint 0 (mem_univ _) j k hjk _ _ h
  · refine (SkeinObject.column_sigma _ _ J).trans (congrArg _ (funext fun j => ?_))
    exact ((SkeinObject.isMovedTo_pushforward ..).column_map (M.isImmersionFamily j)
      fun _ _ => Eventually.of_forall fun _ => rfl).symm

open Canon.Skein.PlaneGraphs.LineConfiguration in
/-- The diagram `H` over the square **has the class** `f` of diagrams over the plane between
juxtaposed objects: it has the picture of a diagram whose ends are the points of the two summands,
placed next to each other, and `f` is the class of that diagram after the summands slide to the two
halves of the plane. -/
def HasJuxtaposedClass (H : Diagram A B) {X Y X' Y' : SkeinObject V (𝓡 2) Plane}
    (f : RibbonIsotopyCategory.obj (X.juxtapose X') ⟶
      RibbonIsotopyCategory.obj (Y.juxtapose Y')) : Prop :=
  ∃ (c : LineConfiguration 2) (P Q : SkeinObject V (𝓡 2) Plane)
    (hP : c.IsArranged ![X, X'] P) (hQ : c.IsArranged ![Y, Y'] Q) (U : SkeinDiagram P Q),
    HasSlabPicture H U.picture ∧
      RibbonIsotopyCategory.mk U ≫ (slideIso c halves hQ (isArranged_halves _)).hom =
        (slideIso c halves hP (isArranged_halves _)).hom ≫ f

open Canon.Skein.PlaneGraphs.LineConfiguration in
/-- **Juxtapositions agree.** If two diagrams over the square have the pictures of two diagrams over
the plane, then their juxtaposition has the class of the juxtaposition of these. -/
theorem hasJuxtaposedClass_of_isTensor {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (h : F.IsTensor G H)
    {X Y X' Y' : SkeinObject V (𝓡 2) Plane} {T : SkeinDiagram X Y} {T' : SkeinDiagram X' Y'}
    (hT : HasSlabPicture F T.picture) (hT' : HasSlabPicture G T'.picture) :
    HasJuxtaposedClass H (RibbonIsotopyCategory.juxtaposeHom (RibbonIsotopyCategory.mk T)
      (RibbonIsotopyCategory.mk T')) := by
  obtain ⟨δ, hδ, hF, hG⟩ : ∃ δ > (0 : ℝ), (∀ p ∈ F.support, p.2.1 < 1 - δ) ∧
      ∀ p ∈ G.support, δ < p.2.1 := by
    obtain ⟨δ, hδ, h0⟩ := Diagram.exists_pos_lt_of_isCompact F.isCompact_support
      (f := fun p => 1 - p.2.1) (by fun_prop) fun p hp =>
        sub_pos.2 (F.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2.2
    obtain ⟨ε, hε, h1⟩ := Diagram.exists_pos_lt_of_isCompact G.isCompact_support
      (f := fun p => p.2.1) (by fun_prop) fun p hp =>
        (G.mem_openSquare_and_mem_Icc_of_mem_support hp).1.2.1
    exact ⟨min δ ε, lt_min hδ hε, fun p hp => lt_sub_comm.1 ((min_le_left _ _).trans_lt (h0 p hp)),
      fun p hp => (min_le_right _ _).trans_lt (h1 p hp)⟩
  obtain ⟨c, h0, h1⟩ := exists_lineConfiguration (δ := 2 * δ) (by linarith)
  obtain ⟨P, hP⟩ := exists_isArranged c ![X, X']
  obtain ⟨Q, hQ⟩ := exists_isArranged c ![Y, Y']
  let S : ∀ j, SkeinDiagram (![X, X'] j) (![Y, Y'] j) := Fin.cases T (Fin.cases T' fun i => i.elim0)
  obtain ⟨U, hU⟩ := exists_picture hP hQ S
  refine ⟨c, P, Q, hP, hQ, U, ?_, ?_⟩
  · rw [hU, RibbonPicture.iUnion_two]
    obtain ⟨hdet, hm, -⟩ := Block.isConfig_halves
    have hp {X Y : SkeinObject V (𝓡 2) Plane} (T : SkeinDiagram X Y) :
        ∀ d ∈ T.picture.ribbons, d.framed.1 = d.direction.1 := by
      rintro _ ⟨e, t, ht, r, hr, rfl⟩
      rfl
    have hx : Continuous fun w : Plane × ℝ => w.1 0 := by fun_prop
    refine (hT.moveBy (hp T) (hdet 0) (hm 0) (mdifferentiable_prodMap_productMap
      (c.contDiff_line 0)) fun z hz => ?_).union (hT'.moveBy (hp T') (hdet 1) (hm 1)
      (mdifferentiable_prodMap_productMap (c.contDiff_line 1)) fun z hz => ?_) ?_
    · have hz' : z.1 0 < 1 - 2 * δ := by
        have : (1 + z.1 0) / 2 < 1 - δ := hF _ hz
        linarith
      filter_upwards [hx.continuousAt.eventually (gt_mem_nhds hz')] with w hw
      simp [cubePoint, Block.tube, Block.lHalf, Block.app_rect, h0 _ hw.le]
      ring
    · have hz' : 2 * δ - 1 < z.1 0 := by
        have : δ < (1 + z.1 0) / 2 := hG _ hz
        linarith
      filter_upwards [hx.continuousAt.eventually (lt_mem_nhds hz')] with w hw
      simp [cubePoint, Block.tube, Block.rHalf, Block.app_rect, h1 _ hw.le]
      ring
    · rw [Diagram.figure_moveBy, Diagram.figure_moveBy]
      exact h
  · rw [mk_eq_slide_self hP hQ hU]
    refine (slide_natural hP hQ (isArranged_halves _) (isArranged_halves _) S).trans ?_
    rw [← RibbonIsotopyCategory.juxtaposeHom_slide_halves]
    rfl

/-- **The unit objects agree.** Vertical ribbons over a boundary of the square have the picture of
the lines over the object without points exactly when the boundary is empty. -/
theorem hasSlabPicture_noPoints_iff {E : Diagram A A} (hE : E.IsVertical) :
    HasSlabPicture E ((SkeinObject.noPoints V).column (CouponColour V) (Icc 0 1)) ↔
      A = Boundary.empty := by
  rw [SkeinObject.column_noPoints]
  constructor
  · intro h
    have hA : A.pts = ∅ := by
      refine eq_empty_of_forall_notMem fun a ha => ?_
      have hz := (Set.ext_iff.1 (congrArg Prod.fst hE) _).2
        ⟨a, ha, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
      obtain ⟨d, hd, -⟩ := h.exists_ribbon _ hz
      exact hd
    cases A
    subst hA
    rfl
  · rintro rfl
    have h1 : E.strandFigure = ∅ := by
      refine (congrArg Prod.fst hE).trans (eq_empty_of_forall_notMem ?_)
      rintro z ⟨a, ha, -⟩
      exact ha
    exact ⟨(congrArg Prod.snd hE).trans (image_empty _).symm, fun z hz => (h1 ▸ hz).elim,
      fun d hd => hd.elim⟩

open RibbonGraphB in
/-- **Juxtaposition with vertical ribbons agrees.** In a monoidal structure given by juxtaposition,
let a diagram `F` over the square have the picture of a diagram over the plane, and let vertical
ribbons over `A'` have the picture of the lines over `X'`. Then the morphism of `F`, whiskered with
`A'` on the right, is given by a diagram with the class that `juxtaposeRight X'` gives. -/
theorem exists_hasJuxtaposedClass_whiskerRight {k : Type*} [CommRing k]
    {M : MonoidalCategory (RibbonCat k V)} (hM : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    {F : Diagram A B} {X Y X' : SkeinObject V (𝓡 2) Plane} {T : SkeinDiagram X Y}
    (hT : HasSlabPicture F T.picture) {E : Diagram A' A'} (hE : E.IsVertical)
    (hX' : HasSlabPicture E (X'.column (CouponColour V) (Icc 0 1))) :
    ∃ H : Diagram (A.tensor A') (B.tensor A'),
      Arrow.mk (M.whiskerRight (F.hom k) A') = Arrow.mk (H.hom k) ∧
        HasJuxtaposedClass H (X := X) (Y := Y) (X' := X') (Y' := X')
          ((RibbonIsotopyCategory.juxtaposeRight X').map (RibbonIsotopyCategory.mk T)) := by
  let := M
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hM
  obtain ⟨H, hH, e⟩ := h F E
  refine ⟨H, ?_, ?_⟩
  · rw [← e, ← show 𝟙 _ = E.hom k from RibbonCat.idHom_eq k hE]
    exact congrArg Arrow.mk (MonoidalCategory.tensorHom_id _ _).symm
  · let S : ∀ j, SkeinDiagram (![X, X'] j) (![Y, X'] j) :=
      Fin.cases T (Fin.cases (.lines X') fun i => i.elim0)
    exact (congrArg (HasJuxtaposedClass H) ((Category.id_comp _).trans
      (RibbonIsotopyCategory.juxtaposeHom_slide_halves S).symm)).mpr
      (hasJuxtaposedClass_of_isTensor hH hT
        ((SkeinDiagram.isVerticalLines_lines X').symm ▸ hX'))

end Published2.Links.SkeinCategory

end
