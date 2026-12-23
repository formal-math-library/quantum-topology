import Canon.Lemmas.Links2.Proofs.SkeinCategory.Juxtaposition
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator

/-!
# The associator and the unitors of juxtaposition, over the plane and over the square

In the proofs the vertical ribbons over juxtaposed objects of the plane slide from one nesting of
its two halves to the other, `Canon.RibbonIsotopyCategory.associatorIso`, and those over an object
next to no points slide to the whole plane, `Canon.RibbonIsotopyCategory.leftUnitorIso` and
`Canon.RibbonIsotopyCategory.rightUnitorIso`.  Officially these diagrams lie over the square: the
associator and the unitors of a monoidal structure with
`RibbonGraphB.RibbonCat.IsCrossingTwist.IsJuxtaposition`.  In the coordinates of
`Published2.Links.SkeinCategory.HasSlabPicture` the two agree, once the ends slide from the strips
of the square to those of the plane.

## Main definitions and results

* `Published2.Links.SkeinCategory.HasPlacedClass`: a diagram over the square has a given class
  between objects placed along the plane.
* `Published2.Links.SkeinCategory.hasPlacedClass_slide`: diagrams that slide together between strips
  of the square have the class of the slide over the plane.
* `Published2.Links.SkeinCategory.exists_hasPlacedClass_associatorIso`,
  `Published2.Links.SkeinCategory.exists_hasPlacedClass_leftUnitorIso`,
  `Published2.Links.SkeinCategory.exists_hasPlacedClass_rightUnitorIso`: the associators and the
  unitors agree.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (CouponColour SkeinObject SkeinDiagram RibbonIsotopyCategory Arrangement)
open Canon.Skein (RibbonPicture)
open Canon.Skein.SlabDiagram
open Canon.Skein.PlaneGraphs
open RibbonGraphB (Boundary Diagram Block det3 openSquare smoothStep)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Diagrams over the square which are carried along paths of blocks and form one diagram have the
images of their pictures under maps that are those of the paths near the points of the diagrams. -/
theorem hasSlabPicture_iUnion {κ : Type*} {A B : κ → Boundary V} {F : ∀ j, Diagram (A j) (B j)}
    {P : κ → RibbonPicture V (CouponColour V) ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ)}
    (h : ∀ j, HasSlabPicture (F j) (P j))
    (hP : ∀ j, ∀ d ∈ (P j).ribbons, d.framed.1 = d.direction.1) {m : κ → ℝ → Block}
    (hm : ∀ j, ContDiff ℝ ∞ (m j)) (hdet : ∀ j t, 0 < (m j t).det)
    {f : κ → Plane × ℝ → Plane × ℝ}
    (hf : ∀ j, MDifferentiable ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (f j))
    (hfm : ∀ j z, cubePoint z ∈ (F j).support →
      cubePoint ∘ f j =ᶠ[𝓝 z] Block.tube (m j) ∘ cubePoint)
    {X Y : Boundary V} {H : Diagram X Y}
    (hH : H.figure = ⨆ j, (F j).figure.map (Block.tube (m j))) :
    HasSlabPicture H (RibbonPicture.iUnion fun j => (P j).map (f j)) := by
  have hc : Differentiable ℝ cubePoint := differentiable_cubePoint
  have hf' (j : κ) : Differentiable ℝ (f j) := by
    have := hf j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at this
    exact mdifferentiable_iff_differentiable.1 this
  have hd (j : κ) (z : Plane × ℝ) (hz : cubePoint z ∈ (F j).support) (w : Plane × ℝ) :
      fderiv ℝ cubePoint (f j z) (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (f j) z w) =
        fderiv ℝ (Block.tube (m j)) (cubePoint z) (fderiv ℝ cubePoint z w) := by
    have e : mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) (f j) z = fderiv ℝ (f j) z := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    have h1 := ((hc _).hasFDerivAt.comp z (hf' j z).hasFDerivAt).unique
      ((((Block.contDiff_tube (hm j)).differentiable (by simp) _).hasFDerivAt.comp z
        (hc z).hasFDerivAt).congr_of_eventuallyEq (hfm j z hz))
    rw [e]
    exact DFunLike.congr_fun h1 w
  have h1 : H.strandFigure = ⋃ j, ((F j).figure.map (Block.tube (m j))).1 :=
    (congrArg Prod.fst hH).trans (Prod.fst_iSup _)
  have h2 : H.couponFigure = ⋃ j, ((F j).figure.map (Block.tube (m j))).2 :=
    (congrArg Prod.snd hH).trans (Prod.snd_iSup _)
  refine ⟨?_, ?_, ?_⟩
  · rw [h2]
    show _ = _ '' ⋃ j, _
    rw [image_iUnion]
    refine iUnion_congr fun j => ?_
    show (fun w => (Block.tube (m j) ∘ w.1, w.2)) '' (F j).couponFigure = _
    rw [(h j).coupons_eq, image_image]
    show _ = _ '' ((fun c => (f j ∘ c.1, c.2)) '' (P j).coupons)
    rw [image_image]
    refine image_congr fun c hc => Prod.ext (funext fun q => ?_) rfl
    have hq : _ ∈ (F j).couponFigure := (h j).coupons_eq ▸ mem_image_of_mem _ hc
    exact (hfm j _ ((F j).apply_mem_support_of_mem_figure hq q)).eq_of_nhds.symm
  · intro z' hz'
    obtain ⟨j, z, hz, rfl⟩ := mem_iUnion.1 (h1 ▸ hz')
    obtain ⟨d, hd', h1, h2, h3, h4⟩ := (h j).exists_ribbon z hz
    have hs := (F j).fst_mem_support_of_mem_figure hz
    rw [← h1] at hs
    have hs' : cubePoint d.framed.1 ∈ (F j).support := (hP j d hd').symm ▸ hs
    refine ⟨_, mem_iUnion.2 ⟨j, mem_image_of_mem _ hd'⟩, ?_, ?_, h3, ?_⟩
    · exact (hfm j _ hs).eq_of_nhds.trans (congrArg _ h1)
    · exact (hd j _ hs _).trans (by rw [h1, h2])
    · have e := (hd j _ hs' d.framed.2).trans (congrArg
        (fun p => fderiv ℝ (Block.tube (m j)) p (fderiv ℝ cubePoint d.framed.1 d.framed.2))
        ((congrArg cubePoint (hP j d hd')).trans h1))
      refine ((mul_pos (hdet j _) h4).trans_eq
        (Block.det3_fderiv_tube (hm j) z.1 _ _ _).symm).trans_eq ?_
      exact congrArg (fun a => det3 (fderiv ℝ (Block.tube (m j)) z.1 z.2.1) a
        (fderiv ℝ (Block.tube (m j)) z.1 z.2.2.1)) e.symm
  · intro d' hd₀
    obtain ⟨j, d, hd', rfl⟩ := mem_iUnion.1 hd₀
    obtain ⟨n, hn⟩ := (h j).exists_strand d hd'
    have hs := (F j).fst_mem_support_of_mem_figure hn
    refine ⟨fderiv ℝ (Block.tube (m j)) (cubePoint d.direction.1) n, ?_⟩
    rw [h1]
    refine mem_iUnion.2 ⟨j, _, hn, Prod.ext (hfm j _ hs).eq_of_nhds.symm (Prod.ext ?_ rfl)⟩
    exact (hd j _ hs _).symm

/-- An increasing map of the line into the interval from `-1` to `1` that fixes the points whose
distance from the ends is at least `δ`. -/
theorem exists_increasing_mem_Ioo {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ s : ℝ → ℝ, ContDiff ℝ ∞ s ∧ (∀ x, 0 < deriv s x) ∧ (∀ x, s x ∈ Ioo (-1 : ℝ) 1) ∧
      ∀ x ∈ Icc (δ - 1) (1 - δ), s x = x := by
  have hg (x : ℝ) : HasDerivAt (fun x : ℝ => 1 - δ / 2 * Real.exp (-(x - 1)))
      (δ / 2 * Real.exp (-(x - 1))) x := by
    simpa using ((((hasDerivAt_id x).sub_const 1).neg.exp.const_mul (δ / 2)).const_sub 1)
  obtain ⟨k, hk, hk', h0, h1⟩ := Canon.exists_increasing_join (a := 1 - δ) (b := 1) (f := id)
    (g := fun x => 1 - δ / 2 * Real.exp (-(x - 1))) (by linarith) contDiff_id (by fun_prop)
    (fun x => by simp) (fun x => by rw [(hg x).deriv]; positivity) (by simp; linarith)
  have hmono : StrictMono k := strictMono_of_deriv_pos hk'
  have hlt (x : ℝ) : k x < 1 := by
    refine (hmono.monotone (le_max_left x 1)).trans_lt ?_
    rw [h1 _ (le_max_right x 1)]
    have := Real.exp_pos (-(max x 1 - 1))
    nlinarith
  have hd (x : ℝ) : HasDerivAt (fun x => -k (-k x)) (deriv k (-k x) * deriv k x) x := by
    have h (x : ℝ) := (hk.differentiable (by simp) x).hasDerivAt
    exact ((h (-k x)).comp x (h x).neg).neg.congr_deriv (by ring)
  refine ⟨fun x => -k (-k x), (hk.comp hk.neg).neg, fun x => ?_, fun x => ⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [(hd x).deriv]
    exact mul_pos (hk' _) (hk' _)
  · exact neg_lt_neg (hlt _)
  · have h2 : k (-1) = -1 := h0 _ (by linarith)
    have h3 := hmono (neg_lt_neg (hlt x))
    rw [h2] at h3
    linarith
  · show -k (-k x) = x
    rw [h0 x hx.2, id, h0 (-x) (by linarith [hx.1]), id, neg_neg]

/-- A path of heights whose time is the step of the official slides. -/
theorem exists_isHeightPath_smoothStep : ∃ a : ℝ → ℝ, Canon.IsHeightPath a 0 2 ∧
    ∀ h, Real.smoothTransition (a h) = smoothStep (1 / 3) (2 / 3) h := by
  have h1 : (1 / 6 : ℝ) < 1 / 3 := by norm_num
  have h2 : (2 / 3 : ℝ) < 5 / 6 := by norm_num
  refine ⟨fun h => smoothStep (1 / 6) (1 / 3) h * (1 - smoothStep (2 / 3) (5 / 6) h) * (3 * h - 1) +
    2 * smoothStep (2 / 3) (5 / 6) h, ⟨?_, 1 / 6, by norm_num, fun h hh => ?_, fun h hh => ?_⟩,
    fun h => ?_⟩
  · exact (((RibbonGraphB.contDiff_smoothStep _ _).mul (contDiff_const.sub
      (RibbonGraphB.contDiff_smoothStep _ _))).mul ((contDiff_const.mul contDiff_id).sub
      contDiff_const)).add (contDiff_const.mul (RibbonGraphB.contDiff_smoothStep _ _))
  · rw [RibbonGraphB.smoothStep_of_le h1 hh,
      RibbonGraphB.smoothStep_of_le h2 (hh.trans (by norm_num))]
    ring
  · rw [RibbonGraphB.smoothStep_of_ge h2 (by linarith)]
    ring
  · dsimp only
    rcases le_total h (1 / 3) with h3 | h3
    · rw [RibbonGraphB.smoothStep_of_le (by norm_num) h3,
        RibbonGraphB.smoothStep_of_le h2 (h3.trans (by norm_num))]
      refine Real.smoothTransition.zero_of_nonpos ?_
      have := RibbonGraphB.smoothStep_nonneg (1 / 6) (1 / 3) h
      nlinarith
    rcases le_total h (2 / 3) with h4 | h4
    · rw [RibbonGraphB.smoothStep_of_ge h1 h3, RibbonGraphB.smoothStep_of_le h2 h4, smoothStep]
      congr 1
      ring
    · rw [RibbonGraphB.smoothStep_of_ge (by norm_num) h4, RibbonGraphB.smoothStep_of_ge h1 h3]
      refine Real.smoothTransition.one_of_one_le ?_
      have := RibbonGraphB.smoothStep_nonneg (2 / 3) (5 / 6) h
      have := RibbonGraphB.smoothStep_le_one (2 / 3) (5 / 6) h
      nlinarith

/-- Summands are placed along the first coordinate by an increasing map into the interval from `-1`
to `1`, followed by affine maps onto disjoint parts of it. -/
theorem exists_lineConfiguration_affine {n : ℕ} {b h : Fin n → ℝ} (hh : ∀ j, 0 < h j)
    (hb : ∀ j k, j < k → b j + h j ≤ b k) {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s)
    (hs' : ∀ x, 0 < deriv s x) (hs1 : ∀ x, s x ∈ Ioo (-1 : ℝ) 1) :
    ∃ c : LineConfiguration n, ∀ j x, c.line j x = 2 * b j + h j * (1 + s x) - 1 := by
  refine ⟨⟨fun j x => 2 * b j + h j * (1 + s x) - 1, fun j => (contDiff_const.add
    (contDiff_const.mul (contDiff_const.add hs))).sub contDiff_const, fun j x => ?_,
    fun j k hjk x y => ?_⟩, fun _ _ => rfl⟩
  · have := (((((hs.differentiable (by simp) x).hasDerivAt.const_add 1).const_mul (h j)).const_add
      (2 * b j)).sub_const 1).deriv
    exact (mul_pos (hh j) (hs' x)).trans_eq this.symm
  · have := hb j k hjk
    have := mul_pos (hh j) (sub_pos.2 (hs1 x).2)
    have := mul_pos (hh k) (neg_lt_iff_pos_add.1 (hs1 y).1)
    linarith

open Canon.Skein.PlaneGraphs.LineConfiguration

variable {n : ℕ} {X Y : Fin n → SkeinObject V (𝓡 2) Plane} {Z W P Q : SkeinObject V (𝓡 2) Plane}
  {c d e : LineConfiguration n}

/-- Slides compose with slides of lines on top. -/
theorem slide_comp_slideIso (hP : c.IsArranged X P) (hQ : d.IsArranged Y Q)
    (hW : e.IsArranged Y W) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    slide c d hP hQ T ≫ (slideIso d e hQ hW).hom = slide c e hP hW T := by
  choose U hU hst using fun j => (T j).exists_isIsotopic_isStack_lines
  exact (slide_comp hP hQ hW hst).trans (slide_congr _ _ hU).symm

/-- Slides compose with slides of lines at the bottom. -/
theorem slideIso_comp_slide (hP : c.IsArranged X P) (hZ : d.IsArranged X Z)
    (hW : e.IsArranged Y W) (T : ∀ j, SkeinDiagram (X j) (Y j)) :
    (slideIso c d hP hZ).hom ≫ slide d e hZ hW T = slide c e hP hW T := by
  choose U hU hst using fun j => (T j).exists_isIsotopic_lines_isStack
  exact (slide_comp hP hZ hW hst).trans (slide_congr _ _ hU).symm

/-- The diagram `H` over the square **has the class** `f` of diagrams over the plane between objects
placed by configurations: it has the picture of a diagram whose ends are the points of the same
summands, placed next to each other, and `f` is the class of that diagram after the summands slide
to the places of the configurations. -/
def HasPlacedClass {A B : Boundary V} (H : Diagram A B) (hZ : c.IsArranged X Z)
    (hW : d.IsArranged Y W) (f : RibbonIsotopyCategory.obj Z ⟶ RibbonIsotopyCategory.obj W) :
    Prop :=
  ∃ (c' d' : LineConfiguration n) (P Q : SkeinObject V (𝓡 2) Plane) (hP : c'.IsArranged X P)
    (hQ : d'.IsArranged Y Q) (U : SkeinDiagram P Q), HasSlabPicture H U.picture ∧
      RibbonIsotopyCategory.mk U ≫ (slideIso d' d hQ hW).hom = (slideIso c' c hP hZ).hom ≫ f

/-- **Slides agree.** Diagrams over the square slide from strips of the square to other strips and
form one diagram.  If they have the pictures of diagrams over the plane, then it has the class of
the slide of these. -/
theorem hasPlacedClass_slide {A B : Fin n → Boundary V} {F : ∀ j, Diagram (A j) (B j)}
    {T : ∀ j, SkeinDiagram (X j) (Y j)} (hT : ∀ j, HasSlabPicture (F j) (T j).picture)
    {b h b' h' : Fin n → ℝ} (hh : ∀ j, 0 < h j) (hb : ∀ j k, j < k → b j + h j ≤ b k)
    (hh' : ∀ j, 0 < h' j) (hb' : ∀ j k, j < k → b' j + h' j ≤ b' k) {C D : Boundary V}
    {H : Diagram C D} (hH : H.figure = ⨆ j, (F j).figure.map (Block.tube
      (Block.slide (Block.rect 0 1 (b j) (h j)) (Block.rect 0 1 (b' j) (h' j)))))
    (hZ : c.IsArranged X Z) (hW : d.IsArranged Y W) :
    HasPlacedClass H hZ hW (slide c d hZ hW T) := by
  obtain ⟨δ, hδ, h0⟩ := Diagram.exists_pos_lt_of_isCompact
    (isCompact_iUnion fun j => (F j).isCompact_support)
    (f := fun p => min p.2.1 (1 - p.2.1)) (by fun_prop) fun p hp => by
      obtain ⟨j, hp⟩ := mem_iUnion.1 hp
      have := ((F j).mem_openSquare_and_mem_Icc_of_mem_support hp).1.2
      exact lt_min this.1 (sub_pos.2 this.2)
  obtain ⟨s, hs, hs', hs1, hs2⟩ := exists_increasing_mem_Ioo (δ := min (2 * δ) 1)
    (lt_min (by linarith) one_pos) (min_le_right _ _)
  obtain ⟨c', hc'⟩ := exists_lineConfiguration_affine hh hb hs hs' hs1
  obtain ⟨d', hd'⟩ := exists_lineConfiguration_affine hh' hb' hs hs' hs1
  obtain ⟨P, hP⟩ := exists_isArranged c' X
  obtain ⟨Q, hQ⟩ := exists_isArranged d' Y
  obtain ⟨a, ha, haw⟩ := exists_isHeightPath_smoothStep
  have hu : IsSmoothFamily fun t : ℝ => c'.mix d' t :=
    (isSmoothFamily_const c').mix (isSmoothFamily_const d') contDiff_id
  have h2 : c'.mix d' 2 = d' := by
    ext j x
    simp [mix, Real.smoothTransition.one_of_one_le]
  have hp := isPath_arrangement (hu := hu) ha
  have hP' := hP.at_eq (hu := hu) (mix_zero c' d')
  have hQ' := hQ.at_eq (hu := hu) h2
  obtain ⟨U, hU⟩ := Arrangement.exists_isMoved hp hP' hQ' T
  refine ⟨c', d', P, Q, hP, hQ, U, ?_, ?_⟩
  · have hslide (j : Fin n) (t : ℝ) : Block.slide (Block.rect 0 1 (b j) (h j))
        (Block.rect 0 1 (b' j) (h' j)) t = Block.rect 0 1
          ((1 - smoothStep (1 / 3) (2 / 3) t) * b j + smoothStep (1 / 3) (2 / 3) t * b' j)
          ((1 - smoothStep (1 / 3) (2 / 3) t) * h j + smoothStep (1 / 3) (2 / 3) t * h' j) := by
      simp [Block.slide, Block.rect]
    rw [show U.picture = _ from hU]
    refine hasSlabPicture_iUnion hT (fun j => ?_) (fun j => ?_) (fun j t => ?_) (fun j =>
      (Canon.contMDiff_heightMap ((arrangement _ _).isImmersionFamily _) ha.smooth).mdifferentiable
        (by simp)) (fun j z hz => ?_) hH
    · rintro _ ⟨e, t, ht, r, hr, rfl⟩
      rfl
    · exact Block.contDiff_slide _ _
    · rw [hslide, Block.det_rect, one_mul]
      have h1 := RibbonGraphB.smoothStep_nonneg (1 / 3) (2 / 3) t
      rcases (RibbonGraphB.smoothStep_le_one (1 / 3) (2 / 3) t).eq_or_lt with e | e
      · rw [e]
        simpa using hh' j
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) (hh j)) (mul_nonneg h1 (hh' j).le)
    · have hz' : δ < min ((1 + z.1 0) / 2) (1 - (1 + z.1 0) / 2) := h0 _ (mem_iUnion.2 ⟨j, hz⟩)
      have hx : Continuous fun w : Plane × ℝ => w.1 0 := by fun_prop
      filter_upwards [hx.continuousAt.eventually (lt_mem_nhds
        (show 2 * δ - 1 < z.1 0 by linarith [(lt_min_iff.1 hz').1])),
        hx.continuousAt.eventually (gt_mem_nhds
        (show z.1 0 < 1 - 2 * δ by linarith [(lt_min_iff.1 hz').2]))] with w hw hw'
      have e : s (w.1 0) = w.1 0 := hs2 _ ⟨by linarith [min_le_left (2 * δ) 1],
        by linarith [min_le_left (2 * δ) 1]⟩
      simp [cubePoint, Block.tube, hslide, Block.app_rect, Canon.heightMap, arrangement, mix, hc',
        hd', e, haw]
      ring
  · rw [Arrangement.mk_eq_move hp hP' hQ' hU, move_eq_slide hp (mix_zero c' d') h2 hP hQ,
      slide_comp_slideIso, slideIso_comp_slide]

variable {k : Type*} [CommRing k] {M : MonoidalCategory (RibbonGraphB.RibbonCat k V)}

open RibbonGraphB in
/-- **The associators agree.** In a monoidal structure given by juxtaposition, let vertical ribbons
over three objects have the pictures of the lines over `X`, `Y` and `Z`.  Then the associator of the
objects is given by a diagram with the class `associatorIso X Y Z`. -/
theorem exists_hasPlacedClass_associatorIso (hM : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    {A B D : Boundary V} {X Y Z : SkeinObject V (𝓡 2) Plane} {E₁ : Diagram A A}
    (h₁ : E₁.IsVertical) (hX : HasSlabPicture E₁ (X.column (CouponColour V) (Icc 0 1)))
    {E₂ : Diagram B B} (h₂ : E₂.IsVertical)
    (hY : HasSlabPicture E₂ (Y.column (CouponColour V) (Icc 0 1))) {E₃ : Diagram D D}
    (h₃ : E₃.IsVertical) (hZ : HasSlabPicture E₃ (Z.column (CouponColour V) (Icc 0 1))) :
    ∃ H : Diagram ((A.tensor B).tensor D) (A.tensor (B.tensor D)),
      Arrow.mk (M.associator A B D).hom = Arrow.mk (H.hom k) ∧
        HasPlacedClass (X := ![X, Y, Z]) (Y := ![X, Y, Z]) H (isArranged_halves _).appendRight
          (isArranged_halves _).prependLeft (RibbonIsotopyCategory.associatorIso X Y Z).hom := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hM
  obtain ⟨H, hH, e⟩ := h A B D
  refine ⟨H, e, ?_⟩
  let A' : Fin 3 → Boundary V := ![A, B, D]
  let F : ∀ j, Diagram (A' j) (A' j) := Fin.cases E₁ (Fin.cases E₂ (Fin.cases E₃ fun i => i.elim0))
  refine hasPlacedClass_slide (A := A') (B := A') (F := F) (b := ![0, 1 / 4, 1 / 2])
    (h := ![1 / 4, 1 / 4, 1 / 2]) (b' := ![0, 1 / 2, 3 / 4]) (h' := ![1 / 2, 1 / 4, 1 / 4])
    (fun j => ?_) (fun j => ?_) (fun j k hjk => ?_) (fun j => ?_) (fun j k hjk => ?_) ?_ _ _
  · rw [SkeinDiagram.isVerticalLines_lines]
    fin_cases j
    exacts [hX, hY, hZ]
  · fin_cases j <;> norm_num
  · fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num
  · fin_cases j <;> norm_num
  · fin_cases j <;> fin_cases k <;> simp at hjk ⊢ <;> norm_num
  · rw [_root_.iSup_fin_three, hH, Boundary.assocFigure]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_
    · refine (congrArg₂ Figure.map ?_ h₁).symm
      simp [Block.lHalf, Block.comp_rect]
      norm_num
    · refine (congrArg₂ Figure.map ?_ h₂).symm
      simp [Block.lHalf, Block.rHalf, Block.comp_rect]
      norm_num
    · refine (congrArg₂ Figure.map ?_ h₃).symm
      simp [Block.rHalf, Block.comp_rect]
      norm_num

open RibbonGraphB in
/-- **The left unitors agree.** In a monoidal structure given by juxtaposition, let vertical ribbons
over `A` have the picture of the lines over `X`.  Then the left unitor of `A` is given by a diagram
with the class `leftUnitorIso X`. -/
theorem exists_hasPlacedClass_leftUnitorIso (hM : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    {A : Boundary V} {X : SkeinObject V (𝓡 2) Plane} {E : Diagram A A} (hE : E.IsVertical)
    (hX : HasSlabPicture E (X.column (CouponColour V) (Icc 0 1))) :
    ∃ H : Diagram (Boundary.empty.tensor A) A,
      Arrow.mk (M.leftUnitor A).hom = Arrow.mk (H.hom k) ∧
        HasPlacedClass (Y := ![X]) H (isArranged_half_true ![X]) (isArranged_whole _)
          (RibbonIsotopyCategory.leftUnitorIso X).hom := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hM
  obtain ⟨H, hH, e⟩ := h A
  refine ⟨H, e, hasPlacedClass_slide (F := fun _ => E) (b := fun _ => 1 / 2) (h := fun _ => 1 / 2)
    (b' := fun _ => 0) (h' := fun _ => 1) (fun j => ?_) (by simp) (by simp) (by simp) (by simp)
    (hH.trans ((ciSup_const (ι := Fin 1)).trans (congrArg _ hE)).symm) _ _⟩
  rw [SkeinDiagram.isVerticalLines_lines, Fin.fin_one_eq_zero j]
  exact hX

open RibbonGraphB in
/-- **The right unitors agree.** In a monoidal structure given by juxtaposition, let vertical
ribbons over `A` have the picture of the lines over `X`.  Then the right unitor of `A` is given by a
diagram with the class `rightUnitorIso X`. -/
theorem exists_hasPlacedClass_rightUnitorIso (hM : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    {A : Boundary V} {X : SkeinObject V (𝓡 2) Plane} {E : Diagram A A} (hE : E.IsVertical)
    (hX : HasSlabPicture E (X.column (CouponColour V) (Icc 0 1))) :
    ∃ H : Diagram (A.tensor Boundary.empty) A,
      Arrow.mk (M.rightUnitor A).hom = Arrow.mk (H.hom k) ∧
        HasPlacedClass (Y := ![X]) H (isArranged_half_false ![X]) (isArranged_whole _)
          (RibbonIsotopyCategory.rightUnitorIso X).hom := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hM
  obtain ⟨H, hH, e⟩ := h A
  refine ⟨H, e, hasPlacedClass_slide (F := fun _ => E) (b := fun _ => 0) (h := fun _ => 1 / 2)
    (b' := fun _ => 0) (h' := fun _ => 1) (fun j => ?_) (by simp) (by simp) (by simp) (by simp)
    (hH.trans ((ciSup_const (ι := Fin 1)).trans (congrArg _ hE)).symm) _ _⟩
  rw [SkeinDiagram.isVerticalLines_lines, Fin.fin_one_eq_zero j]
  exact hX

end Published2.Links.SkeinCategory

end
