/-
The value of the 3-sphere with a spherical wall.
-/
import Canon.Lemmas.DefectTQFT.RT.IsModular
import Canon.Lemmas.DefectTQFT.RTDefect.LabelDimension
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereDrawing
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereValue
import Canon.Lemmas.FurtherNotions.RTDefect.EquatorTube
import Canon.Lemmas.FurtherNotions.RTDefect.ProductNetwork
import Canon.Lemmas.FurtherNotions.RTDefect.TetrahedralNetwork
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels

/-!
# The 3-sphere with a spherical wall

The dual graph of the tetrahedral sphere on the equator of the 3-sphere, coloured by a Δ-separable
symmetric Frobenius algebra, is drawn in a plane, where its products and coproducts read as a word
that reduces to the unit followed by the counit.  So in every Reshetikhin–Turaev theory its number
is the dimension of the algebra times that of the 3-sphere.

## Main results

* `DefectTQFT.RTDefect.TetrahedralGraph.figure_cobordismGraph_eq`: the graph as the drawing of a
  network.
* `DefectTQFT.RTDefect.TetrahedralGraph.closedValue_cobordismGraph`: its number.
-/

open CategoryTheory MonoidalCategory Manifold Module Set RibbonGraphB BordismB
open DefectTQFT.FRS DefectTQFT.RoundSphere DefectTQFT.RoundSheets FurtherTheory.FRSCorrelator
open scoped Manifold ContDiff MonObj ComonObj

noncomputable section

universe w v u

namespace DefectTQFT.RTDefect.TetrahedralGraph

/-- The open faces are disjoint. -/
theorem eq_of_mem_face {x y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {s t : Finset (Fin 4)} (h : y = x) (hs : x ∈ face s) (ht : y ∈ face t) : s = t := by
  obtain ⟨y, hy, rfl⟩ := hs
  obtain ⟨z, hz, e⟩ := ht
  obtain rfl := (sphereTriangulation 2).toHomeomorph.injective (e.trans h)
  exact Finset.ext fun i => (hy i).symm.trans (hz i)

/-- The sheet times the line, as the thickened equator of the 3-sphere. -/
def tube (p : Sheet × ℝ) : (BordismB.sphere 2).carrier :=
  equatorThickening (toSheet.symm p.1, p.2)

theorem contMDiff_tube : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ tube :=
  contMDiff_equatorThickening.1.comp (toSheet.symm.contMDiff.prodMap contMDiff_id)

theorem injective_tube : Function.Injective tube := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (FurtherNotions.RTDefect.injective_equatorThickening h)
  exact Prod.ext (toSheet.symm.injective h1) h2

theorem preservesAt_tube (p : Sheet × ℝ) :
    (sheetOrientation.prod realLine).PreservesAt (BordismB.sphere 2).orientation tube p := by
  obtain ⟨q, rfl⟩ : ∃ q : S2 × ℝ, Prod.map toSheet id q = p :=
    ⟨(toSheet.symm p.1, p.2), Prod.ext (toSheet.apply_symm_apply _) rfl⟩
  have hd : MDifferentiable ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (Prod.map toSheet (id : ℝ → ℝ)) := fun x =>
    (toSheet.mdifferentiable (by simp) _).prodMap mdifferentiableAt_id
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (Manifold.Orientation.Preserves.prodMap preserves_toSheet
      (o₂ := realLine) (o₂' := realLine) (fun x => realLine.preservesAt_id x)
      (toSheet.mdifferentiable (by simp)) mdifferentiable_id q) ?_
    (contMDiff_tube.mdifferentiableAt (by simp)) (hd q)
  have he : tube ∘ Prod.map toSheet id = equatorThickening := funext fun x =>
    congrArg (fun y => equatorThickening (y, x.2)) (toSheet.symm_apply_apply x.1)
  rw [he]
  exact FurtherNotions.RTDefect.preserves_equatorThickening q

/-- The velocity of a ribbon in the 3-sphere. -/
theorem mfderiv_tube_velocity (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube (sheetCore r s, 0)
      (curveVelocity (fun t => (sheetCore r t, (0 : ℝ))) s) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => equatorThickening (coreOf r t, 0)) s (1 : ℝ) := by
  have hf : ContMDiff 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ fun t => (sheetCore r t, (0 : ℝ)) :=
    (contMDiff_sheetCore r).prodMk contMDiff_const
  have he : (fun t => equatorThickening (coreOf r t, 0)) =
      tube ∘ fun t => (sheetCore r t, (0 : ℝ)) := funext fun t =>
    congrArg (fun y => equatorThickening (y, 0)) (toSheet.symm_apply_apply (coreOf r t)).symm
  unfold curveVelocity
  rw [he, mfderivWithin_eq_mfderiv (((uniqueDiffOn_Icc zero_lt_one) s hs).uniqueMDiffWithinAt)
    (hf.mdifferentiableAt (by simp))]
  exact (_root_.mfderiv_comp_apply s (contMDiff_tube.mdifferentiableAt (by simp))
    (hf.mdifferentiableAt (by simp)) _).symm

/-- The framing of a ribbon in the 3-sphere. -/
theorem mfderiv_tube_normal (r : Fin 6) (s : ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube (sheetCore r s, 0)
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) : EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => equatorThickening (coreOf r s, t)) 0 (1 : ℝ) := by
  have hf : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (sheetCore r s, t)) 0
      ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (sheetCore r s) 0).prodMk (hasMFDerivAt_id 0)
  have he : (fun t => equatorThickening (coreOf r s, t)) = tube ∘ fun t => (sheetCore r s, t) :=
    funext fun t => congrArg (fun y => equatorThickening (y, t))
      (toSheet.symm_apply_apply (coreOf r s)).symm
  rw [he, ((contMDiff_tube.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hf).mfderiv]
  rfl

section

variable (k : Type w) [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] (A : C) [FrobeniusObj A]

/-- The network misses a vertex of the sphere. -/
theorem exists_notMem_trace_network : ∃ p : Sheet, p ∉ (network k A).trace := by
  have h0 : sphereTriangulationMap 2 (Pi.single 0 1) ∈ face {0} :=
    triangulationMap_mem_face (m := 0) (Finset.singleton_nonempty _) (by decide)
      (fun i hi => by simp [Finset.mem_singleton.1 hi]) fun i hi => by
        simp [Pi.single_eq_of_ne (Finset.notMem_singleton.1 hi)]
  refine ⟨toSheet (sphereTriangulationMap 2 (Pi.single 0 1)), ?_⟩
  rintro (h | h)
  · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 h
    exact (by decide : ∀ c : Fin 4, ({0} : Finset (Fin 4)) ≠
        {(triangleOf c).1, (triangleOf c).2.1, (triangleOf c).2.2}) c
      (eq_of_mem_face (toSheet.injective e) h0
        (square_mem_face (triangleOf_lt c).1 (triangleOf_lt c).2 hq.1 hq.2))
  · obtain ⟨r, s, hs, e⟩ := mem_iUnion.1 h
    by_cases h2 : s = 1 / 2
    · subst h2
      exact (by decide : ∀ r : Fin 6, ({0} : Finset (Fin 4)) ≠ {(edgeOf r).1, (edgeOf r).2}) r
        (eq_of_mem_face (toSheet.injective e) h0 (core_half_mem_face (edgeOf_lt r)))
    · obtain ⟨t, ht, -, -, hm⟩ := core_mem_triangle (edgeOf_lt r) hs h2
      rw [← eq_of_mem_face (toSheet.injective e) h0 hm] at ht
      exact absurd ht (by decide)

/-- The network is connected. -/
theorem isPreconnected_trace_network : _root_.IsPreconnected (network k A).trace := by
  let S : Fin 4 ⊕ Fin 6 → Set Sheet :=
    Sum.elim (fun c => sheetSquare c '' unitSquare) fun r => sheetCore r '' Icc 0 1
  have hS : (network k A).trace = ⋃ i, S i := (iUnion_sum (s := S)).symm
  have hR : ∀ r e c top, (r, e) ∈ graph.legs c top → (S (.inl c) ∩ S (.inr r)).Nonempty :=
    fun r e c top h => by
      obtain ⟨x, -, -, hx, hpt, -⟩ := forall₂_exists_of_mem (legs_attachedTo c top) h
      exact ⟨sheetCore r (level e),
        ⟨(x, level top), ⟨⟨hx.1.le, hx.2.le⟩, by cases top <;> simp [level]⟩,
          (congrArg toSheet hpt).symm⟩, level e, by cases e <;> simp [level], rfl⟩
  let R : Fin 4 ⊕ Fin 6 → Fin 4 ⊕ Fin 6 → Prop := fun i j => (S i ∩ S j).Nonempty
  have hsymm : ∀ {i j}, R i j → R j i := fun {i j} h => by
    rw [show R j i = (S j ∩ S i).Nonempty from rfl, inter_comm]
    exact h
  have : Std.Symm R := ⟨fun _ _ => hsymm⟩
  have hc : ∀ c, Relation.ReflTransGen R (.inl 0) (.inl c) := fun c => by
    fin_cases c
    · exact .refl
    · exact (Relation.ReflTransGen.single (hR 5 false 0 true (by decide))).tail
        (hsymm (hR 5 true 1 false (by decide)))
    · exact (Relation.ReflTransGen.single (hR 4 true 0 false (by decide))).tail
        (hsymm (hR 4 false 2 true (by decide)))
    · exact (Relation.ReflTransGen.single (hR 3 false 0 true (by decide))).tail
        (hsymm (hR 3 true 3 false (by decide)))
  have h0 : ∀ i, Relation.ReflTransGen R (.inl 0) i
    | .inl c => hc c
    | .inr r => by
      obtain ⟨c, top, h⟩ := exists_leg (r, true)
      exact (hc c).tail (hR r true c top h)
  rw [hS]
  refine IsPreconnected.iUnion_of_reflTransGen (fun i => ?_) fun i j =>
    (Relation.ReflTransGen.stdSymm.symm _ _ (h0 i)).trans (h0 j)
  rcases i with c | r
  · exact (isPreconnected_Icc.prod isPreconnected_Icc).image _
      (contMDiff_sheetSquare c).continuous.continuousOn
  · exact isPreconnected_Icc.image _ (contMDiff_sheetCore r).continuous.continuousOn

/-- The drawing of a network whose coupons read as pieces is a network of pieces. -/
theorem isPieceNetwork_of_isStripDrawing {k : Type w} [Semiring k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [BraidedCategory C] [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
    {N : Network X} {Γ : ColumnChart X} (hcol : ∀ r, N.colouring.ribbon r = A)
    (hends : ∀ c top, ∀ p ∈ N.graph.legs c top, p.2 = !top)
    (hne : ∀ c, ∃ top, N.graph.legs c top ≠ [])
    (hc : ∀ c, FrobeniusNetwork.ReadsAsPieces A (N.graph.legs c false).length
      (N.graph.legs c true).length (Arrow.mk (N.colouring.coupon c)))
    {B B' : Boundary C} {T : Diagram B B'} (hT : IsStripDrawing Γ N T) :
    FrobeniusNetwork.IsPieceNetwork A T where
  isUpright :=
    { annular := hT.annular
      ends := fun r e c top hm => by
        obtain ⟨c₀, -, -, -, hl⟩ := hT.coupon c
        obtain ⟨p, hp, h, -⟩ := forall₂_exists_of_mem (hl top) hm
        exact h.trans (hends c₀ top p hp)
      inPlane := hT.inPlane
      upright := fun c => by
        obtain ⟨c₀, -, ⟨l, r, b', t, hlr, hbt, hq⟩, -⟩ := hT.coupon c
        exact ⟨l, r, b', t, hlr, hbt, fun q hq' => (hq q hq').1⟩
      legs_ne := fun c => by
        obtain ⟨c₀, -, -, -, hl⟩ := hT.coupon c
        obtain ⟨top, h⟩ := hne c₀
        exact ⟨top, fun h0 => h (List.length_eq_zero_iff.1
          ((hl top).length_eq.symm.trans (List.length_eq_zero_iff.2 h0)))⟩ }
  colour r := by
    obtain ⟨r₀, hcol₀, -⟩ := hT.ribbon r
    exact hcol₀.trans (hcol r₀)
  dir r _ _ _ _ := hT.dir r
  coupon c := by
    obtain ⟨c₀, -, -, hmk, hl⟩ := hT.coupon c
    rw [hmk, (hl false).length_eq, (hl true).length_eq]
    exact hc c₀

variable {k A}

omit [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [BraidedCategory C] [RightRigidCategory C] [FrobeniusObj A] [Semiring k] in
/-- A point of a ribbon with its tangent and its framing, in the 3-sphere. -/
theorem tube_point (r : Fin 6) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (a b c : ℝ) (B : C) :
    (⟨tube (sheetCore r s, 0),
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube (sheetCore r s, 0)
        (a • curveVelocity (fun t => (sheetCore r t, (0 : ℝ))) s),
      mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube (sheetCore r s, 0)
        (b • ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) +
          c • curveVelocity (fun t => (sheetCore r t, (0 : ℝ))) s), B⟩ :
        Σ x : (BordismB.sphere 2).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
          TangentSpace (𝓡∂ (2 + 1)) x × C) =
    ⟨equatorThickening (core (edgeOf r).1 (edgeOf r).2 s, 0),
      a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun t => equatorThickening (core (edgeOf r).1 (edgeOf r).2 t, 0)) s 1,
      b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => equatorThickening (core (edgeOf r).1 (edgeOf r).2 s, t)) 0 1 +
        c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
          (fun t => equatorThickening (core (edgeOf r).1 (edgeOf r).2 t, 0)) s 1, B⟩ := by
  refine sigma_tangent_ext (congrArg (fun y => equatorThickening (y, 0))
      (toSheet.symm_apply_apply (coreOf r s))) ?_
  let L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) :=
    mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube (sheetCore r s, 0)
  have e1 := mfderiv_tube_velocity r hs
  have e2 := mfderiv_tube_normal r s
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact (map_smul L a _).trans (congrArg (a • ·) e1)
  · exact (map_add L _ _).trans (congrArg₂ (· + ·)
      ((map_smul L b _).trans (congrArg (b • ·) e2)) ((map_smul L c _).trans (congrArg (c • ·) e1)))

omit [RightRigidCategory C] in
/-- The figure in the 3-sphere of a figure of space over a chart of the sheet. -/
theorem image_tube_comp {Γ : ColumnChart (BareSphere.sheet k A)} (hΓ : Γ.dom = univ)
    (F : Figure C) :
    Figure.image (𝓡∂ (2 + 1)) (tube ∘ spaceMap Γ 1) F =
      ((fun z : Σ x : Sheet × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C =>
        ⟨tube z.1, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube z.1 z.2.1,
          mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube z.1 z.2.2.1, z.2.2.2⟩) ''
        (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ 1) F).1,
      {w | ∃ w₀ ∈ (Figure.image ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ 1) F).2, w.2 = w₀.2 ∧
        IsSameCoupon (tube ∘ w₀.1) w.1}) := by
  refine Prod.ext ?_ (Set.ext fun w => ⟨?_, ?_⟩)
  · refine ((image_image _ _ F.1).trans (image_congr fun z hz => ?_)).symm
    have hd : ∀ v, mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) tube (spaceMap Γ 1 z.1)
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (spaceMap Γ 1) z.1 v) =
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (tube ∘ spaceMap Γ 1) z.1 v := fun v =>
      (_root_.mfderiv_comp_apply z.1 (contMDiff_tube.mdifferentiableAt (by simp))
        (hasMFDerivAt_spaceMap (hΓ ▸ mem_univ _)).mdifferentiableAt v).symm
    exact sigma_tangent_ext rfl (Prod.ext (hd _) (Prod.ext (hd _) rfl))
  · rintro ⟨w₀, hw₀, hc, hs⟩
    exact ⟨(spaceMap Γ 1 ∘ w₀.1, w₀.2), ⟨w₀, hw₀, rfl, .refl _⟩, hc, hs⟩
  · rintro ⟨w₁, ⟨w₀, hw₀, hc, hs⟩, hc', hs'⟩
    exact ⟨w₀, hw₀, hc'.trans hc, (hs.comp_left tube).trans hs'⟩

/-- **The graph in the 3-sphere is the drawing of the network.** -/
theorem figure_cobordismGraph_eq {Γ : ColumnChart (BareSphere.sheet k A)} (hΓ : Γ.dom = univ)
    (h : IsStripPart Γ (network k A) (n := 0) (m := 0) Fin.elim0 Fin.elim0)
    (hup : IsUprightIn Γ (network k A)) (hT : (network k A).trace ⊆ Γ '' openSquare) :
    (cobordismGraph A).figure =
      Figure.image (𝓡∂ (2 + 1)) (tube ∘ spaceMap Γ 1) (closedPiece h hup).figure := by
  rw [image_tube_comp hΓ, ← strandFigure_eq h hup one_pos hT (hgt := fun _ => 1)
    fun _ _ => one_pos, ← couponFigure_eq h hup 1 hT]
  refine Prod.ext ?_ ?_
  · rw [(figure_cobordismGraph A).1]
    ext z
    constructor
    · rintro ⟨i, j, hij, -, s, hs, a, ha, b, hb, c, rfl⟩
      obtain ⟨r, hr⟩ := exists_edgeOf i j hij
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hr
      exact ⟨_, ⟨r, s, hs, show (0 : ℝ) ^ 2 < 1 by norm_num, a, ha, b, hb, c, rfl⟩,
        tube_point r hs a b c A⟩
    · rintro ⟨_, ⟨(r : Fin 6), s, hs, -, a, ha, b, hb, c, rfl⟩, rfl⟩
      exact ⟨_, _, edgeOf_lt r, ⟨Finset.insert_nonempty _ _, (by decide : ∀ r : Fin 6,
          ({(edgeOf r).1, (edgeOf r).2} : Finset (Fin 4)) ≠ Finset.univ) r⟩,
        s, hs, a, ha, b, hb, c, tube_point r hs a b c A⟩
  · have e : (cobordismGraph A).figure.2 = (Figure.image (𝓡∂ (2 + 1)) placement
        ({z ∈ (diagram A).figure.1 | z.1 ∈ openCube}, (diagram A).figure.2)).2 :=
      congrArg Prod.snd (iSup_pos (f := fun _ => _) univ_nonempty)
    have ht : ∀ c, tube ∘ (fun q : unitSquare => (sheetSquare c q, (0 : ℝ))) =
        fun q : unitSquare => equatorThickening
          (square (triangleOf c).1 (triangleOf c).2.1 (triangleOf c).2.2 q, 0) := fun c =>
      funext fun q => congrArg (fun y => equatorThickening (y, 0))
        (toSheet.symm_apply_apply (squareOf c q))
    rw [e]
    ext w
    constructor
    · rintro ⟨_, ⟨(c : Fin 4), rfl⟩, hw, hs⟩
      exact ⟨(fun q => (sheetSquare c q, 0), Arrow.mk ((colouring A).coupon c)),
        ⟨c, rfl, .refl _⟩, hw,
        (congrArg (IsSameCoupon · w.1) (ht c)).mpr ((sameCoupon_square c).1 hs)⟩
    · rintro ⟨w₀, ⟨(c : Fin 4), hc, hs⟩, hw, hs'⟩
      exact ⟨_, ⟨c, rfl⟩, hw.trans hc, (sameCoupon_square c).2
        ((congrArg (IsSameCoupon · w.1) (ht c)).mp ((hs.comp_left tube).trans hs'))⟩

end

section Value

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] (A : C)
  [FrobeniusObj A]

/-- The coupons of the network read as pieces. -/
theorem readsAsPieces_network : ∀ c, FrobeniusNetwork.ReadsAsPieces A (graph.legs c false).length
    (graph.legs c true).length (Arrow.mk ((colouring A).coupon c))
  | 0 => FrobeniusNetwork.readsAsPieces_comul A
  | 1 => FrobeniusNetwork.readsAsPieces_mul A
  | 2 => FrobeniusNetwork.readsAsPieces_comul A
  | 3 => FrobeniusNetwork.readsAsPieces_mul A

variable {k : Type v} [Field k] [Preadditive C] [Linear k C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : k}

/-- The dual graph of the tetrahedral sphere in the 3-sphere has `D⁻¹` times the value
`η ≫ ε`. -/
theorem closedValue_cobordismGraph_of_one_counit [MonoidalPreadditive C] [MonoidalLinear k C]
    (Z : RTTheory k θ D) (hθ : TensorCat.IsRibbon θ)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) {a : k}
    (ha : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C)) (n : ℤ) :
    closedValue Z.map Z.unit ⟨BordismB.sphere 2, cobordismGraph A, n⟩ =
      ReshetikhinTuraev.anomalyFactor k θ D n * (D⁻¹ * a) := by
  obtain ⟨p, hp⟩ := exists_notMem_trace_network k A
  obtain ⟨Γ₀, hdom, hr⟩ := exists_planeChart (k := k) (A := A) p
  obtain ⟨Γ, hΓ, h, hup, hT⟩ := exists_stripChart Γ₀ hdom (network k A) (fun x hx => by
    rw [hr]
    rintro rfl
    exact hp hx) (fun _ _ _ => ⟨rfl, rfl⟩) exists_leg
  obtain ⟨Λ, G, hfig, hG, he⟩ := exists_closedDiagram_of_isPreconnected hθ
    (isPreconnected_trace_network k A)
    ⟨sheetCore 0 0, Or.inr (mem_iUnion.2 ⟨(0 : Fin 6), 0, left_mem_Icc.2 zero_le_one, rfl⟩)⟩
    h hup hT fun Λ hΛ hc hne => presentedVal_of_word hθ hμΔ
      ((isPieceNetwork_of_isStripDrawing (fun _ => rfl)
        (by decide : ∀ c top, ∀ p ∈ graph.legs c top, p.2 = !top)
        (by decide : ∀ c, ∃ top, graph.legs c top ≠ []) (readsAsPieces_network A) hΛ).exists_word
          hθ hs Boundary.isCentred_empty Boundary.isCentred_empty (by simp)) hc hne ha
  have hm : ∀ q, q ∈ Γ.dom := fun q => hΓ ▸ mem_univ q
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (spaceMap Γ 1) := by
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 2) ∞ fun p : ℝ × ℝ × ℝ => Γ p.2 :=
      contMDiffOn_univ.1 (Γ.contMDiffOn.comp contDiff_snd.contMDiff.contMDiffOn fun _ _ => hm _)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (1 : ℝ) * (2 * p.1 - 1) :=
      contDiff_const.mul ((contDiff_const.mul contDiff_fst).sub contDiff_const)
    exact h1.prodMk h2.contMDiff
  refine closedValue_sphere_weight Z (χ := tube ∘ spaceMap Γ 1) (contMDiff_tube.comp hsm) ?_
    (fun p => (preservesAt_tube _).comp (preservesAt_spaceMap one_pos (hm _))
      (contMDiff_tube.mdifferentiableAt (by simp)) (hsm.mdifferentiableAt (by simp))) _
    ((figure_cobordismGraph_eq hΓ h hup hT).trans (by rw [hfig])) hG he n
  refine injective_tube.comp fun p q e => ?_
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  exact Prod.ext (by simpa [spaceMap] using h2) (Γ.injOn (hm _) (hm _) h1)

open TensorCat in
/-- **The value of the 3-sphere with a spherical wall.**  The dual graph of the tetrahedral sphere,
on the equator of the 3-sphere, has the dimension of the algebra times the value of the 3-sphere. -/
theorem closedValue_cobordismGraph (Z : RTTheory k θ D)
    (hA : ∃ h : IsTwist θ, letI := twistPivotal θ h; IsDeltaSeparableSymmetric A) (n : ℤ) :
    closedValue Z.map Z.unit ⟨BordismB.sphere 2, cobordismGraph A, n⟩ =
      ribbonScalarDim k θ A * (ReshetikhinTuraev.anomalyFactor k θ D n * D⁻¹) := by
  obtain ⟨⟨hf, hθ⟩, -⟩ := Z.isModular
  have := hf.monoidalPreadditiveB
  have := hf.monoidalLinear
  obtain ⟨ht, hA⟩ := hA
  have hd : η[A] ≫ ε[A] = ribbonScalarDim k θ A • 𝟙 (𝟙_ C) := by
    rw [one_counit_eq_ribbonDim ht A hA]
    obtain ⟨a, ha⟩ := hf.unit_end.2 (ribbonDim θ A)
    exact (endScalar_smul_self k ⟨a, (algebraMap_end_apply _ a).symm.trans ha⟩).symm
  let _ := twistPivotal θ ht
  have hs : IsSymmetricAlgebra A θ ε[A] := hA.symmetric.trans (by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal,
      SymmetricFrobeniusModels.coevaluation_twistPivotal hθ A])
  rw [closedValue_cobordismGraph_of_one_counit A Z hθ hs hA.comul_mul hd]
  ring

end Value

end DefectTQFT.RTDefect.TetrahedralGraph

end
