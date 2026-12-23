/-
Readings of lasagna algebras from the formula for diagrams cut open along a tree.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.ShellReading
import Canon.Lemmas.FurtherTheory.TreeChart.SplitPair
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.ShellOrientation
import Canon.Lemmas.KhovanovStudies.LasagnaOne.Surfaces
import Canon.Lemmas.Lasagna.ZeroTheory
import Canon.Models.FurtherNotions.FoamAlgebra.SplitUnionDiagram

/-!
# From the tree formula to readings

If natural identifications turn the map of every lasagna diagram cut open along a tree into the
map of a movie after the product of classes, foams side by side, then they read the lasagna algebra
as foam homology.  For a cobordism in a shell this is the case of one ball.  A straight split
diagram is moved until its surface is radial and its two balls lie in the half ball; then it is cut
open by the shell, its surface is a product cobordism, and the movie may be constant.

## Main results

* `FurtherTheory.TreeChart.IsCollaredPair.exists_radialPair`: collared pairs made radial.
* `FurtherTheory.TreeChart.exists_isTreeChart_of_isSplitUnion`: two balls cut open along a tree.
* `FurtherTheory.TreeChart.isReading_of_treeFormula`: **the tree formula gives readings.**
-/

open Set Function Filter Metric Knot GlFoam FoamCat Lasagna
open KhovanovStudies.LasagnaAlgebra KhovanovStudies.LasagnaOne
open scoped ContDiff Topology Manifold DirectSum

noncomputable section

namespace FurtherTheory.TreeChart

/-- The shell is a chart of the ball over every compact set. -/
theorem isCollarChart_radialPoint {Q : Set R3} (hQ : IsCompact Q) :
    IsCollarChart Q univ radialPoint where
  isCompact := hQ
  isOpen := isOpen_univ
  subset := subset_univ _
  contDiffOn := contDiff_radialPoint.contDiffOn
  injOn := injOn_radialPoint.mono fun q hq => show -1 < q.2 by linarith [hq.2.1]
  bijective q hq := by
    have hi := injective_fderiv_radialPoint (q := q) (by linarith [hq.2.1])
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ radialPoint q : R3 × ℝ →ₗ[ℝ] R4)) (by simp)).1 hi⟩
  norm_top x _ := by rw [norm_radialPoint (by norm_num)]; norm_num
  norm_lt x _ t ht := by
    rw [norm_radialPoint (by linarith [ht.1])]
    linarith [ht.2]

/-- A ball is squeezed into a neighbourhood of a cap, which it keeps. -/
theorem exists_squeezedBall (b : Ball (Manifold.Orientation.euclidean 4)) {K : Set R3}
    (hK : IsCompact K) (hv : Convex ℝ K) (hne : K.Nonempty) {O : Set R4} (hO : IsOpen O)
    (hKO : ∀ x ∈ K, b.sphereMap (stereoInv x) ∈ O) :
    ∃ c : Ball (Manifold.Orientation.euclidean 4), c.image ⊆ b.image ∩ O ∧
      ∀ᶠ x in 𝓝ˢ K, c.sphereMap (stereoInv x) = b.sphereMap (stereoInv x) := by
  obtain ⟨U, hU, hcU, hs, hi, hp, -⟩ := b.exists_open'
  have hO' : IsOpen (U ∩ b.toFun ⁻¹' O) :=
    (contMDiffOn_iff_contDiffOn.1 hs).continuousOn.isOpen_inter_preimage hU hO
  obtain ⟨W, hW, hKW, hΘ⟩ := exists_supportedFamily_squeeze hK hv hne hO'
    fun x hx => ⟨hcU (sphere_subset_closedBall (stereoInv x).2), hKO x hx⟩
  obtain ⟨Θ, hΘs, hΘW, hΘO⟩ := hΘ 1 one_pos
  obtain ⟨φ, hφ⟩ := Ball.standard.exists_image (o' := Manifold.Orientation.euclidean 4)
    isOpen_univ (subset_univ _) (hΘs.contDiff 1).contMDiff.contMDiffOn (hΘs.bijective 1).1.injOn
    (fun x _ _ => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv (f := Θ 1) (x := x)) (hΘs.det_fderiv_pos 1 x))
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  have hφ' : φ.toFun = Θ 1 := hφ
  obtain ⟨c, hc⟩ := φ.exists_image (o' := Manifold.Orientation.euclidean 4) hU
    (by
      rintro _ ⟨p, hp, rfl⟩
      rw [hφ']
      exact (hΘO p hp).1.1) hs hi (fun x hx _ => hp x hx)
    fun x _ _ => BoundarylessManifold.isInteriorPoint
  refine ⟨c, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hc, comp_apply, hφ']
    exact ⟨mem_image_of_mem _ (mem_closedBall_zero_iff.2 (hΘO p hp).2), (hΘO p hp).1.2⟩
  · filter_upwards [(hW.preimage (continuous_subtype_val.comp continuous_stereoInv)).mem_nhdsSet.2
      hKW] with x hx
    show c.toFun _ = b.toFun _
    rw [hc, comp_apply, hφ']
    exact congrArg b.toFun (hΘW 1 _ hx)

variable {N : ℕ} {k : Type} [CommRing k] {A : Theory.{0} k N}

/-- **A collared pair made radial.**  There is a diagram of the same value whose balls lie in the
half ball and touch its sphere along caps, and whose surface consists of the segments from the
links in these caps to the outer sphere. -/
theorem IsCollaredPair.exists_radialPair (A : Theory.{0} k N) {L : Bool → SphereLink}
    {T : SphereLink} {D : Lasagna.Diagram L T} {K : Bool → Set Space} {U : Set (R3 × ℝ)}
    {Φ : R3 × ℝ → R4} (h : IsCollaredPair D K U Φ) :
    ∃ E : Lasagna.Diagram L T,
      (∀ b, ∀ᶠ x in 𝓝ˢ (K b), (E.ball b).sphereMap (stereoInv x) = radialPoint (x, 0)) ∧
      (∀ b, (E.ball b).image ⊆ closedBall 0 (1 / 2)) ∧
      E.surface.carrier =
        {y | ∃ b x, stereoInv x ∈ (L b).carrier ∧ ∃ t ∈ Icc (0 : ℝ) 1, y = radialPoint (x, t)} ∧
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
        DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) =
          DirectSum.of (fun p => A.space T p) (D.surface.degree N d) (A.evaluate D d v) := by
  have hside : ∀ b, ∀ x ∈ K b, x 0 ≠ 0 ∧ side x = b := fun b x hx => by
    cases b
    · exact ⟨(h.neg x hx).ne, side_of_neg (h.neg x hx)⟩
    · exact ⟨(h.pos x hx).ne', side_of_pos (h.pos x hx)⟩
  have hKQ : ∀ b, K b ⊆ K false ∪ K true := fun b => by
    cases b
    exacts [subset_union_left, subset_union_right]
  have hmem : ∀ b x, stereoInv x ∈ (L b).carrier → x ∈ K b := fun b x hx => by
    obtain ⟨y, hy, e⟩ := h.mem b _ hx
    exact stereoInv_injective e ▸ hy
  have hsplit : ∀ b, ∀ x ∈ K b, InSplitHemisphere b (stereoInv x) := fun b x hx => by
    have := inSplitHemisphere_stereoInv (hside b x hx).1
    rwa [(hside b x hx).2] at this
  have hscale : ∀ b, ∀ x ∈ K b, ∀ t ∈ Icc (0 : ℝ) 1, InSplitHemisphere b (radialPoint (x, t)) :=
    fun b x hx t ht => by
      have := hsplit b x hx
      rw [InSplitHemisphere] at this ⊢
      rw [radialPoint, inner_smul_right]
      exact mul_pos (by linarith [ht.1]) this
  -- the diagram is moved to the shell
  obtain ⟨Θ, hΘ, hfix, hag⟩ := h.chart.exists_supportedFamily
    (isCollarChart_radialPoint h.chart.isCompact)
    (h.top.mono fun x hx => hx.trans (by simp [radialPoint]))
  rw [eventually_nhdsSet_iff_forall] at hag
  obtain ⟨D₁, hD₁, -, hv₁⟩ := exists_moved A D hΘ hfix
  have hcar : D₁.surface.carrier = {y | ∃ b x, stereoInv x ∈ (L b).carrier ∧
      ∃ t ∈ Icc (0 : ℝ) 1, y = radialPoint (x, t)} := by
    have hray : ∀ b x, stereoInv x ∈ (L b).carrier → ∀ t ∈ Icc (0 : ℝ) 1,
        Θ 1 (Φ (x, t)) = radialPoint (x, t) := fun b x hx t ht =>
      (hag (x, t) ⟨hKQ b (hmem b x hx), ht⟩).self_of_nhds
    rw [← hD₁.2.1, h.carrier]
    ext y
    constructor
    · rintro ⟨_, ⟨b, x, hx, t, ht, rfl⟩, rfl⟩
      exact ⟨b, x, hx, t, ht, hray b x hx t ht⟩
    · rintro ⟨b, x, hx, t, ht, rfl⟩
      exact ⟨_, ⟨b, x, hx, t, ht, rfl⟩, hray b x hx t ht⟩
  have hcap : ∀ b, ∀ᶠ x in 𝓝ˢ (K b), (D₁.ball b).sphereMap (stereoInv x) =
      radialPoint (x, 0) := fun b => by
    have hc := h.cap b
    rw [eventually_nhdsSet_iff_forall] at hc ⊢
    intro x hx
    filter_upwards [hc x hx, (Continuous.prodMk_left (0 : ℝ)).continuousAt.eventually
      (hag (x, 0) ⟨hKQ b hx, by simp⟩)] with y hy h1
    rw [← h1, ← hy]
    exact hD₁.1 b _ (sphere_subset_closedBall (stereoInv y).2)
  -- its balls are squeezed to their sides
  have hO : ∀ b, IsOpen {y : R4 | InSplitHemisphere b y} := fun b =>
    isOpen_lt continuous_const (continuous_const.inner continuous_id)
  obtain ⟨D₂, hS₂, hi₂, hW₂, hv₂⟩ := exists_squeezed A D₁ h.isCompact h.convex h.nonempty h.mem hO
    fun b x hx => by
      rw [(eventually_nhdsSet_iff_forall.1 (hcap b) x hx).self_of_nhds]
      exact hscale b x hx 0 (by simp)
  -- and replaced by half balls squeezed to their sides
  have hhalf : ∀ b, ∃ c : Ball (Manifold.Orientation.euclidean 4),
      c.image ⊆ closedBall 0 (1 / 2) ∩ {y | InSplitHemisphere b y} ∧
      ∀ᶠ x in 𝓝ˢ (K b), c.sphereMap (stereoInv x) = radialPoint (x, 0) := fun b => by
    have e : ∀ x, (Ball.affine 0 (1 / 2) (by norm_num)).sphereMap (stereoInv x) =
        radialPoint (x, 0) := fun x => by simp [Ball.sphereMap, Ball.affine, radialPoint]
    obtain ⟨c, hc, hc'⟩ := exists_squeezedBall (Ball.affine 0 (1 / 2) (by norm_num))
      (h.isCompact b) (h.convex b) (h.nonempty b) (hO b) fun x hx =>
        (e x).symm ▸ hscale b x hx 0 (by simp)
    refine ⟨c, hc.trans (inter_subset_inter_left _ ?_), hc'.mono fun x hx => hx.trans (e x)⟩
    rintro _ ⟨q, hq, rfl⟩
    have hq' := mem_closedBall_zero_iff.1 hq
    rw [mem_closedBall_zero_iff]
    show ‖(0 : R4) + (1 / 2 : ℝ) • q‖ ≤ 1 / 2
    rw [zero_add, norm_smul]
    norm_num
    linarith
  choose c hc hc' using hhalf
  have hcap₂ : ∀ b, ∀ᶠ x in 𝓝ˢ (K b), (c b).sphereMap (stereoInv x) =
      (D₂.ball b).sphereMap (stereoInv x) := fun b => by
    obtain ⟨W, hW, hKW, hWe⟩ := hW₂ b
    have h1 : ∀ᶠ x in 𝓝ˢ (K b), (stereoInv x : R4) ∈ W :=
      (hW.preimage (continuous_subtype_val.comp continuous_stereoInv)).mem_nhdsSet.2 hKW
    filter_upwards [hcap b, hc' b, h1] with x hx hx' hxW
    exact (hx'.trans hx.symm).trans (hWe ⟨hxW, sphere_subset_closedBall (stereoInv x).2⟩).symm
  have hc1 : ∀ b, (c b).image ⊆ ball 0 1 := fun b y hy =>
    closedBall_subset_ball (by norm_num) (hc b hy).1
  have hcS : ∀ b, D₁.surface.carrier ∩ (c b).image = (c b).sphereMap '' (L b).carrier := fun b => by
    have hcx : ∀ x ∈ K b, (c b).sphereMap (stereoInv x) = radialPoint (x, 0) := fun x hx =>
      (eventually_nhdsSet_iff_forall.1 (hc' b) x hx).self_of_nhds
    refine Subset.antisymm ?_ ?_
    · rintro y ⟨hy, hyc⟩
      rw [hcar] at hy
      obtain ⟨i, x, hx, t, ht, rfl⟩ := hy
      obtain rfl := eq_of_inSplitHemisphere (hscale i x (hmem i x hx) t ht) (hc b hyc).2
      have h1 := mem_closedBall_zero_iff.1 (hc i hyc).1
      rw [norm_radialPoint (by linarith [ht.1])] at h1
      obtain rfl : t = 0 := le_antisymm (by linarith) ht.1
      exact ⟨_, hx, hcx x (hmem i x hx)⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨?_, mem_image_of_mem _ (sphere_subset_closedBall p.2)⟩
      obtain ⟨x, hx, rfl⟩ := h.mem b p hp
      rw [hcar, hcx x hx]
      exact ⟨b, x, hp, 0, by simp, rfl⟩
  have hdis : ∀ b (B : Set R4), B ⊆ {y | InSplitHemisphere (!b) y} → Disjoint B (c b).image :=
    fun b B hB => disjoint_left.2 fun y hy hyc => by
      have := eq_of_inSplitHemisphere (hB hy) (hc b hyc).2
      cases b <;> simp at this
  obtain ⟨D₃, hS₃, hb₃, ho₃, hv₃⟩ := exists_recapped A D₂ false (h.isCompact _) (h.convex _)
    (h.nonempty _) (h.mem _) (c false) (hcap₂ false) (hc1 _) (fun j hj => hdis _ _ (by
      rw [Bool.eq_true_of_not_eq_false hj]
      exact (hi₂ true).trans inter_subset_right)) (hS₂ ▸ hcS false)
  obtain ⟨D₄, hS₄, hb₄, ho₄, hv₄⟩ := exists_recapped A D₃ true (h.isCompact _) (h.convex _)
    (h.nonempty _) (h.mem _) (c true) (by rw [ho₃ true (by simp)]; exact hcap₂ true) (hc1 _)
    (fun j hj => hdis _ _ (by
      rw [Bool.eq_false_of_not_eq_true hj, hb₃]
      exact fun y hy => (hc false hy).2)) (hS₃ ▸ hS₂ ▸ hcS true)
  have hb : ∀ b, D₄.ball b = c b := fun b => by
    cases b
    exacts [(ho₄ false (by simp)).trans hb₃, hb₄]
  exact ⟨D₄, fun b => hb b ▸ hc' b, fun b => hb b ▸ (hc b).trans inter_subset_left,
    by rw [hS₄, hS₃, hS₂, hcar], fun d v => by rw [hv₄, hv₃, hv₂, hv₁]⟩

/-- A compact part of a half-space lies in a compact convex part of it, which is not empty. -/
private theorem exists_convex {σ : ℝ} (hσ : σ ≠ 0) {C : Set Space} (hC : IsCompact C)
    (hC' : ∀ x ∈ C, 0 < σ * x 0) :
    ∃ K, IsCompact K ∧ Convex ℝ K ∧ K.Nonempty ∧ C ⊆ K ∧ ∀ x ∈ K, 0 < σ * x 0 := by
  set f : Space → ℝ := fun y => σ * y 0
  have hf : Continuous f := by fun_prop
  obtain ⟨x, hx, hmin⟩ := (hC.insert (EuclideanSpace.single 0 σ)).exists_isMinOn
    (insert_nonempty _ C) hf.continuousOn
  have hx0 : 0 < f x := hx.elim (fun h => by simp [f, h, hσ]) (hC' x)
  obtain ⟨R, hR⟩ := (hC.insert (EuclideanSpace.single 0 σ)).isBounded.subset_closedBall 0
  exact ⟨closedBall 0 R ∩ {y | f x ≤ f y},
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const hf),
    (convex_closedBall 0 R).inter (convex_halfSpace_ge
      ⟨fun x y => by simp [f, mul_add], fun c x => by simp [f, mul_left_comm]⟩ _),
    ⟨x, hR hx, le_refl (f x)⟩,
    fun y hy => ⟨hR (mem_insert_of_mem _ hy), hmin (mem_insert_of_mem _ hy)⟩,
    fun y hy => hx0.trans_le hy.2⟩

/-- The row of two drawn links with the split union `Z`. -/
def pairRow (X Z : DrawnLink) : Fin 3 → DrawnLink :=
  Fin.cons DrawnExamples.empty (Fin.cons X fun _ => Z)

/-- It is a row. -/
theorem isRow_pairRow {X Y Z : DrawnLink} (h : IsSplitUnion X Y Z) :
    IsRow (fun i : Fin 2 => bif finTwoEquiv i then Y else X) (pairRow X Z) :=
  ⟨rfl, Fin.forall_fin_two.2 ⟨(isRow_oneRow X).2 0, h.2.2.1,
    ⟨⟨0, h.2.2.2.1.1, h.2.2.2.1.2.1⟩, h.2.2.2.1.2.2⟩, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- **A straight split diagram cut open along a tree.**  There is a diagram of the same value which
the shell cuts open; its surface is the cylinder over the split union. -/
theorem exists_isTreeChart_of_isStraightSplit (A : Theory.{0} k N) {X Y Z : DrawnLink}
    {L : Bool → SphereLink} {T : SphereLink} (hX : IsVerticalLink (L false) X.link)
    (hY : IsVerticalLink (L true) Y.link) (hZ : IsVerticalLink T Z.link)
    {E : Lasagna.Diagram L T} (hU : IsSplitUnion X Y Z) (hE : IsStraightSplit E) :
    ∃ D : Lasagna.Diagram (fun i : Fin 2 => L (finTwoEquiv i)) T,
      IsTreeChart D (fun i => bif finTwoEquiv i then Y else X) (fun _ => Diffeomorph.refl _ _ ∞)
        (Diffeomorph.refl _ _ ∞) radialPoint ∧
      IsCobordismIn D radialPoint (LinkCobordism.cylinder Z.link) ∧
      ∀ (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)),
        DirectSum.of (fun p => A.space T p) (D.surface.degree N fun i => d (finTwoEquiv i))
            (A.evaluate D _ fun i => v (finTwoEquiv i)) =
          DirectSum.of (fun p => A.space T p) (E.surface.degree N d) (A.evaluate E d v) := by
  let W : Bool → DrawnLink := fun b => bif b then Y else X
  have hW : ∀ b, IsVerticalLink (L b) (W b).link := fun b => by
    cases b
    exacts [hX, hY]
  have hLW : ∀ b x, stereoInv x ∈ (L b).carrier ↔ x ∈ (W b).link.carrier := fun b x => by
    rw [carrier_eq_image (hW b), stereoInv_injective.mem_set_image]
  -- the links lie in convex sets on the two sides
  choose K hKc hKv hKn hWK hK using fun b => exists_convex (σ := bif b then 1 else -1)
    (by cases b <;> norm_num) (W b).link.isCompact_carrier fun x hx => by
      cases b
      exacts [by simpa using hU.1 x hx, by simpa using hU.2.1 x hx]
  obtain ⟨E', hcap, hball, hcar, hv⟩ := (isCollaredPair_of_isStraightSplit hE hKc hKv hKn
    (fun b p hp => by
      rw [carrier_eq_image (hW b)] at hp
      exact hp.imp fun x hx => ⟨hWK b hx.1, hx.2⟩)
    (fun x hx => by simpa using hK false x hx)
    fun x hx => by simpa using hK true x hx).exists_radialPair A
  have hV : ∀ b, ∃ V : Set Space, IsOpen V ∧ Convex ℝ V ∧ K b ⊆ V ∧ ∀ x ∈ V,
      (E'.ball b).sphereMap (stereoInv x) = radialPoint (x, 0) ∧
        0 < (bif b then 1 else -1) * x 0 := fun b => by
    have ho : IsOpen {x : Space | 0 < (bif b then 1 else -1) * x 0} :=
      isOpen_lt continuous_const (by fun_prop)
    obtain ⟨V, hV, hKV, hV'⟩ := mem_nhdsSet_iff_exists.1 ((hcap b).and (ho.mem_nhdsSet.2 (hK b)))
    obtain ⟨δ, hδ, hth⟩ := (hKc b).exists_thickening_subset_open hV hKV
    exact ⟨thickening δ (K b), isOpen_thickening, (hKv b).thickening δ,
      self_subset_thickening hδ _, fun x hx => hV' (hth hx)⟩
  choose V hVo hVv hKV hVs using hV
  -- the diagram is cut open by the shell
  refine ⟨E'.reindex finTwoEquiv, isTreeChart_of_caps (U := fun i => V (finTwoEquiv i))
    (fun i => hball _) (fun i => ⟨hVo _, hVv _, (hKn _).mono (hKV _), (hWK _).trans (hKV _),
      fun x hx => (hVs _ x hx).1⟩) ?_, ?_, fun d v =>
        (A.of_evaluate_reindex E' finTwoEquiv (by decide) d v).trans (hv d v)⟩
  · intro i j hij x hx y hy
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    have h1 := (hVs _ x hx).2
    have h2 := (hVs _ y hy).2
    simp [finTwoEquiv] at h1 h2
    linarith
  · have hS : E'.surface.carrier = radialPoint '' (LinkCobordism.cylinder Z.link).surface := by
      rw [hcar]
      ext y
      constructor
      · rintro ⟨b, x, hx, t, ht, rfl⟩
        refine ⟨(x, t), ⟨?_, ht⟩, rfl⟩
        show x ∈ Z.link.carrier
        rw [hU.2.2.1]
        cases b
        exacts [Or.inl ((hLW _ x).1 hx), Or.inr ((hLW _ x).1 hx)]
      · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
        have hx' : x ∈ X.link.carrier ∪ Y.link.carrier := hU.2.2.1 ▸ hx
        rcases hx' with hx' | hx'
        exacts [⟨false, x, (hLW _ x).2 hx', t, ht, rfl⟩, ⟨true, x, (hLW _ x).2 hx', t, ht, rfl⟩]
    exact ⟨hS, orientsShell_cylinder hZ (fun q hq => hS ▸ mem_image_of_mem _ hq)
      E'.crosses_standard'⟩

/-- **Two balls cut open along a tree.**  Over a split union of drawn links there is a diagram with
two balls which the shell cuts open; its surface is the cylinder over the split union. -/
theorem exists_isTreeChart_of_isSplitUnion {X Y Z : DrawnLink} (hU : IsSplitUnion X Y Z)
    {L : Bool → SphereLink} {T : SphereLink} (hX : IsVerticalLink (L false) X.link)
    (hY : IsVerticalLink (L true) Y.link) (hZ : IsVerticalLink T Z.link) :
    ∃ D : Lasagna.Diagram (fun i : Fin 2 => L (finTwoEquiv i)) T,
      IsTreeChart D (fun i => bif finTwoEquiv i then Y else X) (fun _ => Diffeomorph.refl _ _ ∞)
        (Diffeomorph.refl _ _ ∞) radialPoint ∧
      IsCobordismIn D radialPoint (LinkCobordism.cylinder Z.link) := by
  obtain ⟨E, hE⟩ := FurtherNotions.FoamAlgebra.exists_isStraightSplit_of_isSplitUnion hU hX hY hZ
  exact (exists_isTreeChart_of_isStraightSplit (zeroTheory ℤ 0) hX hY hZ hU hE).imp
    fun _ h => ⟨h.1, h.2.1⟩

variable {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- **Straight split diagrams put foams side by side**: this follows from the tree formula. -/
theorem HasTreeFormula.eval_split (h : HasTreeFormula A e) {X Y Z : DrawnLink}
    {L : Bool → SphereLink} {T : SphereLink} (hX : IsVerticalLink (L false) X.link)
    (hY : IsVerticalLink (L true) Y.link) (hZ : IsVerticalLink T Z.link)
    {E : Lasagna.Diagram L T} (hU : IsSplitUnion X Y Z) (hE : IsStraightSplit E)
    (d : Bool → ℤ × ℤ) (v : ∀ b, A.space (L b) (d b)) {z : KhR N k Z.diagram}
    (hz : IsSplitProduct N k (e X _ hX _ (v false)).1 (e Y _ hY _ (v true)).1 z) :
    (e Z T hZ _ (A.evaluate E d v)).1 = z := by
  obtain ⟨D, hD, hS, hv⟩ := exists_isTreeChart_of_isStraightSplit A hX hY hZ hU hE
  rw [← reading_eq_of_of_eq (e Z T hZ) (hv d v)]
  exact h 2 (fun i => L (finTwoEquiv i)) T D (fun i => bif finTwoEquiv i then Y else X)
    (pairRow X Z) Z (fun i => by
      cases h : finTwoEquiv i
      exacts [hX, hY]) hZ radialPoint (LinkCobordism.cylinder Z.link) LinearMap.id hD
    (isRow_pairRow hU) hS (isMovieMap_cylinder k Z) (fun i => d (finTwoEquiv i))
    (fun i => v (finTwoEquiv i))
    (Fin.cons (emptyUnit N k) (Fin.cons (e X _ hX _ (v false)).1 fun _ => z))
    ⟨isEmptyClass_emptyUnit, Fin.forall_fin_two.2
      ⟨isSplitProduct_empty_left (e X _ hX _ (v false)).2, hz⟩⟩

/-- **The tree formula gives readings.** -/
theorem isReading_of_treeFormula (hn : IsTransportNatural A e) (h : HasTreeFormula A e) :
    IsReading A e :=
  ⟨hn, fun _ _ _ _ _ hX hY hZ _ hU hE d v _ hz => h.eval_split hX hY hZ hU hE d v hz,
    fun _ _ _ _ hK hK' _ _ _ hE hf p x => h.eval_shell hK hK' hE hf p x⟩

end FurtherTheory.TreeChart

end
