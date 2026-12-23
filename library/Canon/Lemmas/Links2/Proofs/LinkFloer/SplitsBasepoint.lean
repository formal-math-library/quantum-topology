/-
The small pairs of circles of the proofs and the official pairs that split a basepoint.
-/
import Canon.Lemmas.FloerAnalysis.INV.PieceFamily
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeStepJoins
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.FingerDisc
import Canon.Lemmas.Links2.Proofs.LinkFloer.Diagram
import Canon.Lemmas.Manifold.MovePoints
import Canon.Published2.LinkFloer.Stabilisation

/-!
# Pairs of circles that split a basepoint

Two round circles in a disc about a basepoint of the second kind split this basepoint when the disc
meets no other circle and contains no other basepoint.  The proofs use such pairs in two places: in
a holomorphic coordinate, where the circles meet at right angles, and in any disc about the
basepoint.  Both times the diagram with the new circles is the official stabilised diagram.

## Main results

* `Published2.Links.SplitsBasepoint.of_isDisc`: round circles that split a basepoint.
* `Published2.Links.SplitsBasepoint.exists_freePointed_eq`: the pairs in a coordinate.
* `Published2.Links.SplitsBasepoint.exists_freeStabilised_eq`: the pairs in a disc.
-/

open Set Metric Function FloerAnalysis FloerAnalysis.Link Complex
open scoped Manifold ContDiff
open Published2.FreeStabilisation (NewPair)
open Published2.LinkFloer (LinkDiagram SplitsBasepoint)
open Published2.Links.FreeStabilisation Published2.Links.LinkFloerDiagram

noncomputable section

namespace Published2.Links.SplitsBasepoint

section Disc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [T2Space S] {ψ : ℂ → S} {O : Set ℂ}

/-- A closed disc in a connected open set lies in a closed disc of this set that also contains a
given point and avoids finitely many others. -/
theorem exists_disc_insert (h : BP.IsDisc ψ O) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hO : ball 0 R ⊆ O) {U F : Set S} (hUo : IsOpen U) (hU : IsPreconnected U)
    (hψU : ψ '' ball 0 R ⊆ U) (hF : F.Finite) (hψF : Disjoint (ψ '' ball 0 R) F) {p : S}
    (hp : p ∈ U \ F) :
    ∃ φ : closedBall (0 : ℂ) 1 → S, Topology.IsEmbedding φ ∧
      insert p (ψ '' closedBall 0 r) ⊆ range φ ∧ range φ ⊆ U \ F := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := hr.trans hrs
  have hsb : closedBall (0 : ℂ) s ⊆ ball 0 R := closedBall_subset_ball hsR
  have hrb : closedBall (0 : ℂ) r ⊆ closedBall 0 s := closedBall_subset_closedBall hrs.le
  have hc : ContinuousOn ψ (closedBall 0 s) := h.contMDiffOn.continuousOn.mono (hsb.trans hO)
  have hK : IsClosed (ψ '' closedBall 0 r) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (hc.mono hrb)).isClosed
  have hsm : (s : ℂ) ∈ closedBall (0 : ℂ) s := by simp [abs_of_pos hs]
  have hsK : ψ s ∉ ψ '' closedBall 0 r := by
    rw [h.injOn.mem_image_iff ((hrb.trans hsb).trans hO) (hO (hsb hsm))]
    simpa [abs_of_pos hs] using hrs
  obtain ⟨Φ, hΦp, hΦ, hΦF⟩ : ∃ Φ : S ≃ₜ S, p ∈ Φ '' (ψ '' closedBall 0 s) ∧
      (∀ x ∉ U \ ψ '' closedBall 0 r, Φ x = x) ∧ ∀ x ∈ F, Φ x = x := by
    by_cases hpK : p ∈ ψ '' closedBall 0 r
    · exact ⟨Homeomorph.refl S, by simpa using image_mono hrb hpK, fun _ _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨Φ, h1, h2, h3, -⟩ := Manifold.exists_diffeomorph_apply_eq_of_finite
        (I := 𝓘(ℝ, ℂ)) (by simp) (hUo.sdiff hK)
        (h.isPreconnected_diff_image_closedBall hr.le hrR hO hU hψU)
        (fun x _ => BoundarylessManifold.isInteriorPoint) hF (a := ψ s) (b := p)
        ⟨⟨hψU (mem_image_of_mem ψ (hsb hsm)), hsK⟩,
          disjoint_left.1 hψF (mem_image_of_mem ψ (hsb hsm))⟩ ⟨⟨hp.1, hpK⟩, hp.2⟩
      exact ⟨Φ.toHomeomorph, ⟨_, mem_image_of_mem ψ hsm, h1⟩, h2, h3⟩
  have hΦU : ∀ x ∈ U, Φ x ∈ U := fun x hx => by
    by_contra hn
    exact hn (by rwa [Φ.injective (hΦ (Φ x) fun h => hn h.1)])
  have hsc : ∀ z ∈ closedBall (0 : ℂ) 1, (s : ℂ) * z ∈ closedBall (0 : ℂ) s := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_of_le_one_right hs.le hz
  have hrange : range (fun z : closedBall (0 : ℂ) 1 => Φ (ψ (s * z))) =
      Φ '' (ψ '' closedBall 0 s) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact mem_image_of_mem Φ (mem_image_of_mem ψ (hsc z z.2))
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨⟨z / s, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff] at hz ⊢
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs.le]
        exact div_le_one_of_le₀ hz hs.le
      · simp only
        rw [mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 hs.ne')]
  refine ⟨fun z => Φ (ψ (s * z)), ?_, ?_, ?_⟩
  · refine Φ.isEmbedding.comp (Continuous.isClosedEmbedding ?_ fun z w hzw => ?_).isEmbedding
    · exact hc.comp_continuous (by fun_prop) fun z => hsc z z.2
    · exact Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne')
        (h.injOn (hO (hsb (hsc z z.2))) (hO (hsb (hsc w w.2))) hzw))
  · rw [hrange]
    refine insert_subset hΦp ?_
    rintro x hx
    exact ⟨x, image_mono hrb hx, hΦ x fun h => h.2 hx⟩
  · rw [hrange]
    rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ ψ '' ball 0 R := image_mono hsb hx
    exact ⟨hΦU x (hψU hx'), fun hF => disjoint_left.1 hψF hx' (by
      rwa [Φ.injective (hΦF _ hF)] at hF)⟩

/-- The points inside a round circle of a disc are a component of the complement of the circle and
any set that misses them. -/
theorem connectedComponentIn_compl_sdiff (h : BP.IsDisc ψ O) {k : ℂ} {r : ℝ}
    (hO : closedBall k r ⊆ O) {B : Set S} (hB : Disjoint (ψ '' ball k r) B) {w : ℂ}
    (hw : w ∈ ball k r) : connectedComponentIn (Bᶜ \ ψ '' sphere k r) (ψ w) = ψ '' ball k r := by
  have hb := ball_subset_closedBall.trans hO
  refine INV.connectedComponentIn_eq_of_isOpen (h.isOpen_image isOpen_ball hb)
    ((convex_ball k r).isPreconnected.image _ (h.contMDiffOn.continuousOn.mono hb))
    (fun x hx => ⟨disjoint_left.1 hB hx, ?_⟩) ?_ (mem_image_of_mem ψ hw)
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [h.injOn.mem_image_iff (sphere_subset_closedBall.trans hO) (hb hz)]
    exact fun hz' => (mem_ball.1 hz).ne hz'
  · rintro x ⟨hx, hx'⟩
    obtain ⟨z, hz, rfl⟩ := closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall k r).image_of_continuousOn
        (h.contMDiffOn.continuousOn.mono hO)).isClosed hx
    rw [← ball_union_sphere] at hz
    exact mem_image_of_mem ψ (hz.resolve_right fun hz => hx'.2 (mem_image_of_mem ψ hz))

end Disc

/-- **Round circles of a disc that split a basepoint.** The new circles are round circles in a disc
that lies with the basepoint `z i` in a connected open set off the other circles, and the disc
contains no other basepoint.  The new basepoint is inside both circles, and the two new further
points are each inside one of them only. -/
theorem of_isDisc {D : LinkDiagram} {N : NewPair D.toPointedDiagram} {ψ : ℂ → D.Surface}
    {O : Set ℂ} (h : BP.IsDisc ψ O) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hO : ball 0 R ⊆ O)
    {U : Set D.Surface} (hUo : IsOpen U) (hU : IsPreconnected U) (hψU : ψ '' ball 0 R ⊆ U)
    (hUc : Disjoint U ((⋃ l, range (D.lower l)) ∪ ⋃ l, range (D.upper l))) {i : Fin D.k}
    (hi : D.z i ∈ U) (hF : Disjoint (ψ '' ball 0 R) (range D.w ∪ D.z '' {i}ᶜ)) {a b : ℂ} {s t : ℝ}
    (ha : range N.lower = ψ '' sphere a s) (hb : range N.upper = ψ '' sphere b t)
    (has : closedBall a s ⊆ closedBall 0 r) (hbt : closedBall b t ⊆ closedBall 0 r)
    (hcard : (range N.lower ∩ range N.upper).ncard = 2) {w x y : ℂ} (hNw : N.w = ψ w)
    (hw : w ∈ ball a s ∩ ball b t) (hx : x ∈ ball a s \ closedBall b t)
    (hy : y ∈ ball b t \ closedBall a s) : SplitsBasepoint D i N (ψ x) (ψ y) := by
  have hrb : closedBall (0 : ℂ) r ⊆ ball 0 R := closedBall_subset_ball hrR
  have hrO := hrb.trans hO
  have hba : ball a s ⊆ closedBall 0 r := ball_subset_closedBall.trans has
  have hbb : ball b t ⊆ closedBall 0 r := ball_subset_closedBall.trans hbt
  have hsa : sphere a s ⊆ closedBall 0 r := sphere_subset_closedBall.trans has
  have hsb : sphere b t ⊆ closedBall 0 r := sphere_subset_closedBall.trans hbt
  have hold := hUc.mono_left ((image_mono hrb).trans hψU)
  -- the components of the new basepoint
  have hl : connectedComponentIn (⋃ l, range (N.diagram.lower l))ᶜ N.w = ψ '' ball a s := by
    rw [hNw, compl_iUnion_range_vecCons, ha]
    exact connectedComponentIn_compl_sdiff h (has.trans hrO)
      (hold.mono (image_mono hba) subset_union_left) hw.1
  have hu : connectedComponentIn (⋃ l, range (N.diagram.upper l))ᶜ N.w = ψ '' ball b t := by
    rw [hNw, compl_iUnion_range_vecCons, hb]
    exact connectedComponentIn_compl_sdiff h (hbt.trans hrO)
      (hold.mono (image_mono hbb) subset_union_right) hw.2
  -- the closed disc
  have hiF : D.z i ∉ range D.w ∪ D.z '' {i}ᶜ := by
    rintro (⟨m, hm⟩ | ⟨m, hm, hm'⟩)
    · exact D.w_ne_z m i hm
    · exact hm (D.z_injective hm')
  obtain ⟨φ, hφ, hφr, hφU⟩ := exists_disc_insert h hr hrR hO hUo hU hψU
    ((finite_range D.w).union (toFinite (D.z '' {i}ᶜ))) hF ⟨hi, hiF⟩
  obtain ⟨hφi, hφr⟩ := insert_subset_iff.1 hφr
  refine ⟨hcard, ⟨φ, hφ, ?_, ?_⟩, ?_, ?_⟩
  · rw [ha, hb, hNw]
    refine union_subset (union_subset ?_ ((image_mono hsa).trans hφr)) ((image_mono hsb).trans hφr)
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [hφr (mem_image_of_mem ψ (hba hw.1)), hφr (mem_image_of_mem ψ (hba hx.1)),
      hφr (mem_image_of_mem ψ (hbb hy.1)), hφi]
  · rw [union_assoc, disjoint_union_right]
    exact ⟨hUc.mono_left (hφU.trans sdiff_subset), disjoint_sdiff_left.mono_left hφU⟩
  · rw [hl, hu, hb, ← image_union, sphere_union_ball]
    exact ⟨mem_image_of_mem ψ hx.1, fun hx' => hx.2
      ((h.injOn.mem_image_iff (hbt.trans hrO) (hrO (hba hx.1))).1 hx')⟩
  · rw [hl, hu, ha, ← image_union, sphere_union_ball]
    exact ⟨mem_image_of_mem ψ hy.1, fun hy' => hy.2
      ((h.injOn.mem_image_iff (has.trans hrO) (hrO (hbb hy.1))).1 hy')⟩

section Numbering

variable {k : ℕ} {P : LinkPointed k}

/-- The numbering of the basepoints of a diagram with one pair more: the proofs put the new pair
last, and the official diagram puts it first. -/
def newNumbering (P : LinkPointed k) : Fin (k + 1) ≃ Fin (P.D.k + 1) :=
  finSuccEquivLast.trans ((numbering P).optionCongr.trans (finSuccEquiv P.D.k).symm)

/-- The new pair has the last number. -/
theorem vecCons_comp_newNumbering {X : Type*} (P : LinkPointed k) (a : X) (f : Fin P.D.k → X) :
    Matrix.vecCons a f ∘ newNumbering P = (Fin.snoc (f ∘ numbering P) a : Fin (k + 1) → X) := by
  funext m
  induction m using Fin.lastCases <;> simp [newNumbering]

/-- The official diagram in which a basepoint is split is the diagram with the new circles, in
which the new basepoint and the first of the two new further points are the last pair, and the
second further point replaces the split one. -/
theorem mk_eq_ofLinkDiagram {hP : HasSecondFamily P} {j : Fin k} {N : NewPair P.D}
    {x y : P.D.Surface} (hs : SplitsBasepoint (toLinkDiagram P hP) (numbering P j) N x y)
    (h₁ : Injective (Fin.snoc P.w N.w : Fin (k + 1) → P.D.Surface))
    (h₂ : range (Fin.snoc P.w N.w : Fin (k + 1) → P.D.Surface) = range N.diagram.w) :
    LinkPointed.mk N.diagram (Fin.snoc P.w N.w) (Fin.snoc (update P.z j y) x) h₁ h₂ =
      ofLinkDiagram hs.diagram (newNumbering P) := by
  have hw : (Fin.snoc P.w N.w : Fin (k + 1) → P.D.Surface) =
      Matrix.vecCons N.w P.D.w ∘ newNumbering P := by
    rw [vecCons_comp_newNumbering, show P.D.w ∘ numbering P = P.w from funext (w_numbering P)]
  have hz : (Fin.snoc (update P.z j y) x : Fin (k + 1) → P.D.Surface) =
      Matrix.vecCons x (update (P.z ∘ (numbering P).symm) (numbering P j) y) ∘
        newNumbering P := by
    rw [vecCons_comp_newNumbering, update_comp_eq_of_injective _ (numbering P).injective,
      comp_assoc, Equiv.symm_comp_self, comp_id]
  simp only [hw, hz]
  rfl

end Numbering

section FreePair

variable {k : ℕ} {P : LinkPointed k} {τ l : ℝ} {c : BoundaryCoordinates P.D.Surface 1}

/-- The positions of the three points in the two round circles of a free pair. -/
theorem mem_ball_of_isFreeScale (h : IsFreeScale τ l) :
    (0 : ℂ) ∈ ball (-I / (τ : ℂ)) (lowerRadius τ) ∩ ball (τ * I) (upperRadius τ) ∧
      -I / (τ : ℂ) ∈ ball (-I / (τ : ℂ)) (lowerRadius τ) \ closedBall (τ * I) (upperRadius τ) ∧
      τ * I ∈ ball (τ * I) (upperRadius τ) \ closedBall (-I / (τ : ℂ)) (lowerRadius τ) := by
  have hτ : 0 < |τ| := abs_pos.2 h.ne_zero
  have hu : upperRadius τ ^ 2 = 1 + |τ| ^ 2 := by
    rw [upperRadius, Real.sq_sqrt (by positivity), sq_abs]
  have hu0 : 0 < upperRadius τ := h.norm_lt.2.2.2
  have hτu : |τ| < upperRadius τ := by nlinarith
  have h1u : 1 < upperRadius τ := by nlinarith
  have hd : dist (-I / (τ : ℂ)) (τ * I) = upperRadius τ ^ 2 / |τ| := by
    have : -I / (τ : ℂ) - τ * I = -I * ((1 + τ ^ 2 : ℝ) : ℂ) / τ := by
      have hτ0 : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 h.ne_zero
      push_cast
      field_simp
      ring
    rw [dist_eq_norm, this, norm_div, norm_mul, norm_neg, norm_I, one_mul, norm_real, norm_real,
      Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hu, sq_abs]
  have hl : lowerRadius τ = upperRadius τ / |τ| := rfl
  have h1 : upperRadius τ < upperRadius τ ^ 2 / |τ| := by
    rw [lt_div_iff₀ hτ]
    nlinarith
  have h2 : lowerRadius τ < upperRadius τ ^ 2 / |τ| := by
    rw [hl]
    gcongr
    nlinarith
  refine ⟨⟨?_, ?_⟩, ⟨mem_ball_self h.norm_lt.2.2.1, ?_⟩, mem_ball_self hu0, ?_⟩
  · simpa [hl] using (div_lt_div_iff_of_pos_right hτ).2 h1u
  · simpa using hτu
  · rwa [mem_closedBall, hd, not_le]
  · rwa [mem_closedBall, dist_comm, hd, not_le]

/-- **The free pairs of the proofs split a basepoint.** -/
theorem of_isFreeScale (hP : HasSecondFamily P) (j₀ : Fin k) (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hs : IsFreeScale τ l) (hsub : (c.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z j₀))
    (hnot : ∀ j, j ≠ j₀ → P.z j ∉ (c.coord 0).source) :
    SplitsBasepoint (toLinkDiagram P hP) (numbering P j₀)
      (pairDataEquiv P.D (freePairData hc hdis hs)).1
      (freePoint c l (-I / τ) : P.D.Surface) (freePoint c l (τ * I) : P.D.Surface) := by
  have := ChartedSpace.locallyConnectedSpace ℂ P.D.Surface
  obtain ⟨hw, hx, hy⟩ := mem_ball_of_isFreeScale hs
  obtain ⟨h1, h2, h3, h4⟩ := hs.norm_lt
  have hl := hs.pos
  have hψ := isDisc_freePoint (c := c) hc hl
  have hsrc : freePoint c l '' ball 0 (4 / l) ⊆ (c.coord 0).source := by
    rintro _ ⟨z, hz, rfl⟩
    exact freePoint_mem_source hc hs hz
  have hmax : max (‖-I / (τ : ℂ)‖ + lowerRadius τ) (‖(τ : ℂ) * I‖ + upperRadius τ) < 4 / l := by
    rw [max_lt_iff, lt_div_iff₀ hl, lt_div_iff₀ hl]
    constructor <;> nlinarith
  refine of_isDisc (D := toLinkDiagram P hP) hψ (lt_max_of_lt_left (by positivity)) hmax subset_rfl
    (isOpen_offCurves (fun l => (P.D.isClosed_circles l).1)
      fun l => (P.D.isClosed_circles l).2).connectedComponentIn isPreconnected_connectedComponentIn
    (hsrc.trans hsub) ?_ ?_ ?_ (range_freeLower c hs) (range_freeUpper c hs) ?_ ?_ ?_
    (freePoint_zero c l).symm hw hx hy
  · exact disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx
  · have hz : (toLinkDiagram P hP).z (numbering P j₀) = P.z j₀ :=
      congrArg P.z ((numbering P).symm_apply_apply j₀)
    rw [hz]
    exact mem_connectedComponentIn
      (connectedComponentIn_nonempty_iff.1 ⟨_, hsub (c.point_mem 0)⟩)
  · refine disjoint_left.2 fun x hx hx' => ?_
    obtain hx' | ⟨m, hm, rfl⟩ := hx'
    · exact notMem_of_mem_source hdis (hsrc hx) (Or.inr hx')
    · exact hnot _ (fun h => hm ((numbering P).symm_apply_eq.1 h)) (hsrc hx)
  · exact closedBall_subset_closedBall' (by
      rw [dist_zero_right, add_comm]
      exact le_max_left _ _)
  · exact closedBall_subset_closedBall' (by
      rw [dist_zero_right, add_comm]
      exact le_max_right _ _)
  · refine (congrArg ncard (range_inter_range hc hs)).trans (ncard_pair fun h => ?_)
    have h4 : (1 : ℝ) < 4 / l := (one_lt_div hl).2 (by linarith [hs.small, hs.le_one])
    have := hψ.injOn (by simpa using h4) (by simpa using h4) h
    norm_num at this

/-- **The diagram with a small pair of circles.** When the further points of a numbered diagram are
a second family of basepoints and the coordinate lies in the region of the further point `j₀` and
contains no other further point, then the diagram that the proofs make from a small pair of circles
in this coordinate is the official stabilised diagram, with the new pair last, once the two new
further points are exchanged. -/
theorem exists_freePointed_eq (hP : HasSecondFamily P) (j₀ : Fin k)
    (hc : (c.coord 0).target = ball 0 4) (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper ∪ range P.D.w))
    (hs : IsFreeScale τ l) (hsub : (c.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (P.z j₀))
    (hnot : ∀ j, j ≠ j₀ → P.z j ∉ (c.coord 0).source) :
    ∃ h : SplitsBasepoint (toLinkDiagram P hP) (numbering P j₀)
        (pairDataEquiv P.D (freePairData hc hdis hs)).1
        (freePoint c l (-I / τ) : P.D.Surface) (freePoint c l (τ * I) : P.D.Surface),
      (freePointed P j₀ hc hdis hs).withZ
          ((freePointed P j₀ hc hdis hs).z ∘ Equiv.swap j₀.castSucc (Fin.last k)) =
        ofLinkDiagram h.diagram (newNumbering P) := by
  refine ⟨of_isFreeScale hP j₀ hc hdis hs hsub hnot, ?_⟩
  rw [← P.exchangedPoints_eq]
  exact mk_eq_ofLinkDiagram (of_isFreeScale hP j₀ hc hdis hs hsub hnot) _ _

end FreePair

section FreeDisc

variable {k : ℕ} {P : LinkPointed k} {i : Fin k} {ψ : ℂ → P.D.Surface} {O : Set ℂ}

/-- **The free stabilisation in a disc.** When the further points of a numbered diagram are a second
family of basepoints, the free stabilisation of the proofs in a disc about the further point `i` is
the official stabilised diagram, with the new pair last. -/
theorem exists_freeStabilised_eq (hP : HasSecondFamily P)
    (h : BP.IsFreeDisc P.D (range P.z) (P.z i) ψ O) :
    ∃ hs : SplitsBasepoint (toLinkDiagram P hP) (numbering P i) (pairDataEquiv P.D h.pairData).1
        (ψ (-1)) (ψ 1),
      P.freeStabilised i h = ofLinkDiagram hs.diagram (newNumbering P) := by
  have hs : SplitsBasepoint (toLinkDiagram P hP) (numbering P i)
      (pairDataEquiv P.D h.pairData).1 (ψ (-1)) (ψ 1) := by
    have hb : ball (0 : ℂ) 2 ⊆ O := ball_subset_closedBall.trans h.subset
    have hav := h.avoids.mono_left (image_mono ball_subset_closedBall)
    refine of_isDisc (D := toLinkDiagram P hP) h.isDisc (r := 3 / 2) (by norm_num) (by norm_num) hb
      (h.isDisc.isOpen_image isOpen_ball hb) ((convex_ball 0 2).isPreconnected.image _
        (h.isDisc.contMDiffOn.continuousOn.mono hb)) subset_rfl
      (hav.mono_right fun _ hx => Or.inl (Or.inl hx)) ?_ (hav.mono_right ?_)
      (BP.range_discCircle ψ _) (BP.range_discCircle ψ _) ?_ ?_ ?_ rfl ?_ ?_ ?_
    · rw [show (toLinkDiagram P hP).z (numbering P i) = P.z i from
        congrArg P.z ((numbering P).symm_apply_apply i)]
      exact ⟨0, by simp, h.centre⟩
    · rintro _ (hx | ⟨m, hm, rfl⟩)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨mem_range_self _, fun hx => hm ((numbering P).symm_apply_eq.1
          (hP.injective.comp Sum.inr_injective hx))⟩
    · exact closedBall_subset_closedBall' (by norm_num)
    · exact closedBall_subset_closedBall' (by norm_num)
    · exact ((isFree_fingerDisc_iff h.isFingerDisc).2
        (h.disjoint_range (by simp) fun _ hx => Or.inl (Or.inl (Or.inl hx)))).1
    · norm_num [dist_eq_norm]
    · norm_num [dist_eq_norm]
    · norm_num [dist_eq_norm]
  exact ⟨hs, mk_eq_ofLinkDiagram hs _ _⟩

end FreeDisc

end Published2.Links.SplitsBasepoint
