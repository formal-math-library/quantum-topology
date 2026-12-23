/-
Ribbon diagrams over a surface with given curves, normals and squares.
-/
import Canon.Bridge.Proofs.CGP.Graph.SquaresReplaced
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reading
import Canon.Bridge.Proofs.Skein.Ribbon.GraphDrawing
import Canon.Lemmas.Links2.Proofs.RibbonGraph.OpenGraph
import Canon.Lemmas.Links2.Proofs.SkeinCategory.FieldAlong
import Canon.Lemmas.Links2.Proofs.SkeinCategory.Match
import Canon.Lemmas.FurtherNotions.CouponTurn.Coupons
import Canon.Lemmas.RibbonGraph.Surface.LegDirection
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.GeneralFamily
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Arrangement
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Ends

/-!
# Diagrams of the skein category as ribbon diagrams over the surface

A diagram of the skein category of a surface `M` (`Canon.SkeinDiagram`) whose coupons are upward is
a ribbon diagram over the surface (`RibbonGraphB.SurfaceDiagram`). The curves, normals and squares
of the ribbon diagram may be prescribed: they are smooth extensions of the strands, vectors on the
front sides of the bands, and the coupons in any upward parameters.

## Main definitions

* `Published2.Links.SkeinCategory.IsSurfaceDrawing`: maps that draw a diagram.
* `Published2.Links.SkeinCategory.IsSurfaceDrawing.diagram`: the ribbon diagram that they make.

## Main results

* `Published2.Links.SkeinCategory.IsSurfaceDrawing.surfaceMatch`: this ribbon diagram is the
  diagram.
* `Published2.Links.SkeinCategory.exists_surfaceDiagram`: every diagram with upward coupons is a
  ribbon diagram over the surface.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.SkeinCategory

open Canon (SkeinObject SkeinDiagram EmbeddedRibbonGraph CouponColour)
open FurtherNotions.CouponTurn (IsSquareMap)
open Published2.Links.RibbonGraph (openLabelling labellingEquivColouring)
open RibbonGraphB (SurfaceBoundary SurfaceDiagram IsOrientedAtlas IsSameCoupon det3 dirParam outward
  spaceDeriv unitSquare level IsSurfaceLegAt)
open RibbonSkein.OtherBridge (labelArrow)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

section Graph

variable {κ : Type u} {Coupon : List (Canon.TangleEnd κ) → List (Canon.TangleEnd κ) → Type v}
  (G : EmbeddedRibbonGraph κ Coupon thickModel (M × ℝ))

/-- A smooth extension of a strand has the velocity of the strand. -/
theorem mfderiv_eq_velocity {e : G.Strand} {γ : ℝ → M × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ)
    (he : ∀ t ∈ G.domain e, γ t = G.curve e t) {t : ℝ} (ht : t ∈ G.domain e) :
    (mfderiv 𝓘(ℝ) thickModel γ t (1 : ℝ) : (ℝ × ℝ) × ℝ) = G.velocity e t := by
  have hd : MDifferentiableAt 𝓘(ℝ) thickModel γ t := hγ.mdifferentiableAt (by simp)
  rw [EmbeddedRibbonGraph.velocity, ← mfderivWithin_eq_mfderiv (G.uniqueMDiffOn_domain e t ht) hd]
  exact congrArg (fun L : ℝ →L[ℝ] (ℝ × ℝ) × ℝ => L 1) (mfderivWithin_congr he (he t ht))

/-- A smooth extension of a strand has the velocity of the strand, written as a triple. -/
theorem spaceDeriv_eq_velocity {e : G.Strand} {γ : ℝ → M × ℝ}
    (hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ) (he : ∀ t ∈ G.domain e, γ t = G.curve e t) {t : ℝ}
    (ht : t ∈ G.domain e) : spaceDeriv γ t 1 = triple (G.velocity e t) :=
  (RibbonGraphB.spaceDeriv_eq_mfderiv (hγ.mdifferentiableAt (by simp)) 1).trans
    (congrArg triple (mfderiv_eq_velocity G hγ he ht))

/-- A strand at a place leaves the coupon across the side of the place. -/
theorem outward_arrives_pos {l : Canon.CouponLabel κ Coupon} (p : l.Port) {x : ℝ}
    (hx : 0 < if (l.portEnd p).2 then x else -x) :
    0 < -outward (l.arrives p) * x * outward p.isRight := by
  have key : ∀ b : Bool, (0 < if b then x else -x) →
      0 < -outward b * x * outward false ∧ 0 < -outward (!b) * x * outward true := fun b hb => by
    cases b <;> simpa [outward] using hb
  rcases p with j | j
  exacts [(key _ hx).1, (key _ hx).2]

/-- An end of an arc at the place of a coupon is a leg, for every smooth extension of the arc and
every vector on the front side of its band. -/
theorem isSurfaceLegAt {i : Fin G.numEdges} {k : Fin 2} {c : Fin G.numCoupons}
    {p : (G.label c).Port} (hp : G.endpoint (i, k) = Sum.inl ⟨c, p⟩) {γ : ℝ → M × ℝ}
    {ν : ℝ → ℝ × ℝ × ℝ} (hγ : ContMDiff 𝓘(ℝ) thickModel ∞ γ)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, γ t = G.curve (Sum.inr i) t)
    (hν : 0 < det3 (triple (G.velocity (Sum.inr i) ((k : ℕ) : ℝ)))
      (triple (G.band (Sum.inr i) ((k : ℕ) : ℝ)).2) (ν ((k : ℕ) : ℝ))) :
    IsSurfaceLegAt γ ν (G.coupon c) (decide (k = 1)) p.isRight ((G.label c).portPoint p).1 := by
  have hlev : level (decide (k = 1)) = ((k : ℕ) : ℝ) := RibbonSkein.OtherBridge.level_decide k
  have hmem : ((k : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc k
  obtain ⟨hsq, hs⟩ := RibbonGraph.portPoint_mem_side p
  have hpt : ((((G.label c).portPoint p).1, level p.isRight) : ℝ × ℝ) =
      (G.label c).portPoint p := Prod.ext rfl hs.symm
  obtain ⟨-, harr, hproj, x, y, hx, hxy, hv, hf⟩ := G.attached i k c p hp
  have hd : ∀ w, triple (Canon.differential 𝓘(ℝ, ℝ × ℝ) thickModel (G.coupon c)
      ((G.label c).portPoint p) w) = spaceDeriv (G.coupon c) ((G.label c).portPoint p) w :=
    fun w => (RibbonGraphB.spaceDeriv_eq_mfderiv
      ((G.smooth_coupon c).mdifferentiableAt (by simp)) w).symm
  have hv' : triple (G.velocity (Sum.inr i) ((k : ℕ) : ℝ)) =
      x • spaceDeriv (G.coupon c) ((G.label c).portPoint p) (0, 1) :=
    (congrArg triple hv).trans ((map_smul triple x _).trans (congrArg (x • ·) (hd _)))
  have hf' : triple (G.band (Sum.inr i) ((k : ℕ) : ℝ)).2 =
      y • spaceDeriv (G.coupon c) ((G.label c).portPoint p) (1, 0) :=
    (congrArg triple hf).trans ((map_smul triple y _).trans (congrArg (y • ·) (hd _)))
  rw [hv', hf', RibbonSkein.OtherBridge.det3_smul_swap] at hν
  simp only [IsSurfaceLegAt, hlev, hpt]
  refine ⟨(he _ hmem).trans hproj, ⟨0, -outward (decide (k = 1)) * x * outward p.isRight, ?_, ?_⟩,
    pos_of_mul_pos_right hν (neg_nonneg.2 hxy.le)⟩
  · rw [harr]
    exact outward_arrives_pos p hx
  · rw [spaceDeriv_eq_velocity G (e := Sum.inr i) hγ he hmem, hv', zero_smul, zero_add, smul_smul]
    congr 1
    cases p.isRight <;> simp [outward]

end Graph

section Parameters

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- Two squares in `M × ℝ` with the same points have the same differentials. -/
theorem spaceDeriv_congr_unitSquare {f g : ℝ × ℝ → M × ℝ} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickModel f q)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickModel g q) (h : EqOn f g unitSquare) (w : ℝ × ℝ) :
    spaceDeriv f q w = spaceDeriv g q w := by
  have hU : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) unitSquare q :=
    ((UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq)
      |>.uniqueMDiffWithinAt
  rw [RibbonGraphB.spaceDeriv_eq_mfderiv hf, RibbonGraphB.spaceDeriv_eq_mfderiv hg,
    ← mfderivWithin_eq_mfderiv hU hf, ← mfderivWithin_eq_mfderiv hU hg]
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ => triple (L w)) (mfderivWithin_congr h (h hq))

/-- Legs along a side of a coupon stay legs, in the same order, in other parameters of the
coupon. -/
theorem exists_surfaceLegs_reparam {P P' : ℝ × ℝ → M × ℝ}
    (hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickModel ∞ P)
    (hd : ∀ q ∈ unitSquare, Function.Injective (spaceDeriv P q))
    (hP' : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickModel ∞ P')
    (hd' : ∀ q ∈ unitSquare, Function.Injective (spaceDeriv P' q))
    (h : IsSameCoupon (unitSquare.domRestrict P) (unitSquare.domRestrict P')) {β : Type*}
    {γ : β → ℝ → M × ℝ} {ν : β → ℝ → ℝ × ℝ × ℝ} {e : β → Bool} {top : Bool} {bs : List β}
    {xs : List ℝ} (h1 : xs.SortedLT) (h2 : ∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1)
    (h3 : List.Forall₂ (fun b x => IsSurfaceLegAt (γ b) (ν b) P (e b) top x) bs xs) :
    ∃ ys : List ℝ, ys.SortedLT ∧ (∀ y ∈ ys, y ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun b x => IsSurfaceLegAt (γ b) (ν b) P' (e b) top x) bs ys := by
  have hinj : ∀ {Q : ℝ × ℝ → M × ℝ}, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickModel ∞ Q →
      (∀ q ∈ unitSquare, Function.Injective (spaceDeriv Q q)) →
        ∀ q ∈ unitSquare, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) thickModel Q q) :=
    fun hQ hQd q hq v w hvw => by
      have h1 := RibbonGraphB.spaceDeriv_eq_mfderiv (hQ.mdifferentiableAt (x := q) (by simp))
      exact hQd q hq ((h1 v).trans ((congrArg _ hvw).trans (h1 w).symm))
  obtain ⟨ρ, H, hρ⟩ := FurtherNotions.CouponTurn.exists_isSquareMap hP (hinj hP hd) hP' (hinj hP' hd') h
  have hder : ∀ q ∈ unitSquare, ∀ w, spaceDeriv P' q w = spaceDeriv P (ρ q) (fderiv ℝ ρ q w) :=
    fun q hq w => by
      have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickModel P (ρ q) := hP.mdifferentiableAt (by simp)
      have hρd : DifferentiableAt ℝ ρ q := H.smooth.differentiable (by simp) q
      rw [spaceDeriv_congr_unitSquare hq (hP'.mdifferentiableAt (by simp))
        (hPd.comp q hρd.mdifferentiableAt) hρ]
      exact RibbonGraphB.spaceDeriv_comp hPd hρd.hasFDerivAt w
  refine H.exists_positions (top := top) (fun b x y hy hxy h => ?_) h1 h2 h3
  have hl : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have hq : (y, level top) ∈ unitSquare := ⟨hy, by rcases hl with e | e <;> rw [e] <;> simp⟩
  obtain ⟨e1, e2, e3⟩ := H.base hq hl
  refine ⟨h.1.trans ((hρ _ hq).trans (congrArg P hxy)).symm, ?_⟩
  rw [hder _ hq, hder _ hq, RibbonGraphB.spaceDeriv_apply_eq_add,
    RibbonGraphB.spaceDeriv_apply_eq_add _ _ (fderiv ℝ ρ (y, level top) (0, 1)), hxy, e1, zero_smul,
    add_zero]
  exact FurtherNotions.CouponTurn.exists_combination e2 e3 h.2

end Parameters

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {U : Opens M}
  {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V}

/-- The determinant of a vertical vector and two horizontal ones. -/
theorem det3_vertical (h : ℝ) (v w : ℝ × ℝ) :
    det3 (0, 0, h) (v.1, v.2, 0) (w.1, w.2, 0) = h * (v.1 * w.2 - v.2 * w.1) := by
  simp only [det3]
  ring

/-- The arc `i` of a diagram ends, by its end `k`, over the point `a` of a boundary on the face
`top`. -/
structure IsEndOver (T : SkeinDiagram X Y) (i : Fin T.graph.numEdges) (k : Fin 2) (top : Bool)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × V × Bool) : Prop where
  colour_eq : T.graph.edgeColour i = a.2.1
  upward_eq : a.2.2 = (decide (k = 1) == top)
  curve_eq : T.graph.curve (Sum.inr i) ((k : ℕ) : ℝ) = (a.1.proj, level top)
  vertical : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), (T.graph.curve (Sum.inr i) t).1 = a.1.proj
  framing_pos : 0 < det3 (triple (T.graph.velocity (Sum.inr i) ((k : ℕ) : ℝ)))
    (triple ((T.graph.band (Sum.inr i) ((k : ℕ) : ℝ)).2 : (ℝ × ℝ) × ℝ))
    ((a.1.2 : ℝ × ℝ).1, (a.1.2 : ℝ × ℝ).2, 0)

/-- A free end of a diagram ends over a point of the boundary of its face. -/
theorem exists_isEndOver (hA : PointsMatch X A) (hB : PointsMatch Y B) (T : SkeinDiagram X Y)
    {i : Fin T.graph.numEdges} {k : Fin 2} {j : Fin T.graph.numEnds}
    (h : T.graph.endpoint (i, k) = Sum.inr j) :
    ∃ top, ∃ a ∈ (if top then B else A).pts, IsEndOver T i k top a := by
  have hk : ((k : ℕ) : ℝ) ∈ T.graph.domain (Sum.inr i) := Canon.arcEnd_mem_Icc k
  obtain ⟨top, htop⟩ : ∃ top, (T.graph.curve (Sum.inr i) ((k : ℕ) : ℝ)).2 = level top := by
    rcases T.free_end i k j h with h0 | h1
    exacts [⟨false, h0⟩, ⟨true, h1⟩]
  set Z : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M := if top then Y else X with hZ
  have hm : PointsMatch Z (if top then B else A) := by
    cases top
    exacts [hA, hB]
  obtain ⟨l, hl⟩ : ∃ l, T.IsOverPoint Z l (Sum.inr i) ((k : ℕ) : ℝ) := by
    cases top
    · exact (T.exists_vertical_of_height_eq hk).1 htop
    · exact (T.exists_vertical_of_height_eq hk).2 htop
  obtain ⟨a, ha, hla⟩ := hm.exists_mem l
  obtain ⟨h1, h2, h3, r, hr, h4⟩ := id hl
  have hpos := T.derivWithin_height_pos i k htop (by cases top <;> simp [level])
  have hv := SkeinDiagram.velocity_snd (T := T) (Sum.inr i) hk
  refine ⟨top, a, ha, h3.trans hla.colour_eq.symm, ?_, Prod.ext (h1.trans hla.proj_eq.symm) htop,
    ?_, ?_⟩
  · have hd : derivWithin (fun u => (T.graph.edge i u).proj.2) (Icc 0 1) ((k : ℕ) : ℝ) =
        if Z.upward l then r else -r := hv.symm.trans (congrArg Prod.snd h4)
    rw [hd] at hpos
    rw [hla.upward_eq]
    revert hpos
    cases Z.upward l <;> cases top <;> fin_cases k <;> norm_num [level, hr.le, hr]
  · have := ChartedSpace.t1Space (ℝ × ℝ) M
    obtain ⟨η, hη⟩ : ∃ η, T.IsCollarWidth η := T.collar
    obtain ⟨h0, h1', -⟩ := id hη
    have hc : ContinuousWithinAt (T.graph.curve (Sum.inr i)) (Icc 0 1) ((k : ℕ) : ℝ) :=
      (T.graph.contMDiffOn_curve (Sum.inr i)).continuousOn _ hk
    have hF : IsClosed ((fun l => (Z.point l).proj) '' {l}ᶜ) := (toFinite _).isClosed
    have h5 : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ),
        (T.graph.curve (Sum.inr i) t).1 ∉ (fun l => (Z.point l).proj) '' {l}ᶜ :=
      (continuous_fst.continuousAt.comp_continuousWithinAt hc).eventually
        (hF.isOpen_compl.mem_nhds (by
          rintro ⟨l', hl', he⟩
          exact hl' (Z.injective_proj (he.trans h1))))
    have h6 : ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ),
        |(T.graph.curve (Sum.inr i) t).2 - level top| < η := by
      have h7 := (continuous_snd.continuousAt.comp_continuousWithinAt hc).eventually
        (Metric.ball_mem_nhds (T.graph.curve (Sum.inr i) ((k : ℕ) : ℝ)).2 h0)
      rw [htop] at h7
      exact h7
    filter_upwards [h5, h6, self_mem_nhdsWithin] with t h5 h6 ht
    rw [abs_lt] at h6
    have h7 : ∃ l, (T.graph.curve (Sum.inr i) t).1 = (Z.point l).proj := by
      cases top
      · simp only [level, Bool.false_eq_true, if_false] at h6
        rcases hη.exists_isOverPoint (Sum.inr i) ht (fun h => by linarith [h.1]) with
          ⟨-, l, hl⟩ | ⟨h, -⟩
        exacts [⟨l, hl.1⟩, absurd h.1 (by linarith)]
      · simp only [level, if_true] at h6
        rcases hη.exists_isOverPoint (Sum.inr i) ht (fun h => by linarith [h.2]) with
          ⟨h, -⟩ | ⟨-, l, hl⟩
        exacts [absurd h.2 (by linarith), ⟨l, hl.1⟩]
    obtain ⟨l', hl'⟩ := h7
    obtain rfl : l' = l := by
      by_contra hne
      exact h5 ⟨l', hne, hl'.symm⟩
    rw [hl', hla.proj_eq]
  · have h5 := hla.framing_pos.trans_eq
      (det3_vertical _ ((Z.point l).2 : ℝ × ℝ) (a.1.2 : ℝ × ℝ))
    rw [h4, h2]
    refine lt_of_lt_of_eq ?_ (det3_vertical _ ((Z.point l).2 : ℝ × ℝ) (a.1.2 : ℝ × ℝ)).symm
    revert h5
    cases Z.upward l <;> simp only [outward, Bool.false_eq_true, if_false, if_true] <;> intro h5 <;>
      nlinarith

/-- Every point of a boundary is a free end of the diagram. -/
theorem exists_free_of_mem (hA : PointsMatch X A) (hB : PointsMatch Y B) (T : SkeinDiagram X Y)
    {top : Bool} {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × V × Bool}
    (ha : a ∈ (if top then B else A).pts) :
    ∃ i k, (∃ j, T.graph.endpoint (i, k) = Sum.inr j) ∧
      T.graph.curve (Sum.inr i) ((k : ℕ) : ℝ) = (a.1.proj, level top) := by
  have hlev : level top = 0 ∨ level top = 1 := by cases top <;> simp [level]
  have h1 : (a.1.proj, level top) ∈ T.picture.points := by
    cases top
    · obtain ⟨i, hi⟩ := hA.exists_index a ha
      exact hi.proj_eq ▸ T.objects_mem_points.1 i
    · obtain ⟨i, hi⟩ := hB.exists_index a ha
      exact hi.proj_eq ▸ T.objects_mem_points.2 i
  obtain ⟨_, ⟨e, t, ht, r, -, rfl⟩, he⟩ | h1 := h1
  · have he' : T.graph.curve e t = (a.1.proj, level top) := he
    obtain ⟨i, k, rfl, rfl, hj⟩ := T.exists_free_of_height_eq ht (by rwa [he'])
    exact ⟨i, k, hj, he'⟩
  · simp only [mem_iUnion] at h1
    obtain ⟨_, ⟨c, rfl⟩, q, hq⟩ := h1
    obtain ⟨η, hη⟩ : ∃ η, T.IsCollarWidth η := T.collar
    have h2 := hη.coupon_mem c q.2
    have h3 : T.graph.coupon c q = (a.1.proj, level top) := hq
    rw [h3] at h2
    rcases hlev with h | h <;> rw [h] at h2 <;> linarith [h2.1, h2.2, hη.1]

/-- The curves `γ`, the vectors `ν` along them and the squares `K` **draw the diagram** `T` of the
skein category between the boundaries `A` and `B`: the curves are smooth extensions of the strands,
the vectors are on the front sides of the bands, and near the free ends they are the framing vectors
of the boundaries, and the squares are the coupons in parameters for which the height grows from the
bottom base to the top base. -/
structure IsSurfaceDrawing (T : SkeinDiagram X Y) (A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U V)
    (γ : T.graph.Strand → ℝ → M × ℝ) (ν : T.graph.Strand → ℝ → (ℝ × ℝ) × ℝ)
    (K : Fin T.graph.numCoupons → ℝ × ℝ → M × ℝ) : Prop where
  isSmoothField : ∀ e, IsSmoothField (γ e) (ν e)
  contMDiff_plaque : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickModel ∞ (K c)
  periodic : ∀ i, Periodic (γ (Sum.inl i)) 1 ∧ Periodic (ν (Sum.inl i)) 1
  strand_eq : ∀ e, ∀ t ∈ T.graph.domain e, γ e t = T.graph.curve e t
  normal_pos : ∀ e, ∀ t ∈ T.graph.domain e,
    0 < det3 (triple (T.graph.velocity e t)) (triple (T.graph.band e t).2) (triple (ν e t))
  plaque_immersion : ∀ c, ∀ q ∈ unitSquare, Function.Injective (spaceDeriv (K c) q)
  plaque_upward : ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (K c) q (0, 1)).2.2
  isSameCoupon : ∀ c, IsSameCoupon (fun q : unitSquare => T.graph.coupon c q)
    (unitSquare.domRestrict (K c))
  free_end : ∀ i k j, T.graph.endpoint (i, k) = Sum.inr j → ∃ top, ∃ a ∈ (if top then B else A).pts,
    IsEndOver T i k top a ∧ ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), ν (Sum.inr i) t = (a.1.2, 0)

namespace IsSurfaceDrawing

variable {T : SkeinDiagram X Y} {γ : T.graph.Strand → ℝ → M × ℝ}
  {ν : T.graph.Strand → ℝ → (ℝ × ℝ) × ℝ} {K : Fin T.graph.numCoupons → ℝ × ℝ → M × ℝ}
  (hd : IsSurfaceDrawing T A B γ ν K)
include hd

/-- The curves of a drawing are smooth. -/
theorem contMDiff_strand (e : T.graph.Strand) : ContMDiff 𝓘(ℝ) thickModel ∞ (γ e) :=
  (Bundle.contMDiff_proj (TangentSpace thickModel : M × ℝ → Type _)).comp (hd.isSmoothField e)

/-- The points of a square are those of its coupon. -/
theorem exists_plaque_eq (c : Fin T.graph.numCoupons) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ q' ∈ unitSquare, K c q = T.graph.coupon c q' ∧
      ∀ top, q'.2 = level top → q.2 = level top := by
  obtain ⟨σ, hσ, hb, -⟩ := hd.isSameCoupon c
  exact ⟨σ ⟨q, hq⟩, (σ ⟨q, hq⟩).2, hσ ⟨q, hq⟩,
    fun top => (RibbonGraphB.coupon_reparam_snd hb top ⟨q, hq⟩).1⟩

variable [IsOrientedAtlas M]

/-- **The maps that draw a diagram make a ribbon diagram over the surface.** -/
def diagram (hA : PointsMatch X A) (hB : PointsMatch Y B) (hU : ∀ z ∈ T.graph.image, z.1 ∈ U) :
    SurfaceDiagram U A B where
  graph := T.graph.openGraph
  colouring := labellingEquivColouring V _ (openLabelling T.graph)
  strand ρ := γ (T.graph.ribbonEquiv.symm ρ)
  framing ρ s := triple (ν (T.graph.ribbonEquiv.symm ρ) s)
  plaque := K
  boundary_covered top a ha := by
    obtain ⟨i, k, ⟨j, hj⟩, hc⟩ := exists_free_of_mem hA hB T ha
    refine ⟨_, T.graph.isFree_openGraph hj, ?_⟩
    simp only [Equiv.symm_apply_apply, RibbonSkein.OtherBridge.level_decide]
    exact (hd.strand_eq _ _ (Canon.arcEnd_mem_Icc k)).trans hc
  plaque_upward := hd.plaque_upward
  strand_contMDiff ρ := ⟨(hd.contMDiff_strand _).fst, (hd.contMDiff_strand _).snd.contDiff⟩
  framing_contMDiff ρ := (isSmoothField_iff (hd.contMDiff_strand _)).1 (hd.isSmoothField _)
  plaque_contMDiff c := ⟨(hd.contMDiff_plaque c).fst, (hd.contMDiff_plaque c).snd.contDiff⟩
  framing_independent ρ s hs := by
    have hs' := T.graph.Icc_subset_domain' (T.graph.ribbonEquiv.symm ρ) hs
    have h1 := hd.normal_pos _ s hs'
    rw [← spaceDeriv_eq_velocity T.graph (hd.contMDiff_strand _) (hd.strand_eq _) hs'] at h1
    exact RibbonSkein.OtherBridge.linearIndependent_of_det3_ne_zero h1.ne'
  plaque_immersion := hd.plaque_immersion
  annular_periodic ρ hρ := by
    obtain ⟨e, rfl⟩ := T.graph.ribbonEquiv.surjective ρ
    rw [T.graph.annular_openGraph] at hρ
    simp only [Equiv.symm_apply_apply]
    rcases e with i | i
    · exact ⟨(hd.periodic i).1, (hd.periodic i).2.comp _⟩
    · simp at hρ
  strand_injective ρ ρ' s s' hs hs' he := by
    obtain ⟨e, rfl⟩ := T.graph.ribbonEquiv.surjective ρ
    obtain ⟨e', rfl⟩ := T.graph.ribbonEquiv.surjective ρ'
    simp only [Equiv.symm_apply_apply] at he
    rw [hd.strand_eq e _ (T.graph.Icc_subset_domain' e hs),
      hd.strand_eq e' _ (T.graph.Icc_subset_domain' e' hs')] at he
    obtain ⟨rfl, h1⟩ := RibbonGraph.eq_of_curve_eq T.graph hs hs' he
    exact ⟨rfl, h1.imp_right fun h2 => ⟨(T.graph.annular_openGraph _).trans h2.1, h2.2⟩⟩
  plaque_injective c c' q q' hq hq' he := by
    choose σ hσ _ using hd.isSameCoupon
    have hmem : ∀ x : unitSquare, (x : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun x =>
      RibbonSkein.OtherBridge.unitSquare_eq ▸ x.2
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (@T.graph.injOn_coupon (c, σ c ⟨q, hq⟩) (hmem _)
      (c', σ c' ⟨q', hq'⟩) (hmem _) ((hσ c ⟨q, hq⟩).symm.trans (he.trans (hσ c' ⟨q', hq'⟩))))
    exact ⟨rfl, congrArg Subtype.val ((σ c).injective (Subtype.ext h2))⟩
  strand_plaque ρ c s q hs hq he := by
    obtain ⟨e, rfl⟩ := T.graph.ribbonEquiv.surjective ρ
    obtain ⟨q', hq', hqe, hlev⟩ := hd.exists_plaque_eq c hq
    simp only [Equiv.symm_apply_apply] at he
    rw [hd.strand_eq e _ (T.graph.Icc_subset_domain' e hs), hqe] at he
    obtain ⟨i, k, p, rfl, rfl, hp, rfl⟩ :=
      RibbonGraph.exists_end_of_curve_eq_coupon T.graph hs hq' he
    exact ⟨decide (k = 1), p.isRight,
      T.graph.mem_portBases.2 ⟨p, rfl, T.graph.portBase_of_endpoint hp⟩,
      (RibbonSkein.OtherBridge.level_decide k).symm, hlev _ (RibbonGraph.portPoint_mem_side p).2⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := RibbonGraph.exists_sortedLT_forall₂ T.graph (c := c) (top := top)
      (P := fun x y => IsSurfaceLegAt (γ (T.graph.ribbonEquiv.symm x.1))
        (fun s => triple (ν (T.graph.ribbonEquiv.symm x.1) s)) (T.graph.coupon c) x.2 top y)
      fun p hp => by
        obtain ⟨⟨i, k⟩, hik⟩ := T.graph.endpoint.surjective (Sum.inl ⟨c, p⟩)
        rw [T.graph.portBase_of_endpoint hik]
        simp only [Equiv.symm_apply_apply]
        exact hp ▸ isSurfaceLegAt T.graph hik (hd.contMDiff_strand _) (hd.strand_eq (Sum.inr i))
          (hd.normal_pos (Sum.inr i) _ (Canon.arcEnd_mem_Icc k))
    exact exists_surfaceLegs_reparam (T.graph.smooth_coupon c) (fun q hq v w hvw =>
      T.graph.immersed_coupon c q (RibbonSkein.OtherBridge.unitSquare_eq ▸ hq) (triple.injective
        (((RibbonGraphB.spaceDeriv_eq_mfderiv ((T.graph.smooth_coupon c).mdifferentiableAt
          (by simp)) v).symm.trans hvw).trans (RibbonGraphB.spaceDeriv_eq_mfderiv
            ((T.graph.smooth_coupon c).mdifferentiableAt (by simp)) w))))
      (hd.contMDiff_plaque c) (hd.plaque_immersion c) (hd.isSameCoupon c) h1 h2 h3
  strand_mem ρ s hs hfree := by
    obtain ⟨e, rfl⟩ := T.graph.ribbonEquiv.surjective ρ
    have hs' := T.graph.Icc_subset_domain' e hs
    simp only [Equiv.symm_apply_apply]
    rw [hd.strand_eq e s hs']
    obtain ⟨η, hη⟩ : ∃ η, T.IsCollarWidth η := T.collar
    have h1 := hη.height_mem e hs'
    have h2 : ¬((T.graph.curve e s).2 = 0 ∨ (T.graph.curve e s).2 = 1) := fun h => by
      obtain ⟨i, k, rfl, rfl, j, hj⟩ := T.exists_free_of_height_eq hs' h
      exact hfree _ (T.graph.isFree_openGraph hj) (RibbonSkein.OtherBridge.level_decide k).symm
    rw [not_or] at h2
    exact ⟨hU _ (T.graph.curve_mem e hs'), lt_of_le_of_ne h1.1 (Ne.symm h2.1),
      lt_of_le_of_ne h1.2 h2.2⟩
  plaque_mem c q hq := by
    obtain ⟨q', hq', he, -⟩ := hd.exists_plaque_eq c hq
    have hq'' : q' ∈ Icc (0 : ℝ × ℝ) 1 := RibbonSkein.OtherBridge.unitSquare_eq ▸ hq'
    obtain ⟨η, hη⟩ : ∃ η, T.IsCollarWidth η := T.collar
    have h1 := hη.coupon_mem c hq''
    rw [he]
    exact ⟨hU _ (.inr (mem_iUnion.2 ⟨c, q', hq'', rfl⟩)), hη.1.trans h1.1, by linarith [h1.2, hη.1]⟩
  free_end ρ hρ := by
    obtain ⟨i, k, j, rfl, hj⟩ := T.graph.exists_end_of_isFree hρ
    obtain ⟨top, a, ha, he, hv⟩ := hd.free_end i k j hj
    have hk : ((k : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc k
    refine ⟨top, a, ha, ?_, ?_, ?_⟩
    · exact (congrArg T.graph.strandColour (T.graph.ribbonEquiv.symm_apply_apply
        (Sum.inr i))).trans he.colour_eq
    · refine he.upward_eq.trans ?_
      show (decide (k = 1) == top) = ((decide (k = 1) == true) == top)
      cases decide (k = 1) <;> rfl
    · simp only [Equiv.symm_apply_apply, RibbonGraphB.IsSurfaceVerticalEnd,
        RibbonSkein.OtherBridge.level_decide]
      refine ⟨(hd.strand_eq _ _ hk).trans he.curve_eq, congrArg triple (hv.self_of_nhdsWithin hk),
        ?_⟩
      filter_upwards [he.vertical, hv, self_mem_nhdsWithin] with t h1 h2 ht
      rw [hd.strand_eq (Sum.inr i) t ht]
      exact ⟨h1, congrArg triple (h2.trans (hv.self_of_nhdsWithin hk).symm)⟩

/-- **The ribbon diagram made of the maps that draw a diagram is the diagram.** -/
def surfaceMatch (hA : PointsMatch X A) (hB : PointsMatch Y B) (hU : ∀ z ∈ T.graph.image, z.1 ∈ U) :
    SurfaceMatch T (hd.diagram hA hB hU) where
  ribbon := T.graph.ribbonEquiv
  coupon := Equiv.refl _
  annular_eq := T.graph.annular_openGraph
  colour_eq e := congrArg T.graph.strandColour (T.graph.ribbonEquiv.symm_apply_apply e)
  strand_eq e t ht := by
    show γ (T.graph.ribbonEquiv.symm (T.graph.ribbonEquiv e)) (dirParam true t) = _
    rw [Equiv.symm_apply_apply]
    exact hd.strand_eq e t ht
  framing_pos e t ht := by
    show 0 < det3 _ _ (triple (ν (T.graph.ribbonEquiv.symm (T.graph.ribbonEquiv e))
      (dirParam true t)))
    rw [Equiv.symm_apply_apply]
    exact hd.normal_pos e t ht
  arrow_eq c := RibbonGraph.arrow_labellingEquivColouring (openLabelling T.graph) c
  isSameCoupon := hd.isSameCoupon

end IsSurfaceDrawing

variable [IsOrientedAtlas M]

/-- A strand has a smooth extension with smooth normals of its band on the front side, which near
the free ends are the framing vectors of the boundaries. -/
theorem exists_strand_normal (hA : PointsMatch X A) (hB : PointsMatch Y B) (T : SkeinDiagram X Y)
    (e : T.graph.Strand) : ∃ (γ : ℝ → M × ℝ) (ν : ℝ → (ℝ × ℝ) × ℝ), IsSmoothField γ ν ∧
      (e.isLeft = true → Periodic γ 1 ∧ Periodic ν 1) ∧
      (∀ t ∈ T.graph.domain e, γ t = T.graph.curve e t ∧
        0 < det3 (triple (T.graph.velocity e t)) (triple (T.graph.band e t).2) (triple (ν t))) ∧
      ∀ i k j, e = Sum.inr i → T.graph.endpoint (i, k) = Sum.inr j →
        ∃ top, ∃ a ∈ (if top then B else A).pts, IsEndOver T i k top a ∧
          ∀ᶠ t in 𝓝[Icc 0 1] ((k : ℕ) : ℝ), ν t = (a.1.2, 0) := by
  rcases e with i | i
  · have hγ : ContMDiff 𝓘(ℝ) thickModel ∞ (T.graph.curve (Sum.inl i)) :=
      T.graph.isFramedLinkBand.contMDiff_proj i
    have hγp : Periodic (T.graph.curve (Sum.inl i)) 1 :=
      (T.graph.isFramedLinkBand.periodic i).comp Bundle.TotalSpace.proj
    obtain ⟨w, hw, hwp, hpos⟩ := exists_periodic_normal_field (isSmoothField_velocity hγ)
      (v := fun t => (T.graph.loop i t).2) (T.graph.isFramedLinkBand.smooth i) hγp
      (fun t => by
        have h := Canon.Skein.curveVelocity_add_intCast hγ hγp t 1
        rwa [Int.cast_one] at h)
      ((T.graph.isFramedLinkBand.periodic i).comp fun b => (b.2 : (ℝ × ℝ) × ℝ))
      (T.graph.isFramedLinkBand.independent i)
    exact ⟨_, w, hw, fun _ => ⟨hγp, hwp⟩, fun t ht => ⟨rfl,
      mfderiv_eq_velocity T.graph hγ (fun _ _ => rfl) ht ▸ hpos t⟩, fun i k j h => by simp at h⟩
  obtain ⟨g, hg, hgi⟩ := exists_contMDiff_eqOn_Icc (T.graph.smooth_edge i)
  have hγ : ContMDiff 𝓘(ℝ) thickModel ∞ fun t => (g t).proj :=
    (Bundle.contMDiff_proj (TangentSpace thickModel : M × ℝ → Type _)).comp hg
  have hγi : ∀ t ∈ T.graph.domain (Sum.inr i), (g t).proj = T.graph.curve (Sum.inr i) t :=
    fun t ht => congrArg Bundle.TotalSpace.proj (hgi ht)
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, ((g t).2 : (ℝ × ℝ) × ℝ) = (T.graph.band (Sum.inr i) t).2 :=
    fun t ht => congrArg (fun b : TangentBundle thickModel (M × ℝ) => (b.2 : (ℝ × ℝ) × ℝ)) (hgi ht)
  have hi : ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ) thickModel (fun t => (g t).proj) t (1 : ℝ) : (ℝ × ℝ) × ℝ), (g t).2] :=
    fun t ht => by
      rw [mfderiv_eq_velocity T.graph hγ hγi ht, hv t ht]
      exact T.graph.independent_edge i t ht
  have hw₀ : ∀ k : Fin 2, ∃ w₀ : (ℝ × ℝ) × ℝ,
      0 < det3 (triple (T.graph.velocity (Sum.inr i) ((k : ℕ) : ℝ)))
        (triple (T.graph.band (Sum.inr i) ((k : ℕ) : ℝ)).2) (triple w₀) ∧
      ∀ j, T.graph.endpoint (i, k) = Sum.inr j → ∃ top, ∃ a ∈ (if top then B else A).pts,
        IsEndOver T i k top a ∧ w₀ = (a.1.2, 0) := fun k => by
    have hk : ((k : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := Canon.arcEnd_mem_Icc k
    cases hx : T.graph.endpoint (i, k) with
    | inl x =>
      obtain ⟨w₀, h⟩ := exists_det3_pos (T.graph.independent_edge i _ hk)
      exact ⟨w₀, h, fun j hj => by simp at hj⟩
    | inr j =>
      obtain ⟨top, a, ha, h⟩ := exists_isEndOver hA hB T hx
      exact ⟨(a.1.2, 0), h.framing_pos, fun _ _ => ⟨top, a, ha, h, rfl⟩⟩
  choose w₀ hpos₀ hfree₀ using hw₀
  have hlev : ∀ e, level e = (((if e then 1 else 0 : Fin 2) : ℕ) : ℝ) := fun e => by
    cases e <;> simp [level]
  obtain ⟨w, hw, hpos, hend⟩ := exists_normal_field (isSmoothField_velocity hγ)
    (v := fun t => (g t).2) hg isClosed_Icc hi (fun e => w₀ (if e then 1 else 0)) fun e => by
      have hk : level e ∈ Icc (0 : ℝ) 1 := by cases e <;> simp [level]
      rw [mfderiv_eq_velocity T.graph hγ hγi hk, hv _ hk, hlev]
      exact hpos₀ _
  refine ⟨_, w, hw, fun h => by simp at h, fun t ht => ⟨hγi t ht, ?_⟩, fun i' k j hi' hj => ?_⟩
  · have h := hpos t ht
    rwa [mfderiv_eq_velocity T.graph hγ hγi ht, hv _ ht] at h
  obtain rfl : i = i' := Sum.inr_injective hi'
  obtain ⟨top, a, ha, h, hw₀⟩ := hfree₀ k j hj
  refine ⟨top, a, ha, h, ?_⟩
  have hk := hend (decide (k = 1))
  rw [RibbonSkein.OtherBridge.level_decide] at hk
  filter_upwards [h.vertical, mem_nhdsWithin_of_mem_nhds hk, self_mem_nhdsWithin] with t h1 h2 h3
  rw [h2, ← hw₀, spread_eq]
  · congr 1
    fin_cases k <;> rfl
  · rw [hγi t h3, h1, hγi _ (Canon.arcEnd_mem_Icc k), h.curve_eq]

/-- A diagram with upward coupons has a drawing. -/
theorem exists_isSurfaceDrawing (hA : PointsMatch X A) (hB : PointsMatch Y B)
    {T : SkeinDiagram X Y} (hT : HasUpwardCoupons T) : ∃ γ ν K, IsSurfaceDrawing T A B γ ν K := by
  choose γ ν hν hper hγ hfree using exists_strand_normal hA hB T
  choose K hK hKd hKs using hT
  exact ⟨γ, ν, K, hν, hK, fun i => hper _ rfl, fun e t ht => (hγ e t ht).1,
    fun e t ht => (hγ e t ht).2, fun c q hq => (hKd c q hq).1, fun c q hq => (hKd c q hq).2, hKs,
    fun i k j => hfree _ i k j rfl⟩

/-- **Every diagram of the skein category with upward coupons is a ribbon diagram over the
surface**, between all boundaries that are its families of points. -/
theorem exists_surfaceDiagram (hA : PointsMatch X A) (hB : PointsMatch Y B)
    {T : SkeinDiagram X Y} (hU : ∀ z ∈ T.graph.image, z.1 ∈ U) (hT : HasUpwardCoupons T) :
    ∃ D : SurfaceDiagram U A B, Nonempty (SurfaceMatch T D) := by
  obtain ⟨γ, ν, K, hd⟩ := exists_isSurfaceDrawing hA hB hT
  exact ⟨_, ⟨hd.surfaceMatch hA hB hU⟩⟩

end Published2.Links.SkeinCategory

end
