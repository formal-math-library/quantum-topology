/-
The ribbons of a graph along the dual of a triangulation as ribbons of a dual graph.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Place
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Square
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Exists

/-!
# Ribbons along dual lines can be ribbons of a dual graph

The ribbons and coupons of a graph along the dual of a triangulation satisfy in the bordism the
conditions on ribbons and coupons from which dual graphs are built.  So they can be joined by
further ribbons along the missing lines.

## Main results

* `FurtherNotions.DualGraph.IsDrawn.exists_couponSquares`: the coupons extend to squares from which
  lines can start.
* `FurtherNotions.DualGraph.IsDrawn.isDualRibbon`: a ribbon can be one of the graph.
* `FurtherNotions.DualGraph.IsDrawn.isDualCurve`: its points satisfy the conditions of a dual graph.
-/

open BordismB CategoryTheory Filter RibbonGraphB Set DefectTQFT FieldTheoryResults.Orbifold
  FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.DualGraph

section Point

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

/-- The conditions of a dual graph do not depend on the speed. -/
theorem isDualPoint_smul {f : t.toTriangulation.Simplex 2} {x : W.carrier}
    {v n : TangentSpace (𝓡∂ (2 + 1)) x} {A : Set W.carrier}
    {K : t.toTriangulation.Simplex 3 → Set W.carrier} (h : IsDualPoint t f x v n A K) {k : ℝ}
    (hk : 0 < k) : IsDualPoint t f x (k • v) n A K := by
  refine ⟨h.1, h.2.1, fun s i hi hx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2.2 s i hi hx
  have hv : ∀ j, tetraDeriv t s x (k • v) j = k * tetraDeriv t s x v j := fun j => by
    rw [tetraDeriv, map_smul]
    rfl
  refine ⟨h1, ⟨h2.1, h2.2.1, ?_⟩, h3, fun hpos => ?_⟩
  · rw [hv, mul_left_comm]
    exact mul_pos hk h2.2.2
  · obtain ⟨h5, h6⟩ := h4 hpos
    have hdet : ∀ (a b c : ℝ × ℝ × ℝ) (e : ℝ), 0 < e * det3 a b c →
        0 < e * det3 (k * a.1, k * a.2.1, k * a.2.2) b c := fun a b c e he => by
      have : e * det3 (k * a.1, k * a.2.1, k * a.2.2) b c = k * (e * det3 a b c) := by
        simp only [det3]
        ring
      rw [this]
      exact mul_pos hk he
    simp only [hv]
    exact ⟨hdet _ _ _ _ h5, fun hc => hdet _ _ _ _ (h6 hc)⟩

end Point

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {t : BordismTriangulation W τ τ'} {G : DGGPR.CobordismGraph (S := R) (S' := R') W}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3} {r : ℝ}
  {h : G.nhd.Nonempty} {ρ : Fin G.diagram.graph.ribbons} {θ : ℝ → ℝ}
  {A : ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier}
  {Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k)}

variable (h) in
/-- **The coupons extend to squares from which lines can start.** -/
theorem IsDrawn.exists_couponSquares (hG : IsDrawn t G line point r) :
    ∃ Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k),
      ∀ c k, point c = orbifoldTet t k →
        EqOn (Q k).square (fun q => G.chart h (G.diagram.plaque c q)) unitSquare := by
  have key : ∀ k, ∃ Q : CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k),
      ∀ c, point c = orbifoldTet t k →
        EqOn Q.square (fun q => G.chart h (G.diagram.plaque c q)) unitSquare := fun k => by
    obtain ⟨c, hc⟩ := point.surjective (orbifoldTet t k)
    obtain ⟨Q, -, hQ⟩ := exists_couponSquare_of_rectangle t.isOfClass (s := orbifoldTet t k)
      (tetSign_eq t k) hG.size.1 hG.size.2 (g := fun q => G.chart h (G.diagram.plaque c q))
      (G.isOpen_nhd.preimage (G.diagram.plaque_contDiff c).continuous)
      (fun q hq => plaque_mem_nhd G c hq) ((G.contMDiffOn_chart h).comp
        (G.diagram.plaque_contDiff c).contMDiff.contMDiffOn fun q hq => hq) fun q hq => by
      obtain ⟨h1, h2⟩ := hG.coupon h c q hq
      rw [hc] at h1 h2
      rw [tetraCoord_eq h1, ← inCube_rectangle] at h2
      have h3 := congrArg (ofCube (t.sign (orbifoldTet t k))) h2
      rw [ofCube_inCube, ofCube_inCube] at h3
      exact ⟨h1, h3⟩
    refine ⟨Q, fun c' hc' => ?_⟩
    obtain rfl := point.injective (hc'.trans hc.symm)
    exact hQ
  choose Q hQ using key
  exact ⟨Q, fun c k => hQ k c⟩

/-- The points of the curve at free ends are no points of the graph inside the bordism. -/
theorem ne_level_of_eq_chart (hA : G.IsUprightCurve h ρ θ A) {u : ℝ} {z : ℝ × ℝ × ℝ}
    (hz : z ∈ G.nhd) (hu : (A u).1 = G.chart h z) (e : Bool)
    (he : G.diagram.graph.IsFree (ρ, e)) : u ≠ level (e == G.diagram.graph.dir ρ) := by
  rintro rfl
  rcases hA.free e he with ⟨p, -, hp, -⟩ | ⟨p, -, hp, -⟩
  · exact G.chart_ne_inEnd h hz p.pt (hu.symm.trans hp)
  · exact G.chart_ne_outEnd h hz p.pt (hu.symm.trans hp)

/-- The place at which a line is attached to a coupon. -/
theorem IsDrawn.eq_legPlace (hG : IsDrawn t G line point r) (h : G.nhd.Nonempty)
    {c : Fin G.diagram.graph.coupons} {e top : Bool} {i : Fin 4} (hi : (point c).face i = line ρ)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hleg : G.diagram.strand ρ (level e) = G.diagram.plaque c (x, level top)) :
    x = legPlace i := by
  have hq : (x, level top) ∈ unitSquare := ⟨hx, level_mem_Icc top⟩
  have he : level e ∈ Icc (0 : ℝ) 1 := level_mem_Icc e
  have hc : G.diagram.strand ρ (level e) ∈ openCube := hleg ▸ G.diagram.plaque_mem_openCube c _ hq
  obtain ⟨h1, h2⟩ := hG.coupon h c _ hq
  have hs : G.chart h (G.diagram.strand ρ (level e)) ∈ t.toTriangulation.simplex (point c).1 :=
    hleg ▸ h1
  obtain ⟨h3, h4⟩ := hG.eq_foot h hi he hc hs rfl hq (by rw [hleg]) (by rw [hleg])
  have h5 := (hG.isOnLeg h hi he hc hs).eq
  have h6 := rectangle_legStart (t.sign (point c)) hG.size.1 i (t := 0) (by norm_num)
  rw [add_zero, mul_one] at h6
  rw [h3, h4, ← h6] at h5
  rw [h5, inCube_rectangle] at h2
  have h7 := congrArg Prod.fst h2
  have h8 := hG.size.1
  simp only [legStart] at h7
  have h9 := mul_left_cancel₀ (by positivity) h7
  linarith

variable (hG : IsDrawn t G line point r) (hA : G.IsUprightCurve h ρ θ A)
  (hQ : ∀ c k, point c = orbifoldTet t k →
    EqOn (Q k).square (fun q => G.chart h (G.diagram.plaque c q)) unitSquare)

include hG in
/-- The direction in which the leg of a line leaves its coupon. -/
theorem IsDrawn.outgoing_eq {c : Fin G.diagram.graph.coupons} {e top : Bool}
    (hb : (ρ, e) ∈ G.diagram.graph.legs c top) {a : Fin (orbifoldSystem t).card × Fin 4}
    (hc : point c = orbifoldTet t a.1) (ha : arcFace t a = line ρ) :
    (orbifoldSystem t).outgoing a = top ∧ (e == G.diagram.graph.dir ρ) = !top := by
  have h1 := hG.outward_eq hb (i := a.2.rev) (hc ▸ ha)
  have h2 := (hG.legs c top).2 _ hb
  have h3 := tetSign_mul_pow t a
  rw [tetSign, ← hc] at h3
  rw [h3] at h1
  rw [upward] at h2
  revert h1 h2
  generalize (orbifoldSystem t).outgoing a = o
  generalize G.diagram.graph.dir ρ = d
  cases o <;> cases d <;> cases e <;> cases top <;> norm_num [outward]

include hG hA hQ

/-- **A ribbon along a dual line can be a ribbon of a dual graph.** -/
theorem IsDrawn.isDualRibbon (hR : ∀ p ∈ R.marks, ∃ F X, p = dualPuncture τ F X)
    (hR' : ∀ p ∈ R'.marks, ∃ F X, p = dualPuncture τ' F X) {a : (orbifoldSystem t).Arc}
    (ha : arcFace t a.1 = line ρ) : IsDualRibbon Q a A where
  smooth := hA.smooth
  independent := hA.independent
  injOn := hA.injOn
  place u hu := ha ▸ hG.isInPlace hA hu
  coupon k u hu q hq hk := by
    obtain ⟨c, hc⟩ := point.surjective (orbifoldTet t k)
    have h1 : (A u).1 = G.chart h (G.diagram.plaque c q) := hk.trans (hQ c k hc hq)
    obtain ⟨hv, hAu, -⟩ := hA.inside u hu (ne_level_of_eq_chart hA (plaque_mem_nhd G c hq) h1)
    obtain ⟨e, top, hb, he, ht⟩ := G.diagram.strand_plaque ρ c (θ u) q hv.1 hq
      (G.injOn_chart h (strand_mem_nhd G ρ hv.1 hv.2) (plaque_mem_nhd G c hq)
        ((congrArg Bundle.TotalSpace.proj hAu).symm.trans h1))
    obtain ⟨i, -, hi⟩ := hG.exists_face hb
    have hface : arcFace t (k, i.rev) = line ρ := by
      rw [arcFace, Fin.rev_rev, ← hc]
      exact hi
    obtain ⟨ho, hd⟩ := hG.outgoing_eq hb (a := (k, i.rev)) hc hface
    refine ⟨i.rev, ?_, ?_, ho ▸ ht⟩
    · have h2 := (arcOf_eq_of_arcFace_eq t (hface.trans ha.symm)).1
      rwa [(orbifoldSystem t).arcOf_of_isArc a.2] at h2
    · rw [ho, ← hd]
      refine hA.injOn hu (level_mem_Icc _) (congrArg Bundle.TotalSpace.proj ?_)
      rw [(hA.inside_attached fun hf => hf.2 _ _ hb).2.1, hAu, he]
  attached b hb := by
    have hface : arcFace t b = line ρ := by rw [← arcFace_arcOf, hb, ha]
    obtain ⟨c, hc⟩ := point.surjective (orbifoldTet t b.1)
    have hi : (point c).face b.2.rev = line ρ := by
      rw [hc]
      exact hface
    obtain ⟨e, top, hl, -⟩ := hG.exists_end hi
    rw [Equiv.symm_apply_apply] at hl
    obtain ⟨x, hx, hleg⟩ := G.diagram.exists_isLegAt hl
    have hx' := Ioo_subset_Icc_self hx
    obtain ⟨ho, hd⟩ := hG.outgoing_eq hl hc hface
    have h1 := hA.isAttached hl hx' hleg (hQ c b.1 hc)
      (mdifferentiableAt_square _ (unitSquare_subset_wideSquare ⟨hx', level_mem_Icc top⟩))
    rwa [hd, ← ho, hG.eq_legPlace h hi hx' hleg.1] at h1
  free b hb hm := hG.runsInto hA hR hR' (by rw [← arcFace_arcOf, hb, ha]) hm

/-- **The points of a ribbon along a dual line satisfy the conditions of a dual graph.** -/
theorem IsDrawn.isDualCurve : IsDualCurve Q (line ρ) A := by
  intro u hu hint
  obtain ⟨hv, hAu, k, hk, hvel⟩ := hA.inside u hu fun e he hl => by
    have hb : (A u).1 ∈ range W.boundaryMap := by
      rw [hl]
      rcases hA.free e he with ⟨p, -, hp, -⟩ | ⟨p, -, hp, -⟩
      · exact ⟨Sum.inl p.pt, hp.symm⟩
      · exact ⟨Sum.inr p.pt, hp.symm⟩
    rw [W.range_boundaryMap] at hb
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint hb
  have key : ∀ (p : TangentBundle (𝓡∂ (2 + 1)) W.carrier) (v : EuclideanSpace ℝ (Fin (2 + 1))),
      p = G.framedRibbon h ρ (θ u) → v = (k * outward (G.diagram.graph.dir ρ)) •
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h) (G.diagram.strand ρ (θ u))
          (deriv (G.diagram.strand ρ) (θ u)) : EuclideanSpace ℝ (Fin (2 + 1))) →
      IsDualPoint t (line ρ) p.1 v p.2
        ((fun w => (A w).1) '' {w | w ∈ Icc 0 1 ∧ (A w).1 ∈ (𝓡∂ (2 + 1)).interior W.carrier})
        (couponPoints Q) := by
    rintro _ _ rfl rfl
    rw [mul_smul]
    refine isDualPoint_mono (isDualPoint_smul (hG.isDualPoint h ρ hv.1 hv.2) hk) ?_ ?_
    · rintro _ ⟨_, ⟨⟨w, hw, rfl⟩, hwc⟩, rfl⟩
      obtain ⟨w', hw', hfree, rfl⟩ := hA.surjective w ⟨hw, hwc⟩
      have h1 := congrArg Bundle.TotalSpace.proj (hA.inside w' hw' hfree).2.1
      have hz := strand_mem_nhd G ρ hw hwc
      have hint : (𝓡∂ (2 + 1)).IsInteriorPoint (G.chart h (G.diagram.strand ρ (θ w'))) :=
        MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv (G.mdifferentiableAt_chart h hz)
          (G.bijective_mfderiv_chart h hz).surjective BoundarylessManifold.isInteriorPoint
      exact ⟨w', ⟨hw', h1 ▸ hint⟩, h1⟩
    · rintro _ _ ⟨k, rfl, q, hq, rfl⟩
      obtain ⟨c, hc⟩ := point.surjective (orbifoldTet t k)
      exact ⟨c, hc, _, mem_image_of_mem _ hq, (hQ c k hc hq).symm⟩
  exact key _ _ hAu hvel

omit hA hQ in
variable (h) in
/-- **The ribbons along dual lines are some of the ribbons of a dual graph**: along the other lines
there are curves that complete them. -/
theorem IsDrawn.exists_dualRibbons (hR : ∀ p ∈ R.marks, ∃ F X, p = dualPuncture τ F X)
    (hR' : ∀ p ∈ R'.marks, ∃ F X, p = dualPuncture τ' F X) :
    ∃ (Q : ∀ k, CouponSquare (T := t.toTriangulation) (orbifoldTet t k) (tetSign t k))
      (A : (orbifoldSystem t).Arc → ℝ → TangentBundle (𝓡∂ (2 + 1)) W.carrier),
      (∀ c k, point c = orbifoldTet t k →
        EqOn (Q k).square (fun q => G.chart h (G.diagram.plaque c q)) unitSquare) ∧
      (∀ a, IsDualRibbon Q a (A a)) ∧ (∀ a, IsDualCurve Q (arcFace t a.1) (A a)) ∧
      ∀ ρ a, arcFace t a.1 = line ρ → ∃ θ, G.IsUprightCurve h ρ θ (A a) := by
  obtain ⟨Q, hQ⟩ := hG.exists_couponSquares h
  obtain ⟨P, hP⟩ := exists_isDualGerms t
  choose L hL using fun a : Fin (orbifoldSystem t).card × Fin 4 =>
    exists_isLeg t.isOfClass (Q a.1) (tetSign_eq t a.1) (hP.isGerm a).choose_spec
  have key : ∀ a : (orbifoldSystem t).Arc, ∃ B, IsDualRibbon Q a B ∧
      IsDualCurve Q (arcFace t a.1) B ∧
      ∀ ρ, arcFace t a.1 = line ρ → ∃ θ, G.IsUprightCurve h ρ θ B := fun a => by
    by_cases ha : ∃ ρ, arcFace t a.1 = line ρ
    · obtain ⟨ρ, ha⟩ := ha
      obtain ⟨θ, B, hB⟩ := DGGPR.CobordismGraph.exists_isUprightCurve h (hG.annular_eq_false ρ)
      refine ⟨B, hG.isDualRibbon hB hQ hR hR' ha, ha ▸ hG.isDualCurve hB hQ, fun ρ' h' => ?_⟩
      obtain rfl := hG.injective (ha.symm.trans h')
      exact ⟨θ, hB⟩
    · exact ⟨_, isDualRibbon_dualStrand hP hL a, isDualCurve_dualStrand hP hL a,
        fun ρ h' => absurd ⟨ρ, h'⟩ ha⟩
  choose A hA hd hc using key
  exact ⟨Q, A, hQ, hA, hd, fun ρ a => hc a ρ⟩

end FurtherNotions.DualGraph

end
