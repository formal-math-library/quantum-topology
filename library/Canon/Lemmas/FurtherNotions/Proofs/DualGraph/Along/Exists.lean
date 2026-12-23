/-
Ribbon graphs along the dual of a triangulation exist.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Carry
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Centre
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Chart
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Front
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Straight
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.DualGraph.Ribbons

/-!
# Ribbon graphs along the dual of a triangulation exist

In a triangulated bordism whose tetrahedra have smooth centres, the dual graph with coupons that are
upright rectangles at the centres is read in space.  Its ribbons need not run along the dual lines
but after a move inside the tetrahedra they do.

## Main results

* `FurtherNotions.DualGraph.exists_isAlongDual`: every triangulated bordism has a ribbon graph along its
  dual lines and points with all ribbons coloured by `T` and coupons by `α` and `ᾱ`.
* `FurtherNotions.DualGraph.exists_isAlongDual_hasSmoothCoupons`: its legs can continue its coupons
  smoothly.
-/

open Set Function RibbonGraphB BordismB DefectTQFT DefectTQFT.SpecialOrbifoldDatum CategoryTheory
  MonoidalCategory DGGPR FieldTheoryResults.Orbifold FieldTheoryResults.Orbifold.Dual FurtherTheory.Orbifold
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FurtherNotions.DualGraph

/-- The coordinates of a point that is given by its coordinates. -/
theorem coordinates_of_cellPoint_eq {M : Type} [TopologicalSpace M] {T : TriangulationB M}
    {s : T.Simplex 3} {z : ℝ × ℝ × ℝ} (hz : z ∈ closedCell) {y : M} (h : cellPoint T s z = y) :
    y ∈ T.simplex s.1 ∧ (fun j => coordinates T y (s.vertex j)) = bary z := by
  subst h
  have h := cellPoint_mem (T := T) s z
  exact ⟨h, (bary_cellCoord h).symm.trans (congrArg bary (cellCoord_cellPoint s hz))⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} (D : SpecialOrbifoldDatum k θ)
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}

/-- **Every triangulated bordism has a ribbon graph along its dual** whose legs continue its coupons
smoothly. -/
theorem exists_isAlongDual_hasSmoothCoupons (t : BordismTriangulation W τ τ') :
    ∃ (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
      (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      G.diagram.HasSmoothCoupons ∧
      IsAlongDual t G line point ∧ (∀ ρ, G.diagram.colouring.ribbon ρ = D.T) ∧
      ∀ c, Arrow.mk (G.diagram.colouring.coupon c) =
        if t.sign (point c) = 1 then Arrow.mk D.alpha else Arrow.mk D.alphaBar := by
  classical
  -- the legs in a triangulation with smooth centres
  obtain ⟨φ₁, h₁, R, hR, hs⟩ := exists_isMove_smooth t
  let t₁ := moved t h₁
  obtain ⟨r, hr, hr9, hrR⟩ : ∃ r > 0, r < 1 / 9 ∧ 9 / 4 * r < R :=
    ⟨min (1 / 10) (R / 4), by positivity, (min_le_left _ _).trans_lt (by norm_num), by
      linarith [min_le_right (1 / 10) (R / 4)]⟩
  have hr4 : r < 1 / 4 := hr9.trans (by norm_num)
  obtain ⟨P, hP⟩ := exists_isDualGerms t₁
  let Q : ∀ c, CouponSquare (T := t₁.toTriangulation) (orbifoldTet t₁ c) (tetSign t₁ c) := fun c =>
    couponRectangle (tetSign_eq t₁ c) hr hr9 hrR (hs (orbifoldTet t₁ c))
  choose L hL using fun a : Fin (orbifoldSystem t₁).card × Fin 4 =>
    exists_isLeg t₁.isOfClass (Q a.1) (tetSign_eq t₁ a.1) (hP.isGerm a).choose_spec
  have hLi : ∀ c i, IsLeg (Q c) i (P (c, Fin.rev i)) (L (c, Fin.rev i)) := fun c i => by
    simpa using hL (c, i.rev)
  -- the moves that take the dual lines to the legs
  have hH := fun c : Fin (orbifoldSystem t₁).card => exists_isCellMove_dualLine
    (ε := t₁.sign (orbifoldTet t₁ c)) (Q := Q c) t₁.isOfClass hr hr4
    (fun q hq => cellCoord_cellPoint _ (openCell_subset
      (rectangle_mem_openCell hr hr9 (tetSign_eq t₁ c) hq))) rfl
    (P := fun i => P (c, i.rev)) (L := fun i => L (c, i.rev))
    (fun i => by simpa using (hP.isGerm (c, i.rev)).choose_spec) (hLi c)
  choose H hHmove hHQ hHL using hH
  obtain ⟨φ, hφ, hφH⟩ := h₁.exists_cellPoint
    (e := fun s => H ((orbifoldTet t₁).symm s)) fun s => hHmove _
  let T := TriangulationB.ofHomeomorph t.toTriangulation.complex φ
  have hφc : ∀ c, ∀ z ∈ closedCell, cellPoint T (orbifoldTet t₁ c) z =
      cellPoint t₁.toTriangulation (orbifoldTet t₁ c) (H c z) := fun c z hz => by
    have h := hφH (orbifoldTet t₁ c) z hz
    rwa [Equiv.symm_apply_apply] at h
  -- the graph
  let X := dualRibbons D (isDualRibbon_dualStrand hP hL) 0
  obtain ⟨F⟩ := X.exists_reading
  let line : Fin F.cobordismGraph.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2 :=
    (orbifoldSystem t₁).arcEquiv.symm.trans (Equiv.ofBijective _ (bijective_arcFace t₁))
  let point : Fin F.cobordismGraph.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3 :=
    orbifoldTet t₁
  refine ⟨F.cobordismGraph, line, point, hasSmoothCoupons_dualRibbons D hP hL 0 F,
    ⟨φ, r, hφ.1, hφ.2, ⟨hr, hr4⟩, fun c top => ⟨?_, fun b hb => ?_⟩, fun h c q hq => ?_,
      fun h ρ u hu hcube => ?_⟩, fun ρ => rfl, fun c => ?_⟩
  · rw [List.filter_eq_self.2 fun _ _ => by simp]
    exact map_legs t₁ c top
  · obtain ⟨i, rfl⟩ := (orbifoldSystem t₁).mem_legs_iff.1 hb
    show (((!top) == true) == (!top)) = true
    cases top <;> rfl
  · have hz : rectangle r (tetSign t₁ c) q ∈ closedCell := openCell_subset
      (rectangle_mem_openCell hr hr9 (tetSign_eq t₁ c) (unitSquare_subset_wideSquare hq))
    obtain ⟨h1, h2⟩ := coordinates_of_cellPoint_eq hz ((hφc c _ hz).trans
      ((congrArg (cellPoint t₁.toTriangulation (orbifoldTet t₁ c)) (hHQ c q hq)).trans
        (chart_plaque F h c hq).symm))
    exact ⟨h1, (congrArg (inCube _) h2).trans (inCube_rectangle _ r q)⟩
  · -- a point of a ribbon
    obtain ⟨a, v, hv, ha, hau⟩ := exists_arcParam t₁ ((orbifoldSystem t₁).arcEquiv.symm ρ) hu
    have hLa : dualStrand t₁ L ((orbifoldSystem t₁).arcEquiv.symm ρ) u = L a v := by
      rw [← ha, ← hau, dualStrand_arcParam hP hL a hv]
    have hX : X.strand ρ u = (L a v).1 := congrArg Bundle.TotalSpace.proj hLa
    have hx := (chart_strand F h ρ hu hcube).1
    obtain ⟨x, hx01, hxL, hxd⟩ := hHL a.1 a.2.rev v hv
    rw [Fin.rev_rev] at hxL
    set s := orbifoldTet t₁ a.1
    set z := dualLine (t₁.sign s) r a.2.rev x
    have hz : z ∈ closedCell := dualLine_mem_closedCell _ hr hr4 _ hx01
    have hy : cellPoint t₁.toTriangulation s (H a.1 z) = (L a v).1 :=
      (congrArg (cellPoint t₁.toTriangulation s) hxL).trans
        (cellPoint_cellCoord (leg_mem_simplex hP hL a hv))
    obtain ⟨h1, h2⟩ := coordinates_of_cellPoint_eq hz
      ((hφc a.1 z hz).trans (hy.trans (hX.symm.trans hx.symm)))
    refine ⟨s, a.2.rev, ?_, h1, ⟨1 - 4 * x, ⟨by linarith [hx01.2], by linarith [hx01.1]⟩,
      (congrArg (inCube _) h2).trans (inCube_ofCube _ _)⟩, fun hpos => ?_⟩
    · show arcFace t₁ a = arcFace t₁ ((orbifoldSystem t₁).arcEquiv.symm ρ).1
      rw [← ha, arcFace_arcOf]
    have hz' : z ∈ openCell := fun j => congrFun h2 j ▸ hpos j
    have hHz := (hHmove a.1).mem_openCell hz'
    have hv1 : v < 1 := hv.2.lt_of_ne fun h => by
      subst h
      refine facePoint_notMem_cellInterior s s a.2.rev ?_
      rw [← leg_one_proj hP hL a, ← hy]
      exact cellPoint_mem_cellInterior _ hHz
    obtain ⟨w, hw, hd⟩ := hxd hv1
    obtain ⟨d1, d2⟩ := fderiv_coordinates_strand F hφ.1 h s ρ hu hcube fun j => hx ▸ hpos j
    have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (X.strand ρ) (Icc 0 1) u (1 : ℝ) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
          legRate t₁ a • ((germVelocity (L a) 1 v).2 : EuclideanSpace ℝ (Fin (2 + 1))) := by
      rw [← mfderivWithin_dualStrand hP hL a hv, ha, hau]
      rfl
    have key := isInFront_moved t₁.isOfClass hφ.1 s (hφc a.1) hz' hHz hw hd hy
      (v := (germVelocity (L a) 1 v).2) (n := (L a v).2) (legRate_ne_zero t₁ a)
      ((hL a).falls v hv) ((hL a).sheets v hv)
    refine (iff_of_eq (congrArg₂ (IsInFront a.2.rev) (d1.trans ?_) (d2.trans ?_))).2 key
    · exact congrArg (fun p => rate (cellVelocity T s p))
        (Bundle.TotalSpace.ext hX (heq_of_eq hvel))
    · exact congrArg (fun p => rate (cellVelocity T s p)) hLa
  · refine (mk_coupon_dualRibbons D (isDualRibbon_dualStrand hP hL) 0 c).trans ?_
    show Arrow.mk (datumCoupon D (t₁.sign (orbifoldTet t₁ c) == -1) 0) =
      if t₁.sign (orbifoldTet t₁ c) = 1 then _ else _
    rcases Int.units_eq_one_or (t₁.sign (orbifoldTet t₁ c)) with h | h <;> rw [h] <;>
      simp [datumCoupon, couponLabel, orientedCoupon, weightedCoupon, lowRow, highRow,
        reversedExponent, Row.single_zero, rowWeight_zero]

/-- **Every triangulated bordism has a ribbon graph along its dual.** -/
theorem exists_isAlongDual (t : BordismTriangulation W τ τ') :
    ∃ (G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W)
      (line : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
      (point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual t G line point ∧ (∀ ρ, G.diagram.colouring.ribbon ρ = D.T) ∧
      ∀ c, Arrow.mk (G.diagram.colouring.coupon c) =
        if t.sign (point c) = 1 then Arrow.mk D.alpha else Arrow.mk D.alphaBar :=
  let ⟨G, line, point, _, h⟩ := exists_isAlongDual_hasSmoothCoupons D t
  ⟨G, line, point, h⟩

end FurtherNotions.DualGraph

end
