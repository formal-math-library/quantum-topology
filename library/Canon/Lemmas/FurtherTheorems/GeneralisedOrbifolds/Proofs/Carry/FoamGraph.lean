/-
Graphs in a bordism drawn along the dual of a triangulation by graphical calculus.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CalculusValue
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.CouponColumns
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.FoamReading
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.FrameExists
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.PartValue

/-!
# Graphs drawn along the dual of a triangulation

Every graph in a triangulated bordism with ends at barycentres is equal, by graphical calculus, to
one drawn along the dual of the triangulation, with at most one ribbon along every line and one
coupon at every point.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_foamGraph`.
-/

open BordismB CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR DGGPR.Spanning
  MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}

/-- A ribbon along the dual of a triangulation has a base on a coupon, when there is a coupon at
every point. -/
theorem exists_mem_legs {G : CobordismGraph (S := S) (S' := S') W}
    {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
    (hline : Function.Injective line)
    {point : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}
    (h : IsAlongDual t G line point) (r : Fin G.diagram.graph.ribbons) :
    ∃ e c top, (r, e) ∈ G.diagram.graph.legs c top := by
  obtain ⟨φ, _, -, -, -, hlegs, -, hstrand⟩ := h
  have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc : G.diagram.strand r (1 / 2) ∈ openCube :=
    G.diagram.strand_mem_openCube r _ hI fun e _ h => by cases e <;> norm_num [level] at h
  obtain ⟨s, i, hi, -⟩ := hstrand
    ⟨_, G.support_subset_nhd ⟨G.diagram.strand_mem_support r hI, hc⟩⟩ r _ hI hc
  obtain ⟨c, rfl⟩ := point.surjective s
  obtain ⟨top, htop⟩ : ∃ top, i ∈ legFaces (t.sign (point c)) top := by
    rcases Int.units_eq_one_or (t.sign (point c)) with h | h <;> rw [h] <;> fin_cases i <;>
      simp [legFaces]
  obtain ⟨b, hb, hbr⟩ := List.mem_map.1 ((hlegs c top).1.symm ▸ List.mem_filter.2
    ⟨List.mem_map.2 ⟨i, htop, hi⟩, decide_eq_true (mem_range_self r)⟩ :
      line r ∈ (G.diagram.graph.legs c top).map fun b => line b.1)
  exact ⟨b.2, c, top, hline hbr ▸ hb⟩

variable {C₀ : Type u'} [Category.{v'} C₀] [MonoidalCategory C₀] [RightRigidCategory C₀]
  {M : Set (MarkedPoint C₀ S.surface)} {hM : M.Finite} {hMi : InjOn MarkedPoint.pt M}
  {M' : Set (MarkedPoint C₀ S'.surface)} {hM' : M'.Finite} {hMi' : InjOn MarkedPoint.pt M'}
  {R₀ : CobordismGraph (S := (⟨S.toExtendedSurface, M, hM, hMi⟩ : DecoratedSurface C₀))
    (S' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) W}

/-- **A part of a graph along the dual of a triangulation** is along this dual. -/
theorem isAlongDual_of_isPart {line : Fin R₀.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
    (hline : Function.Bijective line)
    {point : Fin R₀.diagram.graph.coupons → t.toTriangulation.Simplex 3}
    (h : IsAlongDual (R := ⟨S.toExtendedSurface, M, hM, hMi⟩)
      (R' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) t R₀ line point)
    {G : CobordismGraph (S := S) (S' := S') W} (hG : G.nhd = R₀.nhd)
    (hG' : ∀ h h₀, G.chart h = R₀.chart h₀)
    {r : Fin G.diagram.graph.ribbons → Fin R₀.diagram.graph.ribbons}
    {q : Fin G.diagram.graph.coupons ≃ Fin R₀.diagram.graph.coupons}
    (hrq : IsPart R₀.diagram G.diagram r q) : IsAlongDual t G (line ∘ r) (point ∘ q) := by
  classical
  obtain ⟨φ, ρ, hT, hφ, hρ, hlegs, hplaque, hstrand⟩ := h
  refine ⟨φ, ρ, hT, hφ, hρ, fun c top => ⟨?_, fun b hb => ?_⟩, fun h c p hp => ?_,
    fun h l u hu hc => ?_⟩
  · have h₁ := (hlegs (q c) top).1.trans
      (List.filter_eq_self.2 fun F _ => decide_eq_true (hline.2 F))
    have h₂ : (G.diagram.graph.legs c top).map (fun b => (line ∘ r) b.1) =
        ((G.diagram.graph.legs c top).map (Prod.map r id)).map fun b => line b.1 := by
      rw [List.map_map]
      rfl
    rw [h₂, hrq.legs, Function.comp_apply, ← h₁, List.filter_map]
    refine congrArg _ (List.filter_congr fun b _ => decide_eq_decide.2 ?_)
    rw [range_comp]
    exact hline.1.mem_set_image.symm
  · have hb' : (r b.1, b.2) ∈ R₀.diagram.graph.legs (q c) top :=
      (List.mem_filter.1 (hrq.legs c top ▸ List.mem_map.2 ⟨b, hb, rfl⟩)).1
    have := (hlegs (q c) top).2 _ hb'
    rwa [upward, hrq.dir]
  · have e : G.chart h = R₀.chart (hG ▸ h) := hG' _ _
    simpa only [Function.comp_apply, hrq.plaque, e] using hplaque (hG ▸ h) (q c) p hp
  · have e : G.chart h = R₀.chart (hG ▸ h) := hG' _ _
    rw [hrq.strand] at hc
    simpa only [Function.comp_apply, hrq.strand, hrq.framing, e] using
      hstrand (hG ▸ h) (r l) u hu hc

variable {k : Type*} [CommRing k] [BraidedCategory C] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C}

/-- **Graphical calculus moves every graph onto the dual of a triangulation.**  Let the ends of a
graph in a bordism be barycentres of triangles, and let `R₀` be a graph along the dual of a
triangulation, with all lines and points, that ends there too.  Then the graph is equal by graphical
calculus to one along this dual. -/
theorem exists_foamGraph (line : Fin R₀.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (point : Fin R₀.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3)
    (h : IsAlongDual (R := ⟨S.toExtendedSurface, M, hM, hMi⟩)
      (R' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) t R₀ line point)
    (hS : ∀ p ∈ S.marks, ∃ p₀ ∈ M, ∃ Y, p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩)
    (hS' : ∀ p ∈ S'.marks, ∃ p₀ ∈ M', ∃ Y,
      p = ⟨p₀.pt, p₀.positive, p₀.vec, p₀.vec_ne_zero, Y⟩)
    (hin : ∀ p ∈ S.marks, ∃ s, p.pt = triangleLine (T := τ.toTriangulation) s 0)
    (hout : ∀ p ∈ S'.marks, ∃ s, p.pt = triangleLine (T := τ'.toTriangulation) s 0)
    (T : CobordismGraph (S := S) (S' := S') W) (n : ℤ) :
    ∃ (G : CobordismGraph (S := S) (S' := S') W)
      (line' : Fin G.diagram.graph.ribbons ↪ t.toTriangulation.Simplex 2)
      (point' : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
      IsAlongDual t G line' point' ∧ IsEqualInCalculus k θ ⟨W, T, n⟩ ⟨W, G, n⟩ := by
  have hbase := exists_mem_legs (S := ⟨S.toExtendedSurface, M, hM, hMi⟩)
    (S' := ⟨S'.toExtendedSurface, M', hM', hMi'⟩) line.injective h
  have hend := fun top a ha => exists_endTube R₀ top (a := a) ha
  obtain ⟨K⟩ := nonempty_couponColumns (D := R₀.diagram) (R₀.isOpen_nhd.inter isOpen_openCube)
    inter_subset_right fun c q hq => by
      have hc := R₀.diagram.plaque_mem_openCube c q hq
      exact ⟨R₀.support_subset_nhd ⟨R₀.diagram.plaque_mem_support c hq, hc⟩, hc⟩
  obtain ⟨F⟩ := nonempty_graphFrame hbase R₀.isOpen_nhd R₀.support_subset_nhd hend K
  obtain ⟨T', hT', hnhd, hchart, hsupp, hpts⟩ := exists_foamReading h F.isOpen_V
    (fun x hx => (F.V_subset hx).1) (fun x hx => (F.V_subset hx).2) F.support_subset F.V_end hS hS'
    hin hout T
  obtain ⟨F', hF'⟩ : ∃ F' : GraphFrame R₀.diagram
      (drawingSpace (⟨W, T', n⟩ : DecoratedCobordism S S')), F'.V = F.V := by
    rw [drawingSpace, hnhd]
    exact ⟨F, rfl⟩
  obtain ⟨D, r, q, hD, hpart, hval⟩ := F'.exists_isPart
    (isLocalFunction_calculusClass (k := k) (θ := θ)) hbase (hF' ▸ hsupp) hpts
  exact ⟨T'.redraw D hD, ⟨line ∘ r, line.injective.comp hpart.injective⟩, q.trans point,
    isAlongDual_of_isPart (G := T'.redraw D hD) line.bijective h hnhd hchart hpart, .refl _,
    (Submodule.Quotient.eq _).1 ((calculusClass_congr (hT' n)).trans hval)⟩

end FurtherTheorems.GeneralisedOrbifolds

end
