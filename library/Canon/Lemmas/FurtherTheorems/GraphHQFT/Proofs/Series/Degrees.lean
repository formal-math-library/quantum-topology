/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.OuterMiddles
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Insertion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Tube

/-!
# The degrees of the sides of an inserted collar

Three annuli on the boundary of a region take the place of one, and a collar is inserted there.  On
its ends the labels of the sides of the triangles have the degrees that they have in the region.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.tubeDeg`: the degrees of the collar.

## Main results

* `FurtherTheorems.GraphHQFT.Region.Part.isSideDegree`: sides of triangles of a part keep their
  degrees.
* `FurtherTheorems.GraphHQFT.Region.Insertion.Filling.tubeDeg_new`, `tubeDeg_old`: the degrees on the
  ends of the collar.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.tubeDeg_nearCell`, `tubeDeg_changed`, `tubeDeg_bottom`:
  the degrees at an erased coupon.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT
  DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
  FieldTheoryResults.PinchCollar
open FieldTheoryResults.CutExterior (wholeSegment)
open FieldTheoryResults.Orbifold (faceMapping)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The degree of a side of a face in a glued system is that of the way along it. -/
theorem exists_colourDeg_eq_deg {W : Type} [TopologicalSpace W] {B : Set W} {T : TetraSystem W B}
    (hT : T.IsGlued) {G : Type w'} [Group G] (ρ : PathDegree W G) (a : Fin T.card × Fin 4)
    (m : Fin 3) : ∃ (y z : W) (p : Path y z),
      (∀ s, p s = faceMapping T a (edgeCurve (m.succAbove 1) (m.succAbove 0) s)) ∧
        colourDeg ρ T (faceMapping T a (sideMiddlePoint m)) = ρ.deg p := by
  refine ⟨_, _, T.edge a.1 (a.2.succAbove (m.succAbove 1)) (a.2.succAbove (m.succAbove 0)),
    fun s => ?_, ?_⟩
  · rw [edge_apply, ← map_edgeCurve]
    rfl
  · rw [← edgeCentre_succAbove, colourDeg_edgeCentre _ _ hT (Fin.strictMono_succAbove a.2
      (Fin.strictMono_succAbove m (by decide)))]

/-- **The edge at the bottom of the collar** has degree one, if the sides from the bottom to the
left end of the slit have one degree on both ends. -/
theorem colourDeg_bottom {G : Type w'} [Group G] (ρ : PathDegree slotPattern.Space G) {e : Bool}
    (he : colourDeg ρ (slotPattern.collarSystem id) (slotFace true e 2 (sideMiddlePoint 2)) =
      colourDeg ρ (slotPattern.collarSystem id) (slotFace false e 2 (sideMiddlePoint 2))) :
    colourDeg ρ (slotPattern.collarSystem id)
      ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1 := by
  have h₀ : ∀ o, slotFace o e 2 (sideMiddlePoint 2) = slotFace o e 0 (sideMiddlePoint 2) :=
    fun o => slotFace_eq_iff.2 ⟨ring_eq_ring_iff_weight.2
      ⟨by simp [ringWeight, sideMiddlePoint_apply], by decide⟩, .inl rfl, .inl rfl⟩
  have h₁ : stdSimplex.map (Fin.succAbove 2) stdSimplex.barycenter = sideMiddlePoint 2 :=
    (congrArg (stdSimplex.map · _) (by ext i; fin_cases i <;> rfl)).trans (edgeMiddle_succAbove 2)
  have h₂ := ((wholeSegment Nat.one_pos).colourDeg_edgePoint [] ρ (⟨0, Nat.one_pos⟩, false, e)).1
  rw [← ((wholeSegment Nat.one_pos).outer_halfSide [] (⟨0, Nat.one_pos⟩, false, e)).2.1, h₁,
    Segment.innerSide, h₁] at h₂
  rw [h₀, h₀] at he
  exact mul_eq_left.1 (h₂.symm.trans he)

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace Part

variable {Q P : Region X x} (p : Q.Part P φ) (hQ : Q.IsRegular) {i : Q.Index} {m : Fin 3} {a : G}
  (ha : Q.IsSideDegree φ i m a)

include hQ ha

/-- The degree of a side of a triangle of a part is that of the way along it in the region. -/
theorem deg_eq_of_isSideDegree (T : P.System φ) (hT : ∀ z, T.gauge z = 1) {y z : T.Space}
    (q : Path y z) (hq : ∀ s, T.place (q s) =
      p.map (Q.face i (edgeCurve (m.succAbove 1) (m.succAbove 0) s))) : T.degree.deg q = a := by
  obtain ⟨S, -⟩ := hQ.exists_system φ
  obtain ⟨b, c, r, hr, h⟩ := (p.pull S T hT).colourDeg_eq_deg hQ.isProper i m
  obtain ⟨z, hz⟩ := S.range_place.ge (hQ.isProper.face_mem i (sideMiddlePoint m))
  rw [← ha (p.pull S T hT) z hz, h z hz]
  refine T.degree.deg_eq_of_apply_eq q (r.map (p.lift S T).continuous) fun t => ?_
  exact T.isEmbedding.injective ((hq t).trans ((congrArg p.map (hr t).symm).trans
    (p.place_lift S T (r t)).symm))

/-- **The sides of the triangles of a part keep their degrees.** -/
theorem isSideDegree (hP : P.IsRegular) {j : P.Index} (hj : ∀ q, P.face j q = p.map (Q.face i q)) :
    P.IsSideDegree φ j m a := by
  obtain ⟨a', ha'⟩ := hP.exists_isSideDegree φ j m
  obtain ⟨T, hT⟩ := hP.exists_system φ
  obtain ⟨b, c, r, hr, h⟩ := T.colourDeg_eq_deg hP.isProper j m
  obtain ⟨z, hz⟩ := T.range_place.ge (hP.isProper.face_mem j (sideMiddlePoint m))
  rwa [← p.deg_eq_of_isSideDegree hQ ha T hT r fun s => (hr s).trans (hj _), ← h z hz,
    ha' T z hz]

end Part

namespace Insertion.Filling

variable {P : Region X x} {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.around.W)}
  {h : P.Insertion f} {D : P.Model} (F : h.Filling D) (T : (P.withTriangles f).System φ)

/-- The degrees of the collar in a system of the region. -/
abbrev tubeDeg (z : slotPattern.Space) : G :=
  colourDeg (T.degree.comap (F.lift T)) (slotPattern.collarSystem id) z

variable {F T} {o e : Bool} {m : Fin 4} {l : Fin 3} {a : G}

theorem tubeDeg_eq_deg {y z : T.Space} (p : Path y z) (hp : ∀ s, T.place (p s) =
    F.place (slotFace o e m (edgeCurve (l.succAbove 1) (l.succAbove 0) s))) :
    F.tubeDeg T (slotFace o e m (sideMiddlePoint l)) = T.degree.deg p := by
  obtain ⟨b, -, hb⟩ := mem_freeFaces_collarSystem.2 ⟨o, e, m, rfl⟩
  have hb : ∀ q, faceMapping (slotPattern.collarSystem id) b q = slotFace o e m q := congrFun hb
  obtain ⟨u, v, r, hr, h⟩ := exists_colourDeg_eq_deg (slotPattern.isGlued_collarSystem id)
    (T.degree.comap (F.lift T)) b l
  rw [tubeDeg, ← hb, h]
  refine T.degree.deg_eq_of_apply_eq (r.map (F.lift T).continuous) p fun s => ?_
  exact T.isEmbedding.injective ((F.place_lift T (r s)).trans
    ((congrArg F.place ((hr s).trans (hb _))).trans (hp s).symm))

/-- **The sides of the new annuli** have their degrees in the region. -/
theorem tubeDeg_new (hP' : (P.withTriangles f).IsProper) {j : ι}
    (ha : (P.withTriangles f).IsSideDegree φ j l a) (ho : (o, e) ≠ (false, h.copy))
    (hj : f j = h.annuli o e m) : F.tubeDeg T (slotFace o e m (sideMiddlePoint l)) = a := by
  obtain ⟨u, v, r, hr, H⟩ := T.colourDeg_eq_deg hP' j l
  obtain ⟨z, hz⟩ := T.range_place.ge (hP'.face_mem j (sideMiddlePoint l))
  rw [← ha T z hz, H z hz]
  refine tubeDeg_eq_deg r fun s => (hr s).trans ?_
  exact (DFunLike.congr_fun hj _).trans (F.place_new o e m _ ho).symm

/-- **The sides of the old annulus** have their degrees before the push. -/
theorem tubeDeg_old (hP : P.IsRegular) (hT : ∀ z, T.gauge z = 1)
    (ha : P.IsSideDegree φ (h.index m) l a) :
    F.tubeDeg T (slotFace false h.copy m (sideMiddlePoint l)) = a := by
  let r := ((edgeCurve (l.succAbove 1) (l.succAbove 0)).map
    (slotFace false h.copy m).continuous).map (F.lift T).continuous
  have hr : ∀ s, T.place (r s) =
      F.place (slotFace false h.copy m (edgeCurve (l.succAbove 1) (l.succAbove 0) s)) := fun s =>
    F.place_lift T _
  rw [tubeDeg_eq_deg r hr]
  exact (F.gluing φ hP).left.deg_eq_of_isSideDegree hP ha T hT r fun s =>
    (hr s).trans (F.place_old m _)

end Insertion.Filling

end Region

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {P : ColouredCutGraph S φ}
  {D : Fin P.graph.coupons} {K : P.graph.Squeeze D} {e : Bool} {h : P.graph.IsErasable D e}
  {ι : Type} {f : ι → C(stdSimplex ℝ (Fin 3), P.space.W)} {g : C(↥h.erase.supportᶜ, X)}
  {η₀ : ∀ q, Path (P.map q) x} {η : ∀ q, Path (g q) x} (hP : (P.region f η₀).IsRegular)
  (hg : ∀ q, P.map q = g (h.offErase q))
  (hη : ∀ i l, (η₀ ⟨_, hP.vertex_notMem i l⟩).Homotopic
    ((((K.way h (h.offErase ⟨_, hP.vertex_notMem i l⟩)).map g.continuous).trans
      (η _)).cast (hg _) rfl)) {hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W}
  {M : (P.erased h f η).Model} {F : (P.insertion K h η hf).Filling M}
  {T : (P.squeezed K h f η).System φ} {o b : Bool} {m : Fin 4} {l : Fin 3} {a : G}

include hη in
/-- **The sides of the squeezed annuli** have their degrees in the old graph. -/
theorem tubeDeg_nearCell (ho : (o, b) ≠ (false, e))
    (ha : (P.region f η₀).IsSideDegree φ (.inl (h.nearCell o (!b) m)) l a) :
    F.tubeDeg T (slotFace o b m (sideMiddlePoint l)) = a :=
  have hP' := P.isRegular_squeezed K h η hP
  Region.Insertion.Filling.tubeDeg_new (j := .inl (h.nearCell o (!b) m)) hP'.isProper
    ((P.squeezedPart K h η hP hg hη).isSideDegree hP ha hP' fun _ => rfl) ho
      (h.annuli_new K (by simpa using ho) m).symm

include hη in
/-- **The edge at the bottom of the collar** has degree one, if the arcs at the slot and at the
coupon have one degree. -/
theorem tubeDeg_bottom
    (ha : (P.region f η₀).IsSideDegree φ (.inl (h.nearCell true e 2)) 2 a)
    (ha' : (P.region f η₀).IsSideDegree φ (.inl (h.nearCell false e 2)) 2 a) :
    F.tubeDeg T ((wholeSegment Nat.one_pos).edgePoint [] (.inl false)) = 1 :=
  colourDeg_bottom (e := !e) _
    ((tubeDeg_nearCell hP hg hη (by simp) (by rwa [Bool.not_not])).trans
      (tubeDeg_nearCell hP hg hη (by simp) (by rwa [Bool.not_not])).symm)

/-- **The sides of the changed annulus** have their degrees in the graph without the coupon. -/
theorem tubeDeg_changed (hE : (P.erased h f η).IsRegular) (hT : ∀ z, T.gauge z = 1)
    (ha : (P.erased h f η).IsSideDegree φ (.inl (h.changed m)) l a) :
    F.tubeDeg T (slotFace false e m (sideMiddlePoint l)) = a :=
  F.tubeDeg_old hE hT ha

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
