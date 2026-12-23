/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Exists

/-!
# Degrees of the sides of triangles

In every system in a regular region the label of a side of a triangle has one degree.

## Main definitions

* `FurtherTheorems.GraphHQFT.Region.IsSideDegree`: the degree of a side of a triangle.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.exists_isSideDegree`: every side has a degree.
* `FurtherTheorems.GraphHQFT.Region.IsProper.isSideDegree_deg`: the degree of a side off the graph.
-/

open Function Set CategoryTheory TensorCat HQFT HQFT.StateSum DefectTQFT DefectTQFT.SurgeryHQFT
  DefectTQFT.TetraSystem FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface
open FieldTheoryResults.Orbifold (faceMapping)

universe w w' v' v₁ u₁

noncomputable section

namespace FurtherTheorems.GraphHQFT

section

variable {W : Type} [TopologicalSpace W] {B : Set W} (T : TetraSystem W B) (a : Fin T.card × Fin 4)
  (m : Fin 3)

/-- The middle of a side of a face is the middle of an edge. -/
theorem edgeCentre_succAbove : T.edgeCentre a.1 (a.2.succAbove (m.succAbove 0))
    (a.2.succAbove (m.succAbove 1)) = faceMapping T a (sideMiddlePoint m) := by
  rw [edgeCentre, ← map_edgeMiddle a.2.succAbove, edgeMiddle_succAbove]
  rfl

theorem faceMapping_side_mem : faceMapping T a (sideMiddlePoint m) ∈ T.edgeCentres :=
  T.mem_edgeCentres.2 ⟨a.1, _, _, Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m
    (by decide : (0 : Fin 2) < 1)), edgeCentre_succAbove T a m⟩

end

namespace Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] {P : Region X x}

/-- **The degree of a side** of a triangle: that of its label in every system. -/
def IsSideDegree (P : Region X x) (φ : FundamentalGroup.Concat X x ≃* G) (i : P.Index) (m : Fin 3)
    (a : G) : Prop :=
  ∀ (S : P.System φ) (z : S.Space), S.place z = P.face i (sideMiddlePoint m) →
    colourDeg S.degree S.system z = a

variable {φ : FundamentalGroup.Concat X x ≃* G}

/-- The degree of a side is that of the way along it. -/
theorem System.colourDeg_eq_deg (hP : P.IsProper) (S : P.System φ) (i : P.Index) (m : Fin 3) :
    ∃ (a b : S.Space) (p : Path a b),
      (∀ s, S.place (p s) = P.face i (edgeCurve (m.succAbove 1) (m.succAbove 0) s)) ∧
        ∀ z, S.place z = P.face i (sideMiddlePoint m) →
          colourDeg S.degree S.system z = S.degree.deg p := by
  obtain ⟨f, hf, hfi⟩ := S.exists_faceMapping_eq hP i
  refine ⟨_, _, S.system.edge f.1 (f.2.succAbove (m.succAbove 1)) (f.2.succAbove (m.succAbove 0)),
    fun s => ?_, fun z hz => ?_⟩
  · rw [edge_apply, ← map_edgeCurve]
    exact hfi _
  · have e : z = S.system.edgeCentre f.1 (f.2.succAbove (m.succAbove 0))
        (f.2.succAbove (m.succAbove 1)) := S.isEmbedding.injective (by
      rw [hz, ← hfi, edgeCentre_succAbove])
    rw [e, colourDeg_edgeCentre _ _ S.isGlued (Fin.strictMono_succAbove f.2
      (Fin.strictMono_succAbove m (by decide)))]

/-- The gauge is one at the ends of a side. -/
theorem System.gauge_eq_one (S : P.System φ) {i : P.Index} {u v : Fin 3} {a b : S.Space}
    {p : Path a b} (hp : ∀ s, S.place (p s) = P.face i (edgeCurve u v s)) :
    S.gauge a = 1 ∧ S.gauge b = 1 :=
  ⟨S.gauge_vertex a i u (by rw [← p.source, hp, (edgeCurve u v).source]),
    S.gauge_vertex b i v (by rw [← p.target, hp, (edgeCurve u v).target])⟩

/-- **Every side has a degree.** -/
theorem IsRegular.exists_isSideDegree (hP : P.IsRegular) (φ : FundamentalGroup.Concat X x ≃* G)
    (i : P.Index) (m : Fin 3) : ∃ a, P.IsSideDegree φ i m a := by
  obtain ⟨D⟩ := hP.nonempty_model
  obtain ⟨g, η, hη⟩ := exists_pathsDegree_extend (V := D.bordism) (D.preimage_graph_subset hP) φ
    (P.map.comp (P.freeMap D.place)) fun q => P.path (P.freeMap D.place q)
  have key : ∀ (S : P.System φ) {a b : S.Space} (p : Path a b),
      (∀ s, S.place (p s) = P.face i (edgeCurve (m.succAbove 1) (m.succAbove 0) s)) →
        S.degree.deg p = (pathsDegree φ g η).deg (p.map (S.toModel D).continuous) :=
    fun S a b p hp => by
      have hv : ∀ l, P.face i (stdSimplex.vertex l) ∉ P.graph := hP.vertex_notMem i
      have e := S.deg_onModel D hP hη (a := S.toModel D a) (b := S.toModel D b)
        (by rw [S.place_toModel, ← p.source, hp, (edgeCurve _ _).source]; exact hv _)
        (by rw [S.place_toModel, ← p.target, hp, (edgeCurve _ _).target]; exact hv _)
        (p.map (S.toModel D).continuous)
      refine (S.degree.deg_eq_of_apply_eq _ _ fun t => ?_).trans (e.symm.trans ?_)
      · exact ((S.toModel D).symm_apply_apply _).symm
      · refine (PathDegree.gauge_deg _ _ _).trans ?_
        rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply, (S.gauge_eq_one hp).1,
          (S.gauge_eq_one hp).2, inv_one, one_mul, mul_one]
        rfl
  obtain ⟨S₀, -⟩ := hP.exists_system φ
  obtain ⟨a₀, b₀, p₀, hp₀, -⟩ := S₀.colourDeg_eq_deg hP.isProper i m
  refine ⟨(pathsDegree φ g η).deg (p₀.map (S₀.toModel D).continuous), fun S z hz => ?_⟩
  obtain ⟨a, b, p, hp, h⟩ := S.colourDeg_eq_deg hP.isProper i m
  rw [h z hz, key S p hp]
  refine PathDegree.deg_eq_of_apply_eq _ _ _ fun t => ?_
  exact D.injective_place ((S.place_toModel D _).trans ((hp t).trans ((hp₀ t).symm.trans
    (S₀.place_toModel D _).symm)))

/-- **The degree of a side off the graph.** -/
theorem IsProper.isSideDegree_deg (hP : P.IsProper) {i : P.Index} {m : Fin 3} {a b : ↥P.graphᶜ}
    (p : Path a b) (hp : ∀ s, (p s : P.around.W) =
      P.face i (edgeCurve (m.succAbove 1) (m.succAbove 0) s)) :
    P.IsSideDegree φ i m ((pathsDegree φ P.map P.path).deg p) := fun S z hz => by
  obtain ⟨a', b', q, hq, h⟩ := S.colourDeg_eq_deg hP i m
  have hfree : ∀ s, q s ∈ P.free S.place := fun s => by
    show S.place (q s) ∉ P.graph
    rw [hq, ← hp]
    exact (p s).2
  let q' : Path (⟨a', q.source ▸ hfree 0⟩ : P.free S.place) ⟨b', q.target ▸ hfree 1⟩ :=
    { toFun := fun s => ⟨q s, hfree s⟩
      continuous_toFun := q.continuous.subtype_mk _
      source' := Subtype.ext q.source
      target' := Subtype.ext q.target }
  rw [h z hz]
  refine (S.degree_free q').trans ?_
  rw [(S.gauge_eq_one hq).1, (S.gauge_eq_one hq).2, inv_one, one_mul, mul_one]
  exact PathDegree.deg_eq_of_apply_eq _ _ _ fun t => Subtype.ext ((hq t).trans (hp t).symm)

end Region

end FurtherTheorems.GraphHQFT

end
