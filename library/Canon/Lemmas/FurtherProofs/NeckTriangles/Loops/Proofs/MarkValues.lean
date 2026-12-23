/-
The multiplicities of the discs of a long neck at the marked points of the torus.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinDiscs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.Tori
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses

/-!
# Multiplicities at the marked points of the torus

A disc of a path of a long neck that is the pair of a generator of the triple and a disc of the
torus has multiplicity zero at the old points.  At a marked point of the torus it has multiplicity
one if the disc of the torus passes this point, and zero otherwise.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.isClassMultiplicity_old`: the old points.
* `FurtherProofs.NeckTriangles.IsNeckTriple.isClassMultiplicity_mark`: the marked points.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hT : T.HasSimpleDiscs) {i j : Fin 3} (hij : i < j) {x : D.Generator i j} {p q : AngleTorus}
  {x' y' : (modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j}
  (hx : x'.1 = gluePoint (oldMap c) (x.1, newMap c p))
  (hy : y'.1 = gluePoint (oldMap c) (x.1, newMap c q))
  {e : C(closedBall (0 : ℂ) 1, AngleTorus)} (he : e ∈ T.discs i j p q)
  {u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : IsPairDisc Θ (.const _ x.1) e u')

include hdis in
/-- The points of a generator are off the disc of the neck. -/
theorem mem_oldMap_source_of_mem_points {a : D.Surface} (ha : a ∈ points x.1) :
    a ∈ circleUnion D ∧ a ∈ (oldMap c).source := by
  obtain ⟨s, hs, hsx⟩ := x.2.1
  obtain ⟨k, rfl⟩ := mem_points_mk.1 (hsx.symm ▸ ha)
  have hk : s k ∈ circleUnion D := mem_iUnion₂.2 ⟨i, k, hs k⟩
  refine ⟨hk, ?_⟩
  rw [oldMap_source]
  exact notMem_small_disc c fun hs => disjoint_left.1 hdis hs (Or.inl hk)

include h hT hij he hu

/-- The points of the pair of a generator and a disc of the torus. -/
theorem IsNeckTriple.mem_points_of_const {r : ModelSurface c} (z : closedBall (0 : ℂ) 1) :
    r ∈ points (u' z) ↔ r = newMap c (e z) ∨ ∃ a ∈ points x.1, oldMap c a = r := by
  rw [hu.apply, ContinuousMap.const_apply,
    (h.apply_of_mem_torus x.2.1 (hT.mem_crossNbhd i j hij p q e he z)).2, points_gluePoint,
    Multiset.mem_cons, Multiset.mem_map]

/-- It misses the old points off the circles. -/
theorem IsNeckTriple.oldMap_notMem_points_of_const {a : D.Surface} (ha : a ∈ (oldMap c).source)
    (hac : a ∉ circleUnion D) (z : closedBall (0 : ℂ) 1) : oldMap c a ∉ points (u' z) := by
  rw [h.mem_points_of_const hT hij he hu]
  rintro (hr | ⟨b, hb, hba⟩)
  · exact (mem_newMap_source_crossNbhd hc (hT.mem_crossNbhd i j hij p q e he z)).2
      (hr ▸ (oldMap c).map_source ha)
  · obtain ⟨hb', hbs⟩ := mem_oldMap_source_of_mem_points (hdis := hdis) hb
    exact hac ((oldMap c).injOn hbs ha hba ▸ hb')

variable {φ' : (modelMultiDiagram D c hc hdis T.isTorusSystem).DiscClass x' y'}
  (hφ' : u' ∈ moduliSpace 𝓘(ℝ, Fin (modelMultiDiagram D c hc hdis T.isTorusSystem).d → ℂ)
    (J' i j) (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i))
    (torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) x'.1 y'.1 φ')
include hφ'

/-- **The multiplicity at an old point** is zero. -/
theorem IsNeckTriple.isClassMultiplicity_old {a : D.Surface} (ha : a ∈ (oldMap c).source)
    (hac : a ∉ circleUnion D) :
    IsClassMultiplicity (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) (oldMap c a) φ' 0 := by
  obtain ⟨-, hW, rfl, -⟩ := hφ'
  exact hasClassMultiplicity_zero_of_notMem_points hW
    (h.oldMap_notMem_points_of_const hT hij he hu ha hac)

include hx hy in
open Classical in
/-- **The multiplicity at a marked point of the torus** is one if the disc of the torus passes this
point, and zero otherwise. -/
theorem IsNeckTriple.isClassMultiplicity_mark {b : ℕ → ℕ} (hold : T.HasOldDiscs b) (hb : b 0 ≤ 1)
    (hk : D.k = 1) (a : Fin T.size) :
    IsClassMultiplicity (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
      (newMap c (AngleTorus.proj (T.mark a))) φ'
      (if AngleTorus.proj (T.mark a) ∈ range e then 1 else 0) := by
  let M := modelMultiDiagram D c hc hdis T.isTorusSystem
  have hmark : ∀ a, AngleTorus.proj (T.mark a) ∈ markDiscs T.mark (2 * T.radius) := fun a =>
    mem_image_of_mem _ (mem_iUnion.2 ⟨a, mem_closedBall_self (by linarith [T.radius_pos])⟩)
  have hoff : ∀ a, newMap c (AngleTorus.proj (T.mark a)) ∈
      offCurves (range ∘ M.curve i) (range ∘ M.curve j) := fun a =>
    mem_offCurves_of_notMem_circleUnion (newMap_notMem_circleUnion T (hmark a))
  obtain ⟨g, hg⟩ := exists_isDomain φ'
  obtain ⟨μ', hμ', -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (M.isCurveFamily_curve i)
    (M.isCurveFamily_curve j) (M.transverse i j hij.ne) φ'
  obtain ⟨φ, f, μ, m, t, hf, -, -, hfg, hgt, hbt⟩ := hold hk hc hdis hij hx hy φ' hg hμ'
  -- the multiplicity at the neck is zero
  have hneck := (neck_coord c hc).1
  have hdis' : Disjoint (c.coord 0).source (circleUnion D) := hdis.mono_right subset_union_left
  have hcen : f (c.point 0) + m = 0 := by
    have hac := disjoint_left.1 hdis' hneck.2
    rw [← domain_eq_of_mem_coord_source hc hdis' hf hneck.2,
      ← hfg _ hneck.1 (mem_offCurves_of_notMem_circleUnion hac)]
    exact ((hg _ (mem_offCurves_of_notMem_circleUnion
      (oldMap_notMem_circleUnion T.isTorusSystem hneck.1 hac)) 0).1
        (h.isClassMultiplicity_old hT hij he hu hφ' hneck.1 hac)).symm
  have hP : (Δ'.pairData i j hij.ne).IsPath (J' i j) := h.path i j hij
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := (Δ'.pairData i j hij.ne).exists_isNearlySymmetric
  have hg0 : ∀ a, 0 ≤ g (newMap c (AngleTorus.proj (T.mark a))) := by
    obtain ⟨g₀, hg₀, h0⟩ := exists_nonneg_isDomain
      (fun k => ((M.pair i j hij.ne).isClosed_circles k).1)
      (fun k => ((M.pair i j hij.ne).isClosed_circles k).2)
      (Δ'.pairData i j hij.ne).meetsEveryRegion hV hBV hP.2.1 hφ'
    exact fun a => hg.eqOn hg₀ (hoff a) ▸ h0 _ (hoff a)
  have hg1 : g (newMap c (AngleTorus.proj (T.mark a))) ≤ 1 := by
    have h1 := hbt 0 (fun a => by linarith [hg0 a, hgt a]) a
    linarith [hgt a, show (b 0 : ℤ) ≤ 1 by exact_mod_cast hb]
  have hnew := fun {e} he => mem_newMap_source_crossNbhd (c := c) (e := e) hc he
  have hm := hnew (crossNbhd_mono (by norm_num) (T.markDiscs_subset (hmark a)))
  obtain ⟨-, hW, rfl, hol⟩ := hφ'
  split_ifs with ha
  · obtain ⟨z, hz⟩ := ha
    by_contra h1
    have h0 : g (newMap c (AngleTorus.proj (T.mark a))) = 0 := by
      have := hg0 a
      have := mt (hg _ (hoff a) 1).2 h1
      omega
    have hcirc := M.notMem_circle (newMap_notMem_circleUnion T (hmark a))
    refine notMem_points_of_multiplicity_zero (hcirc i) (hcirc j) ⟨_, hV, fun s hs => ?_, hP.2.1⟩ hW
      hol ((hg _ (hoff a) 0).2 h0.symm) z
        ((h.mem_points_of_const hT hij he hu z).2 (Or.inl (hz ▸ rfl)))
    obtain ⟨q, ⟨k, hk⟩, hq⟩ := mem_image_mk_iff.2 hs
    exact hBV ⟨q, ⟨k, hk ▸ h.mark_mem a⟩, hq⟩
  · refine hasClassMultiplicity_zero_of_notMem_points hW fun z hz => ?_
    rcases (h.mem_points_of_const hT hij he hu z).1 hz with hz | ⟨b, hb, hba⟩
    · exact ha ⟨z, ((newMap c).injOn hm.1 (hnew (hT.mem_crossNbhd i j hij p q e he z)).1 hz).symm⟩
    · exact hm.2 (hba ▸ (oldMap c).map_source (mem_oldMap_source_of_mem_points (hdis := hdis) hb).2)

end FurtherProofs.NeckTriangles

end
