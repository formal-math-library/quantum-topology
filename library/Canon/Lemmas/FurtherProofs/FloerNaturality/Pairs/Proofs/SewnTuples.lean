/-
The generators of a pair of handlebodies with one more handle.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Proofs.TripleLabels
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.PairingsOver
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.SewnSettings
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.OldThin
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinDegrees
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinMarks

/-!
# Generators on a surface with one more handle

A pair of handlebodies gets one more handle, by a torus sewn in at a disc of the surface. Two
families of circles in general position off the disc get one more circle each, of the thin triple on
the torus. A generator of the new families lies over one of the old families and a crossing of the
two new circles. It has the label of the new pair exactly when the old one has that of the old pair.

## Main results

* `FurtherProofs.FloerNaturality.mem_chernTuples_addCircle_iff`: the labels of one class.
* `FurtherProofs.FloerNaturality.mem_pairTuples_addCircle_iff`: the generators of a pair.
-/

open Set Function Metric Bruschlinsky HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality FloerAnalysis.Isotopy FurtherProofs.NeckTriangles
open FloerTheory.AbsoluteGrading (isAttachingFamily_of_isDiagramFamily)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

section Label

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1} {l : ℝ}
  (hc : IsShrunkCoordinate c N.coord l) {a : Fin 3 → CircleFamily E} (H : AreFamilies E a)
  (ha : ∀ i, N.Misses (a i)) (hk : E.k = 1) {m : Fin E.k} {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8)
  {i j : Fin 3} {x : SymmetricProductSpace E.Surface E.d} {e : AngleTorus}
  (hx : x ∈ torus (range ∘ a i) ∩ torus (range ∘ a j))
  (he : e ∈ range (thinTriple h i) ∩ range (thinTriple h j))
include H ha hk h0 h1 hx he

/-- **The labels of generators with one more handle**, for a class that does not see the torus. -/
theorem mem_chernTuples_addCircle_iff (hij : i ≠ j) {u : C(E.Surface, Circle)}
    {u' : C(ModelSurface c, Circle)} (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) :
    gluePoint (oldMap c) (x, newMap c e) ∈ chernTuples (E := N.model hc) m (cls u')
      (N.addCircle hc (a i) (thinTriple h i)) (N.addCircle hc (a j) (thinTriple h j)) ↔
        x ∈ chernTuples m (cls u) (a i) (a j) := by
  have := E.isOfType.compactSpace
  have : CompactSpace (N.model hc).Surface := (N.model hc).isOfType.compactSpace
  obtain ⟨q, z₀, hq⟩ := exists_thinMarks h0 h1 1
  obtain ⟨R, hR, -⟩ := (hq univ Filter.univ_mem).exists
  have hdis : Disjoint (c.coord 0).source (circleUnion H.multi ∪ range H.multi.w) :=
    disjoint_left.2 fun x hx hx' => by
      have hs := ((hc.mem_source x).1 hx).1
      rcases hx' with hx' | hx'
      · obtain ⟨i, j, t, rfl⟩ := mem_iUnion₂.1 hx'
        exact ha i j t hs
      · exact disjoint_left.1 N.disjoint hs (.inr hx')
  have key : ∀ {i j : Fin 3} (hij : i < j) {u : C(E.Surface, Circle)}
      {u' : C(ModelSurface c, Circle)}, (∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x) →
      (∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) →
      x ∈ torus (range ∘ a i) ∩ torus (range ∘ a j) →
      e ∈ range (thinTriple h i) ∩ range (thinTriple h j) →
      (gluePoint (oldMap c) (x, newMap c e) ∈ chernTuples (E := N.model hc) m (cls u')
        (N.addCircle hc (a i) (thinTriple h i)) (N.addCircle hc (a j) (thinTriple h j)) ↔
          x ∈ chernTuples m (cls u) (a i) (a j)) := fun {i j} hij {u u'} hu hu' hx he =>
    hasLabel_overGenerator_iff (D := H.multi) hc.target hdis hij (T := thinCircles h0 h1 hR)
      (fun k t => hu _ fun h => ha i k t ((hc.mem_source _).1 h).1)
      (fun t => hu' _ ((thinCircles h0 h1 hR).isTorusSystem.notMem i t))
      (hasOldDiscs_thinCircles h0 h1 hR) hk m (isCrossingDegree_thinCircles h0 h1 hR hij)
      (x := (⟨x, hx⟩ : H.multi.Generator i j)) he
  rcases lt_or_gt_of_ne hij with hij | hij
  · exact key hij hu hu' hx he
  · have hF := H.addCircle N hc ha (thinCircles h0 h1 hR).isTorusSystem
    have hC : ∀ i, CurveFamily.IsCurveFamily (a i) := H.multi.isCurveFamily_curve
    have hC' : ∀ i, CurveFamily.IsCurveFamily (N.addCircle hc (a i) (thinTriple h i)) :=
      hF.multi.isCurveFamily_curve
    have := key hij (u := u⁻¹) (u' := u'⁻¹) (fun x hx => congrArg (·⁻¹) (hu x hx))
      (fun y hy => (congrArg (·⁻¹) (hu' y hy)).trans inv_one) hx.symm he.symm
    exact (hasLabel_swap_iff (hC' i) (hC' j) (hF.crosses i j hij.ne')).symm.trans
      (this.trans (hasLabel_swap_iff (κ := cls u) (hC i) (hC j) (H.crosses i j hij.ne')))

end Label

section Pair

open BasedSurface

variable {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
  (hc : IsShrunkCoordinate c N.coord (1 / 2)) {F F' : BasedSurface}
  {d : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} {d' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F'} {K : Cut F'}
  {β : Diffeo F K.base}

/-- **The generators of a pair with one more handle**, where the upper body gets the meridian of the
torus or a dual of it, lie over those of the pair. -/
theorem mem_pairTuples_addCircle_iff (hk : E.k = 1) {m : Fin E.k} (hd : F.IsReadOn (E.w m) d)
    (hd' : F'.IsReadOn (oldMap c (E.w m)) d')
    (hK : K.curve.range = d' '' (newMap c '' range torusLower))
    (hβ : ∀ x ∉ (c.coord 0).source, β (d x) = K.cap.toFun (d' (oldMap c x))) {P : BodyPair F}
    {P' : BodyPair F'} (hP : P' = .sum K (.move β P) ∨ ∃ e, P' = .bend K e (.move β P))
    {a : Fin 3 → CircleFamily E} (H : AreFamilies E a) (ha : ∀ i, N.Misses (a i)) {h : ℝ}
    (h0 : 0 < h) (h1 : h ≤ 1 / 8) {i j : Fin 3} (hij : i ≠ j)
    (hl : AreEquivalentFamilies (E.w m) (bodyCircles d m P.lower) (a i))
    (hu : AreEquivalentFamilies (E.w m) (bodyCircles d m P.upper) (a j))
    (hl' : AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.lower)
      (N.addCircle hc (a i) (thinTriple h i)))
    (hu' : AreEquivalentFamilies ((N.model hc).w m) (bodyCircles (E := N.model hc) d' m P'.upper)
      (N.addCircle hc (a j) (thinTriple h j))) {x : SymmetricProductSpace E.Surface E.d}
    {e : AngleTorus} (hx : x ∈ torus (range ∘ a i) ∩ torus (range ∘ a j))
    (he : e ∈ range (thinTriple h i) ∩ range (thinTriple h j)) :
    gluePoint (oldMap c) (x, newMap c e) ∈ pairTuples (E := N.model hc) d' m P'
      (N.addCircle hc (a i) (thinTriple h i)) (N.addCircle hc (a j) (thinTriple h j)) ↔
        x ∈ pairTuples d m P (a i) (a j) := by
  obtain ⟨κ, hκ⟩ := P.exists_label
  obtain ⟨κ, rfl⟩ := β.pullback_surjective κ
  obtain ⟨κ', u, u', hκ', e₁, e₂, hu₁, hu₂⟩ := exists_modelClass hc hK hβ κ
  have hb : β.label P.label = _ := (congrArg β.label hκ).trans (β.label_chernLabel ..)
  have hκ₁ : P'.label = chernLabel P'.lower P'.upper κ' := by
    rcases hP with rfl | ⟨e, rfl⟩
    · exact (congrArg (K.label _) hb).trans (Cut.label_chernLabel hκ')
    · exact (congrArg (K.label _) hb).trans (Cut.label_chernLabel_dual hκ')
  have hF : AreFamilies (N.model hc) fun i => N.addCircle hc (a i) (thinTriple h i) :=
    H.addCircle N hc ha (isTorusSystem_thinTriple h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩))
  have e₃ := pairTuples_eq hk hd hκ (H.isDiagramFamily i) (H.isDiagramFamily j)
    (H.crosses i j hij) hl hu
  have e₄ := pairTuples_eq (E := N.model hc) hk hd' hκ₁ (hF.isDiagramFamily i)
    (hF.isDiagramFamily j) (hF.crosses i j hij) hl' hu'
  refine (Set.ext_iff.1 (e₄.trans (congrArg (chernTuples (E := N.model hc) m · _ _) e₂)) _).trans
    ((mem_chernTuples_addCircle_iff hc H ha hk h0 h1 hx he hij hu₁ hu₂).trans ?_)
  rw [e₃, e₁]

end Pair

end FurtherProofs.FloerNaturality

end
