/-
Triples of families of circles with an exchange and the exchange back.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.ThinParity
import Canon.Lemmas.FurtherProofs.FloerNaturality.ReturnedExchanges.Proofs.ThinCorners

/-!
# Triples with an exchange and the exchange back

The third of three families of circles comes from the first one when one circle is exchanged for a
dual one, and two points lie on the two sides of the old circle.  The sum of a surface with a thin
triple has such families.

## Main definitions

* `FurtherProofs.FloerNaturality.IsReturnTriple`: the families and the points.

## Main results

* `FurtherProofs.FloerNaturality.isReturnTriple_thinCircles`: thin triples.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- The circle `k` of the third family crosses the circle `k` of the first one once and no other
circle of it.  The points `q` weigh the periodic domains of the first two families by their turns
along this circle, and triangles with two torsion corners at the third family have three. -/
structure IsReturnTriple (M : MultiDiagram 3) (m : Fin M.k) (k : Fin M.d)
    (q : Fin 2 → M.Surface) : Prop where
  /-- The points are off the circles. -/
  notMem : ∀ c, q c ∉ ⋃ e, familySet M.curve e
  /-- The other circles miss the new one. -/
  disjoint : ∀ l ≠ k, Disjoint (range (M.curve 0 l)) (range (M.curve 2 k))
  /-- The old circle crosses it once. -/
  crossing : ∃ x, range (M.curve 0 k) ∩ range (M.curve 2 k) = {x}
  /-- The values of periodic domains at the points. -/
  sub_eq : ∀ {g : M.Surface → ℤ} {n : Fin M.d → ℤ}, Manifold3.IsPeriodicDomain univ
    (Manifold3.circleSet (M.curve 0)) (Manifold3.circleSet (M.curve 1)) ∅ g →
      HasTurns (M.curve 0) (M.curve 1) g n → g (q 0) - g (q 1) = n k
  /-- Triangles with torsion corners. -/
  mem_torsion : ∀ x ∈ torsionGenerators M m 1 2, ∀ y ∈ torsionGenerators M m 2 0, ∀ v,
    Nonempty (M.TriClass x y v) → v ∈ torsionGenerators M m 1 0

/-- **Thin triples** have an exchange and the exchange back. -/
theorem isReturnTriple_thinCircles {D : MultiDiagram 3} {m : Fin D.k} (hk : D.k = 1)
    (hrel : AreEquivalentFamilies (D.w m) (D.curve 2) (D.curve 0))
    {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {h R : ℝ} {z : Fin 3 → ℂ}
    (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hz : IsThinMarking h z R)
    (hw : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0)) :
    IsReturnTriple (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m
      (Fin.last D.d) ![newMap c (AngleTorus.proj (z 1)), oldMap c (D.w m)] := by
  have hM := fun i => curve_modelMultiDiagram hc hdis (thinCircles h0 h1 hz).isTorusSystem i
  have hnew : ∀ i t, thinTriple h i t ∈ (newMap c).source := fun i t => by
    rw [newMap_source c hc]
    exact notMem_small_disc torusCoordinates ((thinCircles h0 h1 hz).isTorusSystem.notMem i t)
  refine ⟨notMem_familySet_thinCircles h0 h1 hz 1 m, fun l hl => ?_, ?_,
    fun hg hn => sub_eq_last_of_thinCircles hw hg hn,
    mem_torsionGenerators_of_triClass_thinCircles hk hrel h0 h1 hz⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl
    rw [(hM 0).1, (hM 2).2, disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, ht⟩
    have hs := (curve_notMem_coord_source hdis).1 0 l s
    refine hs (coord_of_oldMap_eq_newMap c ?_ (hnew 2 t) ht.symm).1
    rw [oldMap_source]
    exact notMem_small_disc c hs
  · have hx := fun s (hs : s ∈ range (thinTriple h 0) ∩ range (thinTriple h 2)) =>
      (thinTriple_crossings h0.ne' (abs_le.2 ⟨by linarith, by linarith⟩)).2.2 hs.1 hs.2
    obtain ⟨r, hr⟩ : (range (thinTriple h 0) ∩ range (thinTriple h 2)).Nonempty :=
      ⟨_, ⟨1, rfl⟩, 1, rfl⟩
    refine ⟨newMap c r, ?_⟩
    have e : range (thinTriple h 0) ∩ range (thinTriple h 2) = {r} :=
      eq_singleton_iff_unique_mem.2 ⟨hr, fun s hs => (hx s hs).trans (hx r hr).symm⟩
    rw [(hM 0).2, (hM 2).2]
    exact (congrArg₂ (· ∩ ·) (range_comp _ _) (range_comp _ _)).trans
      (((newMap c).injOn.image_inter (range_subset_iff.2 (hnew 0))
        (range_subset_iff.2 (hnew 2))).symm.trans ((congrArg _ e).trans image_singleton))

end FloerNaturality

end FurtherProofs

end
