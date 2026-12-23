/-
Plain paths are thin necks.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.PlainNeck
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinData

/-!
# Plain paths are thin necks

A plain path with a cut-off that vanishes near the marked points of the torus is a path of the data
with a thin pair of circles, and a thin neck.

## Main results

* `FurtherProofs.FloerNaturality.IsPlainBase.isThinNeck_plainPath`: the thin necks.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab SymmetricProductSpace
open FurtherProofs.NeckTriangles FurtherTheory.FloerNaturality
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : MultiDiagram 3} {N : MultiPlace D} {c : BoundaryCoordinates D.Surface 1} {l a b : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {T : MarkedCircles} {h01 : (0 : Fin 3) ≠ 1}
  {A : AnalyticData (D.pair 0 1 h01)} {B : AnalyticData ((N.pair h01).model hc)}
  {A' : AnalyticData (N.thinModel hc T)} {J : D.PathOn} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {Y : MarkedSurface (ModelSurface c)}
  {U : Set AngleTorus}

/-- Plain paths are the complex structure where a point is near a marked one, when the cut-off
vanishes there. -/
theorem MultiPlace.plainPath_eq_I_of_mem_markedTuples (hc : IsShrunkCoordinate c N.coord l)
    (hY : IsNeckMarking (D := D.pair 0 1 h01) c P Y) (hl : 16 * l ≤ 1) (haT : a ≤ 2 * T.radius)
    (hχ : ∀ e ∈ markDiscs T.mark a, χ e = 0) {s : ℝ}
    {z : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hz : z ∈ markedTuples c T.mark a (D.d + 1)) (v : Fin (D.d + 1) → ℂ) :
    (N.pair h01).plainPath χ J Y s (SymmetricProductSpace.map Y.map z) v = Complex.I • v := by
  obtain ⟨e, he, hez⟩ := hz
  have he' : e ∈ markDiscs T.mark a :=
    image_mono (iUnion_mono fun _ => ball_subset_closedBall) he
  obtain ⟨hes, heo⟩ := mem_newMap_source_crossNbhd hc.target (crossNbhd_mono (by norm_num)
    (T.markDiscs_subset (markDiscs_mono _ haT he')))
  refine (N.pair h01).plainPath_apply_of_forall hc hY (by linarith [hc.pos])
    (fun x e₁ he₁ hx hxz h0 => ?_) v
  have h1 : Y.map (newMap c e) ∈ points (SymmetricProductSpace.map Y.map z) := by
    rw [points_map]
    exact Multiset.mem_map_of_mem _ hez
  rw [← hxz, points_glueTuple, Multiset.mem_cons, Multiset.mem_map] at h1
  rcases h1 with h1 | ⟨p, hp, hpe⟩
  · exact absurd (hχ e₁ ((newMap c).injOn hes he₁ (Y.map.injective h1) ▸ he')) h0
  · refine absurd ((oldMap c).map_source (hc.mem_oldMap_source fun h => hx.1 p hp
      ⟨h.1, h.2.trans (by linarith [hc.pos])⟩)) ?_
    rwa [Y.map.injective hpe]

/-- **Plain paths are thin necks.** -/
theorem IsPlainBase.isThinNeck_plainPath (hJ : IsPlainBase (N.pair h01) hc A B χ J)
    (hY : IsNeckMarking (D := D.pair 0 1 h01) c P Y) (hB : IsNeckData (N.pair h01) hc A K B)
    (hlb : l ≤ b) (hb : 64 * b ≤ 1) (hχ : IsCrossingCutoff U χ) (haT : a ≤ 2 * T.radius)
    (hχ0 : ∀ e ∈ markDiscs T.mark a, χ e = 0) (hm : A'.metric = B.metric)
    (hn : A'.nearDiagonal = B.nearDiagonal ∪ markedTuples c T.mark a (D.d + 1)) :
    IsThinNeck N hc T A J {e | χ e = 1} K b P Y B A' ((N.pair h01).plainPath χ J Y) := by
  have hl : 16 * l ≤ 1 := by linarith [hc.pos]
  obtain ⟨h1, h2, h3⟩ := hJ.isPath_plainPath hY hB hl hχ
  have hpath : (markedData (D := N.thinModel hc T) Y A').IsPath ((N.pair h01).plainPath χ J Y) := by
    refine ⟨h1, fun s hs x hx v => ?_, fun s hs p hp v w hv hw => ?_⟩
    · obtain ⟨z, hz, rfl⟩ := (nearDiagonal_markedData (D := N.thinModel hc T) Y A').le hx
      rcases hn.le hz with hz | hz
      · exact h2 s hs _ ((nearDiagonal_markedData (D := (N.pair h01).model hc) Y B).ge
          ⟨z, hz, rfl⟩) v
      · exact N.plainPath_eq_I_of_mem_markedTuples hc hY hl haT hχ0 hz v
    · refine (h3 s hs p (fun h => hp ?_) v w hv hw).trans_eq
        (Finset.sum_congr rfl fun k _ => (inner_markedData_thin hm (p k) (v k) (w k)).symm)
      obtain ⟨z, hz, hzp⟩ := (nearDiagonal_markedData (D := (N.pair h01).model hc) Y B).le h
      exact (nearDiagonal_markedData (D := N.thinModel hc T) Y A').ge ⟨z, hn.ge (.inl hz), hzp⟩
  refine { hJ.isShortNeck_plainPath hY hB hlb hb hχ fun _ _ _ _ => rfl with
    metric_eq := hm
    isPath_thin := hpath
    split_of_eq_I := fun s hs p hp hI => ?_ }
  obtain ⟨L, -, hLJ, hQ⟩ := hJ.exists_split hY hχ hs hlb hb hp
  rwa [hLJ (.inr hI)] at hQ

end FurtherProofs.FloerNaturality

end
