/-
The generators of two windings are signed cycles for coordinate systems of orientations.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.LensPolygons
import Canon.Lemmas.FloerApplications.Signs.Lens.Proofs.NicePolygons
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.LensSystem
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaCycle
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedBreakings

/-!
# Cycles for coordinate systems

The circles of two windings that differ by one index bound lenses in pairs, and the discs of index
one that miss the basepoint are in them.  Coordinate systems of orientations give the two lenses of
a band opposite signs, so near the complex structure, where their number is even, the signs of the
discs from a generator cancel.

## Main results

* `FloerTheory.TwistedInfinity.eventually_finsum_diskSign_eq_zero`: the signs cancel.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Degeneration
open FloerTheory.TorsionNonvanishing FarFloer.Signs

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ} {η ψ : ℝ}
  (hs : F.IsThetaShift A j n h η ψ) (hη : 0 < η) (hd : 0 < d)
  (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
  (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)

include hη in
/-- **A signed cycle.**  At regular paths near the complex structure where the discs of index one
from a generator are evenly many and miss the basepoint, their signs for a coordinate system add up
to zero. -/
theorem eventually_finsum_diskSign_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))]
    (Δ : MultiAnalyticData (hs.triple hd hA hA')) (θ : (hs.triple hd hA hA').Generator 1 2)
    {o : TamedSystem ((hs.triple hd hA hA').pair 1 2 (by decide))} (ho : IsCoordinateSystem o) :
    ∃ V ∈ 𝓝 (complexStructurePath (d := (hs.triple hd hA hA').d)
        (SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d)),
      ∀ J ∈ V, Δ.IsRegularPath 3 1 2 (by decide) J →
        (∀ y, Finite (Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) J θ y)) →
        (∀ y (t : Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) J θ y),
          IsClassMultiplicity (range ∘ (hs.triple hd hA hA').curve 1)
            (range ∘ (hs.triple hd hA hA').curve 2) F.z t.1.1 0) →
        (∀ y, (Nat.card (Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2)
          J θ y) : ZMod 2) = 0) →
        ∀ y, ∑ᶠ t : Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) J θ y,
          o.diskSign (x := θ) (y := y) J t.1.1 t.2.1 = 0 := by
  classical
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have : ConnectedSpace (hs.triple hd hA hA').Surface :=
    (hs.triple hd hA hA').isOfType.connectedSpace
  obtain ⟨m, T, hT, hT', -, -, hchoice, -, -, l, G, hl, hlow, hup, hreg⟩ := hs.exists_lensTable hη
  let D := (hs.triple hd hA hA').pair 1 2 h12
  let B : AnalyticData D := Δ.pairData 1 2 h12
  have hne : ∀ c ∉ range (Sum.inl : Fin m × Bool → (Fin m × Bool) ⊕ Unit), ∀ i,
      T.quarter c i = none := fun c hc i => by
    rcases c with c | ⟨⟩
    exacts [absurd ⟨c, rfl⟩ hc, hT' i]
  have ht : {J | B.IsPath J} ⊆ {J | Orientation.IsTamedPath (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) J} := fun P h => isTamedPath_of_isPath h
  have hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    LensTable.isNiceDiagram (D := D) (T := T) (e := Sum.inl) Sum.inl_injective hT hne
  obtain ⟨V, hV, hVJ⟩ := NegativeDefinite.exists_lensDiscs (D := D) (T := T) (e := Sum.inl)
    Sum.inl_injective hT hne rfl (fun x => hchoice x.1 x.2) B θ ⟨0, Nat.one_pos⟩
  have := (toBasedDiagram D).finite_generator
  obtain ⟨W, hW, hWJ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (eventually_all.2
    fun y : D.Generator => eventually_all.2 fun c : Fin m × Bool =>
      FarFloer.Sutured.eventually_diskSign_eq_polygonSign (P := toBasedDiagram D) (toBasedData B)
        hnice θ y (T.spread (Pi.single c 1)))
  refine ⟨V ∩ W, inter_mem hV hW, fun J hJ hJr hfin hmult heven y => ?_⟩
  obtain ⟨c, hcinj, hc⟩ := hVJ J hJ.1 hJr.path y
  have := hfin y
  have := Fintype.ofFinite (Disc D.lower D.upper J θ y)
  have hF0 : ∀ (c : Fin m × Bool) i, T.spread (Pi.single c 1) (D.w i) = 0 := fun c i =>
    T.spread_eq_zero _ (mem_range_self i) (mem_connectedComponentIn (D.w_notMem i))
  -- the signs of the discs are those of the lenses
  have hsign : ∀ t : Disc D.lower D.upper J θ y, o.diskSign (x := θ) (y := y) J t.1.1 t.2.1 =
      FarFloer.Sutured.polygonSign (toBasedData B) (restrictPaths o ht) θ y
        (T.spread (Pi.single (c ⟨t, hmult y t⟩) 1)) := fun t => by
    refine (diskSign_eq_of_sign_eq (o := o) (o' := restrictPaths o ht) (ht hJr.path) hJr.path
      (fun _ _ _ _ => rfl) _).symm.trans (hWJ ⟨hJ.2, hJr.path⟩ y _ t.1.1 ?_
        (hc ⟨t, hmult y t⟩).2 t.2.1 t.2.2 _)
    exact FarFloer.Based.isHatClass_of_isDomain (D := toBasedDiagram D) (hc ⟨t, hmult y t⟩).2
      t.1.2 (hF0 _) (hc ⟨t, hmult y t⟩).2
  have hunit : ∀ t : Disc D.lower D.upper J θ y,
      IsUnit (o.diskSign (x := θ) (y := y) J t.1.1 t.2.1) := fun t =>
    diskSign_eq_of_sign_eq (o := o) (o' := restrictPaths o ht) (ht hJr.path) hJr.path
      (fun _ _ _ _ => rfl) t.2.1 ▸ TriangleLevels.isUnit_diskSign_of_isRegularPath Δ h12 hJr
        (by norm_num) ENNReal.ofNat_ne_top (restrictPaths o ht) t
  refine (finsum_eq_sum_of_fintype _).trans (Eq.trans (Finset.sum_congr rfl fun t _ => ?_)
    (NegativeDefinite.sum_lensSigns_eq_zero ?_ (fun t => (c ⟨t, hmult y t⟩).2)
      (fun t t' h => congrArg Subtype.val (hcinj h)) _ hunit 1 fun a b ha hb => ?_))
  · simp
  · rw [← ZMod.natCast_eq_zero_iff_even, ← Nat.card_eq_fintype_card]
    exact heven y
  -- the two lenses of the band
  set i := (c ⟨a, hmult y a⟩).1
  have ha' : c ⟨a, hmult y a⟩ = (i, true) := Prod.ext rfl ha
  have hb' : c ⟨b, hmult y b⟩ = (i, false) :=
    Prod.ext (NegativeDefinite.eq_of_isFlip Sum.inl_injective (hc _).1 (hc _).1) hb
  have hval : ∀ (s : Bool) (q : D.Surface), T.spread (Pi.single (i, s) 1) q = 0 ∨
      T.spread (Pi.single (i, s) 1) q = 1 ∧ q ∈ T.region (i, s) := fun s q => by
    by_cases hq : ∃ r, q ∈ T.region r
    · obtain ⟨r, hr⟩ := hq
      rw [T.spread_apply _ hr]
      rcases eq_or_ne r (i, s) with rfl | hne
      · exact Or.inr ⟨Pi.single_eq_same .., hr⟩
      · exact Or.inl (Pi.single_eq_of_ne hne _)
    · exact Or.inl (dif_neg hq)
  have hφ : ∀ s, FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper)
      (bif s then a.1.1 else b.1.1) (T.spread (Pi.single (i, s) 1)) := by
    rintro (_ | _)
    exacts [hb' ▸ (hc ⟨b, hmult y b⟩).2, ha' ▸ (hc ⟨a, hmult y a⟩).2]
  have hμ : ∀ s, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper)
      (bif s then a.1.1 else b.1.1) 1 := by
    rintro (_ | _)
    exacts [b.1.2, a.1.2]
  have hθy : θ ≠ y := fun he => by
    have := (hc ⟨a, hmult y a⟩).1 (Sum.inl (i, true))
    simp [he, i] at this
  have key := polygonSign_lenses B ho hl (hlow i) (hup i) hθy hφ hμ (fun s =>
    FarFloer.Based.Cells.isEmptyPolygon_of_index_one (D := toBasedDiagram D) hnice (hφ s) (hF0 _)
      (fun q _ => (hval s q).elim (fun h => h.ge) fun h => h.1.symm ▸ zero_le_one)
      (D.maslovIndex_eq_measures _ _ (hμ s) (hφ s)) rfl)
    (fun s q _ h => hreg (i, s) ▸ ((hval s q).resolve_left h).2) ht
  rw [hsign b, hb', key, ← ha', ← hsign a, mul_neg, neg_neg, Int.isUnit_mul_self (hunit a)]

end FloerTheory.TwistedInfinity

end
