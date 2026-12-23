/-
Lemmas only: the distinguished point of taking one index out is a signed cycle.
-/
import Canon.Lemmas.FloerApplications.Signs.Cycle.Proofs.PointTwist
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SystemChange
import Canon.Lemmas.FloerApplications.Signs.Transport.Extension
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.LensSystem
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.ThetaCycle
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedBreakings
import Canon.Lemmas.FloerTheory.TwistedInfinity.SignedMatrix

/-!
# The distinguished point is a signed cycle

The circles of two windings that differ by one index bound lenses in pairs, and the discs of index
one from the distinguished point are in them.  So near the complex structure, where their number
is even, the twist of any system at one point in each band makes the signs cancel (Ozsváth and
Szabó, Proposition 9.4).

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift.exists_signedCycle`: the system.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Degeneration
open FloerTheory.TwistedInfinity (TamedSystem)
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {A : Finset (Fin k)} {j : Fin k} {n : ℤ} {h : Fin d → ℝ → ℝ} {η ψ : ℝ}
  (hs : F.IsThetaShift A j n h η ψ) (hη : 0 < η) (hd : 0 < d)
  (hA : IsPreconnected (circleSet (F.family A n h))ᶜ)
  (hA' : IsPreconnected (circleSet (F.family (A.erase j) n (F.shiftHeights j h η ψ)))ᶜ)

include hη in
/-- **A signed cycle.**  At regular paths near the complex structure where the discs of index one
from the distinguished point are evenly many and miss the basepoint, their signs add up to zero for
some system of orientations. -/
theorem exists_signedCycle [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : MultiAnalyticData (hs.triple hd hA hA'))
    {θ : (hs.triple hd hA hA').Generator 1 2} (hθ : θ.1 = F.thetaPoint A j n h ψ)
    (o₀ : TamedSystem ((hs.triple hd hA hA').pair 1 2 (by decide))) :
    ∃ V ∈ 𝓝 (complexStructurePath (d := (hs.triple hd hA hA').d)
        (SymmetricProductSpace (hs.triple hd hA hA').Surface (hs.triple hd hA hA').d)),
      ∀ J ∈ V, Δ.IsRegularPath 3 1 2 (by decide) J →
        (∀ y, Finite (Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) J θ y)) →
        (∀ y (t : Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) J θ y),
          IsClassMultiplicity (range ∘ (hs.triple hd hA hA').curve 1)
            (range ∘ (hs.triple hd hA hA').curve 2) F.z t.1.1 0) →
        (∀ y, (Nat.card (Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2)
          J θ y) : ZMod 2) = 0) →
        ∃ o : TamedSystem ((hs.triple hd hA hA').pair 1 2 (by decide)),
          ∀ y, ∑ᶠ t : Disc ((hs.triple hd hA hA').curve 1) ((hs.triple hd hA hA').curve 2) J θ y,
            o.diskSign (x := θ) (y := y) J t.1.1 t.2.1 = 0 := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have : PreconnectedSpace (hs.triple hd hA hA').Surface :=
    (hs.triple hd hA hA').isOfType.connectedSpace.toPreconnectedSpace
  obtain ⟨m, T, hT, hT', -, -, hchoice, htop, -⟩ := hs.exists_lensTable hη
  let D := (hs.triple hd hA hA').pair 1 2 h12
  have hne : ∀ c ∉ range (Sum.inl : Fin m × Bool → (Fin m × Bool) ⊕ Unit), ∀ i,
      T.quarter c i = none := fun c hc i => by
    rcases c with c | ⟨⟩
    exacts [absurd ⟨c, rfl⟩ hc, hT' i]
  choose p hp using fun i : Fin m => T.region_nonempty (i, true)
  have ht := fun P (h : (Δ.pairData 1 2 h12).IsPath P) => FarFloer.Signs.isTamedPath_of_isPath h
  have hz : D.w ⟨0, Nat.one_pos⟩ ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := D.w_notMem _
  obtain ⟨V, hV, hVJ⟩ := NegativeDefinite.exists_twist_weightCount_lenses (D := D) (T := T)
    (e := Sum.inl) Sum.inl_injective hT hne rfl (fun x => hchoice x.1 x.2) (Δ.pairData 1 2 h12) θ
    ⟨0, Nat.one_pos⟩ (fun y φ r hμ hr => by
      obtain ⟨f, hf⟩ := exists_isDomain φ
      have h := LensTable.maslovIndex_eq_lowerCount (D := D) (T := T) (e := Sum.inl)
        Sum.inl_injective hT hne rfl (hchoice θ.1 θ.2) (hchoice y.1 y.2) hμ hf (n := f F.z)
        fun q ⟨_, hq⟩ => by rw [← hq]
      have h' := h.trans (congrArg (fun c : ℕ => (_ : ℤ) - (c : ℤ) + 2 * f F.z)
        ((congrArg (LensTable.lowerCount T Sum.inl) hθ).trans htop))
      rw [(hf _ hz r).1 hr]
      change f F.z ≤ 0
      push_cast at h'
      linarith [Int.natCast_nonneg (LensTable.lowerCount T Sum.inl y.1)])
    (restrictPaths o₀ ht) hp
  refine ⟨V, hV, fun J hJV hJ hfin hmult heven => ?_⟩
  have hzero : ∀ y (t : Disc D.lower D.upper J θ y), IsClassMultiplicity (range ∘ D.lower)
      (range ∘ D.upper) (D.w ⟨0, Nat.one_pos⟩) t.1.1 0 := hmult
  obtain ⟨s, hs'⟩ := hVJ J hJV hJ.path (fun x y φ hφ O hO =>
    TriangleLevels.isUnit_diskSign_of_isRegularPath Δ h12 hJ (by norm_num) ENNReal.ofNat_ne_top
      (restrictPaths o₀ ht) ⟨⟨φ, hφ⟩, ⟨O, hO⟩⟩) fun y r => by
    rcases lt_or_ge r 0 with hr | hr
    · exact DiscLevels.count_of_neg θ y hr
    have := hfin y
    refine (DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      hz hr (Subtype.finite (α := Disc D.lower D.upper J θ y))).trans ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [← heven y]
      exact congrArg Nat.cast (Nat.card_congr (Equiv.subtypeUnivEquiv (hzero y)))
    · have : IsEmpty (DiscLevels.LevelDisc D.lower D.upper (D.w ⟨0, Nat.one_pos⟩) J θ y r) :=
        ⟨fun t => hr0 ((existsUnique_mult t.1.1.1 hz).unique t.2 (hzero y t.1))⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
  obtain ⟨o, ho⟩ := FarFloer.Signs.exists_orientation_twist_at_points D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses o₀
    (fun i => RegionTable.mem_offCurves (T.region_mem (i, true)) (hp i)) hz s
  refine ⟨o, fun y => Eq.trans ?_ (hs' (restrictPaths o ht)
    (fun x y φ f hf J r hJ => ho x y φ f hf J r (ht J hJ)) y 0)⟩
  exact (finsum_eq_of_bijective (Equiv.subtypeUnivEquiv (hzero y)) (Equiv.bijective _) fun t =>
    FarFloer.Signs.diskSign_eq_of_sign_eq (o := o) (o' := restrictPaths o ht) (ht _ hJ.path) hJ.path
      (fun _ _ _ _ => rfl) _).symm

end FloerTheory.TorsionNonvanishing.WindFrame.IsThetaShift

end
