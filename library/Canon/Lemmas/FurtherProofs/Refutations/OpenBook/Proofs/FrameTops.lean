/-
The tops of a frame for the surgery triangle are top generators.
-/
import Canon.Lemmas.FloerAnalysis.ISO.LensClosure
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.LevelEquivalence
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopCycles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TriangleTopLenses
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.LongitudePosition
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.TableTops

/-!
# The tops of a frame

For generic paths the first and the third top of a frame for the surgery triangle are the top
generators of their families, and the second top is a cycle.

## Main results

* `FurtherProofs.OpenBook.holdsForGenericPath_isTopGenerator_topFirst`,
  `FurtherProofs.OpenBook.holdsForGenericPath_isTopGenerator_topThird`: the top generators.
* `FurtherProofs.OpenBook.holdsForGenericPath_count_topSecond`: the cycle.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerTheory.NegativeDefinite
open FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.FloerNaturality
open scoped Manifold ENNReal Real

noncomputable section

namespace FurtherProofs.OpenBook

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ}
  [RiemannSurface S] [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  [Fact ((1 : ℝ≥0∞) ≤ 3)]

include hε16 hεr in
/-- **The first top is the top generator** for generic paths. -/
theorem holdsForGenericPath_isTopGenerator_topFirst (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k) :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      (∀ y n, DiscLevels.count ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)
        ((F.quadruple h hS hc).w m) J (h.topFirst hS hc) y n = 0) ∧
      (Δ.IsRegularPath 3 1 2 (by decide) J → IsTopGenerator (range ∘ (F.quadruple h hS hc).curve 1)
        (range ∘ (F.quadruple h hS hc).curve 2) ((F.quadruple h hS hc).w m) J
        (Finsupp.single (h.topFirst hS hc, ⟨0, mem_Iic.2 le_rfl⟩) 1)) := by
  have : CompactSpace S := hS.compactSpace
  have := hS.t2Space
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := h.exists_table_topFirst hε16 hεr
  have hmeridian : ∀ c : Fin t × Bool,
      (T.crossing (.inl c) : S) ∈ range (F.meridianSystem c.1.castSucc) := fun c => by
    rw [hcr]
    simp only [meridianSystem, Fin.snoc_castSucc]
    exact F.mem_range_graphCircle_band c.1 (fun _ => rfl) rfl
  have hlast : (T.crossing (.inr ()) : S) ∈ range (F.meridianSystem (Fin.last t)) := by
    rw [hcq, meridianSystem, Fin.snoc_last, range_meridian]
    exact ⟨_, rfl⟩
  have hx : ∀ x : (F.quadruple h hS hc).Generator 1 2, ∃ s, x.1 = choiceTuple T s := fun x =>
    exists_eq_choiceTuple T (a := range ∘ F.meridianSystem)
      (fun k l hkl => (F.quadruple h hS hc).curve_disjoint 1 hkl) hmeridian hlast x.2
  have htop : F.topFirst ε = choiceTuple T fun _ => true := by
    simp [choiceTuple, topFirst, hcr, hcq, Isotopy.cornerAngle]
  have hs := hasSubordinatePosition_frame h
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  refine holdsForGenericPath_isTopGenerator Δ rfl hadm (hasTopClass_of_hasSubordinatePosition rfl
    (hadm.pair h12) m hs) T hT hT' (fun hn => ?_) (fun c => ?_) (fun x => ?_)
    fun x => ?_
  · exact Nat.succ_le_succ (Fin.pos_iff_nonempty.2 hn)
  · exact hreg c ▸ ((F.isBandFamily_topBand (by linarith) (by linarith)).isBand
      c.1).nonempty_homeomorph_closure_lenses c.2
  · obtain ⟨s, hs⟩ := hx x
    rw [hs]
    exact isBandChoice_choiceTuple T s
  · exact (lowerCount_eq_zero_iff_of_eq_choiceTuple T (hx x)).trans
      ⟨fun e => Subtype.ext (e.trans htop.symm), fun e => e ▸ htop⟩

include hε16 in
/-- **The third top is the top generator** for generic paths. -/
theorem holdsForGenericPath_isTopGenerator_topThird (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k) :
    (Δ.pairData 1 3 (by decide)).HoldsForGenericPath fun J =>
      (∀ y n, DiscLevels.count ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 3)
        ((F.quadruple h hS hc).w m) J ⟨F.topThird, F.topThird_mem ε⟩ y n = 0) ∧
      (Δ.IsRegularPath 3 1 3 (by decide) J → IsTopGenerator (range ∘ (F.quadruple h hS hc).curve 1)
        (range ∘ (F.quadruple h hS hc).curve 3) ((F.quadruple h hS hc).w m) J
        (Finsupp.single (⟨F.topThird, F.topThird_mem ε⟩, ⟨0, mem_Iic.2 le_rfl⟩) 1)) := by
  have : CompactSpace S := hS.compactSpace
  have := hS.t2Space
  obtain ⟨T, hreg, hcr, hcq, hT, hT'⟩ := h.exists_table_topThird hε16
  have hmeridian : ∀ c : Fin t × Bool,
      (T.crossing (.inl c) : S) ∈ range (F.meridianSystem c.1.castSucc) := fun c => by
    rw [hcr]
    simp only [meridianSystem, Fin.snoc_castSucc]
    exact F.mem_range_graphCircle_band c.1 (fun _ => rfl) rfl
  have hlast : (T.crossing (.inr ()) : S) ∈ range (F.meridianSystem (Fin.last t)) := by
    rw [hcq, meridianSystem, Fin.snoc_last, range_meridian]
    exact ⟨_, rfl⟩
  have hx : ∀ x : (F.quadruple h hS hc).Generator 1 3, ∃ s, x.1 = choiceTuple T s := fun x =>
    exists_eq_choiceTuple T (a := range ∘ F.meridianSystem)
      (fun k l hkl => (F.quadruple h hS hc).curve_disjoint 1 hkl) hmeridian hlast x.2
  have htop : F.topThird = choiceTuple T fun _ => true := by
    simp [choiceTuple, topThird, hcr, hcq, Isotopy.cornerAngle]
  have hs := hasSubordinatePosition_longitudeSystem F hε (by linarith)
  have h13 : (1 : Fin 4) ≠ 3 := by decide
  refine holdsForGenericPath_isTopGenerator Δ rfl hadm (hasTopClass_of_hasSubordinatePosition rfl
    (hadm.pair h13) m hs) T hT hT' (fun hn => ?_) (fun c => ?_) (fun x => ?_)
    fun x => ?_
  · exact Nat.succ_le_succ (Fin.pos_iff_nonempty.2 hn)
  · exact hreg c ▸ ((F.isBandFamily_topBand (by linarith) (by linarith)).isBand
      c.1).nonempty_homeomorph_closure_lenses c.2
  · obtain ⟨s, hs⟩ := hx x
    rw [hs]
    exact isBandChoice_choiceTuple T s
  · exact (lowerCount_eq_zero_iff_of_eq_choiceTuple T (hx x)).trans
      ⟨fun e => Subtype.ext (e.trans htop.symm), fun e => e ▸ htop⟩

omit [Fact ((1 : ℝ≥0∞) ≤ 3)] in
include hε16 hεr in
/-- The second top is a cycle for generic paths. -/
theorem holdsForGenericPath_count_topSecond (Δ : MultiAnalyticData (F.quadruple h hS hc))
    (m : Fin (F.quadruple h hS hc).k) : (Δ.pairData 2 3 (by decide)).HoldsForGenericPath fun J =>
      ∀ z, DiscLevels.count ((F.quadruple h hS hc).curve 2) ((F.quadruple h hS hc).curve 3)
        ((F.quadruple h hS hc).w m) J (h.topSecond hS hc) z 0 = 0 := by
  have : Subsingleton (Fin (F.quadruple h hS hc).k) := inferInstanceAs (Subsingleton (Fin 1))
  have : Finite ((F.quadruple h hS hc).Generator 2 3) :=
    ((F.quadruple h hS hc).pair 2 3 (by decide)).finite_generator
  obtain ⟨G, hG, hd, hP⟩ := h.holdsForGenericPath_topSecond (by linarith) hεr hS hc Δ
  exact ⟨G, hG, hd, fun J hJ z => (MinusTriangle.levelCount_zero (F.quadruple h hS hc).w m J.1 _
    z).symm.trans (DFunLike.congr_fun (hP J hJ) z)⟩

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
