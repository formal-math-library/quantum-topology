/-
The first top of a frame for the surgery triangle is the top generator of Floer homology.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.FrameTops

/-!
# The first top of a frame

A frame for the surgery triangle names a tuple of crossings of its second and third families of
circles: the points at angle zero of the bands with the crossing on the meridian.  For generic paths
of almost complex structures this tuple is the only chain that represents the top generator of the
two families.

## Main result

* `Published2.Links.FrameTop.holdsForGenericPath_isTopGenerator_iff`: the comparison.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
  FloerAnalysis.Isotopy FloerAnalysis.Isotopy.LensTable
open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame
open FurtherTheory.FloerNaturality FurtherProofs.ContactClass FurtherProofs.OpenBook
open scoped Manifold ENNReal Real

noncomputable section

namespace Published2.Links.FrameTop

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : TriangleFrame S t} {ε : ℝ}
  [RiemannSurface S] [Nonempty S] {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε16 : ε < 1 / 16)
  (hεr : ε ≤ F.radius / 2) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)

include hε16 hεr in
/-- **The first top of a frame is the top generator**: for generic paths of almost complex
structures a chain represents the top generator of the second and the third family exactly when it
is the first top, in level zero. -/
theorem holdsForGenericPath_isTopGenerator_iff (hadm : (F.quadruple h hS hc).IsAdmissible)
    (Δ : MultiAnalyticData (F.quadruple h hS hc)) (m : Fin (F.quadruple h hS hc).k) :
    (Δ.pairData 1 2 (by decide)).HoldsForGenericPath fun J =>
      ∀ θ : (F.quadruple h hS hc).Generator 1 2 × ↥(Iic (0 : ℤ)) →₀ ZMod 2,
        IsTopGenerator (range ∘ (F.quadruple h hS hc).curve 1)
            (range ∘ (F.quadruple h hS hc).curve 2) ((F.quadruple h hS hc).w m) J θ ↔
          θ = Finsupp.single (h.topFirst hS hc, ⟨0, mem_Iic.2 le_rfl⟩) 1 := by
  have : CompactSpace S := hS.compactSpace
  have := hS.t2Space
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have h12 : (1 : Fin 4) ≠ 2 := by decide
  obtain ⟨T, -, hcr, hcq, hT, hT'⟩ := h.exists_table_topFirst hε16 hεr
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
    simp [choiceTuple, TriangleFrame.topFirst, hcr, hcq, Isotopy.cornerAngle]
  have hlow : ∀ x : (F.quadruple h hS hc).Generator 1 2,
      lowerCount T Sum.inl x.1 = 0 ↔ x = h.topFirst hS hc := fun x =>
    (lowerCount_eq_zero_iff_of_eq_choiceTuple T (hx x)).trans
      ⟨fun e => Subtype.ext (e.trans htop.symm), fun e => e ▸ htop⟩
  have hne : ∀ c ∉ range (Sum.inl : Fin t × Bool → (Fin t × Bool) ⊕ Unit), ∀ j,
      T.quarter c j = none := by
    rintro (c | ⟨⟩) hc
    exacts [absurd ⟨c, rfl⟩ hc, hT']
  obtain ⟨G, hG, hd, hP⟩ := (Δ.pairData 1 2 h12).holdsForGenericPath_forall (ι := Bool)
    (P := fun b J => if b then Δ.IsRegularPath 3 1 2 h12 J else
      (∀ y n, DiscLevels.count ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)
        ((F.quadruple h hS hc).w m) J (h.topFirst hS hc) y n = 0) ∧
      (Δ.IsRegularPath 3 1 2 h12 J → IsTopGenerator (range ∘ (F.quadruple h hS hc).curve 1)
        (range ∘ (F.quadruple h hS hc).curve 2) ((F.quadruple h hS hc).w m) J
        (Finsupp.single (h.topFirst hS hc, ⟨0, mem_Iic.2 le_rfl⟩) 1))) fun b => by
      cases b
      · simpa using holdsForGenericPath_isTopGenerator_topFirst h hε16 hεr hS hc hadm Δ m
      · simpa using Δ.holdsForGenericPath_isRegularPath (by norm_num) (by norm_num) h12
  refine ⟨G, hG, hd, fun J hJ θ => ⟨fun hθ => ?_, fun hθ => hθ ▸ ?_⟩⟩
  · exact eq_single_of_isTopGenerator (D := (F.quadruple h hS hc).pair 1 2 h12) Sum.inl_injective
      hT hne rfl (fun x => by
        obtain ⟨s, hs⟩ := hx x
        rw [hs]
        exact isBandChoice_choiceTuple T s) m ((hlow _).2 rfl) (fun x => (hlow x).1)
      (hP J hJ false).1 hθ
  · exact (hP J hJ false).2 (hP J hJ true)

end Published2.Links.FrameTop

end
