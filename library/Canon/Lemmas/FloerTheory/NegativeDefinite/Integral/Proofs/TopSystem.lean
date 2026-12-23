/-
Lemmas only: the first top of a small frame is a signed cycle for a system chosen before the paths.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Integral.Proofs.LensSystem
import Canon.Lemmas.FloerTheory.TriangleLevels.Proofs.SignedLeibniz
import Canon.Lemmas.FloerAnalysis.SURG.Plus.AuxPairs
import Canon.Lemmas.FloerAnalysis.SURG.TriangleInstance

/-!
# The first top as a signed cycle

The meridian family and the middle family of a small frame bound two lenses in each tunnel, and
the index of a class from the first top is at least twice its multiplicity at the basepoint.  So
for any system of orientations of their pair one of finitely many twists, at points off all four
families of the quadruple, makes the top a signed cycle of every multiplicity at a given generic
path near the complex structure (Ozsváth and Szabó, Proposition 9.4).

## Main results

* `FloerTheory.NegativeDefinite.exists_twist_topFirst`: the twists.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame FloerAnalysis.Degeneration
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {Q K : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S}
  {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1} (h : F.IsSmall Q K circ lo hi ch q hε hε') (hε20 : ε < 1 / 20)
  (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
  (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ)
  (Δ : MultiAnalyticData (F.quadruple h hS hc))

/-- A region of a pair of the quadruple has a point off all four families. -/
theorem exists_mem_region_notMem {i j : Fin 4} {R : Set S}
    (hR : R ∈ regions (range ∘ (F.quadruple h hS hc).curve i)
      (range ∘ (F.quadruple h hS hc).curve j)) :
    ∃ x ∈ R, ∀ l k, x ∉ range ((F.quadruple h hS hc).curve l k) := by
  obtain ⟨x, hx, rfl⟩ := hR
  have : CompactSpace S := hS.compactSpace
  have : LocallyConnectedSpace (F.quadruple h hS hc).Surface :=
    ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ l, IsClosed (⋃ k, range ((F.quadruple h hS hc).curve l k)) := fun l =>
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (((F.quadruple h hS hc).isCurveFamily_curve l).continuous k)).isClosed
  have hopen : IsOpen (offCurves (range ∘ (F.quadruple h hS hc).curve i)
      (range ∘ (F.quadruple h hS hc).curve j)) := ((hclosed i).union (hclosed j)).isOpen_compl
  obtain ⟨y, hy, hy'⟩ := (F.quadruple h hS hc).dense_compl_curves.exists_mem_open
    hopen.connectedComponentIn ⟨x, mem_connectedComponentIn hx⟩
  exact ⟨y, hy', fun l k hk => hy (mem_iUnion.2 ⟨l, mem_iUnion.2 ⟨k, hk⟩⟩)⟩

include hε20 in
/-- **The twists for the first top.**  There are points off the four families such that for any
system of its pair, near the complex structure, where the first top is a cycle modulo two and signs
are units, the twist by some signs at the points makes it a signed cycle of every multiplicity. -/
theorem exists_twist_topFirst :
    ∃ p : Fin t → S, (∀ i l k, p i ∉ range ((F.quadruple h hS hc).curve l k)) ∧
      ∀ obc : CoherentOrientation
          {J : (F.quadruple h hS hc).PathOn | (Δ.pairData 1 2 (by decide)).IsPath J}
          (torus (range ∘ (F.quadruple h hS hc).curve 1))
          (torus (range ∘ (F.quadruple h hS hc).curve 2)),
      ∃ V ∈ 𝓝 (complexStructurePath (d := (F.quadruple h hS hc).d)
          (SymmetricProductSpace (F.quadruple h hS hc).Surface (F.quadruple h hS hc).d)),
        ∀ J ∈ V, (Δ.pairData 1 2 (by decide)).IsPath J →
          (∀ (x y : (F.quadruple h hS hc).Generator 1 2)
            (φ : Cls ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2) x y),
            IsMaslovIndex (range ∘ (F.quadruple h hS hc).curve 1)
              (range ∘ (F.quadruple h hS hc).curve 2) φ 1 →
            ∀ O ∈ Orbits ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2) J φ,
              IsUnit (obc.diskSign (x := x) (y := y) J φ O)) →
          (∀ (y : (F.quadruple h hS hc).Generator 1 2) (n : ℤ),
            DiscLevels.count ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2)
              F.base J (h.topFirst hS hc) y n = 0) →
          ∃ s : Fin t → ℤˣ, ∀ o : CoherentOrientation
              {J : (F.quadruple h hS hc).PathOn | (Δ.pairData 1 2 (by decide)).IsPath J}
              (torus (range ∘ (F.quadruple h hS hc).curve 1))
              (torus (range ∘ (F.quadruple h hS hc).curve 2)),
            (∀ (x y : (F.quadruple h hS hc).Generator 1 2)
              (φ : Cls ((F.quadruple h hS hc).curve 1) ((F.quadruple h hS hc).curve 2) x y)
              (f : S → ℤ),
              IsDomain (range ∘ (F.quadruple h hS hc).curve 1)
                (range ∘ (F.quadruple h hS hc).curve 2) φ f →
                Orientation.HasSignRatio obc o φ (∏ i, s i ^ (f (p i) - f F.base))) →
            ∀ (y : (F.quadruple h hS hc).Generator 1 2) (n : ℤ),
              TriangleLevels.signedDiscs o J F.base (h.topFirst hS hc) y n = 0 := by
  have hε4 : ε < 1 / 4 := by linarith
  have hr := h.le_radius
  have hm : F.squeezedTorus ε (auxMeetCoord 1 2) ∈ F.auxMeets hε hε' 1 2 :=
    (F.mem_auxMeets_iff hε hε' hε4 hr (by decide)).2 (Or.inl rfl)
  obtain ⟨D, hD, -⟩ := F.exists_indexCount hε hε' hε20 hr hS hc (a := 1) (b := 2) (by decide)
    (by decide) hm (top := ⟨F.topFirst ε, F.topFirst_mem hε hε'⟩) (F.topFirst_eq_auxTuple ε)
  obtain ⟨T₀, hT⟩ := F.exists_isAuxTable hε hε' hε20 hr (a := 1) (b := 2) (by decide)
  choose p hp hoff using fun i : Fin t =>
    exists_mem_region_notMem h hS hc (i := 1) (j := 2) (T₀.region_mem (i, true))
  have hfam := F.isCurveFamily_auxFamilies hε hε' (by linarith) hr 1
  have hmark : F.auxMarked ε 1 2 = range ((F.quadruple h hS hc).pair 1 2 (by decide)).w := by
    ext x
    simp only [auxMarked, mem_insert_iff, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨⟨h1, -⟩, -⟩)
      exacts [⟨⟨0, Nat.one_pos⟩, rfl⟩, absurd h1 (by decide)]
    · rintro ⟨_, rfl⟩
      exact Or.inl rfl
  suffices main : ∀ W, W = range ((F.quadruple h hS hc).pair 1 2 (by decide)).w →
      ∀ (T : RegionTable (range ∘ F.auxFamilies hε hε' 1) (range ∘ F.auxFamilies hε hε' 2) W
        (Fin t × Bool) ((Fin t × Bool) ⊕ ↥(F.auxMeets hε hε' 1 2))),
      (∀ i, p i ∈ T.region (i, true)) →
      (∀ c k, T.quarter (.inl c) k = (Isotopy.lensQuarter c.2 k).map (Prod.mk c.1)) →
      (∀ q k, T.quarter (.inr q) k = none) →
      (∀ x ∈ torus (range ∘ F.auxFamilies hε hε' 1) ∩ torus (range ∘ F.auxFamilies hε hε' 2),
        Isotopy.LensTable.IsBandChoice T Sum.inl x) → _ by
    exact ⟨p, hoff, main _ hmark T₀ hp hT.quarter hT.quarter_meet fun x hx => hT.choice hfam hx⟩
  rintro _ rfl T hpT hq hq' hchoice obc
  exact exists_twist_weightCount_lenses
    (D := (F.quadruple h hS hc).pair 1 2 (by decide)) (T := T) Sum.inl_injective hq
    (fun c hc' k => by
      rcases c with c | q
      exacts [absurd ⟨c, rfl⟩ hc', hq' q k])
    rfl (fun x => hchoice x.1 x.2) (Δ.pairData 1 2 (by decide)) (h.topFirst hS hc)
    ⟨0, Nat.one_pos⟩
    (fun y φ n hμ hn => by
      have := hD y φ 1 n hμ hn
      omega)
    obc hpT

end FloerTheory.NegativeDefinite

end
