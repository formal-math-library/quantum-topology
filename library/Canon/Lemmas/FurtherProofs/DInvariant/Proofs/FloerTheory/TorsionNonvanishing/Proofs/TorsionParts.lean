import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.BaseLines
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.TorsionNonvanishing.Proofs.CountingFrame

/-!
# Torsion parts along the wound circles

The winding of no circle has no periodic domain, so all its generators have torsion.  When each
further wound circle carries torsion generators to torsion generators and different parts to
different parts, so does the winding of all circles, and then every torsion structure of its
manifold has a generator there (Ozsváth and Szabó, *Holomorphic disks and three-manifold
invariants: properties and applications*, Section 10).  The count also shows that each torsion
part meets the image of the last step.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isTorsionAt_empty`:
  no circle wound.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_lift_of_steps`: the
  first steps together.
* `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.exists_mem_part_of_steps`: no
  torsion part is missed by the last step.
*
  `FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame.spinGenerators_nonempty_of_steps`:
  the generators. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.GradingAgreement FurtherProofs.DInvariant.FloerTheory.GradingAgreement

open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

open _root_.FloerTheory.TorsionNonvanishing

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d k : ℕ}
  {F : WindFrame X d k} {n : ℤ} {h : Fin d → ℝ → ℝ}

/-- **Without wound circles every generator has torsion.** -/
theorem IsWinding.isTorsionAt_empty (hw : F.IsWinding n h) (hd : 0 < d)
    (x : (hw.isSmallTranslate.diagram hd ∅ (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator) :
    IsTorsionAt (hw.isSmallTranslate.diagram hd ∅ (hw.isPreconnected _) F.z (hw.z_notMem _)) x := by
  let P := hw.isSmallTranslate.diagram hd ∅ (hw.isPreconnected _) F.z (hw.z_notMem _)
  have : Subsingleton (Fin P.k) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨Q, -, -, -, -, hQ, -⟩ := hw.exists_periodicBasis ∅
  let i : Fin P.k := ⟨0, Nat.one_pos⟩
  obtain ⟨M, hM⟩ := P.exists_grading_of_periodic_null i fun f hf p hp =>
    (hQ f ⟨hf.1, fun w hw' => hf.2.1 w ⟨i, (mem_singleton_iff.1 hw').symm⟩, hf.2.2⟩ p hp).trans
      Finset.sum_empty
  rintro m ⟨φ, μ, l, hμ, hl, rfl⟩
  have := hM x x φ μ (l i) hμ (hl i)
  rw [maslovDifference, Fintype.sum_subsingleton _ i]
  omega

/-- **The steps together.**  If for many turns each of the first `s` steps carries torsion
generators of some translate as flat as wanted to torsion generators of any translate flat enough,
and different parts to different parts, so does their composite from a winding of no circle. -/
theorem exists_lift_of_steps (F : WindFrame X d k) (hd : 0 < d) {s : ℕ}
    (hstep : ∀ t < s, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ δ' : ℝ, 0 < δ' → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∃ h', IsFlatTranslate δ' h' ∧ ∃ (hw' : F.IsWinding (-(N : ℤ)) h')
          (f : (hw'.isSmallTranslate.diagram hd (firstIndices k t)
              (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
            (hw.isSmallTranslate.diagram hd (firstIndices k (t + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
          ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
            ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∀ A, A = firstIndices k s → ∃ (h₀ : Fin d → ℝ → ℝ) (hw₀ : F.IsWinding (-(N : ℤ)) h₀)
          (lift : (hw₀.isSmallTranslate.diagram hd ∅
              (hw₀.isPreconnected _) F.z (hw₀.z_notMem _)).Generator →
            (hw.isSmallTranslate.diagram hd A
              (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
          (∀ x, IsTorsionAt _ (lift x)) ∧
            ∀ x y, lift y ∈ part _ (lift x) → y ∈ part _ x := by
  induction s with
  | zero =>
    refine ⟨0, fun N _ => ⟨1, one_pos, fun h _ hw A hA => ?_⟩⟩
    obtain rfl : A = ∅ := hA.trans (firstIndices_zero k)
    exact ⟨h, hw, id, hw.isTorsionAt_empty hd, fun _ _ h => h⟩
  | succ s ih =>
    obtain ⟨N₁, h₁⟩ := ih fun t ht => hstep t (by omega)
    obtain ⟨N₂, h₂⟩ := hstep s (by omega)
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨δ', hδ', h₁⟩ := h₁ N (by omega)
    obtain ⟨δ, hδ, h₂⟩ := h₂ N (by omega) δ' hδ'
    refine ⟨δ, hδ, fun h hflat hw A hA => ?_⟩
    subst hA
    obtain ⟨h', hflat', hw', f, hf⟩ := h₂ h hflat hw
    obtain ⟨h₀, hw₀, lift, hlift, hinj⟩ := h₁ h' hflat' hw' _ rfl
    exact ⟨h₀, hw₀, f ∘ lift, fun x => (hf _ (hlift x)).1,
      fun x y hxy => hinj x y ((hf _ (hlift x)).2 _ (hlift y) hxy)⟩

/-- **Each torsion part has an image of the last step.** -/
theorem exists_mem_part_of_steps (F : WindFrame X d k) (hd : 0 < d) {s : ℕ}
    (hstep : ∀ t < s, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ δ' : ℝ, 0 < δ' → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∃ h', IsFlatTranslate δ' h' ∧ ∃ (hw' : F.IsWinding (-(N : ℤ)) h')
          (f : (hw'.isSmallTranslate.diagram hd (firstIndices k t)
              (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
            (hw.isSmallTranslate.diagram hd (firstIndices k (t + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
          ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
            ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h', IsFlatTranslate δ h' → ∀ (hw' : F.IsWinding (-(N : ℤ)) h') (h : Fin d → ℝ → ℝ)
        (hw : F.IsWinding (-(N : ℤ)) h)
        (f : (hw'.isSmallTranslate.diagram hd (firstIndices k s)
            (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
          (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
            (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
        (∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
          ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x) →
        ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd (firstIndices k (s + 1))
          (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
          ∃ y, IsTorsionAt _ y ∧ f y ∈ part _ x := by
  have := F.isOfType.compactSpace
  obtain ⟨N₀, hN₀⟩ := F.exists_lift_of_steps hd hstep
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hlifts⟩ := hN₀ N hN
  refine ⟨δ, hδ, fun h' hflat' hw' h hw f hf x hx => ?_⟩
  obtain ⟨h₀, hw₀, lift, hlift, hinj⟩ := hlifts h' hflat' hw' _ rfl
  obtain ⟨Z, _, _, _, _, _, _, oZ, E₀, hE₀, hq⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw₀.isAttachingFamily ∅)
    (isTransversePair_of_crosses (hw₀.isSmallTranslate.crosses_lower_family ∅)) (ε := 1) (.inl rfl)
  obtain ⟨Y, _, _, _, _, _, _, o, E, hE, -⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower)
    (hw.isAttachingFamily (firstIndices k (s + 1)))
    (isTransversePair_of_crosses
      (hw.isSmallTranslate.crosses_lower_family (firstIndices k (s + 1)))) (ε := 1) (.inl rfl)
  obtain ⟨y, m, hm⟩ := (F.count_of_lift hd hw₀.isSmallTranslate (hw₀.isPreconnected _)
    (hw₀.z_notMem _) hw.isSmallTranslate (hw.isPreconnected _) (hw.z_notMem _)
    (hq.2 hw₀.det_intersectionMatrix_ne_zero)
    (hw₀.isSmallTranslate.isDiagramOf_diagram hd _ _ hE₀) (f ∘ lift)
    (fun x => (hf _ (hlift x)).1)
    (fun x y hxy => hinj x y ((hf _ (hlift x)).2 _ (hlift y) hxy)) hE).1 x hx
  exact ⟨lift y, hlift y, -m, hm.symm⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Every torsion structure has a generator** on the windings of all circles by many turns, when
for many turns each step carries the torsion parts over. -/
theorem spinGenerators_nonempty_of_steps (F : WindFrame X d k) (hd : 0 < d)
    (hstep : ∀ t < k, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ δ' : ℝ, 0 < δ' → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∃ h', IsFlatTranslate δ' h' ∧ ∃ (hw' : F.IsWinding (-(N : ℤ)) h')
          (f : (hw'.isSmallTranslate.diagram hd (firstIndices k t)
              (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
            (hw.isSmallTranslate.diagram hd (firstIndices k (t + 1))
              (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
          ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
            ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ε : ℝ, 0 < ε ∧ ∀ h, IsFlatTranslate ε h →
      F.IsWinding (-(N : ℤ)) h → ∀ E : AnalyticDiagram o,
        IsRealisedBy F.lower (F.family (firstIndices k k) (-(N : ℤ)) h) F.z 1 E →
          (E.spinGenerators s).Nonempty := by
  have := F.isOfType.compactSpace
  obtain ⟨N₀, hN₀⟩ := F.exists_lift_of_steps hd hstep
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hlifts⟩ := hN₀ N hN
  refine ⟨δ, hδ, fun h hflat hw E hE => ?_⟩
  rw [firstIndices_self] at hE
  obtain ⟨h₀, hw₀, lift, hlift, hinj⟩ := hlifts h hflat hw _ (firstIndices_self k).symm
  obtain ⟨Z, _, _, _, _, _, _, oZ, E₀, hE₀, hq⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw₀.isAttachingFamily ∅)
    (isTransversePair_of_crosses (hw₀.isSmallTranslate.crosses_lower_family ∅)) (ε := 1) (.inl rfl)
  exact F.spinGenerators_nonempty_of_lift hd hw₀.isSmallTranslate (hw₀.isPreconnected _)
    (hw₀.z_notMem _) hw.isSmallTranslate (hw.isPreconnected _) (hw.z_notMem _)
    (hq.2 hw₀.det_intersectionMatrix_ne_zero)
    (hw₀.isSmallTranslate.isDiagramOf_diagram hd _ _ hE₀) lift hlift hinj hE hs

end FurtherProofs.DInvariant.FloerTheory.TorsionNonvanishing.WindFrame

end
