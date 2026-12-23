/-
Every torsion structure has a generator when each step carries the torsion parts over.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.BaseLines
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.CountingFrame

/-!
# Torsion parts along the wound circles

The winding of no circle has no periodic domain, so all its generators have torsion.  When each
further wound circle carries torsion generators to torsion generators and different parts to
different parts, so does the winding of all circles, and then every torsion structure of its
manifold has a generator there, and with another basepoint every structure with the right pairings
(Ozsváth and Szabó, *Holomorphic disks and three-manifold invariants: properties and applications*,
Section 10).  The count also shows that each torsion part meets the image of the last step.

## Main definitions

* `FloerTheory.TorsionNonvanishing.WindFrame.CarriesParts`: torsion parts go from one winding to
  another.

## Main results

* `FloerTheory.TorsionNonvanishing.WindFrame.IsWinding.isTorsionAt_empty`: no circle wound.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_lift_of_steps`: the steps together.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_mem_part_of_steps`: no torsion part is
  missed by the last step.
* `FloerTheory.TorsionNonvanishing.WindFrame.exists_mem_spinGenerators_of_steps`: the generators with
  any basepoint.
* `FloerTheory.TorsionNonvanishing.WindFrame.spinGenerators_nonempty_of_steps`: torsion structures.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  FloerTheory.GradingAgreement
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing.WindFrame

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

/-- For many turns torsion generators of some translate as flat as wanted of the winding of `A'` go
to torsion generators of any translate flat enough of the winding of `A`, and different parts to
different parts. -/
def CarriesParts (F : WindFrame X d k) (hd : 0 < d) (A' A : Finset (Fin k)) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ δ' : ℝ, 0 < δ' → ∃ δ : ℝ, 0 < δ ∧
    ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
      ∃ h', IsFlatTranslate δ' h' ∧ ∃ (hw' : F.IsWinding (-(N : ℤ)) h')
        (f : (hw'.isSmallTranslate.diagram hd A'
            (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
          (hw.isSmallTranslate.diagram hd A (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
        ∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
          ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x

/-- **The steps together.**  If each wound circle carries the torsion parts over, so does the
winding of any circles from a winding of no circle. -/
theorem exists_lift_of_steps (F : WindFrame X d k) (hd : 0 < d)
    (hstep : ∀ A : Finset (Fin k), ∀ j ∈ A, F.CarriesParts hd (A.erase j) A) (A : Finset (Fin k)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h, IsFlatTranslate δ h → ∀ hw : F.IsWinding (-(N : ℤ)) h,
        ∃ (h₀ : Fin d → ℝ → ℝ) (hw₀ : F.IsWinding (-(N : ℤ)) h₀)
          (lift : (hw₀.isSmallTranslate.diagram hd ∅
              (hw₀.isPreconnected _) F.z (hw₀.z_notMem _)).Generator →
            (hw.isSmallTranslate.diagram hd A
              (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
          (∀ x, IsTorsionAt _ (lift x)) ∧
            ∀ x y, lift y ∈ part _ (lift x) → y ∈ part _ x := by
  induction A using Finset.induction_on with
  | empty =>
    exact ⟨0, fun N _ => ⟨1, one_pos, fun h _ hw =>
      ⟨h, hw, id, hw.isTorsionAt_empty hd, fun _ _ h => h⟩⟩⟩
  | insert j A hj ih =>
    obtain ⟨N₁, h₁⟩ := ih
    have h₂ := hstep (insert j A) j (Finset.mem_insert_self j A)
    rw [Finset.erase_insert hj] at h₂
    obtain ⟨N₂, h₂⟩ := h₂
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨δ', hδ', h₁⟩ := h₁ N (by omega)
    obtain ⟨δ, hδ, h₂⟩ := h₂ N (by omega) δ' hδ'
    refine ⟨δ, hδ, fun h hflat hw => ?_⟩
    obtain ⟨h', hflat', hw', f, hf⟩ := h₂ h hflat hw
    obtain ⟨h₀, hw₀, lift, hlift, hinj⟩ := h₁ h' hflat' hw'
    exact ⟨h₀, hw₀, f ∘ lift, fun x => (hf _ (hlift x)).1,
      fun x y hxy => hinj x y ((hf _ (hlift x)).2 _ (hlift y) hxy)⟩

/-- **Each torsion part has an image of a step.** -/
theorem exists_mem_part_of_steps (F : WindFrame X d k) (hd : 0 < d)
    (hstep : ∀ A : Finset (Fin k), ∀ j ∈ A, F.CarriesParts hd (A.erase j) A)
    (A' A : Finset (Fin k)) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧
      ∀ h', IsFlatTranslate δ h' → ∀ (hw' : F.IsWinding (-(N : ℤ)) h') (h : Fin d → ℝ → ℝ)
        (hw : F.IsWinding (-(N : ℤ)) h)
        (f : (hw'.isSmallTranslate.diagram hd A'
            (hw'.isPreconnected _) F.z (hw'.z_notMem _)).Generator →
          (hw.isSmallTranslate.diagram hd A
            (hw.isPreconnected _) F.z (hw.z_notMem _)).Generator),
        (∀ x, IsTorsionAt _ x → IsTorsionAt _ (f x) ∧
          ∀ y, IsTorsionAt _ y → f y ∈ part _ (f x) → y ∈ part _ x) →
        ∀ x, IsTorsionAt (hw.isSmallTranslate.diagram hd A
          (hw.isPreconnected _) F.z (hw.z_notMem _)) x →
          ∃ y, IsTorsionAt _ y ∧ f y ∈ part _ x := by
  have := F.isOfType.compactSpace
  obtain ⟨N₀, hN₀⟩ := F.exists_lift_of_steps hd hstep A'
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hlifts⟩ := hN₀ N hN
  refine ⟨δ, hδ, fun h' hflat' hw' h hw f hf x hx => ?_⟩
  obtain ⟨h₀, hw₀, lift, hlift, hinj⟩ := hlifts h' hflat' hw'
  obtain ⟨Z, _, _, _, _, _, _, oZ, E₀, hE₀, hq⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw₀.isAttachingFamily ∅)
    (isTransversePair_of_crosses (hw₀.isSmallTranslate.crosses_lower_family ∅)) (ε := 1) (.inl rfl)
  obtain ⟨Y, _, _, _, _, _, _, o, E, ⟨hg, e, he, hl, hu, -⟩, -⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower)
    (hw.isAttachingFamily A)
    (isTransversePair_of_crosses (hw.isSmallTranslate.crosses_lower_family A)) (ε := 1) (.inl rfl)
  obtain ⟨y, m, hm⟩ := (F.count_of_lift hd hw₀.isSmallTranslate (hw₀.isPreconnected _)
    (hw₀.z_notMem _) hw.isSmallTranslate (hw.isPreconnected _) (hw.z_notMem _)
    (hq.2 hw₀.det_intersectionMatrix_ne_zero)
    (hw₀.isSmallTranslate.isDiagramOf_diagram hd _ _ hE₀) (f ∘ lift)
    (fun x => (hf _ (hlift x)).1)
    (fun x y hxy => hinj x y ((hf _ (hlift x)).2 _ (hlift y) hxy)) (by omega)
    (fun x _ => by simpa using he x) hl hu).1 x hx
  exact ⟨lift y, hlift y, -m, hm.symm⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **Each class with the right pairings has a torsion generator** on the windings by many turns,
with any basepoint, when for many turns each step carries the torsion parts over. -/
theorem exists_mem_spinGenerators_of_steps (F : WindFrame X d k) (hd : 0 < d)
    (hstep : ∀ A : Finset (Fin k), ∀ j ∈ A, F.CarriesParts hd (A.erase j) A)
    (A : Finset (Fin k)) (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ε : ℝ, 0 < ε ∧ ∀ h, IsFlatTranslate ε h →
      ∀ hw : F.IsWinding (-(N : ℤ)) h, ∀ (E : AnalyticDiagram o)
        (s : Manifold.VectorFieldClass (𝓡 3) Y) (e : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface)
        (hdd : E.genus + 1 - 1 = d), IsOrientationPreservingOn e univ →
        range (fun i => range (e ∘ F.lower i)) = range (range ∘ E.lower) →
        range (fun i => range (e ∘ F.family A (-(N : ℤ)) h i)) = range (range ∘ E.upper) →
        (∀ P : E.Surface → ℤ,
          IsPeriodicDomain univ (circleSet E.lower) (circleSet E.upper) {E.basepoint} P →
          HasChernPairing o E.lowerBody E.upperBody (fun i => E.inclusion ∘ E.lower i)
            (fun i => E.inclusion ∘ E.upper i) (extend E.inclusion P 0) s (2 * P (e F.z))) →
        ∃ x : (hw.isSmallTranslate.diagram hd A (hw.isPreconnected _) F.z
            (hw.z_notMem _)).Generator,
          IsTorsionAt _ x ∧ ∃ r, x.1 = SymmetricProductSpace.mk r ∧ ∃ y ∈ E.spinGenerators s,
            y.1 = SymmetricProductSpace.mk fun i => e (r (Fin.cast hdd i)) := by
  have := F.isOfType.compactSpace
  obtain ⟨N₀, hN₀⟩ := F.exists_lift_of_steps hd hstep A
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨δ, hδ, hlifts⟩ := hN₀ N hN
  refine ⟨δ, hδ, fun h hflat hw E s e hdd he hl hu hs => ?_⟩
  obtain ⟨h₀, hw₀, lift, hlift, hinj⟩ := hlifts h hflat hw
  obtain ⟨Z, _, _, _, _, _, _, oZ, E₀, hE₀, hq⟩ := exists_realisation F.isOfType
    (F.isAttachingFamily_lower F.z_notMem_lower) (hw₀.isAttachingFamily ∅)
    (isTransversePair_of_crosses (hw₀.isSmallTranslate.crosses_lower_family ∅)) (ε := 1) (.inl rfl)
  obtain ⟨y, r, hr, hy⟩ := (F.count_of_lift hd hw₀.isSmallTranslate (hw₀.isPreconnected _)
    (hw₀.z_notMem _) hw.isSmallTranslate (hw.isPreconnected _) (hw.z_notMem _)
    (hq.2 hw₀.det_intersectionMatrix_ne_zero)
    (hw₀.isSmallTranslate.isDiagramOf_diagram hd _ _ hE₀) lift hlift hinj hdd he hl hu).2 hs
  exact ⟨lift y, hlift y, r, hr, hy⟩

/-- **Every torsion structure has a generator** on the windings of all circles by many turns, when
for many turns each step carries the torsion parts over. -/
theorem spinGenerators_nonempty_of_steps (F : WindFrame X d k) (hd : 0 < d)
    (hstep : ∀ A : Finset (Fin k), ∀ j ∈ A, F.CarriesParts hd (A.erase j) A)
    {s : Manifold.VectorFieldClass (𝓡 3) Y} (hs : HasTorsionChernClass o s) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ε : ℝ, 0 < ε ∧ ∀ h, IsFlatTranslate ε h →
      F.IsWinding (-(N : ℤ)) h → ∀ E : AnalyticDiagram o,
        IsRealisedBy F.lower (F.family (firstIndices k k) (-(N : ℤ)) h) F.z 1 E →
          (E.spinGenerators s).Nonempty := by
  obtain ⟨N₀, hN₀⟩ := F.exists_mem_spinGenerators_of_steps hd hstep (firstIndices k k) o
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨ε, hε, hgen⟩ := hN₀ N hN
  refine ⟨ε, hε, fun h hflat hw E ⟨hg, e, he, hl, hu, hez⟩ => ?_⟩
  obtain ⟨-, -, -, -, y, hy, -⟩ := hgen h hflat hw E s e (by omega) (fun x _ => by simpa using he x)
    hl hu fun P hP => by
      rw [hez, hP.2.1 _ rfl, mul_zero]
      exact hasChernPairing_zero_of_torsion hs E hP
  exact ⟨y, hy⟩

end FloerTheory.TorsionNonvanishing.WindFrame

end
