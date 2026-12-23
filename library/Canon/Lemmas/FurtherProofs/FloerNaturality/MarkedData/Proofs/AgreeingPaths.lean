/-
The path of a diagram that agrees with another one up to the complex structure, read on the marked
surface.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Regular
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.CircleOrder
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.AgreeingDiagram
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedDiagram

/-!
# Paths of agreeing diagrams

Two diagrams with analytic data that agree up to the complex structure have the same circles in
another order.  So the second diagram is the first one with the complex structure of a marked
surface: a nearly symmetric path of the second diagram is a path of the data on the marked surface,
with the same counts of discs, and it is regular in low index there if the discs of low index of the
second diagram are cut out transversally.

## Main definition

* `FurtherProofs.FloerNaturality.markedPath`: the path on the marked surface.

## Main results

* `FurtherProofs.FloerNaturality.isPath_markedPath`: it is a path of the data.
* `FurtherProofs.FloerNaturality.isLowRegular_markedPath`: regularity.
* `FurtherProofs.FloerNaturality.levelCount_markedPath`: the counts.
-/

open scoped Manifold ContDiff ENNReal
open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- **A transversally cut out disc is regular.** -/
theorem isRegularDisc_of_stripRep {D : PointedDiagram} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (A : AnalyticData D) (hp : 2 < p) (hp' : p ≠ ⊤) (J : A.PathsOf)
    {x y : D.Generator} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : TR.IsDisc A J x y u)
    (htr : ∃ r : StripRep D.d (SymmetricProductSpace D.Surface D.d),
      r.IsOver (Quot.mk _ ⟨u, hu.1⟩ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1) ∧
      (∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧ r.IsLinearization J.1 ∧
      SurjOn (r.operator J.1) (stripSections D.d) (stripTargets D.d)) :
    TR.IsRegularDisc p J.1 (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1 u := by
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y J u hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, h, ξ, hξ⟩ := GLUA.hasDiscCharts A p J x y u hu
  obtain ⟨r, hr, hrm, hl, hs⟩ := htr
  exact FloerTheory.GenericPaths.isRegularDisc_of_surjOn hp hp' J.2.1 hu.1 hu.2 hsm hends h
    (TR.isStripCoeff_const h (EuclideanSpace ℝ (Fin 0)) J) hξ
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs A) J x y u hu Φ Ψ V W ρ R h ξ hξ).1
    hr hrm hl hs

/-- **Transversally cut out discs of low index are regular.** -/
theorem isLowRegular_of_hasRegularLowDiscs {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {E : AnalyticDiagram o} (hd : 0 < E.genus + 1 - 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {G : Set E.Generator} {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    (hreg : HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' G) K) :
    IsLowRegular (D := AnalyticBridge.pointed E hd) p G K := by
  intro x hx y hy φ μ hμ hμ1 u hu _
  have hd' := (TR.mem_moduliSpace_iff_isDisc (A := AnalyticBridge.data E hd) (J := ⟨K, hK⟩)).1 hu
  refine isRegularDisc_of_stripRep (AnalyticBridge.data E hd) hp hp' ⟨K, hK⟩ hd'.1 ?_
  obtain ⟨r, hr⟩ := hreg x.1 (mem_image_of_mem _ hx) y.1 (mem_image_of_mem _ hy) φ μ hμ1 hμ u hu
  obtain ⟨-, hw, rfl, -⟩ := hu
  exact ⟨r, hr⟩

/-- A path on the unordered tuples of `n'` points, read on those of `n = n'` points. -/
def castPath {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {n n' : ℕ} (e : n' = n) (K : EndomorphismPath 𝓘(ℝ, Fin n' → ℂ) (SymmetricProductSpace S n')) :
    EndomorphismPath 𝓘(ℝ, Fin n → ℂ) (SymmetricProductSpace S n) :=
  e ▸ K

/-- A map carries a tuple to the tuple of the images. -/
theorem map_eq_of_carries {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] {n : ℕ}
    {h : S → S'} {x : SymmetricProductSpace S n} {y : SymmetricProductSpace S' n}
    (hy : Carries h x y) : SymmetricProductSpace.map h x = y := by
  obtain ⟨p, σ, rfl, rfl⟩ := hy
  exact (SymmetricProductSpace.map_mk h p).trans
    ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨σ, rfl⟩)

variable {X : BasedThreeManifold} {D E : AnalyticDiagram X.orientation}
  {h : D.Surface ≃ₜ E.Surface} {F : D.SymProduct → E.SymProduct}

/-- A path of a diagram that agrees with `D` up to the complex structure, on the marked surface. -/
def markedPath (hA : AgreeUpToStructure D E h F) (K : E.StructurePath) :
    EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (markedSurface hA).Carrier (D.genus + 1 - 1)) :=
  castPath (S := E.Surface) (congrArg (· + 1 - 1) hA.1.1) K

/-- The identity of the tuples carries the same endomorphisms to both paths. -/
theorem mfderiv_map_markedPath (hA : AgreeUpToStructure D E h F) {K : E.StructurePath} {s : ℝ}
    {z : D.SymProduct} {v w : Fin (D.genus + 1 - 1) → ℂ}
    (hK : (show Fin (E.genus + 1 - 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F z v) =
      K s (F z)
        (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (E.genus + 1 - 1) → ℂ) F z w)) :
    (show Fin (D.genus + 1 - 1) → ℂ from
        mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace.map (markedSurface hA).map) z v) =
      markedPath hA K s (SymmetricProductSpace.map (markedSurface hA).map z)
        (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace.map (markedSurface hA).map) z w) := by
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  obtain rfl : F = SymmetricProductSpace.map h :=
    funext fun x => (map_eq_of_carries (hA.2.1 x)).symm
  exact hK

variable (hd : 0 < D.genus + 1 - 1)

/-- The marked surface carries the same area form. -/
theorem area_markedSurface (hA : AgreeUpToStructure D E h F) (q : E.Surface) (v w : ℂ) :
    (markedData (D := AnalyticBridge.pointed D hd) (markedSurface hA)
        (AnalyticBridge.data D hd)).metric.inner q (Complex.I * v) w =
      E.metric.inner q (Complex.I * v) w := by
  obtain ⟨p, rfl⟩ := h.surjective q
  obtain ⟨v, rfl⟩ : ∃ v' : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (markedSurface hA).map p v') =
    v := ModuliTransport.mfderiv_surjective (markedSurface hA).map p v
  obtain ⟨w, rfl⟩ : ∃ w' : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (markedSurface hA).map p w') =
    w := ModuliTransport.mfderiv_surjective (markedSurface hA).map p w
  exact (metric_markedData (D := AnalyticBridge.pointed D hd) (markedSurface hA)
    (AnalyticBridge.data D hd) p v w).trans (hA.2.2.2.2 p v w).symm

/-- **The path on the marked surface is one of the data.** -/
theorem isPath_markedPath (hA : AgreeUpToStructure D E h F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K) :
    (markedData (D := AnalyticBridge.pointed D hd) (markedSurface hA)
      (AnalyticBridge.data D hd)).IsPath (markedPath hA K) := by
  have harea := area_markedSurface hd hA
  have hV := nearDiagonal_markedData (D := AnalyticBridge.pointed D hd) (markedSurface hA)
    (AnalyticBridge.data D hd)
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  have hnd : symmetricHomeomorph (markedSurface hA).map '' D.nearDiagonal = nd := by
    have h1 : F = symmetricHomeomorph (markedSurface hA).map := funext fun x =>
      (map_eq_of_carries (hA.2.1 x)).symm
    have h2 : F ⁻¹' nd = D.nearDiagonal := hA.2.2.2.1
    exact (congrArg (image _) (h2.symm.trans (congrArg (· ⁻¹' nd) h1))).trans
      (image_preimage_eq _ (symmetricHomeomorph (markedSurface hA).map).surjective)
  obtain ⟨h1, h2, h3⟩ := hK
  refine ⟨h1, fun s hs x hx v => h2 s hs x (hnd.subset (hV.subset hx)) v,
    fun s hs p hp v w hv hw => ?_⟩
  exact lt_of_lt_of_eq (h3 s hs p (fun h => hp (hV.symm.subset (hnd.symm.subset h))) v w hv hw)
    (Finset.sum_congr rfl fun k _ => (harea (p k) (v k) (w k)).symm)

/-- **The counts on the marked surface** are those of the diagram that agrees with `D`. -/
theorem levelCount_markedPath (hA : AgreeUpToStructure D E h F) (K : E.StructurePath)
    {x y : D.Generator} {x' y' : E.SymProduct} (hx : Carries h x.1 x') (hy : Carries h y.1 y')
    (n : ℤ) :
    levelCount SymmetricProductSpace.mk
        (range ∘ (markedDiagram (AnalyticBridge.pointed D hd) (markedSurface hA)).lower)
        (range ∘ (markedDiagram (AnalyticBridge.pointed D hd) (markedSurface hA)).upper)
        ((markedSurface hA).map D.basepoint) (markedPath hA K)
        (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) x).1
        (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) y).1 n =
      levelCount SymmetricProductSpace.mk (range ∘ E.lower) (range ∘ E.upper) E.basepoint K
        x' y' n := by
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
  have hbp : h D.basepoint = E.basepoint := hA.1.2.2.2.2.2.2
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  have h1 : (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) x).1 = x' :=
    map_eq_of_carries hx
  have h2 : (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) y).1 = y' :=
    map_eq_of_carries hy
  rw [h1, h2]
  have h3 := levelCount_of_perm (S := S') (a := range ∘ fun i => h ∘ D.lower i)
    (b := range ∘ fun i => h ∘ D.upper i) (a' := range ∘ lo) (b' := range ∘ up) (π := π) (ρ := ρ)
    hπ hρ bp K x' y' n
  refine Eq.trans ?_ h3.symm
  exact congrArg (fun p => levelCount SymmetricProductSpace.mk (range ∘ fun i => h ∘ D.lower i)
    (range ∘ fun i => h ∘ D.upper i) p K x' y' n) hbp

/-- **The path on the marked surface is regular in low index**, if the discs of low index of the
diagram that agrees with `D` are cut out transversally. -/
theorem isLowRegular_markedPath {s : X.SpinClass} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hA : AgreeUpToStructure D E h F) {K : E.StructurePath}
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk E.nearDiagonal E.metric K)
    (hreg : HasRegularLowDiscs (range ∘ E.lower) (range ∘ E.upper)
      (Subtype.val '' E.spinGenerators s) K) :
    IsLowRegular (D := markedDiagram (AnalyticBridge.pointed D hd) (markedSurface hA)) p
      (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) '' D.spinGenerators s)
      (markedPath hA K) := by
  have hmem : ∀ x ∈ D.spinGenerators s, ∃ y ∈ E.spinGenerators s, Carries h x.1 y.1 :=
    fun x hx => (exists_carries hA.1 x).imp fun y hy =>
      ⟨mem_spinGenerators_of_carries hA.1 hy hx, hy⟩
  obtain ⟨π, ρ, hπ, hρ⟩ := exists_equiv_circles hA.1
  have hlow := isLowRegular_of_hasRegularLowDiscs (E := E) (by rw [hA.1.1]; exact hd) hp hp' hK
    hreg
  obtain ⟨g, lb, ub, S', inc, lo, up, bp, isD, sph, ma, nd, me, ex, mr, bm, dc⟩ := E
  obtain rfl : g = D.genus := hA.1.1
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ φ μ hμ hμ1 u ⟨hac, hw, rfl, hol⟩ hne
  obtain ⟨⟨x', hx'⟩, hx's, hxx⟩ := hmem x hx
  obtain ⟨⟨y', hy'⟩, hy's, hyy⟩ := hmem y hy
  obtain rfl : (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) x).1 = x' :=
    map_eq_of_carries hxx
  obtain rfl : (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) y).1 = y' :=
    map_eq_of_carries hyy
  have hT : torus (range ∘ lo) = torus (range ∘ fun i => h ∘ D.lower i) := torus_eq_of_perm hπ
  have hU : torus (range ∘ up) = torus (range ∘ fun i => h ∘ D.upper i) := torus_eq_of_perm hρ
  have hw' : IsWhitneyDisk (torus (range ∘ lo)) (torus (range ∘ up))
      (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) x).1
      (markedGenerator (AnalyticBridge.pointed D hd) (markedSurface hA) y).1 u := by
    rw [hT, hU]
    exact hw
  exact isRegularDisc_congr hT hU (hlow ⟨_, hx'⟩ hx's ⟨_, hy'⟩ hy's (Quot.mk _ ⟨u, hw'⟩) μ
    (isMaslovIndex_of_perm hπ hρ hw hw' hμ) hμ1 u ⟨hac, hw', rfl, hol⟩ hne)

end FurtherProofs.FloerNaturality
