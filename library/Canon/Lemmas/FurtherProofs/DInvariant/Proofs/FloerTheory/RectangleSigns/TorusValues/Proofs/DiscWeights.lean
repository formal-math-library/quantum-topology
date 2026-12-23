import Canon.Lemmas.FloerTheory.SignedRectangles.Proofs.WeightedCounts
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.RectangleSigns.TorusValues.Proofs.LabelWeights

/-!
# The weights of the discs of the upper pairs

A class of discs of two of the three upper families has label zero, so its weight at the two
points beside the meridian is one.  So one more weight at these points changes none of the
weighted signed discs of these pairs, and a weighted cycle stays one.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.jumpWeight_upperDisc`: the weight is one.
* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.weightedDiscs_option_eq`: a further weight of
  one changes nothing.
* `FurtherProofs.DInvariant.FloerTheory.RectangleSigns.weightedDiscs_upper_eq_zero`: cycles stay
  cycles.
-/

open Set Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

open FloerAnalysis.Degeneration (Gen Cls Disc)

open FloerAnalysis.Surgery FloerAnalysis.Surgery.TriangleFrame

open FloerTheory.SignedRectangles (jumpWeight multiWeight weightedDiscs)

open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.RectangleSigns

open _root_.FloerTheory.RectangleSigns

/-- **A further weight of one changes nothing.** -/
theorem weightedDiscs_option_eq {N : ℕ} {D : MultiDiagram N} {a b : Fin N} {R : Type*}
    [CommRing R] (u : Rˣ) {P Q : D.Surface} {ι : Type*} [Fintype ι] (us : ι → Rˣ)
    (Ps Qs : ι → D.Surface)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (os : CoherentOrientation 𝒥 (HeegaardFloer.torus (range ∘ D.curve a))
      (HeegaardFloer.torus (range ∘ D.curve b)))
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) (p : D.Surface)
    (x y : D.Generator a b) (k : ℤ)
    (hone : ∀ t : Disc (D.curve a) (D.curve b) J x y,
      jumpWeight (R := R) u (IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) P t.1.1)
        (IsClassMultiplicity (range ∘ D.curve a) (range ∘ D.curve b) Q t.1.1) = 1) :
    weightedDiscs (Option.elim' u us) (Option.elim' P Ps) (Option.elim' Q Qs) os J p x y k =
      weightedDiscs us Ps Qs os J p x y k := by
  simp only [weightedDiscs, DiscLevels.weightCount, multiWeight, Fintype.prod_option,
    Option.elim'_none, Option.elim'_some, hone, one_mul]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {t : ℕ} {F : TriangleFrame S t} {ε : ℝ} {hε : 0 < ε} {hε' : ε ≤ 1}

/-- **A class of discs of two upper families has weight one.** -/
theorem jumpWeight_upperDisc (hε4 : ε < 1 / 4) (hr : ε ≤ F.radius) {R : Type*} [CommRing R]
    (u : Rˣ) {a b : Fin 4} (ha : a ≠ 0) (hab : a < b)
    {x y : Gen (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b)}
    (φ : Cls (F.auxFamilies hε hε' a) (F.auxFamilies hε hε' b) x y) :
    jumpWeight u
      (IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
        (FloerTheory.RectangleSigns.meridianPoint F ε true) φ)
      (IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a) (range ∘ F.auxFamilies hε hε' b)
        (FloerTheory.RectangleSigns.meridianPoint F ε false) φ) = 1 := by
  have hε2 : ε < 1 / 2 := by linarith
  have hb : b ≠ 0 := fun h => absurd (h ▸ hab) (by simp)
  obtain ⟨f, hf, hi, hj, hmult⟩ := Plus.exists_discDomain
    (F.isCurveFamily_auxFamilies hε hε' hε2 hr a) (F.isCurveFamily_auxFamilies hε hε' hε2 hr b) φ
  rw [jumpWeight_eq_meridianJump u
      (M := fun p n => IsClassMultiplicity (range ∘ F.auxFamilies hε hε' a)
        (range ∘ F.auxFamilies hε hε' b) p φ n) (g := f) fun c n =>
        hmult _ ((meridianPoint_notMem F hε hε' hε2 hr c).2 a)
          ((meridianPoint_notMem F hε hε' hε2 hr c).2 b) n,
    meridianJump_eq_label_fst F hf hε hε' hε2 hr
      (F.pair_subset_biUnion hε hε' (A := ({0}ᶜ : Set (Fin 4))) ha hb),
    (F.label_of_disc hε hε' hε4 hr hab hf hi hj).1, Prod.fst_zero, zpow_zero, Units.val_one]

/-- **Cycles stay cycles.**  Where the weighted discs of an upper pair from `x` vanish, they do
so with one more weight at the points beside the meridian. -/
theorem weightedDiscs_upper_eq_zero {hε8 : ε < 1 / 8} {hr : ε ≤ F.radius}
    {hS : _root_.Surface.IsOfType S (t + 1) 0 0}
    {hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ} {R : Type*} [CommRing R]
    (u : Rˣ) {ι : Type*} [Fintype ι] (us : ι → Rˣ)
    (Ps Qs : ι → (F.auxQuadruple hε hε' hε8 hr hS hc).Surface) {a b : Fin 4} (ha : a ≠ 0)
    (hab : a < b)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
      (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hc).d))}
    (os : CoherentOrientation 𝒥
      (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve a))
      (HeegaardFloer.torus (range ∘ (F.auxQuadruple hε hε' hε8 hr hS hc).curve b)))
    (J : EndomorphismPath 𝓘(ℝ, Fin (F.auxQuadruple hε hε' hε8 hr hS hc).d → ℂ)
      (SymmetricProductSpace (F.auxQuadruple hε hε' hε8 hr hS hc).Surface
        (F.auxQuadruple hε hε' hε8 hr hS hc).d))
    (p : (F.auxQuadruple hε hε' hε8 hr hS hc).Surface)
    (x y : (F.auxQuadruple hε hε' hε8 hr hS hc).Generator a b) (k : ℤ)
    (h0 : weightedDiscs us Ps Qs os J p x y k = 0) :
    weightedDiscs (D := F.auxQuadruple hε hε' hε8 hr hS hc) (Option.elim' u us)
      (Option.elim' (FloerTheory.RectangleSigns.meridianPoint (S := S) F ε true) Ps)
      (Option.elim' (FloerTheory.RectangleSigns.meridianPoint (S := S) F ε false)
          Qs) os J p x y k = 0 :=
  (weightedDiscs_option_eq u us Ps Qs os J p x y k fun d =>
    jumpWeight_upperDisc (by linarith) hr u ha hab d.1.1).trans h0

end FurtherProofs.DInvariant.FloerTheory.RectangleSigns

end
