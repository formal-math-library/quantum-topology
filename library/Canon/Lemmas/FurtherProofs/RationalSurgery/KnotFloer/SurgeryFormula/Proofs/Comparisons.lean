/-
The comparisons of all classes from one level at a time.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.Geometry

/-!
# The comparisons of the classes from levels

Where the Alexander grading of the knot is `κ` above the level of the generators, the classes of the
surgery are the residues of `q` times `κ` less the label, and the residue `i` has the labels
`⌊(i + n k) / q⌋`.  One grading of all generators is relative on every class, so the
comparisons of all classes follow when arbitrarily high levels give, at one path and one knot
complex each, the data of every residue in that grading.

## Main definitions

* `KnotFloer.SurgeryFormula.HasLevelComparisons`: one level with the data of every residue.

## Main results

* `KnotFloer.SurgeryFormula.hasClassComparisons_of_levels`: the comparisons of all classes.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- *The data of every residue at levels above `N₁`*: some level has one regular path of some data
of the surgery and one knot complex with the property `P` at which, in the grading `gr`, the class
where `q` times the label is `q κ - i` compares with the cone of the labels `⌊(i + n k) / q⌋`, for
each residue `i`. -/
def HasLevelComparisons (G : SurgeryGeometry T q n) (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (Hw : ℝ → ℝ)
    (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
    {U₁ U₂ : Set Y} {j : G.S → Y}
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    (P : KnotComplex (G.knotDiagram A₁ hc₁).Generator → Prop)
    (gr : (G.surgeryDiagram A hc).Generator → ℤ) (κ : ℤ) (N₁ : ℕ) : Prop :=
  let D := G.surgeryDiagram A hc
  ∃ N ≥ N₁, ∃ (C : KnotComplex (G.knotDiagram A₁ hc₁).Generator) (hC : HasFlipEquivalence C),
    P C ∧ ∃ (A' : AnalyticData G.surgeryPair) (J' : D.StructurePath),
      FlavourLevels.IsPlusRegular A' J' ∧ ∀ i : ℕ, i < n.natAbs →
        let S : Set D.Generator := {x | (q : ZMod n.natAbs) * surgeryLabel n.natAbs
          (shiftedFamily G.F G.φ G.γ) (update (fun k s => M k (s, shiftHeight G.φ s)) G.F.μ Hw)
          x.1 = ((q * κ - i : ℤ) : ZMod n.natAbs)}
        Nonempty (SurgeryComparisonData hC (fun k => ((i : ℤ) + |n| * k) / q) n.sign
          (fun k => coneShift (fun l => ((i : ℤ) + n * l) / q) 1 (n.sign * k))
          (fun x y : S => levelCount SymmetricProductSpace.mk (range ∘ D.lower)
            (range ∘ D.upper) D.basepoint J' (x.1 : D.SymProduct) (y.1 : D.SymProduct))
          (fun x : S => gr x.1) N)

/-- **The comparisons of all classes from levels**, for either family of labels: the grading of
all generators exists as the surgery is a rational homology sphere. -/
theorem hasClassComparisons_of_levels [CompactSpace Y] (hz : T.IsZeroFramed) (hn : n ≠ 0)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o) {s : ℕ → ℤ → ℤ} (hs : ∀ i k, s i k = ((i : ℤ) + n * k) / q)
    (hlevel : ∀ (G : SurgeryGeometry T q n) (Hb : Fin (G.t + 1) → ℝ → ℝ)
      (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ) (Hw : ℝ → ℝ), G.F.IsBandLifts Hb M →
      IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R →
      IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
        (M G.F.μ) R Hw →
      ∃ κ : ℤ, ∀ (A₁ : AnalyticData G.knotPair) (A : AnalyticData G.surgeryPair)
        (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
        (U₁ U₂ : Set Y) (j : G.S → Y)
        (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j),
        IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint →
        (G.surgeryDiagram A hc).IsAdmissible →
        ∀ P : KnotComplex (G.knotDiagram A₁ hc₁).Generator → Prop,
          (∀ A₂ : AnalyticData G.knotPair,
            SurgeryFormula.HoldsForKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint P) →
          ∀ gr : (G.surgeryDiagram A hc).Generator → ℤ,
            (∀ S, (G.surgeryDiagram A hc).IsRelativeGrading S gr) →
            ∀ N₁, HasLevelComparisons G M Hw A₁ A hc₁ hc P gr κ N₁) :
    HasClassComparisons T q n s o := by
  intro G Hb M R Hw hM hR hHw
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.2 hn⟩
  obtain ⟨κ, hlevel⟩ := hlevel G Hb M R Hw hM hR hHw
  refine ⟨fun i => ((q * κ - (i : ℕ) : ℤ) : ZMod n.natAbs), ⟨fun i i' h => ?_, fun x =>
    ⟨⟨((q * κ : ℤ) - x : ZMod n.natAbs).val, ZMod.val_lt _⟩, by simp⟩⟩, ?_⟩
  · simp only [Int.cast_sub, sub_right_inj, Int.cast_natCast] at h
    have := congrArg ZMod.val h
    rwa [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt i'.isLt, Fin.val_inj] at this
  intro A₁ A H₁ H₂ ι hc₁ U₁ U₂ j hc hK hadm P hP i D S
  have hsign : n * n.sign = |n| := by rw [mul_comm, Int.sign_mul_self_eq_abs]
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨gr, hgr⟩ := RationalGrading.exists_isRelativeGrading
    (hY.isRationalHomologySphere hz hn) D G.t.succ_pos
  refine ⟨⟨gr, hgr S⟩, fun N₁ => ?_⟩
  obtain ⟨N, hN, C, hC, hPC, A', J', hreg, hdata⟩ :=
    hlevel A₁ A H₁ H₂ ι hc₁ U₁ U₂ j hc hK hadm P hP gr hgr N₁
  refine ⟨N, hN, C, hC, hPC, A', J', hreg, ?_⟩
  have e₁ : (fun k => s i (n.sign * k)) = fun k => (((i : ℕ) : ℤ) + |n| * k) / q := by
    funext k
    rw [hs, ← mul_assoc, hsign]
  have e₂ : (fun k => coneShift (s i) 1 (n.sign * k)) =
      fun k => coneShift (fun l => (((i : ℕ) : ℤ) + n * l) / q) 1 (n.sign * k) := by
    rw [show s i = _ from funext (hs i)]
  rw [e₁, e₂]
  exact hdata i i.isLt

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
