/-
The degrees and the counts of the knot complex at the levels of a surgery.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTargetSquare
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SweepCounts

/-!
# The knot complex of a geometry at the levels

Any two generators of the diagram of the knot are joined by a class of discs, and such a class
fixes the difference of their Maslov degrees.  So the two degrees of a copy differ boundedly,
independently of the data and the path, and the Maslov grading is, up to one constant, any grading
that is relative at the basepoint of the surgery, where the classes have the multiplicity that they
have at `w`.  The entries of the differential are the counts of discs by their multiplicity at `w`,
and, moved by the drop of the Alexander grading, the counts by their multiplicity at `z`.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.isClassMultiplicity_core_base`: one multiplicity at
  the two basepoints.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_degreeBound`: the bound of the degrees.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_maslov_eq`: the constant of the Maslov grading.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.count_wPoint_eq`: the counts at `w`.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.count_zPoint_eq`: the counts at `z`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  FloerAnalysis.FlavourLevels HeegaardFloer HeegaardFloer.CurveFamily Finsupp
open FloerAnalysis.Degeneration (Gen existsUnique_mult)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open _root_.KnotFloer
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **One multiplicity** of a class of the cores at `w` and at the basepoint of the surgery. -/
theorem isClassMultiplicity_core_base {x y : SymmetricProductSpace G.S (G.t + 1)}
    (ψ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) x y) (i : ℤ) :
    IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint ψ i ↔
      IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.p ψ i :=
  G.first.isClassMultiplicity_core_wPoint G ψ i

/-- The generators of the diagram of the knot are finitely many. -/
private theorem finite_gen : Finite (Gen G.F.lower G.F.core) :=
  (finite_generators G.F.isCurveFamily_lower G.F.isCurveFamily_core
    (G.first.crosses 0 3 (by decide))).to_subtype

/-- The two basepoints of the knot lie off the circles. -/
private theorem wPoint_mem_offCurves :
    G.F.wPoint ∈ offCurves (range ∘ G.F.lower) (range ∘ G.F.core) ∧
      G.F.zPoint ∈ offCurves (range ∘ G.F.lower) (range ∘ G.F.core) :=
  ⟨WindingFrame.mid_mem_offCurves (G.F.notMem_lower (by norm_num))
      (G.F.notMem_core (by norm_num) (by norm_num)),
    WindingFrame.mid_mem_offCurves (G.F.notMem_lower (by norm_num))
      (G.F.notMem_core (by norm_num) (by norm_num))⟩

/-- Two generators are joined by a class with an index and a multiplicity at `w`. -/
private theorem exists_class (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (x y : Gen G.F.lower G.F.core) :
    ∃ (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) x.1 y.1) (μ k : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ ∧
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint φ k := by
  obtain ⟨φ, f, -, μ, hf, hμ, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf
    (G.frame.isKnotDiagramOf_tripleW G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq G.preserves
      0 0) x y
  exact ⟨φ, μ, f G.F.wPoint, hμ, (hf G.F.wPoint G.wPoint_mem_offCurves.1 _).2 rfl⟩

variable {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
    (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
    (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι}

section Complex

variable {A₂ : AnalyticData G.knotPair}
  {J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
    TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
  {C : KnotComplex (Gen G.F.lower G.F.core)}
  (hC : IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C)

include hC

/-- **The Maslov grading is relative at `w`.** -/
theorem maslov_relative (v v' : Gen G.F.lower G.F.core)
    (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) v.1 v'.1) (μ k : ℤ)
    (hμ : IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ)
    (hk : IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint φ k) :
    μ - 2 * k = C.maslov v - C.maslov v' := by
  obtain ⟨_, _, h⟩ := hC
  exact (h.relative.1 v v' φ μ k hμ hk).symm

/-- The differential is the count of the discs at `w`. -/
theorem differential_eq_minusDifferential :
    C.differential = minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
      (fun _ : Fin 1 => G.F.wPoint) J := by
  obtain ⟨_, _, h⟩ := hC
  exact h.differential_eq

/-- The drop of the Alexander grading is the multiplicity at `z` less that at `w`. -/
private theorem alexander_relative (v v' : Gen G.F.lower G.F.core)
    (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) v.1 v'.1) (k l : ℤ)
    (hk : IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint φ k)
    (hl : IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.zPoint φ l) :
    C.alexander v - C.alexander v' = l - k := by
  obtain ⟨_, _, h⟩ := hC
  exact h.relative.2 v v' φ k l hk hl

variable (hfin : ∀ v v' : Gen G.F.lower G.F.core, Finite (MinusDifferential.IndexOneDiscs
  SymmetricProductSpace.mk (range ∘ G.F.lower) (range ∘ G.F.core) J v.1 v'.1))

include hfin

/-- **The counts at `w`** are the entries of the differential. -/
theorem count_wPoint_eq (x y : Gen G.F.lower G.F.core) (j : ℕ) :
    DiscLevels.count G.F.lower G.F.core G.F.wPoint J x y j =
      (C.differential (single x 1) y).coeff (single 0 j) := by
  have := G.finite_gen
  rw [G.differential_eq_minusDifferential hC]
  exact (DiscLevels.coeff_minusDifferential (hfin x y) j).symm

/-- **The counts at `z`** are the entries of the differential moved by the drop of the Alexander
grading, when no disc of index one is negative at `w`. -/
theorem count_zPoint_eq (hnn : ∀ (v v' : Gen G.F.lower G.F.core)
      (o : MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ G.F.lower)
        (range ∘ G.F.core) J v.1 v'.1) k,
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ G.F.lower) (range ∘ G.F.core)
        G.F.wPoint o.1.1 k → 0 ≤ k)
    (x y : Gen G.F.lower G.F.core) (j : ℤ) :
    DiscLevels.count G.F.lower G.F.core G.F.zPoint J x y j =
      coeffCounts C.differential (Equiv.refl _) (fun v => C.alexander v - C.alexander x) x y j := by
  obtain ⟨hw, hz⟩ := G.wPoint_mem_offCurves
  simp only [coeffCounts, Equiv.refl_apply]
  rcases lt_or_ge j 0 with hj | hj
  · rw [DiscLevels.count_of_neg x y hj]
    by_cases hi : 0 ≤ j + (C.alexander y - C.alexander x)
    · refine Eq.trans ?_ (if_pos hi).symm
      by_contra hne
      have := C.alexander_differential x y _ (MvPolynomial.mem_support_iff.2 (Ne.symm hne))
      simp only [single_eq_same] at this
      omega
    · exact (if_neg hi).symm
  -- one class gives both multiplicities
  have key : ∀ (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) x.1 y.1),
      (∀ k, IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.zPoint φ k ↔ k = j) ↔
        ∀ k, IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint φ k ↔
          k = j + (C.alexander y - C.alexander x) := fun φ => by
    obtain ⟨k, hk, hku⟩ := existsUnique_mult φ hw
    obtain ⟨l, hl, hlu⟩ := existsUnique_mult φ hz
    have := G.alexander_relative hC x y φ k l hk hl
    refine ⟨fun h i => ⟨fun hi => ?_, fun hi => ?_⟩, fun h i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · have := (h l).1 hl
      have := hku i hi
      omega
    · have := (h l).1 hl
      rwa [show i = k by omega]
    · have := (h k).1 hk
      have := hlu i hi
      omega
    · have := (h k).1 hk
      rwa [show i = l by omega]
  by_cases hi : 0 ≤ j + (C.alexander y - C.alexander x)
  · refine Eq.trans ?_ (if_pos hi).symm
    rw [← G.count_wPoint_eq hC hfin, Int.toNat_of_nonneg hi]
    simp only [DiscLevels.count, levelCount, if_neg (not_lt.2 hi), if_neg (not_lt.2 hj)]
    congr 1
    funext φ
    exact propext (and_congr_right fun _ => key φ)
  · refine Eq.trans ?_ (if_neg hi).symm
    by_contra hne
    simp only [DiscLevels.count, levelCount, if_neg (not_lt.2 hj)] at hne
    obtain ⟨φ, hμ, ⟨-, hk⟩, O, hO⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
    exact hi (hnn x y ⟨⟨φ, hμ⟩, O, hO⟩ _ (((key φ).1 hk _).2 rfl))

end Complex

/-- **The bound of the degrees**: the degree of a copy at `w` exceeds that at `z` by less than
twice the level, above one bound for all data, paths and complexes. -/
theorem exists_degreeBound (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (Hb : Fin (G.t + 1) → ℝ → ℝ) (κ : ℤ) :
    ∃ W : ℤ, 0 ≤ W ∧ ∀ (A₂ : AnalyticData G.knotPair)
      (J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
      (C : KnotComplex (Gen G.F.lower G.F.core)),
      IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C →
      (∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ) →
      ∀ N : ℕ, W ≤ N → ∀ x y : Gen G.F.lower G.F.core,
        columnDegree C (Equiv.refl _) y - rowDegree C (Equiv.refl _) x + 1 < 2 * (N : ℤ) := by
  have := G.finite_gen
  have := Fintype.ofFinite (Gen G.F.lower G.F.core)
  choose φ μ k hμ hk using G.exists_class ho
  let val : Gen G.F.lower G.F.core × Gen G.F.lower G.F.core → ℤ := fun p =>
    |μ p.2 p.1 - 2 * k p.2 p.1 + 2 * (G.F.coreGrading Hb p.1.1 + κ) + 1|
  have hval : ∀ p, 0 ≤ val p := fun _ => abs_nonneg _
  refine ⟨∑ p, val p + 1, by linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hval p],
    fun A₂ J C hC hA N hN x y => ?_⟩
  have h₁ := G.maslov_relative hC y x (φ y x) _ _ (hμ y x) (hk y x)
  have h₂ : val (x, y) ≤ ∑ p, val p :=
    Finset.single_le_sum (fun p _ => hval p) (Finset.mem_univ _)
  have h₃ := le_abs_self (μ y x - 2 * k y x + 2 * (G.F.coreGrading Hb x.1 + κ) + 1)
  have h₄ := hval (x, y)
  simp only [val] at h₂ h₄
  simp only [columnDegree, rowDegree, Equiv.refl_apply, hA]
  linarith

/-- **The constant of the Maslov grading**: it differs by one constant from every grading that is
relative at the basepoint of the surgery. -/
theorem exists_maslov_eq (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {A₂ : AnalyticData G.knotPair}
    {J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {C : KnotComplex (Gen G.F.lower G.F.core)}
    (hC : IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C)
    (Me : Gen G.F.lower G.F.core → ℤ)
    (hMe : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ G.F.core)) x.1 x'.1) (μ e : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.p φ e →
          Me x - Me x' = μ - 2 * e) :
    ∃ σ : ℤ, ∀ v, C.maslov v = Me v + σ := by
  rcases isEmpty_or_nonempty (Gen G.F.lower G.F.core) with hE | ⟨⟨v₀⟩⟩
  · exact ⟨0, fun v => isEmptyElim v⟩
  · refine ⟨C.maslov v₀ - Me v₀, fun v => ?_⟩
    obtain ⟨φ, μ, k, hμ, hk⟩ := G.exists_class ho v v₀
    have h₁ := G.maslov_relative hC v v₀ φ μ k hμ hk
    have h₂ := hMe v v₀ φ μ k hμ ((G.isClassMultiplicity_core_base φ k).1 hk)
    linarith

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
