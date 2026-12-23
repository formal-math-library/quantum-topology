/-
The maps of the classes at the bottom of the seam on the geometry of a surgery.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.Proofs.ClassesAtBasepoint
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalCounts
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalDegree
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepChainAdmissible
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedBasepoint

/-!
# The maps of the classes at the bottom of the seam

On the geometry of a surgery let a system without left turns have, at one choice of paths and
family, the counts of each level at the corner of the residue of each label.  Each label then has
a chain map to the complex of the knot of at most its level, with the numbers of the selected
triangles as coefficients.  The discs at `w` keep the label and square to zero, and one grading,
relative at the basepoint of the surgery, is the degree of all these maps.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_quadrant`: the quadrant next to the longitude.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_classMaps`: the maps, the square, the degree.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  FloerAnalysis.FlavourLevels HeegaardFloer HeegaardFloer.CurveFamily KnotFloer Finsupp
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- Points with one multiplicity for every class have one count of discs. -/
private theorem levelCount_eq_of_forall_iff {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {w p : S}
    (h : ∀ (x y : SymmetricProductSpace S d)
      (ψ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x y) (i : ℤ),
      IsClassMultiplicity (range ∘ α) (range ∘ β) w ψ i ↔
        IsClassMultiplicity (range ∘ α) (range ∘ β) p ψ i)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : Gen α β) (n : ℤ) :
    DiscLevels.count α β w J x y n = DiscLevels.count α β p J x y n := by
  simp only [DiscLevels.count, levelCount]
  congr 1
  congr 1
  funext φ
  exact propext (and_congr_right fun _ => forall_congr' fun i =>
    iff_congr (h x.1 y.1 φ i) Iff.rfl)

/-- A count that is not zero has a class of index one of its multiplicity. -/
private theorem exists_class_of_count_ne_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {α β : Fin d → Circle → S} {w : S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {x y : Gen α β} {n : ℤ} (hne : DiscLevels.count α β w J x y n ≠ 0) :
    ∃ φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x.1 y.1,
      IsMaslovIndex (range ∘ α) (range ∘ β) φ 1 ∧
        IsClassMultiplicity (range ∘ α) (range ∘ β) w φ n := by
  simp only [DiscLevels.count, levelCount] at hne
  split_ifs at hne with hn
  · exact absurd rfl hne
  obtain ⟨φ, hμ, ⟨-, hk⟩, -⟩ := HatDifferential.exists_class_of_diskCount_ne_zero hne
  exact ⟨φ, hμ, (hk n).2 rfl⟩

/-- The counts of the discs of a good path square to zero at an admissible pair. -/
private theorem convolve_count_self_eq_zero [Fact (1 ≤ (3 : ℝ≥0∞))] {N : ℕ}
    {Q : MultiDiagram N} (Δ : MultiAnalyticData Q) (hk : Q.k = 1) {i j : Fin N} {hij : i ≠ j}
    {P : Q.PathOn} (h : Δ.IsGoodPath 3 i j hij P) (hadm : (Q.pair i j hij).IsAdmissible)
    (a : Fin Q.k) (x y : Gen (Q.curve i) (Q.curve j)) (e : ℤ) :
    convolve (DiscLevels.count (Q.curve i) (Q.curve j) (Q.w a) P)
      (DiscLevels.count (Q.curve i) (Q.curve j) (Q.w a) P) x y e = 0 := by
  have := (Q.pair i j hij).finite_generator
  have : Finite (Gen (Q.curve i) (Q.curve j)) := this
  have hreg := h.toIsRegularPath.isMinusRegular
  obtain ⟨l, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
  have hI := (Δ.pairData i j hij).levelInputs_univ (by norm_num) ENNReal.ofNat_ne_top h.path hreg
    hk a hw hadm fun u =>
      MinusParity.parity_eq_zero MinusParity.systemInputs _ hk (Δ.pairData i j hij) h.path hreg u
  refine Eq.trans ?_ (hI.convolve_eq_zero (Q.isCurveFamily_curve i) (Q.isCurveFamily_curve j)
    (fun k l s u he => Q.transverse i j hij k l s u he) ⟨x, trivial⟩ ⟨y, trivial⟩ e)
  exact (finsum_comp_equiv (Equiv.Set.univ (Gen (Q.curve i) (Q.curve j)))).symm

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The quadrant**: below the meridian the band next after the longitude lies in the region of
the basepoint. -/
theorem exists_quadrant : ∃ η₀ > 0, ∀ s ∈ Ioo G.F.s₀ (G.F.s₀ + η₀), ∀ x ∈ Ioo (-1 : ℝ) 0,
    G.F.band G.F.μ (s, x) ∈
      connectedComponentIn (univ \ (circleSet G.F.lower ∪ circleSet (coarseFamily G.F))) G.p := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 G.quadrant
  refine ⟨min (u - G.F.s₀) π, lt_min (sub_pos.2 hu) Real.pi_pos, fun s hs x hx => ?_⟩
  have h1 : s < u := by linarith [hs.2, min_le_left (u - G.F.s₀) π]
  have h2 : s < G.F.s₀ + π := by linarith [hs.2, min_le_right (u - G.F.s₀) π]
  have hm : G.F.band G.F.μ (s, -(15 / 16)) ∈ connectedComponentIn
      (univ \ (circleSet G.F.lower ∪ circleSet (coarseFamily G.F))) G.p := hsub ⟨hs.1, h1⟩
  rw [connectedComponentIn_eq hm]
  refine ((isPreconnected_Ioo (a := (-1 : ℝ)) (b := 0)).image (fun y => G.F.band G.F.μ (s, y))
    ((G.F.isBand G.F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
    |>.subset_connectedComponentIn ⟨_, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_ ⟨x, hx, rfl⟩
  rintro _ ⟨y, hy, rfl⟩
  have hy1 : |y| < 1 := abs_lt.2 ⟨hy.1, by linarith [hy.2]⟩
  refine ⟨trivial, ?_⟩
  rw [circleSet_coarseFamily]
  rintro (h | h | ⟨v, hv⟩)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact G.free j s ⟨hs.1.le, h2.le⟩ (((G.F.isRadial G.F.μ).mem_iff j (s, y) hy1).1 hj)
  · exact G.F.band_notMem_core (j := G.F.μ) (p := (s, y)) hy1 hy.2.ne h
  · obtain ⟨-, l, hl⟩ := G.F.eq_of_long_eq (p := (s, y)) hy1 hv
    simp only at hl
    rcases le_or_gt l 0 with hl0 | hl0
    · have : (l : ℝ) ≤ 0 := by exact_mod_cast hl0
      nlinarith [hs.1, Real.pi_pos]
    · have : (1 : ℝ) ≤ l := by exact_mod_cast hl0
      nlinarith [h2, Real.pi_pos]

/-- **The maps of the classes** at the bottom of the seam, their square and their degree. -/
theorem exists_classMaps (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hz : T.IsZeroFramed) {c : ℝ} (hc : c < 0) (hc' : -c ≤ G.ε / 2) {m : ℕ} (hm : 0 < m)
    (hnm : |n| < q * m) {Hb H : Fin (G.t + 1) → ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} (hM : G.F.IsBandLifts Hb M) {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m 0 G.ε (G.b + c)) (G.δ c m 0) (M G.F.μ) R Hw)
    (Δ : MultiAnalyticData ((G.system c hc hc' m 0 hm hnm).quadruple G.p
      ((G.system c hc hc' m 0 hm hnm).base_notMem G.picture G.gap)))
    [Fact (1 ≤ (3 : ℝ≥0∞))]
    {J₀₂ J₂₃ J₀₃ : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {L : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    (hgood : Δ.IsGoodPath 3 0 2 (by decide) J₀₂) {A κ : ℤ}
    (hcnt : ∀ t ∈ Ico (A + q * κ) (A + q * κ + (n + q * m)), ∀ r : Fin q,
      t % (q : ℤ) = ((r : ℕ) : ℤ) →
      LevelTriangles.HasCounts (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0))
        (range ∘ G.F.core) G.F.wPoint G.F.zPoint (G.F.coreGrading Hb) (t / q - κ) J₀₂ J₂₃ J₀₃ L
        ((G.system c hc hc' m 0 hm hnm).secondCorner r))
    {C : KnotComplex (Gen G.F.lower G.F.core)}
    (hA : ∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ)
    (hd : C.differential = minusDifferential (range ∘ G.F.lower) (range ∘ G.F.core)
      (fun _ : Fin 1 => G.F.wPoint) J₀₃)
    (hmas : ∀ (v v' : Gen G.F.lower G.F.core) (φ : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ G.F.core)) v.1 v'.1) (μ k : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint φ k →
          μ - 2 * k = C.maslov v - C.maslov v')
    {lab : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)) → ℤ}
    (hlab : ∀ x, lab x = levelLabel q (n + q * m) A (fractionalFamily G.F (G.δ c m 0))
      (familyLifts G.F M Hw) x.1 + q * κ) :
    ∃ (gr : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)) → ℤ)
      (Ψ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU))
      (δ : ∀ t, ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)),
      (∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ fractionalFamily G.F (G.δ c m 0))) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) φ μ →
          IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) G.p
            φ k → gr x - gr x' = μ - 2 * k) ∧
      GradedTower.IsGradedBy (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0))
        G.F.wPoint J₀₂) gr ∧
      (∀ x y j, DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint J₀₂
        x y j ≠ 0 → lab x = lab y) ∧
      (∀ x y j, convolve (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0))
          G.F.wPoint J₀₂) (DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0))
          G.F.wPoint J₀₂) x y j = 0) ∧
      ∀ t, HasLevelLE (Ψ t) C.alexander (t / q) ∧
        (∀ (x y : {x // lab x = t}) (j : ℕ),
          DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint J₀₂ x.1 y.1 j =
            (δ t (single x 1) y).coeff (single 0 j)) ∧
        Ψ t ∘ₗ δ t = C.differential ∘ₗ Ψ t ∧
        (∀ x v, ∀ μ ∈ (Ψ t (single x 1) v).support, C.maslov v - 2 * (μ 0 : ℤ) = gr x.1) ∧
        ∀ r : Fin q, t % (q : ℤ) = ((r : ℕ) : ℤ) → ∀ (x : {x // lab x = t}) v (j : ℕ),
          (Ψ t (single x 1) v).coeff (single 0 j) =
            (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
                (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) L
                (LevelTriangles.selection (range ∘ G.F.lower)
                  (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) G.F.wPoint
                  G.F.zPoint (G.F.coreGrading Hb) (t / q - κ))
                x.1.1 ((G.system c hc hc' m 0 hm hnm).secondCorner r).1 v.1 //
              IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2) := by
  classical
  have D := G.system c hc hc' m 0 hm hnm
  have hp := D.base_notMem G.picture G.gap
  have hN : 0 < n + q * (m : ℤ) := D.middleSlope_pos
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  obtain ⟨η₀, hη₀, hquad⟩ := G.exists_quadrant
  -- the segment between the basepoints
  have hfree : ∀ j (r : ℝ), |r| ≤ 1 / 4 → G.F.s₀ ≠ twistLevel q n m 0 G.ε (G.b + c) j r :=
    fun j r hr => (twistLevel_middle_ne_radius G.q_pos G.width_pos
      (by linarith [D.radius_lt, Real.pi_pos]) (by linarith [D.lt_half, D.neg, Real.pi_pos])
      (abs_le.1 hr) j).symm
  have hT := D.second.isTranslateTriple hfree
  have hoff : ∀ r : ℝ, |r| ≤ 1 / 4 → r ≠ 0 → G.F.band G.F.μ (G.F.s₀, r) ∉
      circleSet G.F.lower ∪ circleSet (fractionalFamily G.F (G.δ c m 0)) ∪
        circleSet G.F.core := fun r hr h0 => D.second.point_notMem hr h0 fun j => hfree j r hr
  -- the surgery of the middle pair
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨Y, _, _, _, oY, hY⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.second.strands.coprime.symm
  have := hY.1
  have hnull : ∀ {u : G.S}, u ∉ circleSet G.F.lower ∪
      circleSet (fractionalFamily G.F (G.δ c m 0)) ∪ circleSet G.F.core → _ :=
    fun {u} hu => D.second.periodic_null G.isCollar G.isTunnel G.isHandlebody G.oS_eq G.preserves
      hN.ne' hY hz hu
  have hnullY := hnull (hoff (1 / 4) (by norm_num) (by norm_num))
  have hadm : (((D.quadruple G.p hp).pair 0 2 (by decide))).IsAdmissible := fun f hf _ y hy =>
    hnull (fun h => h.elim (fun h => h.elim (hp 0) (hp 2)) (hp 3)) f hf y hy.2
  -- the labels
  have hfam : IsCurveFamily (fractionalFamily G.F (G.δ c m 0)) := D.isCurveFamily 2
  have hx₀₂ : Crosses G.F.lower (fractionalFamily G.F (G.δ c m 0)) := D.crosses 0 2 (by decide)
  have hkeep : ∀ (x y : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0))),
      WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ fractionalFamily G.F (G.δ c m 0))) x.1 y.1 → lab x = lab y := by
    intro x y φ
    rw [hlab, hlab, levelLabel_congr (surgeryLabel_eq_of_whitneyClass G.F.isCurveFamily_lower hfam
      G.F.map_lower (isCircleLift_familyLifts hM hHw.isLift)
      (familyLifts_add_two_pi hM hHw.degree) (fun k => ?_) φ).symm]
    rw [familyDegree]
    split_ifs
    · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self
    · exact Int.cast_zero
  have hwin : ∀ x, lab x ∈ Ico (A + q * κ) (A + q * κ + (n + q * m)) := fun x => by
    rw [hlab]
    obtain ⟨h₁, h₂⟩ := levelLabel_mem (q := q) (A := A)
      (c := fractionalFamily G.F (G.δ c m 0)) (H := familyLifts G.F M Hw) (x := x.1) hN
    exact ⟨by linarith, by linarith⟩
  -- the residue of a label
  let k : ℤ → Fin q := fun t => ⟨(t % (q : ℤ)).toNat, by
    have := Int.emod_lt_of_pos t hq
    have := Int.emod_nonneg t hq.ne'
    omega⟩
  have hk : ∀ t : ℤ, t % (q : ℤ) = (((k t : Fin q) : ℕ) : ℤ) := fun t =>
    (Int.toNat_of_nonneg (Int.emod_nonneg t hq.ne')).symm
  -- the grading of a label
  have hjoin : ∀ v v' : Gen G.F.lower G.F.core,
      Nonempty (WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) v.1 v'.1) :=
    fun v v' => by
      obtain ⟨φ, -⟩ := PointedDiagram.exists_class_of_isKnotDiagramOf
        (G.frame.isKnotDiagramOf_tripleW G.isCollar ho G.isTunnel G.isHandlebody G.oS_eq
          G.preserves 0 0) v v'
      exact ⟨φ⟩
  have : Subsingleton (Fin (D.second.wTriple hfree).k) := inferInstanceAs (Subsingleton (Fin 1))
  choose Mx hdeg hrel using fun t : ℤ => hT.exists_selectedDegree (fun _ => rfl) hnullY hW hmas
    hjoin (θ := D.secondCorner (k t)) (t / q - κ) (⟨0, one_pos⟩ : Fin 1)
  have hrel' : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ fractionalFamily G.F (G.δ c m 0))) x.1 x'.1) (μ i : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0))
          G.F.wPoint φ i → Mx (lab x) x - Mx (lab x') x' = μ - 2 * i := fun x x' φ μ i h₁ h₂ => by
    rw [← hkeep x x' φ]
    exact (hrel (lab x) x x' φ μ i h₁ h₂).symm
  -- the differential
  have hcls : ∀ {x y j}, DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint
      J₀₂ x y j ≠ 0 → lab x = lab y := fun hne => by
    obtain ⟨φ, -⟩ := exists_class_of_count_ne_zero hne
    exact hkeep _ _ φ
  have hfin : ∀ x y : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)),
      Finite (MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ c m 0)) J₀₂ x.1 y.1) := fun x y =>
    (hcnt _ (hwin x) _ (hk _)).finite_discs.1 x y
  have : Finite (Gen G.F.lower (fractionalFamily G.F (G.δ c m 0))) :=
    (finite_generators G.F.isCurveFamily_lower hfam hx₀₂).to_subtype
  have hent : ∀ x y, minusDifferential (range ∘ G.F.lower)
      (range ∘ fractionalFamily G.F (G.δ c m 0)) (fun _ : Fin 1 => G.F.wPoint) J₀₂ (single x 1) y
        ≠ 0 → lab y = lab x := fun x y hne => by
    obtain ⟨μ, hμ⟩ := MvPolynomial.ne_zero_iff.1 hne
    rw [show μ = single 0 (μ 0) from Finsupp.ext fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      simp, DiscLevels.coeff_minusDifferential (hfin x y)] at hμ
    exact (hcls hμ).symm
  -- the offsets of the basepoints
  have hw3 : ∀ r : ℝ, |r| ≤ 1 / 4 → r ≠ 0 →
      (∀ i, G.F.band G.F.μ (G.F.s₀, r) ∉ (range ∘ G.F.lower) i) ∧
      (∀ i, G.F.band G.F.μ (G.F.s₀, r) ∉ (range ∘ fractionalFamily G.F (G.δ c m 0)) i) ∧
        ∀ i, G.F.band G.F.μ (G.F.s₀, r) ∉ (range ∘ G.F.core) i := fun r hr h0 =>
    ⟨fun i h => hoff r hr h0 (Or.inl (Or.inl (mem_iUnion.2 ⟨i, h⟩))),
      fun i h => hoff r hr h0 (Or.inl (Or.inr (mem_iUnion.2 ⟨i, h⟩))),
      fun i h => hoff r hr h0 (Or.inr (mem_iUnion.2 ⟨i, h⟩))⟩
  -- the map of a label
  have hmap : ∀ t, ∃ (f : ({x // lab x = t} →₀ FU) →ₗ[FU] (Gen G.F.lower G.F.core →₀ FU))
      (e : ({x // lab x = t} →₀ FU) →ₗ[FU] ({x // lab x = t} →₀ FU)),
      HasLevelLE f C.alexander (t / q) ∧
      (∀ (x y : {x // lab x = t}) (j : ℕ),
        DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint J₀₂ x.1 y.1 j =
          (e (single x 1) y).coeff (single 0 j)) ∧
      f ∘ₗ e = C.differential ∘ₗ f ∧
      ∀ (x : {x // lab x = t}) v (j : ℕ), (f (single x 1) v).coeff (single 0 j) =
        (Nat.card {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) L
            (LevelTriangles.selection (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) G.F.wPoint
              G.F.zPoint (G.F.coreGrading Hb) (t / q - κ))
            x.1.1 (D.secondCorner (k t)).1 v.1 //
          IsTriangleMultiplicity G.F.wPoint u.1.1.1 (j : ℤ)} : ZMod 2) := by
    intro t
    by_cases ht : t ∈ Ico (A + q * κ) (A + q * κ + (n + q * m))
    · let C' : KnotComplex (Gen G.F.lower G.F.core) :=
        { C with
          alexander := fun v => G.F.coreGrading Hb v.1
          alexander_differential := fun x y μ hμ => by
            linarith [C.alexander_differential x y μ hμ, hA x, hA y] }
      obtain ⟨-, f, e, he, hlev, hf, hfe⟩ := (hcnt t ht (k t) (hk t)).exists_seamMap
        (hw3 (-(1 / 4)) (by norm_num) (by norm_num)) (hw3 (1 / 4) (by norm_num) (by norm_num))
        G.F.isCurveFamily_lower hfam G.F.isCurveFamily_core hx₀₂
        (D.crosses 2 3 (by decide)) (D.crosses 0 3 (by decide)) (C := C') (fun _ => rfl) hd
        (l := t) hent
      refine ⟨f, e, fun x v μ hμ => ?_, fun x y j => (he x y j).symm, hfe, hf⟩
      have := hlev x v μ hμ
      simp only [C'] at this
      rw [hA]
      omega
    · have : IsEmpty {x // lab x = t} := ⟨fun x => ht (x.2 ▸ hwin x.1)⟩
      exact ⟨0, 0, fun x => isEmptyElim x, fun x => isEmptyElim x,
        Finsupp.lhom_ext' fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  choose Ψ δ hlev hδ hchain hf using hmap
  refine ⟨fun x => Mx (lab x) x, Ψ, δ, fun x x' φ μ i h₁ h₂ => hrel' x x' φ μ i h₁
      ((D.isClassMultiplicity_wPoint G.picture G.gap rfl hη₀ hquad φ i).2 h₂),
    ⟨fun x y j hj => DiscLevels.count_of_neg x y hj, fun x y j hne => ?_⟩, fun _ _ _ => hcls,
    fun x y j => ?_, fun t => ⟨hlev t, hδ t, hchain t, fun x v μ hμ => ?_, fun r hr x v j => ?_⟩⟩
  · obtain ⟨φ, h₁, h₂⟩ := exists_class_of_count_ne_zero hne
    have := hrel' x y φ 1 j h₁ h₂
    show Mx (lab x) x - Mx (lab y) y + 2 * j = 1
    omega
  · -- the square, read at the basepoint of the surgery
    rw [show DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.wPoint J₀₂ =
        DiscLevels.count G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.p J₀₂ from
      funext fun x => funext fun y => funext fun j => levelCount_eq_of_forall_iff
        (fun _ _ ψ i => D.isClassMultiplicity_wPoint G.picture G.gap rfl hη₀ hquad ψ i) J₀₂ x y j]
    exact convolve_count_self_eq_zero Δ rfl hgood hadm (⟨0, one_pos⟩ : Fin 1) x y j
  · have hμ0 : μ = single 0 (μ 0) := Finsupp.ext fun i => by
      obtain rfl := Fin.fin_one_eq_zero i
      simp
    rw [MvPolynomial.mem_support_iff, hμ0, hf] at hμ
    obtain ⟨⟨u, hu⟩⟩ : Nonempty {u : MinusTriangle.SelectedTriangles (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) L
        (LevelTriangles.selection (range ∘ G.F.lower)
          (range ∘ fractionalFamily G.F (G.δ c m 0)) (range ∘ G.F.core) G.F.wPoint
          G.F.zPoint (G.F.coreGrading Hb) (t / q - κ))
        x.1.1 (D.secondCorner (k t)).1 v.1 //
        IsTriangleMultiplicity G.F.wPoint u.1.1.1 ((μ 0 : ℕ) : ℤ)} := by
      by_contra he
      rw [not_nonempty_iff] at he
      exact hμ (by rw [Nat.card_of_isEmpty, Nat.cast_zero])
    have h := hdeg t x.1 v u.1.1.1 0 _ u.2 u.1.1.2 hu
    show _ = Mx (lab x.1) x.1
    rw [x.2]
    linarith
  · obtain rfl : r = k t := Fin.ext (by exact_mod_cast hr.symm.trans (hk t))
    exact hf t x v j

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
