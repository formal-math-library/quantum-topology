/-
Framings of the operators of the trivial connection over the round cylinder.
-/
import Canon.Lemmas.InstantonFloer.TrivialConnection.Operator
import Canon.Lemmas.InstantonFloer.TrivialConnection.SquareBorders

/-!
# Framings of the operators of the trivial connection

## Main results

* `SingularInstanton.TrivialConnection.isFraming_trivialOperator_iff`,
  `SingularInstanton.TrivialConnection.hasRelSign_trivialOperator`: framings with as many equations
  as unknowns and their relative signs.
* `SingularInstanton.TrivialConnection.isTransportSign_trivialOperator`: transport from the
  linearised operator to its complex linear part.
-/

open scoped Quaternion ContDiff RealInnerProductSpace Topology
open MeasureTheory Metric Filter

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- The norm is given by a quadratic form. -/
theorem isQuadratic_roundData : roundData.IsQuadratic roundData.norm :=
  isQuadratic_cylinderData (G := 1) isOpen_univ (Set.univ_inter _).symm
    (fun _ _ => contDiffOn_const) fun _ _ => Matrix.PosDef.one

/-- The operators carry smooth sections with compact support to such sections. -/
theorem trivialOperator_mem_testSections (s : ℝ) {φ : PairPath} (hφ : φ ∈ roundData.testSections) :
    trivialOperator s φ ∈ roundData.testSections := by
  obtain ⟨p, rfl⟩ := exists_testPath_eq hφ
  rw [trivialOperator, transitionOperator_testPath, testSections_cylinderData]
  exact testPath_mem _

/-- The operators are invertible for all small positive weights. -/
theorem eventually_bijOn_trivialOperator {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Set.BijOn (roundData.extend (trivialOperator s) ε)
      (roundData.domain (trivialOperator s) ε) (roundData.values ε) := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  exact bijOn_trivialOperator hs hε.1 hε.2

variable {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} {u η : Fin k → PairPath}
  (hu : ∀ j, u j ∈ roundData.testSections) (hη : ∀ i, η i ∈ roundData.testSections)
  (M : Matrix (Fin k) (Fin k) ℝ)
include hu hη

/-- The vectors and functions of the border come from smooth sections with compact support. -/
theorem isTestBorder_squareBorder (s : ℝ) :
    roundData.IsTestBorder (squareBorder (trivialOperator s) u η M) :=
  ⟨fun j => trivialOperator_mem_testSections s (hu j), fun i => ⟨η i, hη i, rfl⟩⟩

include hs

/-- A border with as many equations as unknowns frames the operator exactly when the matrix of its
integrals is invertible. -/
theorem isFraming_trivialOperator_iff : roundData.IsFraming (trivialOperator s)
    (squareBorder (trivialOperator s) u η M) ↔ (pairingMatrix u η M).det ≠ 0 := by
  have h := fun {ε} hb => (SobolevData.squareBorder_of_bijOn (ε := ε) isQuadratic_roundData
    isQuadratic_roundData (isClosable_trivialOperator s)
    (fun _ => trivialOperator_mem_testSections s) hu hη M hb).1
  refine ⟨fun h1 => ?_, fun h1 => ⟨isTestBorder_squareBorder hu hη M s, ?_⟩⟩
  · obtain ⟨ε, h2, h3⟩ := (h1.2.and (eventually_bijOn_trivialOperator hs)).exists
    exact (h h3).1 h2
  · exact (eventually_bijOn_trivialOperator hs).mono fun ε h2 => (h h2).2 h1

/-- Its relative sign to a border without unknowns and equations is the sign of the determinant. -/
theorem hasRelSign_trivialOperator (u₀ η₀ : Fin 0 → PairPath) : roundData.HasRelSign
    (trivialOperator s) (squareBorder (trivialOperator s) u η M)
      (squareBorder (trivialOperator s) u₀ η₀ 0) (SignType.sign (pairingMatrix u η M).det : ℤ) := by
  filter_upwards [eventually_bijOn_trivialOperator hs,
    ((isFraming_trivialOperator_iff hs (u := u₀) (η := η₀) (fun j => j.elim0) (fun j => j.elim0)
      0).2 (by simp)).2] with ε h1 h2
  exact (SobolevData.squareBorder_of_bijOn isQuadratic_roundData isQuadratic_roundData
    (isClosable_trivialOperator s) (fun _ => trivialOperator_mem_testSections s) hu hη M h1).2 _ h2
      ⟨rfl, rfl⟩

omit hu hη hs in
/-- The solutions for a fixed right-hand side depend continuously on `s`. -/
theorem continuousOn_integralAgainst {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1 / 2) {w : SectionClass}
    {v : ℝ → SectionClass} (hv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      roundData.IsImage (trivialOperator s) ε (v s) w) {η : PairPath}
    (hη : η ∈ roundData.testSections) :
    ContinuousOn (fun s => integralAgainst η (ofClass (v s))) (Set.Icc 0 1) := by
  obtain ⟨W, hW, -⟩ := mem_values_iff.1 (hv 0 ⟨le_rfl, zero_le_one⟩).2.1
  choose! V hV hV' using fun s hs => mem_values_iff.1 (hv s hs).1
  have e1 : ∀ r : ℝ, -ε + r * -1 = -r - ε := fun r => by ring
  have e2 : ∀ r a, ![-2 - ε, -2 - ε, -2 - ε] a + r * ![1, 0, 0] a = ![r - 2, -2, -2] a - ε :=
    fun r a => by fin_cases a <;> simp; ring
  have h2 : ContinuousOn V (Set.Icc 0 1) := by
    refine continuousOn_of_isClosureImage (δ := ε) (z₀ := -ε) (d₀ := -1)
      (z := ![-2 - ε, -2 - ε, -2 - ε]) (d := ![1, 0, 0]) (F := W) h0 (by linarith) ?_ ?_ ?_ <;>
      intro r hr <;> simp only [e1, e2]
    · exact (abs_le_of_mem hr h0 h1).1
    · exact (abs_le_of_mem hr h0 h1).2
    · exact (isImage_iff (transitionOperator_testPath r) (hV r hr) hW).1 (hv r hr)
  refine continuousOn_iff_continuous_domRestrict.2 (SeqContinuous.continuous fun x a hx => ?_)
  refine SobolevData.tendsto_integralAgainst isQuadratic_roundData hη (hv a a.2).1.2
    ((tendsto_normSq_iff (fun n => hV _ (x n).2) (hV _ a.2)).2 ?_)
  exact ((continuousOn_iff_continuous_domRestrict.1 h2).tendsto a).comp hx

omit hs in
/-- Transport from the linearised operator to its complex linear part keeps the signs of the
determinants. -/
theorem isTransportSign_trivialOperator {k' : ℕ} {u' η' : Fin k' → PairPath}
    (hu' : ∀ j, u' j ∈ roundData.testSections) (hη' : ∀ i, η' i ∈ roundData.testSections)
    (M' : Matrix (Fin k') (Fin k') ℝ) :
    roundData.IsTransportSign (fun _ => trivialOperator)
      (fun _ => squareBorder (trivialOperator 0) u η M)
      (fun _ => squareBorder (trivialOperator 1) u' η' M')
      (SignType.sign (pairingMatrix u η M).det * SignType.sign (pairingMatrix u' η' M').det) := by
  have i0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
  refine ⟨0, fun _ _ => ?_⟩
  have hd := fun s => domain_trivialOperator s 0 ε
  have hb := fun s hs => bijOn_trivialOperator (s := s) (ε := ε) hs hε.1 hε.2
  have hU : ⋂ r ∈ Set.Icc (0 : ℝ) 1, roundData.domain (trivialOperator r) ε =
      roundData.domain (trivialOperator 0) ε := by
    simp only [hd, Set.biInter_const (Set.nonempty_Icc.2 zero_le_one)]
  rw [hU]
  let e : Border SectionClass SectionClass := ⟨0, 0, Fin.elim0, fun _ => Fin.elim0, 0⟩
  have hq := isQuadratic_roundData
  have hl := fun s => SobolevData.isLinearMap_extend hq hq
    (isClosable_trivialOperator s).toIsTestOperator (ε := ε)
      ((isClosable_trivialOperator s).eq_zero_of_isImage ε)
  have he : ∀ s ∈ Set.Icc (0 : ℝ) 1, e.IsFraming (roundData.extend (trivialOperator s) ε)
      (roundData.domain (trivialOperator s) ε) (roundData.values ε) roundData.forms := fun s hs =>
    (isFraming_iff_of_bijOn (hl s) (T0 := hq.squareSubmodule ε) (hb s hs) (g := Fin.elim0)
      (fun j => j.elim0) (fun j => j.elim0) (fun j => j.elim0)
      ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩).2 (by simp)
  have hs := fun {k} {u η : Fin k → PairPath} s hu hη M hs =>
    (SobolevData.squareBorder_of_bijOn (u := u) (η := η) hq hq (isClosable_trivialOperator s)
      (fun _ => trivialOperator_mem_testSections s) hu hη M (hb s hs)).2 e (he s hs) ⟨rfl, rfl⟩
  refine ⟨fun s _ => ?_, 0, ![0, 1], fun _ => e, rfl, rfl, ?_, fun i s hs => ?_,
    fun i w hw y => ⟨?_, fun q hq' => ?_⟩, ?_⟩
  · rw [← hd s]
    exact ⟨⟨_, rfl, hl s⟩, hq.squareSubmodule ε, rfl⟩
  · exact Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; simp
  · obtain rfl := Fin.fin_one_eq_zero i
    exact hd s ▸ he s hs
  · exact continuousOn_const (c := (Fin.elim0 : Fin 0 → ℝ)) |>.congr fun s _ =>
      funext fun j => j.elim0
  · obtain rfl := Fin.fin_one_eq_zero i
    obtain ⟨_, ⟨ζ, hζ, rfl⟩, rfl⟩ := hq'
    refine continuousOn_integralAgainst hε.1 hε.2 (w := w) (fun s hs => ?_) hζ
    have h0 := he s hs
    rw [hd s] at h0
    have h1 : ∀ x, x.1 ∈ roundData.domain (trivialOperator 0) ε ∧ Border.extend
        (roundData.extend (trivialOperator s) ε) e.ψ e.Q e.M x = (w, y) →
          roundData.IsImage (trivialOperator s) ε x.1 w := fun x ⟨h2, h3⟩ => by
      rw [← hd s] at h2
      obtain ⟨w', h4⟩ := h2
      have h5 := SobolevData.extend_eq hq hq (isClosable_trivialOperator s).toIsTestOperator
        ((isClosable_trivialOperator s).eq_zero_of_isImage ε) h4
      have h6 : roundData.extend (trivialOperator s) ε x.1 + ∑ j : Fin 0, x.2 j • e.ψ j = w :=
        congrArg Prod.fst h3
      rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, h5] at h6
      exact h6 ▸ h4
    exact h1 _ (Classical.epsilon_spec (h0.2.2.2.2 w hw y).exists)
  · have h1 := hs 0 hu hη M i0
    have h2 := hs 1 hu' hη' M' i1
    have h3 := relSign_comm (T0 := hq.squareSubmodule ε) (Q0 := roundData.forms) (hl 1) (f := e)
      (g := classBorder (squareBorder (trivialOperator 1) u' η' M'))
    have h4 : relSign (roundData.extend (trivialOperator 1) ε)
        (roundData.domain (trivialOperator 1) ε) (roundData.values ε) roundData.forms e
          (classBorder (squareBorder (trivialOperator 1) u' η' M')) = _ := h3.trans h2
    rw [hd 1] at h4
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 ?_) h4).trans (by rw [mul_one])
    exact Fintype.prod_empty _

end SingularInstanton.TrivialConnection
