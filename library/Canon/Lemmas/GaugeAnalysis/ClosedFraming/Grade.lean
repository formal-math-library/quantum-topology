/-
The spectral flow to a connection modulo eight.
-/
import Canon.InstantonFloer.Closed.Complex
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SmallShift
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.FurtherNotions.InstantonGap

/-!
# The grading by spectral flow

Along a path from the trivial connection to a connection `α` the operators `L - δ` have the same
flow for all small positive `δ`, and the grade of `α` is its class modulo eight. So every connection
has exactly one grade. At the trivial connection and at the irreducible critical points a shift for
the perturbation gives it.

## Main results

* `FarTopology.InstantonClosed.isGrade_iff_eventually`: the grade is the flow for all small shifts.
* `FarTopology.InstantonClosed.isGrade_iff_eq_of_eventually`: the flow along any path gives it.
* `FarTopology.InstantonClosed.existsUnique_isGrade`: every connection has exactly one grade.
* `FarTopology.InstantonClosed.isGrade_add`: grades add along paths.
* `FarTopology.InstantonClosed.isGrade_iff_of_isShift`: the grade from a shift.
* `FarTopology.InstantonClosed.exists_gauge_of_mk_eq`: points of one class are gauge equivalent.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed FurtherNotions.InstantonFlow
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)
  (π : P.Element)

omit [CompactSpace M] in
/-- A positive number below a shift is a shift. -/
theorem isShift_of_le {δ c : ℝ} (h : IsShift P π δ) (hc : 0 < c) (hle : c ≤ δ) : IsShift P π c :=
  ⟨hc, fun A μ hA hu => hle.trans_lt (h.2 A μ hA hu)⟩

/-- A shift keeps the shifted Hessian injective at the ends. -/
theorem eigenCount_shiftedHessian_singleton {δ : ℝ} (h : IsShift P π δ) {A : Form M}
    (hA : IsConnection A) (hend : A = 0 ∨ A ∈ criticalSet P π ∧ IsIrreducible e A) :
    SpectralFlow.eigenCount (shiftedHessian P π δ A) {0} = 0 :=
  eigenCount_shiftedHessian_of_lt_abs P π hA
    (fun μ hμ => h.2 A μ (hend.imp_left fun h0 => ⟨h0, hμ⟩)) h.1 le_rfl

variable [T2Space M]

/-- **The flow does not depend on the shift** where no shift has a kernel at an end. -/
theorem isSpectralFlow_shiftedHessian_shift_of_eigenCount {A A' : Form M} {B : ℝ → Form M}
    (hB : IsPath A A' B)
    (hA : ∀ c, IsShift P π c → SpectralFlow.eigenCount (shiftedHessian P π c A) {0} = 0)
    (hA' : ∀ c, IsShift P π c → SpectralFlow.eigenCount (shiftedHessian P π c A') {0} = 0)
    {δ δ' : ℝ} (hδ : IsShift P π δ)
    (hδ' : IsShift P π δ') {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ' (B t)) 0 1 n := by
  have hc : ∀ c ∈ uIcc δ δ', IsShift P π c := fun c hc => by
    have hpos : 0 < c := (lt_min hδ.1 hδ'.1).trans_le hc.1
    rcases le_total δ δ' with hle | hle
    · exact isShift_of_le P π hδ' hpos (hc.2.trans_eq (max_eq_right hle))
    · exact isShift_of_le P π hδ hpos (hc.2.trans_eq (max_eq_left hle))
  exact isSpectralFlow_of_eigenCount_uIcc P π hB (fun c h => hA c (hc c h))
    (fun c h => hA' c (hc c h)) h

/-- **The flow does not depend on the shift** between the trivial connection and irreducible
critical points. -/
theorem isSpectralFlow_shiftedHessian_shift {A A' : Form M} {B : ℝ → Form M} (hB : IsPath A A' B)
    (hA : A = 0 ∨ A ∈ criticalSet P π ∧ IsIrreducible e A)
    (hA' : A' = 0 ∨ A' ∈ criticalSet P π ∧ IsIrreducible e A') {δ δ' : ℝ} (hδ : IsShift P π δ)
    (hδ' : IsShift P π δ') {n : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ' (B t)) 0 1 n :=
  isSpectralFlow_shiftedHessian_shift_of_eigenCount P π hB
    (fun _ hc => eigenCount_shiftedHessian_singleton P π hc (hB.1 ▸ hB.2.2.1 0) hA)
    (fun _ hc => eigenCount_shiftedHessian_singleton P π hc (hB.2.1 ▸ hB.2.2.1 1) hA') hδ hδ' h

/-- **The flow depends neither on the path nor on the shift.** -/
theorem isSpectralFlow_shiftedHessian_unique {A A' : Form M} {B B' : ℝ → Form M}
    (hB : IsPath A A' B) (hB' : IsPath A A' B')
    (hA : A = 0 ∨ A ∈ criticalSet P π ∧ IsIrreducible e A)
    (hA' : A' = 0 ∨ A' ∈ criticalSet P π ∧ IsIrreducible e A') {δ δ' : ℝ} (hδ : IsShift P π δ)
    (hδ' : IsShift P π δ') {n m : ℤ}
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n)
    (h' : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ' (B' t)) 0 1 m) : n = m :=
  (isSpectralFlow_shiftedHessian_congr P π δ' hB hB'
    (isSpectralFlow_shiftedHessian_shift P π hB hA hA' hδ hδ' h)).unique h'

/-- **The grade is the flow for all small shifts.** -/
theorem isGrade_iff_eventually {α : Form M} {i : ZMod 8} :
    IsGrade P π α i ↔ ∃ (B : ℝ → Form M) (n : ℤ), IsPath 0 α B ∧
      (∀ᶠ δ in 𝓝[>] (0 : ℝ),
        SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) ∧
      (n : ZMod 8) = i := by
  constructor
  · rintro ⟨δ, B, n, ⟨hδ, hgap⟩, hB, hn, rfl⟩
    refine ⟨B, n, hB, ?_, rfl⟩
    filter_upwards [Ioc_mem_nhdsGT hδ] with c hc
    exact (isSpectralFlow_iff_of_lt_abs P π hB hgap hc.1 hc.2).1 hn
  · rintro ⟨B, n, hB, hn, rfl⟩
    obtain ⟨δ, hflow, hδ⟩ :=
      (hn.and (eventually_lt_abs_eigenvalue P π (hB.2.1 ▸ hB.2.2.1 1))).exists
    exact ⟨δ, B, n, hδ, hB, hflow, rfl⟩

variable {P π}

/-- Every path from the trivial connection to a connection gives its grade. -/
theorem eq_of_isGrade {α : Form M} {i : ZMod 8} (h : IsGrade P π α i) {B : ℝ → Form M}
    (hB : IsPath 0 α B) {n : ℤ} (hn : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    (n : ZMod 8) = i := by
  obtain ⟨B', m, hB', hm, rfl⟩ := (isGrade_iff_eventually P π).1 h
  obtain ⟨δ, h1, h2⟩ := (hn.and_eventually hm).exists
  rw [(isSpectralFlow_shiftedHessian_congr P π δ hB hB' h1).unique h2]

/-- **Grades add along paths.** -/
theorem isGrade_add {α β : Form M} {i : ZMod 8} (h : IsGrade P π α i) {B : ℝ → Form M}
    (hB : IsPath α β B) {n : ℤ} (hn : ∃ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) :
    IsGrade P π β (i + n) := by
  obtain ⟨C, m, hC, hm, rfl⟩ := (isGrade_iff_eventually P π).1 h
  have hD := isPath_segment (isConnection_trivial (M := M)) (hB.2.1 ▸ hB.2.2.1 1)
  obtain ⟨k, hk⟩ := exists_eventually_isSpectralFlow P π hD
  obtain ⟨δ, h1, h2, h3⟩ := (hn.and_eventually (hm.and hk)).exists
  refine (isGrade_iff_eventually P π).2 ⟨_, k, hD, hk, ?_⟩
  rw [h3.unique (isSpectralFlow_shiftedHessian_add P π δ hC hB hD h2 h1), Int.cast_add]

variable (P π)

/-- **Every path from the trivial connection gives the grade**: the class of the flow along it for
small shifts. -/
theorem isGrade_iff_eq_of_eventually {α : Form M} {B : ℝ → Form M} (hB : IsPath 0 α B) {n : ℤ}
    (hn : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) (i : ZMod 8) :
    IsGrade P π α i ↔ i = n :=
  ⟨fun hi => (eq_of_isGrade hi hB hn.frequently).symm,
    fun hi => (isGrade_iff_eventually P π).2 ⟨B, n, hB, hn, hi.symm⟩⟩

/-- **Every connection has exactly one grade**, also where the Hessian has a kernel. -/
theorem existsUnique_isGrade {α : Form M} (hα : IsConnection α) : ∃! i, IsGrade P π α i := by
  have hB := isPath_segment isConnection_trivial hα
  obtain ⟨n, hn⟩ := exists_eventually_isSpectralFlow P π hB
  exact ⟨n, (isGrade_iff_eq_of_eventually P π hB hn n).2 rfl,
    fun i => (isGrade_iff_eq_of_eventually P π hB hn i).1⟩

/-- **The grade from the flow of the Hessians themselves**, which counts an eigenvalue zero as
non-negative at the two ends. -/
theorem isGrade_iff_of_isSpectralFlow {α : Form M} {B : ℝ → Form M} (hB : IsPath 0 α B) {n : ℤ}
    (hn : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π 0 (B t)) 0 1 n) (i : ZMod 8) :
    IsGrade P π α i ↔ i = n - SpectralFlow.eigenCount (shiftedHessian P π 0 α) {0} +
      SpectralFlow.eigenCount (shiftedHessian P π 0 0) {0} := by
  rw [isGrade_iff_eq_of_eventually P π hB (eventually_isSpectralFlow_shiftedHessian P π hB hn),
    sub_add]
  push_cast
  rfl

/-- **The grade from a shift**, at the trivial connection and at the irreducible critical points. -/
theorem isGrade_iff_of_isShift {δ : ℝ} (hδ : IsShift P π δ) {α : Form M}
    (hα : α = 0 ∨ α ∈ criticalSet P π ∧ IsIrreducible e α) {i : ZMod 8} :
    IsGrade P π α i ↔ ∃ (B : ℝ → Form M) (n : ℤ), IsPath 0 α B ∧
      SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n ∧
      (n : ZMod 8) = i := by
  constructor
  · intro h
    obtain ⟨B, n, hB, hn, rfl⟩ := (isGrade_iff_eventually P π).1 h
    obtain ⟨c, hflow, hc⟩ := (hn.and (Ioc_mem_nhdsGT hδ.1)).exists
    exact ⟨B, n, hB, isSpectralFlow_shiftedHessian_shift P π hB (.inl rfl) hα
      (isShift_of_le P π hδ hc.1 hc.2) hδ hflow, rfl⟩
  · rintro ⟨B, n, hB, hn, rfl⟩
    refine ⟨δ, B, n, ⟨hδ.1, fun A μ hA hμ => hδ.2 A μ ?_⟩, hB, hn, rfl⟩
    rcases hA with rfl | rfl
    · exact .inl ⟨rfl, hμ⟩
    · exact hα.imp_left fun h => ⟨h, hμ⟩

omit [CompactSpace M] [T2Space M] in
/-- Critical points of one class differ by a gauge transformation. -/
theorem exists_gauge_of_mk_eq {B B' : IrreducibleCriticalPoint P π}
    (h : IrreducibleCriticalClass.mk B = IrreducibleCriticalClass.mk B') :
    ∃ g ∈ gaugeGroup M, B'.1 = gaugeTransform e g B.1 := by
  have h1 : ∀ A : Form M, gaugeTransform e (fun _ => (1 : ℍ[ℝ])) A = A := fun A =>
    funext fun a => funext fun x => by
      simp [gaugeTransform, OrientedFrame.deriv, Manifold.frameDeriv_fun_const]
  have key : ∀ u v : {A : Form M // A ∈ criticalSet P π},
      Relation.EqvGen (fun A B : {A : Form M // A ∈ criticalSet P π} =>
        ∃ g ∈ gaugeGroup M, B.1 = gaugeTransform e g A.1) u v →
      ∃ g ∈ gaugeGroup M, v.1 = gaugeTransform e g u.1 := fun u v huv => by
    induction huv with
    | rel u v huv => exact huv
    | refl u => exact ⟨_, one_mem_gaugeGroup, (h1 _).symm⟩
    | symm u v _ ih =>
      obtain ⟨g, hg, hgv⟩ := ih
      refine ⟨_, star_mem_gaugeGroup hg, ?_⟩
      rw [hgv, ← gaugeTransform_mul e hg (star_mem_gaugeGroup hg)]
      simp only [mul_star_of_mem_gaugeGroup hg, h1]
    | trans u v w _ _ ih ih' =>
      obtain ⟨g, hg, hgv⟩ := ih
      obtain ⟨k, hk, hkw⟩ := ih'
      exact ⟨_, mul_mem_gaugeGroup hg hk, by rw [hkw, hgv, gaugeTransform_mul e hg hk]⟩
  exact key _ _ (Quot.eq.1 (congrArg Subtype.val h))

end FarTopology.InstantonClosed

end
