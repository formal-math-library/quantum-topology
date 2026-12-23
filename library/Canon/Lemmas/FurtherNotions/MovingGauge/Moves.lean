/-
Bijections of the sections over the cylinder which carry operators to operators.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.Lemmas.FurtherNotions.MovingGauge.Conjugation

/-!
# Moves of sections

Gauge transformations and translations in time are bijections of the sections over a part of
`ℝ × S³` that keep the smooth sections with compact support, the weighted spaces and the linear
forms.  If such a move intertwines two operators on the smooth sections with compact support, then
it intertwines their closures.  So it carries borders of the one to borders of the other.

## Main definitions

* `FurtherNotions.MovingGauge.Move`: such a bijection.
* `FurtherNotions.MovingGauge.Move.Intertwines`: it intertwines two operators.
* `FurtherNotions.MovingGauge.Move.borderEquiv`: the equivalence for borders.

## Main results

* `FurtherNotions.MovingGauge.Move.Intertwines.extend_eq`: **closures correspond**.
* `FurtherNotions.MovingGauge.Move.classBorder_transport`: the borders of classes.
* `FurtherNotions.MovingGauge.Move.Intertwines.isComplexFraming`,
  `FurtherNotions.MovingGauge.Move.transportSign_push`: complex framings and transported signs.
-/

open scoped Quaternion Topology NNReal
open MeasureTheory Filter Set SingularInstanton
open FarTopology.InstantonClosed (BorderEquiv)

noncomputable section

namespace FurtherNotions.MovingGauge

variable {S : SobolevData}

/-- The map `e` of classes of sections is the map `F` of paths.  It keeps the smooth sections with
compact support, the square integrable ones and the linear forms. -/
structure IsMove (S : SobolevData) (F : PairPath → PairPath) (e : SectionClass → SectionClass) :
    Prop where
  mapsTo : MapsTo F S.testSections S.testSections
  coeFn {u : PairPath} : AEStronglyMeasurable (valueAt u) cylinderMeasure →
    e (toClass u) =ᵐ[cylinderMeasure] valueAt (F u)
  mem {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : N = S.norm ∨ N = S.valueNorm) {ε : ℝ} {u : SectionClass} :
    u ∈ S.squareIntegrable N ε → e u ∈ S.squareIntegrable N ε
  exists_normSq_le {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : N = S.norm ∨ N = S.valueNorm) (ε : ℝ) :
    ∃ C : ℝ≥0, ∀ u, S.normSq N ε (e u) ≤ C * S.normSq N ε u
  form_mem {q : PairPath → ℝ} : q ∈ S.testForms → (fun u => q (F u)) ∈ S.testForms

variable (S) in
/-- A **move** of the sections over a part of `ℝ × S³`: a bijection of paths of pairs which is an
automorphism on classes. -/
structure Move where
  /-- The bijection of paths. -/
  path : PairPath ≃ PairPath
  /-- The automorphism of classes. -/
  cls : SectionClass ≃ₗ[ℝ] SectionClass
  isMove : IsMove S path cls
  isMove_symm : IsMove S path.symm cls.symm

namespace Move

variable (m : Move S) {D D' : PairPath → PairPath} {ε : ℝ}

/-- The inverse move. -/
protected def symm : Move S := ⟨m.path.symm, m.cls.symm, m.isMove_symm, m.isMove⟩

/-- The moved border. -/
def push (b : Border SectionClass SectionClass) : Border SectionClass SectionClass :=
  ⟨b.m, b.n, fun j => m.cls (b.ψ j), fun u => b.Q (m.cls.symm u), b.M⟩

/-- The class of a moved path. -/
theorem toClass_path (u : PairPath) : toClass (m.path u) = m.cls (toClass u) := by
  have key {m : Move S} {u : PairPath} (hu : AEStronglyMeasurable (valueAt u) cylinderMeasure) :
      AEStronglyMeasurable (valueAt (m.path u)) cylinderMeasure :=
    (m.cls (toClass u)).aestronglyMeasurable.congr (m.isMove.coeFn hu)
  by_cases hu : AEStronglyMeasurable (valueAt u) cylinderMeasure
  · exact AEEqFun.ext ((coeFn_toClass (key hu)).trans (m.isMove.coeFn hu).symm)
  · have h1 : ¬ AEStronglyMeasurable (valueAt (m.path u)) cylinderMeasure := fun h => hu (by
      simpa [Move.symm] using key (m := m.symm) h)
    rw [toClass, toClass, dif_neg hu, dif_neg h1, map_zero]

/-- The values of a moved class. -/
theorem valueAt_ofClass_cls (u : SectionClass) :
    valueAt (ofClass (m.cls u)) =ᵐ[cylinderMeasure] valueAt (m.path (ofClass u)) := by
  have h1 : AEStronglyMeasurable (valueAt (ofClass u)) cylinderMeasure :=
    u.aestronglyMeasurable.congr (.of_forall fun p => (valueAt_ofClass u p).symm)
  have h2 := m.isMove.coeFn h1
  rw [toClass_ofClass] at h2
  exact h2.mono fun p hp => (valueAt_ofClass _ p).trans hp

/-- Linear forms on classes are moved before or after they are applied to paths. -/
theorem form_eq {q : PairPath → ℝ} (hq : q ∈ S.testForms) (u : SectionClass) :
    q (ofClass (m.cls u)) = q (m.path (ofClass u)) := by
  obtain ⟨η, -, rfl⟩ := hq
  exact integralAgainst_congr η (m.valueAt_ofClass_cls u)

/-- The linear forms on classes are kept. -/
theorem form_mem {q : SectionClass → ℝ} (hq : q ∈ S.forms) : (fun u => q (m.cls u)) ∈ S.forms := by
  obtain ⟨r, hr, rfl⟩ := hq
  exact ⟨_, m.isMove.form_mem hr, funext fun u => m.form_eq hr u⟩

/-- Borders of smooth sections with compact support are moved. -/
theorem isTestBorder_transport {b : Border PairPath PairPath} (hb : S.IsTestBorder b) :
    S.IsTestBorder (b.transport m.path m.path.symm) :=
  ⟨fun j => m.isMove.mapsTo (hb.1 j), fun i => m.isMove_symm.form_mem (hb.2 i)⟩

/-- Borders of smooth sections with compact support are moved before or after their classes are
taken. -/
theorem classBorder_transport {b : Border PairPath PairPath} (hb : S.IsTestBorder b) :
    classBorder (b.transport m.path m.path.symm) = m.push (classBorder b) :=
  congrArg₂ (fun ψ Q => (⟨b.m, b.n, ψ, Q, b.M⟩ : Border SectionClass SectionClass))
    (funext fun j => m.toClass_path (b.ψ j))
      (funext fun u => funext fun i => (m.symm.form_eq (hb.2 i) u).symm)

/-- The operators `D` and `D'` correspond under the move. -/
def Intertwines (D D' : PairPath → PairPath) : Prop :=
  ∀ φ ∈ S.testSections, D' (m.path φ) = m.path (D φ)

variable {m}

theorem Intertwines.symm (h : m.Intertwines D D') : m.symm.Intertwines D' D := fun φ hφ =>
  (m.path.eq_symm_apply.2 (by
    rw [← h _ (m.isMove_symm.mapsTo hφ), m.path.apply_symm_apply]) : D (m.path.symm φ) = _)

/-- Moves carry images to images. -/
theorem Intertwines.isImage (h : m.Intertwines D D') {u w : SectionClass}
    (hu : S.IsImage D ε u w) : S.IsImage D' ε (m.cls u) (m.cls w) := by
  obtain ⟨h1, h2, φ, hφ, h3, h4⟩ := hu
  have key {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (hN : N = S.norm ∨ N = S.valueNorm)
      {v : ℕ → SectionClass} {w : SectionClass}
      (hv : Tendsto (fun n => S.normSq N ε (v n - w)) atTop (𝓝 0)) :
      Tendsto (fun n => S.normSq N ε (m.cls (v n) - m.cls w)) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := m.isMove.exists_normSq_le hN ε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      fun n => (map_sub m.cls (v n) w ▸ hC (v n - w) :)
    simpa using ENNReal.Tendsto.const_mul hv (Or.inr ENNReal.coe_ne_top)
  refine ⟨m.isMove.mem (.inl rfl) h1, m.isMove.mem (.inr rfl) h2, fun n => m.path (φ n),
    fun n => m.isMove.mapsTo (hφ n), ?_, ?_⟩
  · simpa only [m.toClass_path] using key (.inl rfl) h3
  · simpa only [h _ (hφ _), m.toClass_path] using key (.inr rfl) h4

theorem Intertwines.isImage_iff (h : m.Intertwines D D') {u w : SectionClass} :
    S.IsImage D' ε (m.cls u) (m.cls w) ↔ S.IsImage D ε u w := by
  refine ⟨fun hu => ?_, h.isImage⟩
  have h1 := h.symm.isImage hu
  simpa [Move.symm] using h1

/-- The domains correspond. -/
theorem Intertwines.mem_domain_iff (h : m.Intertwines D D') {u : SectionClass} :
    m.cls u ∈ S.domain D' ε ↔ u ∈ S.domain D ε :=
  (m.cls.surjective.exists.trans (exists_congr fun _ => h.isImage_iff))

/-- **The closures correspond.** -/
theorem Intertwines.extend_eq (h : m.Intertwines D D') (u : SectionClass) :
    S.extend D' ε (m.cls u) = m.cls (S.extend D ε u) := by
  have h1 : (∃! w, S.IsImage D' ε (m.cls u) w) ↔ ∃! w, S.IsImage D ε u w :=
    (m.cls.toEquiv.existsUnique_congr fun {w} => h.isImage_iff.symm).symm
  unfold SobolevData.extend
  split_ifs with h2 h3 h3
  · exact h2.unique h2.choose_spec.1 (h.isImage h3.choose_spec.1)
  · exact absurd (h1.1 h2) h3
  · exact absurd (h1.2 h3) h2
  · exact (map_zero _).symm

variable (m) in
/-- A move as an equivalence for borders. -/
def borderEquiv (ε : ℝ) {U₀ U₁ : Set SectionClass} (hU : ∀ u, m.cls u ∈ U₁ ↔ u ∈ U₀) :
    BorderEquiv U₀ (S.values ε) S.forms U₁ (S.values ε) S.forms where
  unknown := m.cls
  rhs := m.cls
  mem_unknown := hU
  mem_rhs w := ⟨fun h => m.cls.symm_apply_apply w ▸ m.isMove_symm.mem (.inr rfl) h,
    m.isMove.mem (.inr rfl)⟩
  mem_form q := ⟨fun h => by simpa using m.form_mem h, m.symm.form_mem⟩

/-- Framings correspond. -/
theorem Intertwines.isFraming_push_iff (h : m.Intertwines D D')
    (b : Border SectionClass SectionClass) :
    (m.push b).IsFraming (S.extend D' ε) (S.domain D' ε) (S.values ε) S.forms ↔
      b.IsFraming (S.extend D ε) (S.domain D ε) (S.values ε) S.forms :=
  (m.borderEquiv ε fun _ => h.mem_domain_iff).isFraming_push_iff (fun u => h.extend_eq u) b

/-- **Complex framings correspond**, if the move commutes with the complex structures. -/
theorem Intertwines.isComplexFraming (h : m.Intertwines D D') {I I' : PairPath → PairPath}
    (hI : ∀ u, mapClass I (m.cls u) = m.cls (mapClass I u))
    (hI' : ∀ u, mapClass I' (m.cls u) = m.cls (mapClass I' u)) {b : Border PairPath PairPath}
    (hb : S.IsComplexFraming D I I' b) :
    S.IsComplexFraming D' I I' (b.transport m.path m.path.symm) := by
  refine ⟨m.isTestBorder_transport hb.1, hb.2.mono fun ε ⟨k, l, ψ, Q, M, e, hQ, hf⟩ => ?_⟩
  rw [m.classBorder_transport hb.1]
  refine ⟨k, l, fun j => m.cls (ψ j), fun u => Q (m.cls.symm u), M, ?_, fun u hu i => ?_,
    (h.isFraming_push_iff _).2 hf⟩
  · rw [e]
    refine congrArg (fun φ => (⟨k * 2, l * 2, φ, _, _⟩ : Border SectionClass SectionClass))
      (funext fun j => ?_)
    change m.cls (if _ then _ else _) = _
    rw [apply_ite m.cls, ← hI']
  · obtain ⟨u, rfl⟩ := m.cls.surjective u
    simp only [hI, m.cls.symm_apply_apply, hQ u (h.mem_domain_iff.1 hu)]

/-- **Transported signs correspond** along families of operators. -/
theorem transportSign_push {D D' : ℝ → PairPath → PairPath} (h : ∀ r, m.Intertwines (D r) (D' r))
    {b c : Border SectionClass SectionClass} {σ : ℤ}
    (hσ : TransportSign (fun r => S.extend (D r) ε) (⋂ r ∈ Icc (0 : ℝ) 1, S.domain (D r) ε)
      (S.values ε) S.forms b c σ) :
    TransportSign (fun r => S.extend (D' r) ε) (⋂ r ∈ Icc (0 : ℝ) 1, S.domain (D' r) ε)
      (S.values ε) S.forms (m.push b) (m.push c) σ := by
  obtain ⟨-, F, hF⟩ := hσ.1 0 ⟨le_rfl, zero_le_one⟩
  refine (m.borderEquiv ε fun u => ?_).transportSign_push ?_ ?_ (fun r u => (h r).extend_eq u) hσ
  · simp only [mem_iInter, (h _).mem_domain_iff]
  · rw [← hF]
    exact fun w hw w' hw' => sub_mem hw hw'
  · rw [← hF]
    exact zero_mem F

end Move

end FurtherNotions.MovingGauge
