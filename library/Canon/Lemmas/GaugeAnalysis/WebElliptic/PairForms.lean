/-
Pairs of forms of a bifold bundle without singular set as the sections of their bundle.
-/
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FormPairs
import Canon.Geometry.Manifold.DifferentialOperator
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PairBundle

/-!
# Pairs of forms as sections

On a bifold without singular set a section and a 1-form of the adjoint bundle of a bifold bundle
are the same as a smooth section of the bundle of pairs.

## Main definitions

* `GaugeAnalysis.pairValue`: the coefficients of a pair in a chart.
* `GaugeAnalysis.pairSectionsEquiv`: they are the smooth sections of the bundle of pairs.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The coefficients of a pair at a point of a chart. -/
def pairValue (u : FrameZeroForm A × FrameOneForm A) (i : A.Index) (x : Coord n) : PairFibre n :=
  (skewPart (u.1 i x), fun μ => skewPart (u.2 i x μ))

/-- The section component of the coefficients. -/
theorem fst_pairValue (u : FrameZeroForm A × FrameOneForm A) (i : A.Index) (x : Coord n) :
    (pairValue u i x).1 = skewPart (u.1 i x) :=
  rfl

/-- The 1-form component of the coefficients. -/
theorem snd_pairValue (u : FrameZeroForm A × FrameOneForm A) (i : A.Index) (x : Coord n)
    (μ : Fin n) : (pairValue u i x).2 μ = skewPart (u.2 i x μ) :=
  rfl

/-- The law of forms, read on the coefficients. -/
theorem turn_pairValue (P : BifoldBundle A) {u : FrameZeroForm A × FrameOneForm A}
    (hu : u ∈ pairForms P) {i j : A.Index} {U : Set (Coord n)} {ψ : Coord n → Coord n}
    (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U) (hf : IsFree (A.axes i) r)
    (hT : IsRotation (P.transition i j r (ψ r))) :
    turn (star (P.transition i j r (ψ r))) (fun ν μ => jacobian ψ r ν μ) (pairValue u j (ψ r)) =
      pairValue u i r := by
  obtain ⟨⟨-, -, a3, a4⟩, -, -, b3, b4⟩ := hu
  set T := P.transition i j r (ψ r)
  have hc : ∀ a c : End3, a * T = T * c → star T * (a * star (star T)) = c := fun a c h => by
    rw [star_star, h, ← mul_assoc, hT.1, one_mul]
  have hs : ∀ a : End3, star a = -a → (skewPart a : End3) = a := fun a ha =>
    congrArg Subtype.val (skewPart_coe ⟨a, ha⟩)
  refine PairFibre.ext (Subtype.ext ?_) fun μ => Subtype.ext ?_
  · simp only [turn_fst, coe_conjSkew, fst_pairValue, hs _ (a3 _ _)]
    exact hc _ _ (a4 i j U ψ hl r hr hf)
  · simp only [turn_snd, snd_pairValue, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
      coe_conjSkew, hs _ (b3 _ _ _)]
    rw [← hc _ _ (b4 i j U ψ hl r hr hf μ)]
    simp [Finset.sum_mul, Finset.mul_sum]

/-- The coefficients of a pair of forms are smooth in every chart. -/
theorem contDiffOn_pairValue {P : BifoldBundle A} {u : FrameZeroForm A × FrameOneForm A}
    (hu : u ∈ pairForms P) (i : A.Index) :
    ContDiffOn ℝ ∞ (pairValue u i) (A.domain i) :=
  PairFibre.contDiffOn (skewPart.contDiff.comp_contDiffOn (hu.1.1 i))
    fun μ => skewPart.contDiff.comp_contDiffOn (hu.2.1 i μ)

/-- The pair with the coefficients `v`. -/
def pairOfValue (v : A.Index → Coord n → PairFibre n) : FrameZeroForm A × FrameOneForm A :=
  (fun i x => (v i x).1, fun i x μ => (v i x).2 μ)

/-- The coefficients of the pair with given coefficients. -/
theorem pairValue_pairOfValue (v : A.Index → Coord n → PairFibre n) (i : A.Index) (x : Coord n) :
    pairValue (pairOfValue v) i x = v i x :=
  PairFibre.ext (skewPart_coe _) fun _ => skewPart_coe _

/-- Coefficients that are smooth, vanish outside the domains and obey the law form a pair of
forms. -/
theorem pairOfValue_mem (P : BifoldBundle A) {v : A.Index → Coord n → PairFibre n}
    (hs : ∀ i, ContDiffOn ℝ ∞ (v i) (A.domain i)) (h0 : ∀ i, ∀ x ∉ A.domain i, v i x = 0)
    (hl : ∀ i j U ψ, A.IsLift i j U ψ → ∀ r ∈ U, IsFree (A.axes i) r →
      turn (star (P.transition i j r (ψ r))) (fun ν μ => jacobian ψ r ν μ) (v j (ψ r)) = v i r ∧
        P.transition i j r (ψ r) * star (P.transition i j r (ψ r)) = 1) :
    pairOfValue v ∈ pairForms P := by
  have hc : ∀ T a c : End3, T * star T = 1 → star T * (a * star (star T)) = c → a * T = T * c :=
    fun T a c hT h => by rw [← h, star_star, ← mul_assoc, hT, one_mul]
  refine ⟨⟨fun i => (skewEnd.subtypeL.comp (PairFibre.fstL n)).contDiff.comp_contDiffOn (hs i),
    fun i x hx => ?_,
    fun i x => (v i x).1.2, fun i j U ψ hlift r hr hf => ?_⟩,
    fun i μ => (skewEnd.subtypeL.comp (PairFibre.sndL μ)).contDiff.comp_contDiffOn (hs i),
    fun i x hx => ?_, fun i x μ => ((v i x).2 μ).2, fun i j U ψ hlift r hr hf μ => ?_⟩
  · simp [pairOfValue, h0 i x hx]
  · obtain ⟨e, hT⟩ := hl i j U ψ hlift r hr hf
    refine hc _ _ _ hT ?_
    simp only [pairOfValue, ← e, turn_fst, coe_conjSkew]
  · ext1 μ
    simp [pairOfValue, h0 i x hx]
  · obtain ⟨e, hT⟩ := hl i j U ψ hlift r hr hf
    refine hc _ _ _ hT ?_
    simp only [pairOfValue, ← e, turn_snd, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul,
      coe_conjSkew]
    simp [Finset.sum_mul, Finset.mul_sum]

section Sections

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] {A : BifoldAtlas n I M (∅ : Set M)}
  (P : BifoldBundle A)

/-- The smooth sections of the bundle of pairs. -/
abbrev PairSections : Type _ :=
  ↥(contMDiffSections I ℝ (PairFibre n) (pairCore P).Fiber)

/-- The coefficients of a section in the chart with index `i`. -/
def sectionValue (s : PairSections P) (i : A.Index) (x : Coord n) : PairFibre n :=
  haveI := Classical.propDecidable
  if x ∈ A.domain i then
    turn (P.transition ((pairCore P).indexAt (A.chart i x)).index i
      (((pairCore P).indexAt (A.chart i x)).toFun (A.chart i x)) x)
      (fun ν μ => jacobian (chartChange ((pairCore P).indexAt (A.chart i x)) i) x ν μ)
      (s.1 (A.chart i x))
  else 0

/-- The coefficients of a section at a point of a chart section. -/
theorem sectionValue_toFun (s : PairSections P) {σ : ChartSection A} {p : M}
    (hp : p ∈ σ.baseSet) :
    sectionValue P s σ.index (σ.toFun p) =
      pairChange P ((pairCore P).indexAt p) σ p (s.1 p) := by
  rw [sectionValue, if_pos (σ.mapsTo hp), σ.chart_toFun p hp]
  rfl

/-- The coefficients of a section are smooth in every chart. -/
theorem contDiffOn_sectionValue (s : PairSections P) (i : A.Index) :
    ContDiffOn ℝ ∞ (sectionValue P s i) (A.domain i) := fun x hx => by
  obtain ⟨σ, rfl, hp, -, W, hW, -, hWσ⟩ := exists_injOn_chartSection i hx
  have : MemTrivializationAtlas ((pairCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, PairFibre n) ∞
      (fun q => ((pairCore P).localTriv σ ⟨q, s.1 q⟩).2) (A.chart σ.index x) :=
    (Bundle.Trivialization.contMDiffAt_section_iff ((pairCore P).localTriv σ) hp).1 (s.2 _)
  refine ((h1.comp x (A.contMDiffAt_chart _ x hx (isFree_of_mem_domain hx))).contDiffAt
    |>.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hW] with r hr
  rw [← congrArg (sectionValue P s σ.index) (hWσ r hr).2, sectionValue_toFun P s (hWσ r hr).1]
  rfl

/-- The coefficients of a section form a pair of forms. -/
theorem pairOfValue_sectionValue_mem (s : PairSections P) :
    pairOfValue (sectionValue P s) ∈ pairForms P := by
  refine pairOfValue_mem P (contDiffOn_sectionValue P s) (fun i x hx => if_neg hx)
    fun i j U ψ hl r hr _ => ?_
  have hi : A.IsRegularPoint i r := isRegularPoint_of_mem_domain (hl.2.1 hr)
  have hj : A.IsRegularPoint j (ψ r) := isRegularPoint_of_mem_domain (hl.2.2.1 hr)
  have hc := hl.2.2.2.2 r hr
  refine ⟨?_, by
    rw [← transition_eq_star P hi hj hc.symm, P.transition_comp j i j _ _ _ hj hi hj hc hc.symm,
      P.transition_self j _ hj]⟩
  have hσ := (pairCore P).mem_baseSet_at (A.chart i r)
  rw [sectionValue, sectionValue, if_pos hi.1, if_pos hj.1, hc,
    ← transition_eq_star P hi hj hc.symm]
  refine (turn_turn _ _ (jacobian ψ r) _ _).trans ?_
  rw [jacobian_chartChange_comp _ hl hr hσ,
    P.transition_comp _ j i _ _ _ (ChartSection.isRegularPoint _ hσ) hj hi
      ((ChartSection.chart_toFun _ _ hσ).trans hc.symm) hc]

/-- The section with the coefficients of a pair of forms. -/
def pairSection (u : pairForms P) : PairSections P :=
  ⟨fun p => pairValue u.1 ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p), by
    intro p₀
    have hp := (pairCore P).mem_baseSet_at p₀
    set σ := (pairCore P).indexAt p₀
    have : MemTrivializationAtlas ((pairCore P).localTriv σ) := ⟨⟨σ, rfl⟩⟩
    refine (Bundle.Trivialization.contMDiffAt_section_iff ((pairCore P).localTriv σ) hp).2 ?_
    refine (((contDiffOn_pairValue u.2 σ.index).contDiffAt
      ((A.isOpen_domain _).mem_nhds (σ.mapsTo hp))).contMDiffAt.comp p₀
      (σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hp))).congr_of_eventuallyEq ?_
    filter_upwards [σ.isOpen_baseSet.mem_nhds hp] with q hq
    have hρ := (pairCore P).mem_baseSet_at q
    set ρ := (pairCore P).indexAt q
    have hl := isLift_chartChange ρ σ.index
    have he : chartChange ρ σ.index (σ.toFun q) = ρ.toFun q := by
      rw [chartChange, σ.chart_toFun q hq]
    have hreg := ρ.isRegularPoint hρ
    have hcq : A.chart σ.index (σ.toFun q) = A.chart ρ.index (ρ.toFun q) := by
      rw [σ.chart_toFun q hq, ρ.chart_toFun q hρ]
    have := turn_pairValue P u.2 hl (toFun_mem_changeDomain hq hρ)
      (isFree_of_mem_domain (σ.mapsTo hq))
      (he ▸ P.isRotation _ _ _ _ (σ.isRegularPoint hq) hreg hcq)
    rw [he, ← transition_eq_star P (σ.isRegularPoint hq) hreg hcq] at this
    exact this⟩

/-- The coefficients of a sum of sections. -/
theorem sectionValue_add (s t : PairSections P) (i : A.Index) (x : Coord n) :
    sectionValue P (s + t) i x = sectionValue P s i x + sectionValue P t i x := by
  unfold sectionValue
  split_ifs with h
  · exact (turn _ _).map_add (show PairFibre n from s.1 (A.chart i x))
      (show PairFibre n from t.1 (A.chart i x))
  · exact (add_zero _).symm

set_option synthInstance.maxHeartbeats 80000 in
/-- The coefficients of a multiple of a section. -/
theorem sectionValue_smul (c : ℝ) (s : PairSections P) (i : A.Index) (x : Coord n) :
    sectionValue P (c • s) i x = c • sectionValue P s i x := by
  unfold sectionValue
  split_ifs with h
  · exact (turn _ _).map_smul c (show PairFibre n from s.1 (A.chart i x))
  · exact (smul_zero _).symm

/-- The pairs of forms are the smooth sections of the bundle of pairs. -/
def pairSectionsEquiv : PairSections P ≃ₗ[ℝ] pairForms P where
  toFun s := ⟨pairOfValue (sectionValue P s), pairOfValue_sectionValue_mem P s⟩
  invFun := pairSection P
  map_add' s t := by
    refine Subtype.ext (Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_))
    all_goals simp [pairOfValue, sectionValue_add]
  map_smul' c s := by
    refine Subtype.ext (Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_))
    all_goals simp [pairOfValue, sectionValue_smul]
  left_inv s := by
    refine Subtype.ext (funext fun p => ?_)
    have hp := (pairCore P).mem_baseSet_at p
    show pairValue (pairOfValue (sectionValue P s)) _ _ = s.1 p
    rw [pairValue_pairOfValue, sectionValue_toFun P s hp]
    exact (pairCore P).coordChange_self _ p hp _
  right_inv u := by
    refine Subtype.ext ?_
    have key : ∀ i x, x ∈ A.domain i → sectionValue P (pairSection P u) i x = pairValue u.1 i x := by
      intro i x hx
      have hi : A.IsRegularPoint i x := isRegularPoint_of_mem_domain hx
      have hρ := (pairCore P).mem_baseSet_at (A.chart i x)
      have hρr := ChartSection.isRegularPoint _ hρ
      have hc := (ChartSection.chart_toFun _ _ hρ).symm
      rw [sectionValue, if_pos hx, transition_eq_star P hi hρr hc]
      exact turn_pairValue P u.2 (isLift_chartChange ((pairCore P).indexAt (A.chart i x)) i)
        ⟨hx, hρ⟩ hi.2 (P.isRotation _ _ _ _ hi hρr hc)
    obtain ⟨⟨-, a2, a3, -⟩, -, b2, b3, -⟩ := u.2
    refine Prod.ext (funext fun i => funext fun x => ?_)
      (funext fun i => funext fun x => funext fun μ => ?_)
    · by_cases hx : x ∈ A.domain i
      · simp only [pairOfValue, key i x hx, pairValue]
        exact congrArg Subtype.val (skewPart_coe ⟨_, a3 i x⟩)
      · simp [pairOfValue, sectionValue, hx, a2 i x hx]
    · by_cases hx : x ∈ A.domain i
      · simp only [pairOfValue, key i x hx, pairValue]
        exact congrArg Subtype.val (skewPart_coe ⟨_, b3 i x μ⟩)
      · simp [pairOfValue, sectionValue, hx, b2 i x hx]

/-- The coefficients of the pair of a section are the coefficients of the section. -/
theorem pairSectionsEquiv_apply (s : PairSections P) (i : A.Index) (x : Coord n) :
    pairValue (pairSectionsEquiv P s).1 i x = sectionValue P s i x :=
  pairValue_pairOfValue _ _ _

end Sections

end GaugeAnalysis

end
