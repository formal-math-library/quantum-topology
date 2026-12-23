import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.PointZeros
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Geometry.Restriction
import Mathlib.Algebra.Module.Torsion.Prod
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit

/-!
# Changing the map on the incoming end

A homotopy of maps without zeros off a point is changed into one whose zeros are finitely many
instants over whole orbits and put before the joining: the structure stays the same.  Fields of
one class on a connected end are read as such homotopies.

## Main results

*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.TraceModel.exists_joinData_lowerMap_eq`:
  the change.
*
  `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC.OrbitReading.exists_homotopy_of_mk_eq`:
  classes as homotopies. -/

open Module Set Filter Bundle FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.SpinC

open FurtherProofs.DInvariant

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {g : Metric4 X}

/-- **Fields of one class, read along the orbits, are homotopic off a point.** -/
theorem OrbitReading.exists_homotopy_of_mk_eq {Y Y' : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [PreconnectedSpace Y]
    [TopologicalSpace Y'] {T : ∀ x : X, TangentSpace (𝓡∂ 4) x} (R : OrbitReading X Y' T)
    {oY : Manifold.Orientation (𝓡 3) Y} {j : Y → X}
    {e : ∀ y : Y, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y}
    {A : ∀ y : Y, LoopSurgery.TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) (j y)}
    (hA : IsEndFrame oX oY j e A) (hj : IsBoundaryPiece j)
    (κ : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ) (hdom : ∀ y, j y ∈ R.domain)
    (hread : ∀ y u, R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (e y (κ.symm u))) = u)
    {a a' : Y → ℝ × ℂ} (ha : Continuous a) (ha0 : ∀ y, a y ≠ 0) (ha' : Continuous a')
    (ha'0 : ∀ y, a' y ≠ 0)
    (h : Manifold.VectorFieldClass.mk _ (isRelativeVectorField_frameField hA κ ha ha0) =
      Manifold.VectorFieldClass.mk _ (isRelativeVectorField_frameField hA κ ha' ha'0)) (x : Y) :
    ∃ f : ℝ → Y → ℝ × ℂ,
      ContinuousOn (fun p : ℝ × Y => f p.1 p.2) (Icc 0 1 ×ˢ ({x} : Set Y)ᶜ) ∧
      (∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ≠ x, f σ y ≠ 0) ∧ ∀ y ≠ x, f 0 y = a y ∧ f 1 y = a' y := by
  obtain ⟨F, hF, hF0, hF01⟩ := (Quotient.exact h : SmoothEulerStructure.Homologous (𝓡 3) _ _) x
  rw [PreconnectedSpace.connectedComponent_eq_univ, ← Set.compl_eq_univ_sdiff] at hF hF0 hF01
  refine ⟨fun σ y => R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (F σ y)), ?_, fun σ hσ y hy => ?_,
    fun y hy => ?_⟩
  · exact R.continuousOn_read.comp
      ((hj.1.continuous_tangentMap (by simp)).comp_continuousOn hF) fun q _ => hdom q.2
  · obtain ⟨u, hu⟩ := (hA.bijective y).2 (F σ y)
    show R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (F σ y)) ≠ 0
    rw [← hu, ← κ.symm_apply_apply u, hread]
    intro h0
    refine (hF0 σ hσ y hy).1 ?_
    rw [← hu, κ.map_eq_zero_iff.1 h0, map_zero]
  · obtain ⟨e₀, e₁⟩ := hF01 y hy
    constructor
    · show R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (F 0 y)) = a y
      rw [e₀]
      exact hread y (a y)
    · show R.read (j y) (mfderiv (𝓡 3) (𝓡∂ 4) j y (F 1 y)) = a' y
      rw [e₁]
      exact hread y (a' y)

/-- A homotopy of maps without zeros off a point becomes a homotopy everywhere with zeros over
that point only. -/
theorem exists_continuous_homotopy_of_punctured {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {a b : M → ℝ × ℂ} {x : M}
    (ha : Continuous a) (hb : Continuous b) {f : ℝ → M → ℝ × ℂ}
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Icc 0 1 ×ˢ ({x} : Set M)ᶜ))
    (hf0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ≠ x, f σ y ≠ 0)
    (hf01 : ∀ y ≠ x, f 0 y = a y ∧ f 1 y = b y) (ha0 : ∀ y, a y ≠ 0) (hb0 : ∀ y, b y ≠ 0) :
    ∃ H : ℝ × M → ℝ × ℂ, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ ({x} : Set M), H (t, y) ≠ 0) ∧
      ∀ y, H (0, y) = a y ∧ H (1, y) = b y := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let φ : M → ℝ := fun y => min 1 (dist y x)
  have hφ : Continuous φ := continuous_const.min (continuous_id.dist continuous_const)
  have hφ0 : ∀ {y}, y ≠ x → 0 < φ y := fun {y} hy => lt_min one_pos (dist_pos.2 hy)
  have hφ1 : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y => ⟨le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  have hφx : φ x = 0 := by simp [φ]
  let c : ℝ → M → ℝ := fun τ y => (1 - τ) * ‖a y‖ + τ * ‖b y‖
  have hcc : Continuous fun p : ℝ × M => c p.1 p.2 :=
    ((continuous_const.sub continuous_fst).mul (ha.norm.comp continuous_snd)).add
      (continuous_fst.mul (hb.norm.comp continuous_snd))
  have hc0 : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ y, 0 < c τ y := fun τ hτ y => by
    have h1 := norm_pos_iff.2 (ha0 y)
    have h2 := norm_pos_iff.2 (hb0 y)
    rcases hτ.1.eq_or_lt with rfl | h
    · simpa [c] using h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hτ.2) h1.le) (mul_pos h h2)
  let m : ℝ × M → ℝ × ℂ := fun p => (φ p.2 * c p.1 p.2 / ‖f p.1 p.2‖) • f p.1 p.2
  have hm : ContinuousOn m (Icc 0 1 ×ˢ univ) := fun p hp => by
    by_cases hy : p.2 = x
    · have hzero : m p = 0 := by simp [m, hy, hφx]
      rw [ContinuousWithinAt, hzero]
      refine squeeze_zero_norm (a := fun q => |φ q.2 * c q.1 q.2|) (fun q => ?_) ?_
      · by_cases hf' : f q.1 q.2 = 0
        · simp only [m, hf', smul_zero, norm_zero]
          exact abs_nonneg _
        · simp [m, norm_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hf')]
      · have h : Continuous fun q : ℝ × M => |φ q.2 * c q.1 q.2| :=
          ((hφ.comp continuous_snd).mul hcc).abs
        simpa [ContinuousWithinAt, hy, hφx] using h.continuousWithinAt
            (s := Icc (0 : ℝ) 1 ×ˢ univ) (x := p)
    · have hopen : IsOpen ((univ : Set ℝ) ×ˢ ({x} : Set M)ᶜ) :=
        isOpen_univ.prod isOpen_compl_singleton
      refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_
        (inter_mem_nhdsWithin _ (hopen.mem_nhds (x := p) ⟨mem_univ _, hy⟩))
      have hfc : ContinuousWithinAt (fun q : ℝ × M => f q.1 q.2)
          ((Icc (0 : ℝ) 1 ×ˢ univ) ∩ (univ ×ˢ ({x} : Set M)ᶜ)) p :=
        (hf p ⟨hp.1, hy⟩).mono fun q hq => ⟨hq.1.1, hq.2.2⟩
      exact ((((hφ.comp continuous_snd).mul hcc).continuousWithinAt).div hfc.norm
        (norm_ne_zero_iff.2 (hf0 _ hp.1 _ hy))).smul hfc
  have hm01 : ∀ y, m (0, y) = φ y • a y ∧ m (1, y) = φ y • b y := fun y => by
    by_cases hy : y = x
    · simp [m, hy, hφx]
    · obtain ⟨e₀, e₁⟩ := hf01 y hy
      constructor
      · simp [m, c, e₀, mul_div_assoc, div_self (norm_ne_zero_iff.2 (ha0 y))]
      · simp [m, c, e₁, mul_div_assoc, div_self (norm_ne_zero_iff.2 (hb0 y))]
  refine ⟨fun p => if p.1 ≤ 1 / 3 then (1 - 3 * p.1 + 3 * p.1 * φ p.2) • a p.2
    else if p.1 ≤ 2 / 3 then m (3 * p.1 - 1, p.2)
    else (3 * p.1 - 2 + (3 - 3 * p.1) * φ p.2) • b p.2, ?_, fun t ht y hy => ?_,
        fun y => by norm_num⟩
  · refine ContinuousOn.if ?_ ?_ (ContinuousOn.if ?_ ?_ ?_)
    · rintro p ⟨-, hp⟩
      have h1 : p.1 = 1 / 3 := frontier_le_subset_eq continuous_fst continuous_const hp
      rw [h1]
      norm_num [(hm01 p.2).1]
    · exact (((by fun_prop : Continuous fun p : ℝ × M => 1 - 3 * p.1 + 3 * p.1 * φ p.2)).smul
        (ha.comp continuous_snd)).continuousOn
    · rintro p ⟨-, hp⟩
      have h1 : p.1 = 2 / 3 := frontier_le_subset_eq continuous_fst continuous_const hp
      rw [h1]
      norm_num [(hm01 p.2).2]
    · refine hm.comp (f := fun p : ℝ × M => (3 * p.1 - 1, p.2)) (by fun_prop)
        fun p hp => ⟨?_, mem_univ _⟩
      have h1 : p.1 ≤ 2 / 3 := closure_minimal (s := {p : ℝ × M | p.1 ≤ 2 / 3})
        (t := {p | p.1 ≤ 2 / 3}) (fun _ h => h) (isClosed_le continuous_fst continuous_const) hp.2
      have h2 : 1 / 3 ≤ p.1 := closure_minimal (s := {p : ℝ × M | ¬p.1 ≤ 1 / 3})
        (t := {p | 1 / 3 ≤ p.1}) (fun _ h => (not_le.1 h).le)
        (isClosed_le continuous_const continuous_fst) hp.1.2
      exact ⟨by linarith, by linarith⟩
    · exact (((by fun_prop : Continuous fun p : ℝ × M => 3 * p.1 - 2 + (3 - 3 * p.1) * φ p.2)).smul
        (hb.comp continuous_snd)).continuousOn
  · have hp := hφ0 hy
    show (if _ then _ else if _ then _ else _) ≠ (0 : ℝ × ℂ)
    split_ifs with h h'
    · have h : t ≤ 1 / 3 := h
      refine smul_ne_zero (ne_of_gt (show 0 < 1 - 3 * t + 3 * t * φ y from ?_)) (ha0 y)
      rcases ht.1.eq_or_lt with rfl | ht0
      · norm_num
      · nlinarith [mul_pos ht0 hp]
    · have hτ : 3 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [not_le.1 h], by linarith⟩
      exact smul_ne_zero (div_ne_zero (mul_ne_zero hp.ne' (hc0 _ hτ y).ne')
        (norm_ne_zero_iff.2 (hf0 _ hτ y hy))) (hf0 _ hτ y hy)
    · have h' : 2 / 3 < t := not_le.1 h'
      refine smul_ne_zero (ne_of_gt (show 0 < 3 * t - 2 + (3 - 3 * t) * φ y from ?_)) (hb0 y)
      rcases ht.2.eq_or_lt with rfl | ht1
      · norm_num
      · nlinarith [mul_pos (sub_pos.2 ht1) hp]

namespace TraceModel

open _root_.FloerTheory.NegativeDefinite.SpinC.TraceModel

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] {D : TraceModel X M N}

/-- The point of an inner parameter of a whole orbit is interior. -/
theorem isInteriorPoint_phasePoint (hD : D.IsRegular) {q : ℝ × M} (hq : q.1 ∈ Ioo (0 : ℝ) 1)
    (hy : q.2 ∉ D.core) : (𝓡∂ 4).IsInteriorPoint (D.phasePoint q) := by
  obtain ⟨⟨hl, hu⟩, hb, ht, hm⟩ := D.phase_phasePoint (Ioo_subset_Icc_self hq) hy
  exact hD.interior_of_time _ hl hu (ht.symm ▸ hm.1) (by rw [hb, ht]; exact hm.2)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- **The map on `M` may be changed by a homotopy off a point.** -/
theorem exists_joinData_lowerMap_eq [T2Space X] [T2Space M] [CompactSpace M] [T1Space N]
    (hD : D.IsRegular) (hcore : interior D.core = ∅) {P₀ : Finset (ℝ × M)}
    (F₀ : D.JoinData (P₀ : Set (ℝ × M)))
    (hP₀ : ∀ q ∈ P₀, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q))
    {a' : M → ℝ × ℂ} (ha' : Continuous a') (ha'0 : ∀ y, a' y ≠ 0) {x : M} {f : ℝ → M → ℝ × ℂ}
    (hf : ContinuousOn (fun p : ℝ × M => f p.1 p.2) (Icc 0 1 ×ˢ ({x} : Set M)ᶜ))
    (hf0 : ∀ σ ∈ Icc (0 : ℝ) 1, ∀ y ≠ x, f σ y ≠ 0)
    (hf01 : ∀ y ≠ x, f 0 y = a' y ∧ f 1 y = F₀.lowerMap y) :
    ∃ (P : Finset (ℝ × M)) (F : D.JoinData (P : Set (ℝ × M)))
      (hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q)),
      F.lowerMap = a' ∧ F.upperMap = F₀.upperMap ∧
      (pairOfFields oX g (gluedFields F₀ hP₀)).spinC =
        (pairOfFields oX g (gluedFields F hP)).spinC := by
  classical
  obtain ⟨H₀, hH₀, hH₀0, hH₀01⟩ : ∃ H : ℝ × M → ℝ × ℂ, ContinuousOn H (Icc 0 1 ×ˢ univ) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∉ ({x} : Set M), H (t, y) ≠ 0) ∧
      ∀ y, H (0, y) = a' y ∧ H (1, y) = F₀.lowerMap y :=
    exists_continuous_homotopy_of_punctured ha' F₀.continuous_lowerMap hf hf0 hf01 ha'0
      F₀.lowerMap_ne_zero
  obtain ⟨Q, H', hQ, hQmem, hH', hH'0, hH'01⟩ := exists_homotopy_point_zeros (finite_singleton x)
    hcore hH₀ (fun y => ⟨(hH₀01 y).1 ▸ ha'0 y, (hH₀01 y).2 ▸ F₀.lowerMap_ne_zero y⟩) hH₀0
  have he : ∀ y, H' (0, y) = a' y ∧ H' (1, y) = F₀.lowerMap y := fun y =>
    ⟨(hH'01 y).1.trans (hH₀01 y).1, (hH'01 y).2.trans (hH₀01 y).2⟩
  let P : Finset (ℝ × M) := hQ.toFinset.image (fun q => (q.1 / 2, q.2)) ∪
    (P₀.filter fun q => q.2 ∉ D.core).image fun q => ((q.1 + 1) / 2, q.2)
  have hcut : ∀ {c : ℝ → ℝ} {s : Set (ℝ × M)}, s ⊆ {p | c p.1 ∈ Icc 0 1} → Continuous c →
      ContinuousOn (fun p : ℝ × M => H' (c p.1, p.2)) s := fun {c s} hs hc =>
    hH'.comp ((hc.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun p hp => ⟨hs hp, mem_univ _⟩
  let F : D.JoinData (P : Set (ℝ × M)) :=
    { lowerMap := a'
      upperMap := F₀.upperMap
      joining := fun s y => if s ≤ 1 / 2 then H' (2 * s, y) else F₀.joining (2 * s - 1) y
      continuous_lowerMap := ha'
      continuous_upperMap := F₀.continuous_upperMap
      mem_Ioo := fun q hq => by
        rcases Finset.mem_union.1 hq with hq | hq <;> obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
        · obtain ⟨h1, -⟩ := hQmem q' (hQ.mem_toFinset.1 hq')
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · obtain ⟨h1, h2⟩ := F₀.mem_Ioo q' (Finset.mem_filter.1 hq').1
          exact ⟨by linarith, by linarith⟩
      continuousOn_joining := by
        refine ContinuousOn.if ?_ ?_ ?_
        · rintro q ⟨⟨⟨-, hy⟩, -⟩, hq⟩
          have h1 : q.1 = 1 / 2 := frontier_le_subset_eq continuous_fst continuous_const hq
          rw [h1]
          norm_num [(he q.2).2, F₀.joining_zero q.2 hy]
        · refine hcut (c := fun s => 2 * s) (fun p hp => ?_) (by fun_prop)
          have := closure_minimal (s := {p : ℝ × M | p.1 ≤ 1 / 2}) (t := {p | p.1 ≤ 1 / 2})
            (fun _ h => h) (isClosed_le continuous_fst continuous_const) hp.2
          exact ⟨by linarith [hp.1.1.1.1], by linarith [show p.1 ≤ 1 / 2 from this]⟩
        · refine F₀.continuousOn_joining.comp (f := fun p : ℝ × M => (2 * p.1 - 1, p.2))
            (by fun_prop) fun p hp => ?_
          have h1 : 1 / 2 ≤ p.1 := closure_minimal (s := {p : ℝ × M | ¬p.1 ≤ 1 / 2})
            (t := {p | 1 / 2 ≤ p.1}) (fun _ h => (not_le.1 h).le)
            (isClosed_le continuous_const continuous_fst) hp.2
          refine ⟨⟨⟨by linarith, by linarith [hp.1.1.1.2]⟩, hp.1.1.2⟩, fun hm => hp.1.2 ?_⟩
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_,
            Finset.mem_filter.2 ⟨hm, hp.1.1.2⟩, Prod.ext (by ring) rfl⟩)
      lowerMap_ne_zero := ha'0
      upperMap_ne_zero := F₀.upperMap_ne_zero
      joining_ne_zero := fun q hq => by
        split <;> rename_i h
        · refine hH'0 _ ⟨⟨⟨by linarith [hq.1.1.1], by linarith⟩, mem_univ _⟩, fun hm => hq.2 ?_⟩
          exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, hQ.mem_toFinset.2 hm,
            Prod.ext (by ring) rfl⟩)
        · refine F₀.joining_ne_zero (2 * q.1 - 1, q.2)
            ⟨⟨⟨by linarith [not_le.1 h], by linarith [hq.1.1.2]⟩, hq.1.2⟩, fun hm => hq.2 ?_⟩
          exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_,
            Finset.mem_filter.2 ⟨hm, hq.1.2⟩, Prod.ext (by ring) rfl⟩)
      joining_zero := fun y _ => by norm_num [(he y).1]
      joining_one := fun y hy => by norm_num [F₀.joining_one y hy] }
  have hP : ∀ q ∈ P, q.2 ∉ D.core → (𝓡∂ 4).IsInteriorPoint (D.phasePoint q) := fun q hq hy =>
    isInteriorPoint_phasePoint hD (F.mem_Ioo q hq) hy
  refine ⟨P, F, hP, rfl, rfl, .symm ?_⟩
  let E : Finset M := hQ.toFinset.image Prod.snd ∪
    (P₀.filter fun q => q.2 ∉ D.core).image Prod.snd
  have hE : ∀ y ∈ E, y ∉ D.core := fun y hy => by
    rcases Finset.mem_union.1 hy with hy | hy <;> obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exacts [(hQmem q (hQ.mem_toFinset.1 hq)).2, (Finset.mem_filter.1 hq).2]
  have hE₀ : ∀ q ∈ P₀, q.2 ∉ D.core → q.2 ∈ E := fun q hq hy => Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hq, hy⟩))
  have hEQ : ∀ t y, y ∉ E → (t, y) ∉ Q := fun t y hy h =>
    hy (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(t, y), hQ.mem_toFinset.2 h, rfl⟩))
  have hEP : ∀ t y, y ∉ D.core → y ∉ E → (t, y) ∉ (P₀ : Set (ℝ × M)) := fun t y hy hyE h =>
    hyE (hE₀ _ h hy)
  have hpos : ∀ σ ∈ Icc (0 : ℝ) 1, 0 < (1 + σ) / 2 := fun σ hσ => by linarith [hσ.1]
  refine gluedFields_spinC_eq hD F F₀ hP hP₀ E hE (fun q hq hy => ?_) hE₀ ∅
    (fun _ _ h => absurd h (Finset.notMem_empty _)) (a := fun σ y => H' (σ, y))
    (b := fun _ => F₀.upperMap) (H := fun σ s y =>
      if s ≤ (1 - σ) / 2 then H' (σ + 2 * s, y)
      else F₀.joining ((s - (1 - σ) / 2) / ((1 + σ) / 2)) y)
    ((hH'.mono fun p hp => ⟨hp.1, mem_univ _⟩))
    (F₀.continuous_upperMap.comp continuous_snd).continuousOn ?_
    (fun σ hσ y hy => hH'0 _ ⟨⟨hσ, mem_univ _⟩, hEQ σ y hy⟩)
    (fun _ _ z _ => F₀.upperMap_ne_zero z) (fun σ hσ s hs y hy hyE => ?_) (fun σ hσ y hy hyE => ?_)
    (fun σ hσ y hy hyE => ?_) ⟨fun y _ => (he y).1, fun _ _ => rfl, fun s hs y hy hyE => ?_⟩
    ⟨fun y _ => (he y).2, fun _ _ => rfl, fun s hs y hy hyE => ?_⟩
  · rcases Finset.mem_union.1 hq with hq | hq <;> obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨q', hq', rfl⟩)
    · exact hE₀ q' (Finset.mem_filter.1 hq').1 hy
  · refine ContinuousOn.if ?_ ?_ ?_
    · rintro q ⟨⟨hσ, -, hy⟩, hq⟩
      have h1 : q.2.1 = (1 - q.1) / 2 := frontier_le_subset_eq
        (continuous_fst.comp continuous_snd)
        ((continuous_const.sub continuous_fst).div_const 2) hq
      rw [h1, sub_self, zero_div, F₀.joining_zero _ fun h => hy (Or.inl h),
        show q.1 + 2 * ((1 - q.1) / 2) = 1 by ring, (he q.2.2).2]
    · refine hH'.comp (f := fun q : ℝ × ℝ × M => (q.1 + 2 * q.2.1, q.2.2)) (by fun_prop)
        fun q hq => ⟨⟨by linarith [hq.1.1.1, hq.1.2.1.1], ?_⟩, mem_univ _⟩
      have h1 : q.2.1 ≤ (1 - q.1) / 2 := closure_minimal
          (s := {q : ℝ × ℝ × M | q.2.1 ≤ (1 - q.1) / 2})
        (t := {q | q.2.1 ≤ (1 - q.1) / 2}) (fun _ h => h)
        (isClosed_le (by fun_prop) (by fun_prop)) hq.2
      show q.1 + 2 * q.2.1 ≤ 1
      linarith
    · refine F₀.continuousOn_joining.comp
        (f := fun q : ℝ × ℝ × M => ((q.2.1 - (1 - q.1) / 2) / ((1 + q.1) / 2), q.2.2))
        (((by fun_prop : Continuous fun q : ℝ × ℝ × M => q.2.1 - (1 - q.1) / 2).continuousOn.div
          (by fun_prop : Continuous fun q : ℝ × ℝ × M => (1 + q.1) / 2).continuousOn
          fun q hq => (hpos q.1 hq.1.1).ne').prodMk
              (by fun_prop : Continuous fun q : ℝ × ℝ × M => q.2.2).continuousOn)
        fun q hq => ?_
      have h1 : (1 - q.1) / 2 ≤ q.2.1 := closure_minimal
        (s := {q : ℝ × ℝ × M | ¬q.2.1 ≤ (1 - q.1) / 2}) (t := {q | (1 - q.1) / 2 ≤ q.2.1})
        (fun _ h => (not_le.1 h).le) (isClosed_le (by fun_prop) (by fun_prop)) hq.2
      exact ⟨⟨⟨div_nonneg (by linarith) (hpos _ hq.1.1).le, (div_le_one (hpos _ hq.1.1)).2
        (by linarith [hq.1.2.1.2])⟩, fun h => hq.1.2.2 (Or.inl h)⟩,
        hEP _ _ (fun h => hq.1.2.2 (Or.inl h)) fun h => hq.1.2.2 (Or.inr h)⟩
  · split <;> rename_i h
    · exact hH'0 _ ⟨⟨⟨by linarith [hσ.1, hs.1], by linarith⟩, mem_univ _⟩, hEQ _ y hyE⟩
    · exact F₀.joining_ne_zero (_, y) ⟨⟨⟨div_nonneg (by linarith [not_le.1 h]) (hpos σ hσ).le,
        (div_le_one (hpos σ hσ)).2 (by linarith [hs.2])⟩, hy⟩, hEP _ _ hy hyE⟩
  · rw [if_pos (by linarith [hσ.2]), mul_zero, add_zero]
  · rw [if_neg (by linarith [hσ.1] : ¬(1 : ℝ) ≤ (1 - σ) / 2),
      show (1 - (1 - σ) / 2) / ((1 + σ) / 2) = 1 by
        rw [div_eq_one_iff_eq (hpos σ hσ).ne']; ring, F₀.joining_one y hy]
  · show (if s ≤ (1 - 0) / 2 then _ else _) = if s ≤ 1 / 2 then _ else _
    norm_num
    split <;> congr 1
    ring
  · show (if s ≤ (1 - 1) / 2 then _ else _) = _
    norm_num
    intro h
    obtain rfl : s = 0 := le_antisymm h hs.1
    rw [mul_zero, add_zero, (he y).2, F₀.joining_zero y hy]

end TraceModel

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.SpinC

end
