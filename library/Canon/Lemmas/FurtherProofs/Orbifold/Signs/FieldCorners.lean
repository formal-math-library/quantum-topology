/-
Invertible operators with the linearised equation in the corner, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OneGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.Fields
import Mathlib.Topology.NatEmbedding

/-!
# The linearised equation in the corner of an invertible operator over orbifolds

Where there is no field the linearised equation is zero by definition.  So it is not the corner of
an invertible operator there, since there are infinitely many independent sections of class `L²_1`.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.not_finiteDimensional_jets`: independent sections.
* `FurtherProofs.Orbifold.Family.isField_of_isInvertible`: corners of invertible operators.
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm corner imaginary toForm valuesIn)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]

omit [FiniteDimensional ℝ E] in
/-- A manifold of positive dimension without boundary has infinitely many points. -/
private theorem infinite_of_nontrivial [ChartedSpace H M] [BoundarylessManifold I M] [Nontrivial E]
    [Nonempty M] [T1Space M] : Infinite M := by
  refine not_finite_iff_infinite.1 fun _ => ?_
  obtain ⟨x⟩ := ‹Nonempty M›
  have h := extChartAt_image_nhds_mem_nhds_of_mem_interior_range (mem_extChartAt_source (I := I) x)
    BoundarylessManifold.isInteriorPoint ((isOpen_discrete {x}).mem_nhds rfl)
  have := Module.punctured_nhds_neBot ℝ E (extChartAt I x x)
  rw [image_singleton, ← mem_interior_iff_mem_nhds, interior_singleton] at h
  exact h

variable {I} [OrbifoldSpace I M] [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- Open sets have regular points. -/
private theorem exists_regularPart {U : Set M} (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ r : RegularPart I M, r.val ∈ U := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨u, hu, hu'⟩ := dense_regular.exists_mem_open (hU.preimage continuous_proj)
    ⟨(lift x : Cover I M), (congrArg (· ∈ U) (proj_lift x)).mpr hx⟩
  exact ⟨RegularPart.below u hu, hu'⟩

namespace MetricBundle

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V]

/-- Smooth sections with small support. -/
private theorem exists_smoothSection {T : MetricFrame I M n} (F : MetricBundle T V) {U : Set M}
    (hU : IsOpen U) (hn : U.Nonempty) :
    ∃ w : F.smoothSections, ∃ x ∈ U, w.1 x ≠ 0 ∧ ∀ y ∉ U, w.1 y = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨x, hx⟩ := exists_regularPart (I := I) hU hn
  let k := T.onRegular.index x
  obtain ⟨θ, -, hθ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.1
    (Filter.inter_mem ((hU.preimage RegularPart.isOpenEmbedding_val.continuous).mem_nhds hx)
      ((T.onRegular.isOpen_source k).mem_nhds (T.onRegular.mem_source_index x)))
  let g (y : RegularPart I M) : V := θ y • v
  have h0 (y : RegularPart I M) (hy : y ∉ tsupport θ) : g y = 0 :=
    (congrArg (· • v) (image_eq_zero_of_notMem_tsupport hy)).trans (zero_smul ℝ v)
  set f := F.onRegular.ofGauge k (tsupport θ) g
  have h1 : F.onRegular.IsSmooth f :=
    F.onRegular.isSmooth_ofGauge (isClosed_tsupport θ) (hθ.trans inter_subset_right)
      (θ.contMDiff.smul contMDiff_const).contMDiffOn fun y _ => h0 y
  have hi := (RegularPart.isOpenEmbedding_val (I := I) (X := M)).injective
  have h2 (y : M) (hy : y ∉ RegularPart.val '' tsupport θ) : extend RegularPart.val f 0 y = 0 := by
    by_cases h : ∃ z : RegularPart I M, z.val = y
    · obtain ⟨z, rfl⟩ := h
      exact (hi.extend_apply _ _ _).trans (indicator_of_notMem (fun h => hy ⟨z, h, rfl⟩) _)
    · exact extend_apply' _ _ _ h
  obtain ⟨J, hJ⟩ := (F.isSmooth_extend h1 (.intro θ.hasCompactSupport fun y hy =>
    indicator_of_notMem hy _)).exists_isJet (.intro (θ.hasCompactSupport.isCompact.image
      RegularPart.isOpenEmbedding_val.continuous) h2)
  refine ⟨⟨_, J, hJ⟩, x.val, hx, fun h => hv ?_, fun y hy => h2 y ?_⟩
  · have h3 := F.onRegular.read_ofGauge (k := k) (h0 x)
    rw [InstantonKnot.MetricBundle.read, show F.onRegular.ofGauge k (tsupport θ) g x = 0 from
      (hi.extend_apply _ _ _).symm.trans h, map_zero] at h3
    exact (one_smul ℝ v).symm.trans ((congrArg (· • v) θ.eq_one.symm).trans h3.symm)
  · rintro ⟨z, hz, rfl⟩
    exact hy (hθ hz).1

/-- **There are infinitely many independent sections** of class `L²_1`. -/
theorem not_finiteDimensional_jets [Nonempty M] {T : MetricFrame I M (n + 1)}
    (F : MetricBundle T V) : ¬FiniteDimensional ℝ F.jets := fun _ => by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (T.finrank_eq.trans_gt n.succ_pos)
  have : Nonempty (RegularPart I M) :=
    ⟨(exists_regularPart (I := I) (M := M) isOpen_univ univ_nonempty).choose⟩
  have := infinite_of_nontrivial I (M := RegularPart I M)
  have := Infinite.of_injective _ (RegularPart.isOpenEmbedding_val (I := I) (X := M)).injective
  obtain ⟨U, hU, hUo, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint M
  choose w x hx hw hw0 using fun i => F.exists_smoothSection (hUo i) (hU i).nonempty
  have := Module.Finite.of_injective F.smoothJet fun v v' h => Subtype.ext
    ((isJet_smoothJet v).section_eq (h ▸ isJet_smoothJet v'))
  have h1 : LinearIndependent ℝ w := linearIndependent_iff'.2 fun s c hs i hi => by
    have h2 := congrFun (congrArg Subtype.val hs) (x i)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_eq_single_of_mem i hi fun j _ hj => ?_] at h2
    · exact (smul_eq_zero.1 h2).resolve_right (hw i)
    · exact (congrArg (c j • ·) (hw0 j _ (disjoint_left.1 (hd hj.symm) (hx i)))).trans
        (smul_zero _)
  exact h1.finite.false

end MetricBundle

/-- There are one-forms with imaginary values. -/
private theorem nontrivial_imaginaryForm (n : ℕ) : Nontrivial (ImaginaryForm (n + 1)) :=
  let a : valuesIn (n + 1) imaginary := ⟨WithLp.toLp 2 fun _ => ⟨0, 1, 0, 0⟩, fun _ => rfl⟩
  ⟨a, 0, fun h => one_ne_zero (congrArg (fun b => (toForm b 0).imI) h)⟩

/-- The linearised equation is **the corner of an invertible operator** at fields only. -/
theorem Family.isField_of_isInvertible {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] (P : Family F Λ)
    {z : Λ × (M → FormSpace)} {p q : ℕ}
    {S : F.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin q → ℝ)}
    (hS : corner S = (P.problem fun _ _ => ()).fieldOperator z) (hi : S.IsInvertible) :
    F.theory.IsField z.2 := by
  rcases isEmpty_or_nonempty M with _ | _
  · have := Function.isEmpty (proj : Cover I M → M)
    exact ⟨⟨fun _ x => isEmptyElim x, isEmptyElim⟩, 0, isEmptyElim⟩
  by_contra h
  have h1 : corner S = 0 := hS.trans (if_neg h)
  have h2 : Function.Injective (LinearMap.snd ℝ _ _ ∘ₗ S.toLinearMap ∘ₗ
      LinearMap.inl ℝ F.imaginaryForms.jets (Fin p → ℝ)) := fun v w hvw =>
    congrArg Prod.fst (hi.injective (Prod.ext ((DFunLike.congr_fun h1 v).trans
      (DFunLike.congr_fun h1 w).symm) hvw))
  have := nontrivial_imaginaryForm 3
  exact F.imaginaryForms.not_finiteDimensional_jets (Module.Finite.of_injective _ h2)

end FurtherProofs.Orbifold
