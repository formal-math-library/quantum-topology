/-
Regular families and coherent signs in other coordinates of the parameters.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SlicedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.EndSigns
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Families in other coordinates

If other coordinates are used for the parameters of a family, it stays cylindrical, regular and
sliced, and its coherent signs stay coherent.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsRegularTo.change`: Regular problems are regular in other
  coordinates.
* `FurtherProofs.InstantonKnot.Problem.HasDimension.of_change`: the dimension of solutions does
  not depend on the coordinates.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {Λ Λ' : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : Family F Λ} {Φ Φ' : Type*}
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']

namespace Problem

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {P : Problem 𝒯 Λ Φ}
  (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ D] in
/-- The problem is the given one again if the coordinates are changed back. -/
private theorem change_change_symm : (P.change e f).change e.symm f.symm = P := by
  cases P
  simp [Problem.change, Function.comp_def]

/-- **Regular problems** are regular in other coordinates. -/
theorem IsRegularTo.change {K : Set (Λ × (M → V))} {k : ℤ} (h : P.IsRegularTo K k) :
    (P.change e f).IsRegularTo {z | (e z.1, z.2) ∈ K} k := by
  refine IsRegularTo.of_change e.symm f.symm ?_
  rw [change_change_symm]
  exact h.mono fun z hz => by simpa using hz

/-- The dimension of solutions does not depend on the coordinates. -/
theorem HasDimension.of_change {z : Λ' × (M → V)} {d : ℤ}
    (h : (P.change e f).HasDimension z d) : P.HasDimension (e z.1, z.2) d := by
  obtain ⟨L, hL, hF, rfl⟩ := h
  obtain ⟨L', hL', rfl⟩ := (exists_isLinearization_change_iff e f (p := fun L' => L' = L)).1
    ⟨L, hL, rfl⟩
  obtain ⟨h1, h2⟩ := FloerAnalysis.isFredholm_equiv_comp hF
    (e.symm.prodCongr (.refl ℝ 𝒯.bundle.jets))
    ((ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f.symm)
  have h3 : ((ContinuousLinearEquiv.refl ℝ (Lp D 2 T.volume)).prodCongr f.symm : _ →L[ℝ] _) ∘L
      changeOperator e f L' ∘L (e.symm.prodCongr (.refl ℝ 𝒯.bundle.jets) : _ →L[ℝ] _) = L' :=
    ContinuousLinearMap.ext fun x => by simp [changeOperator, Prod.map]
  rw [h3] at h1 h2
  exact ⟨L', hL', h1, h2⟩

end Problem

namespace Family

variable {f : Λ' → Λ} (hf : ContDiff ℝ ∞ f)

theorem IsCylindrical.comp (h : P.IsCylindrical W) : (P.comp hf).IsCylindrical W :=
  ⟨fun l => h.posDef (f l), h.isAdapted, h.exists_isLocalOver⟩

theorem IsSlicedAfter.comp {R R' : ℝ} (h : P.IsSlicedAfter W R R') :
    (P.comp hf).IsSlicedAfter W R R' := fun l => h (f l)

/-- **Regular families** are regular in other coordinates. -/
theorem IsRegularOver.change (e : Λ' ≃L[ℝ] Λ) (f : Φ ≃L[ℝ] Φ') {c : Λ → (M → FormSpace) → Φ}
    {U : Set Λ} {k : ℤ} (h : P.IsRegularOver W c U k)
    (hc : F.theory.IsCondition fun l A => f (c (e l) A)) :
    (P.comp e.contDiff).IsRegularOver W (fun l A => f (c (e l) A)) (e ⁻¹' U) k := by
  have h1 : closure (e ⁻¹' U) = e ⁻¹' closure U := (e.toHomeomorph.preimage_closure U).symm
  have h2 : frontier (e ⁻¹' U) = e ⁻¹' frontier U := (e.toHomeomorph.preimage_frontier U).symm
  refine ⟨h.isCylindrical.comp e.contDiff, hc, h.isOpen.preimage e.continuous, ?_, fun x => ?_,
    fun x => ?_, fun x z hz => ?_⟩
  · rw [h1]
    exact e.toHomeomorph.isCompact_preimage.2 h.isCompact_closure
  · rw [h1]
    exact (h.isRegularTo x).change e f
  · rw [h1]
    exact (h.isRegularTo_neg x).change e (.refl ℝ Unit)
  · rw [h2]
    exact h.notMem_frontier x (e z.1, z.2) ⟨(Problem.isSolution_change_iff e f).1 hz.1, hz.2.1,
      Problem.HasDimension.of_change e f hz.2.2⟩

end Family

namespace QuaternionBundle.Ends

variable [J.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

open Classical in
/-- **Coherent signs** are coherent in other coordinates. -/
theorem IsCoherent.change {r : κ → ℕ} {d : ∀ k, (N k).CriticalClass → ZMod 2}
    {o₀ : ∀ k, (N k).Signs} {o : ∀ x, P.Signs (W.withLimits x)} (h : W.IsCoherent r d o₀ P o)
    (e : Λ' ≃L[ℝ] Λ) : W.IsCoherent r d o₀ (P.comp e.contDiff) fun x => (o x).change e := by
  have h1 (z : Λ' × (M → FormSpace)) :=
    Problem.fieldOperator_change (P := P.problem fun _ _ => ()) (z := z) e (.refl ℝ Unit)
  refine ⟨fun x => (h.isInvariant x).change e, fun l B k C hk => ?_, fun l B k C hk => ?_⟩
  · obtain ⟨U, hU, h2⟩ := h.incoming (e l) B C hk
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU,
      h2.comap (φ := id) (f := fun _ z => ⟨(e z.1.1, z.1.2), z.2⟩)
        (f₁ := fun z => ⟨(e z.1.1, z.1.2), z.2⟩) (f₂ := id) tendsto_id ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ z => h1 z.1
    · exact fun z => h1 z.1
    · exact fun _ => rfl
    · exact fun _ _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
  · obtain ⟨U, hU, h2⟩ := h.outgoing (e l) B C hk
    refine ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU,
      h2.comap (φ := id) (f := fun _ z => ⟨(e z.1.1, z.1.2), z.2⟩) (f₁ := id)
        (f₂ := fun z => ⟨(e z.1.1, z.1.2), z.2⟩) tendsto_id ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · exact fun _ => rfl
    · exact fun _ _ _ => rfl
    · exact fun _ z => h1 z.1
    · exact fun _ => rfl
    · exact fun z => h1 z.1
    · exact fun _ _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl
    · exact fun _ _ _ _ => rfl

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
