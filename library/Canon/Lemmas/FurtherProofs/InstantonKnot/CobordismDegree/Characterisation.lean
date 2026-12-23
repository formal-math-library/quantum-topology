/-
The canonical grading modulo two in terms of the maps of cobordisms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.ExistsRegular
import Canon.Lemmas.FurtherProofs.InstantonKnot.CobordismDegree.Degree

/-!
# The canonical grading in terms of cobordisms

The canonical grading modulo two of instanton homology is determined by the degrees of the maps of
cobordisms: the map of a cobordism `W` has the degree `ι(W)`.  For other gradings whose differences
are the indices of paths, these maps have some degree as well.

## Main results

* `FurtherProofs.InstantonKnot.Bordism.HasShiftFor.sum_add_eq`: the degrees for two gradings.
* `FurtherProofs.InstantonKnot.Bordism.IsCompletion.exists_isCanonicalParity_iff`: the canonical
  grading.
* `FurtherProofs.InstantonKnot.Bordism.isParity_iff_exists_hasShiftFor`: all gradings.
-/

open scoped Manifold ContDiff Quaternion
open Set GaugeAnalysis InstantonFloer.Admissible AlgebraicTopology

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

/-- The degrees of the map of a bordism for two gradings of the ends: each family of generators is
the limit of a connection, whose index is counted by both. -/
theorem HasShiftFor.sum_add_eq {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → FloerSlice}
    {N' : κ → FloerSlice} {X : Bordism N N'} {s s' : ZMod 2}
    {ε ε' : ∀ e, (Sum.elim N N' e).data.CriticalClass → ZMod 2} (h : X.HasShiftFor ε s)
    (h' : X.HasShiftFor ε' s') (x : ∀ e, (Sum.elim N N' e).data.CriticalClass) :
    ∑ e, ε e (x e) + s = ∑ e, ε' e (x e) + s' := by
  let _ := borel X.Space
  have : BorelSpace X.Space := ⟨rfl⟩
  obtain ⟨m⟩ := X.nonempty_model
  obtain ⟨P, -, -, -, hP⟩ := m.exists_isRegularOver one_pos
  obtain ⟨R, hR⟩ := hP.isCylindrical.isAdapted
  let y (e) : (slice N N' e).CriticalClass := (Sum.elim N N' e).classEquiv.symm (x e)
  obtain ⟨A, hA, hAx⟩ := m.ends.isEndSystem.exists_isConnection_map_eq (Φ := m.ends.toEnd)
    fun e => (Quotient.out (y e)).2.1
  have h1 (e) : (m.ends.toEnd e).IsConstantAfter A (y e) (max 1 R) := ⟨Quotient.out (y e),
    Quotient.out_eq (y e), fun t z ht => hAx e t z ((le_max_left _ _).trans_lt ht)⟩
  have h2 (e) : (m.ends.toEnd e).IsSliceTermAfter P.fixedTerm.toFun (max 1 R) :=
    fun A hA t z ht => hR e A hA t z ((le_max_right _ _).trans_lt ht)
  obtain ⟨C, hC⟩ := m.ends.isEndSystem.exists_isSobolevPiece_univ
  have hC := m.bundle.imaginaryForms.isEmbedded hC
  have hb := m.ends.exists_norm_le hA h1
  have h3 := (h m P.fixedTerm A _ _ hA hb hC y h2 h1).symm.trans
    (h' m P.fixedTerm A _ _ hA hb hC y h2 h1)
  simpa [y] using h3

variable {N N' : FloerSlice} {X : Bordism (fun _ : Unit => N) fun _ : Unit => N'}
  {s : X.Space → ℍ[ℝ]} (hs : X.bundle.IsUnitSection s) {ε : N.data.CriticalClass → ZMod 2}
  (hε : IsCanonicalParity N.orientation ε)
include hs hε

/-- The degree of the map for canonical gradings. -/
private theorem HasFormIndex.hasShiftFor_unit {i : ℤ} (hi : X.HasFormIndex i)
    {ε' : N'.data.CriticalClass → ZMod 2} (hε' : IsCanonicalParity N'.orientation ε') :
    X.HasShiftFor (Sum.rec (fun _ => ε) fun _ => ε') i := by
  have h := hi.hasShiftFor hs (ε := Sum.rec (fun _ => ε) fun _ => ε')
    (Sum.rec (fun _ => hε) fun _ => hε')
  rwa [show ((Fintype.card (Unit ⊕ Unit) : ℕ) : ZMod 2) = 0 from rfl, add_zero] at h

variable [Nonempty N.data.CriticalClass]

/-- **The canonical grading in terms of cobordisms.**  Let `W` be a compact oriented cobordism from
`N` to `N'` with a unitary bundle, and let `N` have generators, with the canonical grading `ε`.  The
canonical grading of `N'` is the only one for which the map of `W` has the degree

`ι(W) = (χ(W) + σ(W) + b₁(N') - b₀(N') - b₁(N) + b₀(N)) / 2`. -/
theorem IsCompletion.exists_isCanonicalParity_iff {W : Type} [TopologicalSpace W] [T2Space W]
    [CompactSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ 4) W} {j : N.Space ⊕ N'.Space → W} {f : W → X.Space}
    (h : X.IsCompletion oW j f) {σ : ℤ} (hσ : Manifold.IsSignature 1 oW σ) :
    ∃ ι : ℤ, 2 * ι = eulerCharacteristic W + σ + (bettiNumber 1 N'.Space).toNat -
        (bettiNumber 0 N'.Space).toNat - (bettiNumber 1 N.Space).toNat +
          (bettiNumber 0 N.Space).toNat ∧
      ∀ ε', IsCanonicalParity N'.orientation ε' ↔
        X.HasShiftFor (Sum.rec (fun _ => ε) fun _ => ε') ι := by
  obtain ⟨ι, hι, h1⟩ := h.exists_intCast_eq hσ
  obtain ⟨i, hi⟩ := X.exists_hasFormIndex
  refine ⟨ι, hι, fun ε' => ⟨fun h' => h1 i hi ▸ hi.hasShiftFor_unit hs hε h', fun h' => ?_⟩⟩
  obtain ⟨ε₀, h₀⟩ := exists_isCanonicalParity N'.orientation
  suffices ε' = ε₀ from this ▸ h₀
  funext y
  have x : N.data.CriticalClass := Classical.arbitrary _
  have h2 := h'.sum_add_eq (hi.hasShiftFor_unit hs hε h₀) (Sum.rec (fun _ => x) fun _ => y)
  rw [h1 i hi] at h2
  simpa using h2

/-- **All gradings in terms of cobordisms.**  The differences of a function on the generators of
`N'` are the indices of paths of connections if and only if the map of a bordism from `N` to `N'`
with a unitary bundle has a degree for it. -/
theorem isParity_iff_exists_hasShiftFor {ε' : N'.data.CriticalClass → ZMod 2} :
    N'.orientation.IsParity ε' ↔
      ∃ p, X.HasShiftFor (Sum.rec (fun _ => ε) fun _ => ε') p := by
  obtain ⟨i, hi⟩ := X.exists_hasFormIndex
  obtain ⟨ε₀, h₀⟩ := exists_isCanonicalParity N'.orientation
  have h1 := isParity_of_isCanonicalParity h₀
  have h2 := hi.hasShiftFor_unit hs hε h₀
  constructor
  · intro h'
    obtain h3 | ⟨⟨y₀⟩⟩ := isEmpty_or_nonempty N'.data.CriticalClass
    · exact ⟨0, fun m P A C R hA hb hC x => h3.elim (N'.classEquiv (x (.inr ())))⟩
    have h4 (y) : ε₀ y - ε' y = ε₀ y₀ - ε' y₀ := by
      obtain ⟨q, hq⟩ :=
        N'.orientation.exists_hasParityDifference N'.marked.isTransverseCurve y₀ y
      linear_combination h1 y₀ y q hq - h' y₀ y q hq
    refine ⟨i + (ε₀ y₀ - ε' y₀), fun m P A C R hA hb hC x hP hx =>
      (h2 m P A C R hA hb hC x hP hx).trans ?_⟩
    have h5 (a b c : ZMod 2) : a + b + i = a + c + (i + (b - c)) := by ring
    rw [← h4 (N'.classEquiv (x (.inr ())))]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    exact h5 _ _ _
  · rintro ⟨p, h'⟩ x y q hq
    have z : N.data.CriticalClass := Classical.arbitrary _
    have h3 (y : N'.data.CriticalClass) := h'.sum_add_eq h2 (Sum.rec (fun _ => z) fun _ => y)
    simp only [Fintype.sum_sum_type, Fintype.sum_unique] at h3
    linear_combination h1 x y q hq + h3 y - h3 x

end FurtherProofs.InstantonKnot.Bordism
