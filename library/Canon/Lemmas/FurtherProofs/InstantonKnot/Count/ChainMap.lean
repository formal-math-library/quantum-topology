/-
The numbers of solutions on a bordism are a chain map.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.SignedSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.PathCalculus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.BasisSign

/-!
# Chain maps

The solutions of dimension one on a bordism, for fixed metric and perturbation, only end where they
lose a trajectory at one of the ends.  So the numbers of solutions of dimension zero commute with
the differentials of the ends.

## Main result

* `FurtherProofs.InstantonKnot.Bordism.ComparisonLaws.differentialRight_eq`: **the chain map**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} {r : ι → ℕ} {r' : κ → ℕ}

private theorem signedSum_sub_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, Fintype (S i)] (D : ∀ i, Matrix (S i) (S i) ℂ) (a : ℂ) (f g h : (∀ i, S i) → ℂ)
    (x : ∀ i, S i) (r : ι → ℕ) (d : ∀ i, S i → ZMod 2) :
    signedSum D (fun y => f y - a * (g y + h y)) x r d =
      signedSum D f x r d - a * (signedSum D g x r d + signedSum D h x r d) := by
  simp only [signedSum, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum, mul_left_comm _ a]

/-- A matrix which is homotopic to a chain map is a chain map. -/
private theorem differentialRight_eq_of_sub [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hr : Injective r) (hr' : Injective r')
    (hd : ∀ N : FloerSlice, N.differential * N.differential = 0)
    (hd' : ∀ {N : FloerSlice} {s t : N.Generator}, N.differential s t ≠ 0 →
      N.parity t = N.parity s + 1) {n m K : Entries N N'} {a : ℂ}
    (hm : m.differentialRight r = m.differentialLeft r')
    (h : ∀ x y, m x y - n x y = a * (K.differentialRight r x y + K.differentialLeft r' x y)) :
    n.differentialRight r = n.differentialLeft r' := by
  obtain rfl : n = fun x y =>
      m x y - a * (K.differentialRight r x y + K.differentialLeft r' x y) :=
    funext₂ fun x y => by rw [← h, sub_sub_cancel]
  funext x y
  have h1 := congrFun₂ (K.differentialRight_differentialRight hr hd hd') x y
  have h2 := congrFun₂ (K.differentialLeft_differentialLeft hr' hd hd') x y
  have h3 := congrFun₂ (K.differentialLeft_differentialRight (r := r) (r' := r')) x y
  have h4 : (K.differentialRight r).differentialRight r x y +
      (K.differentialLeft r').differentialRight r x y =
        (K.differentialRight r).differentialLeft r' x y +
          (K.differentialLeft r').differentialLeft r' x y := by
    rw [h1, h2, h3, add_comm]
  exact (signedSum_sub_mul _ a _ _ _ x r _).trans ((congrArg₂ (fun u v => u - a * v)
    (congrFun₂ hm x y) h4).trans (signedSum_sub_mul _ a _ _ _ y r' _).symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {o₀ : ∀ N : FloerSlice, N.datum.Signs}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {σ : SignSystem W Q o₀ r r'}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

namespace ComparisonLaws

variable (h : ComparisonLaws σ 𝒟)
include h

/-- The chain map for data which are regular up to dimension one. -/
private theorem differentialRight_eq_of_isRegularIn {P : Family F Unit}
    (hP : P.IsRegularIn W Q 𝒟 1) :
    let n : Entries N N' := fun x y => σ.number hP.toIsOver univ (limits x y)
    n.differentialRight r = n.differentialLeft r' := by
  intro n
  funext x y
  have h1 (x) : IsEmpty (((P.problem fun _ _ => ()).level (fun _ _ => (-1 : ℝ)) 0).solutions
      {z | z.2 ∈ W.withLimits x}) :=
    ⟨fun z => absurd (Problem.mem_solutions_level.1 z.2).2 (by norm_num)⟩
  have h2 := (h.number_level_eq hP.toIsOver (φ := fun _ => -1) (c := 1) contDiff_const one_pos
    (toFinite _).isCompact (fun x => (hP.isRegularTo x).mono fun z hz => hz.1)
    (fun x z hz => ((h1 x).false ⟨z, hz⟩).elim) x y).2
  have h3 : ((P.problem fun _ _ => ()).level (fun _ _ => (-1 : ℝ)) 0).number
      {z | z.2 ∈ W.withLimits (limits x y)} (σ.signs hP.toIsOver (limits x y)).sgn = 0 := by
    have := h1 (limits x y)
    exact finsum_of_isEmpty _
  have h4 : entries (σ.signs hP.toIsOver) (P.problem fun _ _ => ()) {_l | (-1 : ℝ) < 0} = n := by
    simp only [neg_lt_zero, zero_lt_one, ofPred_true]
    rfl
  rw [h3, h4, Int.cast_zero, finrank_zero_of_subsingleton, zero_add, pow_one] at h2
  have h5 : (boundarySign Unit : ℂ) ≠ 0 := by
    have h5 : productSign Unit ℝ ≠ 0 := left_ne_zero_of_mul_eq_one productSign_mul_self
    simpa [boundarySign] using h5
  linear_combination (mul_eq_zero.1 h2.symm).resolve_left h5

/-- **The numbers of solutions commute** with the differentials of the ends. -/
theorem differentialRight_eq (hr : Injective r) (hr' : Injective r')
    (hd : ∀ N : FloerSlice, N.differential * N.differential = 0)
    (hd' : ∀ {N : FloerSlice} {s t : N.Generator}, N.differential s t ≠ 0 →
      N.parity t = N.parity s + 1) {P : Family F Unit} (hP : P.IsRegularIn W Q 𝒟 0) :
    let n : Entries N N' := fun x y => σ.number hP.toIsOver univ (limits x y)
    n.differentialRight r = n.differentialLeft r' := by
  intro n
  obtain ⟨P₁, hP₁, -, h1⟩ := h.exists_isRegularTo hP.toIsIn isOpen_univ (toFinite _).isCompact
    isOpen_empty frontier_univ.subset le_rfl fun x z hz => hz.2.2.elim
  replace hP₁ : P₁.IsRegularIn W Q 𝒟 1 :=
    ⟨hP₁, fun x => (h1 x).mono fun z hz => ⟨hz, subset_closure trivial⟩⟩
  obtain ⟨K, hK⟩ := h.exists_isPathNumber hP ⟨hP₁.toIsIn, fun x z hz L hL hF hk =>
    hP₁.isRegularTo x z hz L hL hF (hk.trans zero_le_one)⟩
  exact differentialRight_eq_of_sub hr hr' hd hd' (h.differentialRight_eq_of_isRegularIn hP₁)
    (h.number_sub_eq hP.toIsOver hP₁.toIsOver hK)

end ComparisonLaws

end FurtherProofs.InstantonKnot.Bordism
