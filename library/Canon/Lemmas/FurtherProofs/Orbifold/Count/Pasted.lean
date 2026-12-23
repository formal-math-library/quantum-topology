/-
Families which are put together, and their numbers of solutions, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FurtherParameter
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Parts

/-!
# Families which are put together over orbifolds

Two families of metrics and perturbations which agree near a wall are put together.  The parameters
of several problems are moved apart, and a problem with all these parameters agrees with each of
them near its solutions.  Then the number of solutions is a sum.  For paths of data, one after
another, this is the number of the path which they form.

## Main results

* `FurtherProofs.Orbifold.Family.exists_pasted`: families on two sides of a wall.
* `FurtherProofs.Orbifold.Problem.isLinearization_iff_of_agreesNear`: parameters which are moved.
* `FurtherProofs.Orbifold.Problem.number_eq_sum_number`: the sum.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)
open Real (smoothTransition)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4}

namespace Family

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {Q : Perturbation F} {Λ : Type*} [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] {P P' : Family F Λ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- **Two families which agree near the wall `u = 0`** are put together. -/
theorem exists_pasted (h : P.IsIn W Q 𝒟) (h' : P'.IsIn W Q 𝒟) {u : Λ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hP : ∀ l, |u l| < 1 → P.AgreesAt l P' l) : ∃ R : Family F Λ, R.IsIn W Q 𝒟 ∧
      (∀ l, u l < 1 → R.AgreesAt l P l) ∧ ∀ l, -1 < u l → R.AgreesAt l P' l := by
  have h0 {l : Λ} (hl : u l ≤ -1 / 2) : smoothTransition (u l + 1 / 2) = 0 :=
    smoothTransition.zero_of_nonpos (by linarith)
  have h1 {l : Λ} (hl : 1 / 2 ≤ u l) : smoothTransition (u l + 1 / 2) = 1 :=
    smoothTransition.one_of_one_le (by linarith)
  obtain ⟨R, hR, -, -, hR'⟩ := exists_glued h h' (ψ := fun l => smoothTransition (u l + 1 / 2))
    (smoothTransition.contDiff.comp (hu.add contDiff_const)) fun l => by
      rcases le_or_gt (u l) (-1 / 2) with h2 | h2
      · exact .inl (h0 h2)
      · exact .inr ((le_or_gt (1 / 2) (u l)).imp h1 fun h3 =>
          hP l (abs_lt.2 ⟨by linarith, by linarith⟩))
  exact ⟨R, hR, fun l hl => (hR' l).1 ((le_or_gt (u l) (-1 / 2)).imp h0 fun h2 =>
    hP l (abs_lt.2 ⟨by linarith, hl⟩)), fun l hl => (hR' l).2 ((le_or_gt (1 / 2) (u l)).imp h1
      fun h2 => hP l (abs_lt.2 ⟨hl, by linarith⟩))⟩

end Family

namespace Problem

variable {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {R : Problem 𝒯 Λ Φ}

/-- The linearised problem for parameters which are moved by `v`. -/
theorem isLinearization_iff_of_agreesNear {P : Problem 𝒯 Λ Φ} {l v : Λ} {A : M → V}
    (h : (R.comp (· + v)).AgreesNear P l)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} :
    R.IsLinearization (l + v, A) L ↔ P.IsLinearization (l, A) L := by
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · exact h.isLinearization (hL.comp (f := (· + v)) (π := .id ℝ Λ) fun m => by
      rw [ContinuousLinearMap.id_apply, add_right_comm])
  · have h1 : (R.comp (· + v)).IsLinearization (l + v - v, A) L := by
      rw [add_sub_cancel_right]
      exact h.symm.isLinearization hL
    have h2 : (R.comp (· + v)).comp (· - v) = R := by simp [comp, Function.comp_def]
    exact h2 ▸ h1.comp (f := (· - v)) (π := .id ℝ Λ) fun m => by
      rw [ContinuousLinearMap.id_apply, sub_add_eq_add_sub]

variable {ι : Type*} [Fintype ι] {P : ι → Problem 𝒯 Λ Φ}

/-- **The number of solutions of a problem which is put together** from the problems `P i` with
parameters which are moved by `v i`. -/
theorem number_eq_sum_number (v : ι → Λ) {X : Set (M → V)}
    {sgn : Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ}
    {σ : ι → Λ × (M → V) → (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) → ℤ}
    (hσ : ∀ i, (P i).IsCounted {z | z.2 ∈ X} fun z => σ i z ((P i).linearization z))
    (hP : ∀ i, ∀ z ∈ (P i).solutions {z | z.2 ∈ X}, (P i).IsRegular z →
      (R.comp (· + v i)).AgreesNear (P i) z.1 ∧ ∀ L, (P i).IsLinearization z L → L.IsInvertible →
        sgn (z.1 + v i, z.2) L = σ i z L)
    (hR : ∀ z ∈ R.solutions {z | z.2 ∈ X}, R.IsRegular z →
      ∃ i, (R.comp (· + v i)).AgreesNear (P i) (z.1 - v i))
    (hd : ∀ i, ∀ z ∈ (P i).solutions {z | z.2 ∈ X}, (P i).IsRegular z → ∀ j,
      ∀ w ∈ (P j).solutions {z | z.2 ∈ X}, (P j).IsRegular w → z.1 + v i = w.1 + v j → i = j) :
    R.number {z | z.2 ∈ X} sgn = ∑ i, (P i).number {z | z.2 ∈ X} (σ i) := by
  have h1 {i : ι} {l : Λ} (h : (R.comp (· + v i)).AgreesNear (P i) l) (A : M → V) :
      R.IsSolution (l + v i, A) ↔ (P i).IsSolution (l, A) := by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · exact h.isSolution (P := R.comp (· + v i)) ⟨hz.1, hz.2, hz.3⟩
    · obtain ⟨h1, h2, h3⟩ := h.symm.isSolution hz
      exact ⟨h1, h2, h3⟩
  refine count_eq_sum_count (fun i l => l + v i) hσ (fun i z hz hr => ?_) (fun z hz hr => ?_)
    fun i z hz hr j w hw hr' h2 => ?_
  · obtain ⟨h2, h3⟩ := hP i z hz hr
    obtain ⟨L, hL, hi⟩ := hr
    have h4 := (isLinearization_iff_of_agreesNear h2).2 hL
    refine ⟨⟨(h1 h2 _).2 hz.1, hz.2⟩, ⟨L, h4, hi⟩, ?_⟩
    rw [hL.linearization_eq, h4.linearization_eq]
    exact h3 L hL hi
  · obtain ⟨i, hi⟩ := hR z hz hr
    obtain ⟨L, hL, hLi⟩ := hr
    refine ⟨i, z.1 - v i, sub_add_cancel _ _, ⟨L, ?_, hLi⟩, fun A hA => ⟨(h1 hi A).1 ?_, hA.2⟩⟩
    · refine (isLinearization_iff_of_agreesNear hi).1 ?_
      rwa [sub_add_cancel]
    · rw [sub_add_cancel]
      exact hA.1
  · obtain rfl := hd i z hz hr j w hw hr' h2
    exact ⟨rfl, add_right_cancel h2⟩

end Problem

end FurtherProofs.Orbifold
