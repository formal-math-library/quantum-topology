/-
Paths of equations over orbifolds whose solutions of low energy are known.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HighData
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Pasted

/-!
# Longer paths with the same solutions of low energy over orbifolds

The solutions of low energy are known for a path of metrics and terms over an orbifold.  If the path
goes on at both ends without solutions of low energy, then those of the whole path are the same.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowest.comp_equiv`: other parameters.
* `FurtherProofs.Orbifold.Family.exists_hasLowest`: the whole path.
-/

open scoped ContDiff
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {e : ℝ} {X : Set (∀ k, (N k).CriticalClass)}

/-- **Other parameters** for a family whose solutions of low energy are known. -/
theorem QuaternionBundle.Ends.HasLowest.comp_equiv {Λ Λ' : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] {P : Problem F.theory Λ Unit}
    (h : W.HasLowest P e X) (f : Λ' ≃L[ℝ] Λ) : W.HasLowest (P.comp f) e X := by
  have h1 {x z} (hz : z ∈ (P.comp f).solutions {z | z.2 ∈ W.withLimits x}) :
      (f z.1, z.2) ∈ P.solutions {z | z.2 ∈ W.withLimits x} := ⟨⟨hz.1.1, hz.1.2, hz.1.3⟩, hz.2⟩
  refine ⟨fun hz he => ?_, fun hx => ?_, fun hz hz' he he' => ?_⟩
  · obtain ⟨h2, h3, L, hL, hi⟩ := h.of_le (h1 hz) he
    exact ⟨h2, h3, _, hL.comp (f := f) (π := (f : Λ' →L[ℝ] Λ)) (map_add f _),
      hi.comp (ContinuousLinearMap.isInvertible_equiv (f := f.prodCongr (.refl ℝ _)))⟩
  · obtain ⟨z, hz, he⟩ := h.exists_le hx
    have h2 : (f (f.symm z.1), z.2) = z := Prod.ext (f.apply_symm_apply z.1) rfl
    have h3 := h2.symm ▸ hz
    exact ⟨(f.symm z.1, z.2), ⟨⟨h3.1.1, h3.1.2, h3.1.3⟩, h3.2⟩, he⟩
  · exact (h.eq (h1 hz) (h1 hz') he he').imp_left fun h => f.injective h

variable {Q : Perturbation F} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}
  {P S S' : Family F ℝ}

/-- **Longer paths** with the same solutions of low energy: on the ends `S` and `S'` there are
none. -/
theorem Family.exists_hasLowest (hP : P.IsIn W Q 𝒟) (h0 : ∀ t ≤ -1 / 2, P.AgreesAt t P (-1))
    (h1 : ∀ t ≥ 1 / 2, P.AgreesAt t P 1) (hX : W.HasLowest (P.problem fun _ _ => ()) e X)
    (hS : S.IsIn W Q (𝒟 ∩ W.highData e)) (hS' : S'.IsIn W Q (𝒟 ∩ W.highData e)) {a : ℝ}
    (hSP : ∀ t ≤ a, S.AgreesAt t P (-1)) (hSP' : ∀ t ≤ a, S'.AgreesAt t P 1) :
    ∃ R : Family F ℝ, R.IsIn W Q 𝒟 ∧ W.HasLowest (R.problem fun _ _ => ()) e X ∧
      (∀ t ≤ -1, R.AgreesAt t S (-t + (a - 2))) ∧ ∀ t ≥ 1, R.AgreesAt t S' (t + (a - 2)) := by
  have f0 : ContDiff ℝ ∞ fun t : ℝ => -t + (a - 2) := contDiff_neg.add contDiff_const
  have f1 : ContDiff ℝ ∞ fun t : ℝ => t + (a - 2) := contDiff_id.add contDiff_const
  have h2 {R : Family F ℝ} (h : R.IsIn W Q (𝒟 ∩ W.highData e)) : R.IsIn W Q 𝒟 :=
    ⟨h.toIsOver, fun t => (h.mem t).1⟩
  obtain ⟨R₁, hR₁, h4, h5⟩ := exists_pasted hP ((h2 hS').comp f1) (u := fun t => 2 * (t - 1))
    (contDiff_const.mul (contDiff_id.sub contDiff_const)) fun t ht => by
      rw [abs_lt] at ht
      exact (h1 t (by linarith [ht.1])).trans (hSP' (t + (a - 2)) (by linarith [ht.2])).symm
  obtain ⟨R, hR, h6, h7⟩ := exists_pasted hR₁ ((h2 hS).comp f0) (u := fun t => 2 * (-1 - t))
    (contDiff_const.mul (contDiff_const.sub contDiff_id)) fun t ht => by
      rw [abs_lt] at ht
      exact (h4 t (by linarith [ht.1])).trans ((h0 t (by linarith [ht.1])).trans
        (hSP (-t + (a - 2)) (by linarith [ht.2])).symm)
  have h8 {t : ℝ} (ht : 1 ≤ t) : R.AgreesAt t S' (t + (a - 2)) :=
    (h6 t (by linarith)).trans (h5 t (by linarith))
  have h9 {t : ℝ} (ht : t ≤ -1) : R.AgreesAt t S (-t + (a - 2)) := h7 t (by linarith)
  have h10 {t : ℝ} (ht : t ∉ Ioo (-1 : ℝ) 1) : t ≤ -1 ∨ 1 ≤ t :=
    (le_or_gt t (-1)).imp_right fun h => not_lt.1 fun h' => ht ⟨h, h'⟩
  refine ⟨R, hR, hX.of_agreesAt (U := Ioo (-1) 1) isOpen_Ioo (fun t ht => (h6 t ?_).trans
    (h4 t ?_)) (fun t ht => ?_) fun t ht => ?_, fun t => h9, fun t => h8⟩
  · linarith [ht.1]
  · linarith [ht.2]
  · rcases h10 ht with h | h
    · exact ((h0 t (by linarith)).trans (hSP a le_rfl).symm).mem (hS.mem a).2
    · exact ((h1 t (by linarith)).trans (hSP' a le_rfl).symm).mem (hS'.mem a).2
  · exact (h10 ht).elim (fun h => (h9 h).mem (hS.mem _).2) fun h => (h8 h).mem (hS'.mem _).2

end FurtherProofs.Orbifold
