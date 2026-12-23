/-
Bounds of forms at the solutions of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.KernelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.SmallVector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionForm

/-!
# Bounds of forms at solutions

A form on the connections sees the solutions of the linearised equation mostly near a compact set.
So its values are bounded by norms in `L²` in which the sets of an exhaustion count with smaller and
smaller weights.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.IsBoundedAt P A p B Ω`: at the solution `A` the form
  `Ω` is bounded by the sizes `p` of the tangent vectors.
* `FurtherProofs.InstantonKnot.MetricFrame.fadingNorm T U a`: the norm in `L²` where the set `U n`
  counts with the weight `exp (-n)`.
* `FurtherProofs.InstantonKnot.Perturbation.IsFormBound P K U B Ω`: at the solutions in `K` the
  form `Ω` is bounded by these norms.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsBoundedAt.wedge`: products.
* `FurtherProofs.InstantonKnot.Perturbation.IsBoundedAt.enorm_le`: the value on an orthonormal
  basis is small if one unit vector is small.
* `FurtherProofs.InstantonKnot.Perturbation.isFormBound_of_le_one`: vectors of norm at most one
  suffice.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

namespace MetricFrame

variable {n : ℕ} (T : MetricFrame I M n) {V : Type*} [NormedAddCommGroup V] {U U' : ℕ → Set M}
  {a : M → V}

/-- The norm in `L²` where the set `U n` counts with the weight `exp (-n)`. -/
def fadingNorm (U : ℕ → Set M) (a : M → V) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (Real.exp (-n)) * eLpNorm a 2 (T.volume.restrict (U n))

/-- The norm on one of the sets. -/
theorem eLpNorm_le_fadingNorm (U : ℕ → Set M) (a : M → V) (n : ℕ) :
    eLpNorm a 2 (T.volume.restrict (U n)) ≤ ENNReal.ofReal (Real.exp n) * T.fadingNorm U a := by
  have h1 : ENNReal.ofReal (Real.exp n) * ENNReal.ofReal (Real.exp (-n)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  calc eLpNorm a 2 (T.volume.restrict (U n))
    _ = ENNReal.ofReal (Real.exp n) *
        (ENNReal.ofReal (Real.exp (-n)) * eLpNorm a 2 (T.volume.restrict (U n))) := by
      rw [← mul_assoc, h1, one_mul]
    _ ≤ _ := mul_le_mul_right (le_iSup (fun n : ℕ => ENNReal.ofReal (Real.exp (-n)) *
      eLpNorm a 2 (T.volume.restrict (U n))) n) _

/-- A section which is small on the first sets. -/
theorem fadingNorm_le {ε : ℝ≥0∞} {m : ℝ} (h : ∀ n : ℕ, n < m →
    eLpNorm a 2 (T.volume.restrict (U n)) ≤ ε) : T.fadingNorm U a ≤
      max ε (ENNReal.ofReal (Real.exp (-m)) * eLpNorm a 2 T.volume) := by
  refine iSup_le fun n => ?_
  rcases lt_or_ge (n : ℝ) m with hn | hn
  · refine le_max_of_le_left ((mul_le_of_le_one_left' ?_).trans (h n hn))
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 n.cast_nonneg))
  · exact le_max_of_le_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
      (neg_le_neg hn))) (eLpNorm_mono_measure _ Measure.restrict_le_self))

/-- The norm in `L²` is larger. -/
theorem fadingNorm_le_eLpNorm (U : ℕ → Set M) (a : M → V) :
    T.fadingNorm U a ≤ eLpNorm a 2 T.volume := by
  refine (T.fadingNorm_le (ε := 0) (m := 0) fun n hn => (n.cast_nonneg.not_gt hn).elim).trans ?_
  simp

/-- Larger sets. -/
theorem fadingNorm_mono (h : ∀ n, U n ⊆ U' n) : T.fadingNorm U a ≤ T.fadingNorm U' a :=
  iSup_mono fun n =>
    mul_le_mul_right (eLpNorm_mono_measure _ (Measure.restrict_mono (h n) le_rfl)) _

/-- Multiples. -/
theorem fadingNorm_smul [NormedSpace ℝ V] (U : ℕ → Set M) (c : ℝ) (a : M → V) :
    T.fadingNorm U (fun x => c • a x) = ‖c‖ₑ * T.fadingNorm U a := by
  rw [fadingNorm, fadingNorm, ENNReal.mul_iSup]
  refine iSup_congr fun n => ?_
  rw [mul_left_comm, ← eLpNorm_const_smul]
  rfl

end MetricFrame

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The norm in `L²` of a smooth one-form. -/
theorem QuaternionBundle.eLpNorm_toForm_smoothSection (w : F.imaginaryForms.smoothSections) :
    eLpNorm (fun x => toForm (w.1 x)) 2 T.volume =
      ‖F.imaginaryForms.jetValue (F.imaginaryForms.smoothJet w)‖ₑ := by
  rw [Lp.enorm_def]
  refine eLpNorm_congr_norm_ae ?_
  filter_upwards [(MetricBundle.isJet_smoothJet w).fst_ae_eq] with x hx
  exact (toForm.norm_map _).trans (congrArg norm hx.symm)

namespace Perturbation

/-- At the solution `A` the form `Ω` is bounded by the sizes `p` of the tangent vectors. -/
def IsBoundedAt (P : Perturbation F) (A : M → FormSpace) (p : (M → FormSpace) → ℝ≥0∞) (B : ℝ≥0)
    {k : ℕ} (Ω : SectionForm M FormSpace k) : Prop :=
  ∀ b : Fin k → Unit × F.imaginaryForms.smoothSections,
    (∀ i, b i ∈ P.problem.tangentSpace ((), A)) → ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤
      B * ∏ i, p fun x => toForm ((b i).2.1 x)

/-- At the solutions in `K` the form `Ω` is bounded by the norms in `L²` where the set `U n` counts
with the weight `exp (-n)`. -/
def IsFormBound (P : Perturbation F) (K : Set (M → FormSpace)) (U : ℕ → Set M) (B : ℝ≥0)
    {k : ℕ} (Ω : SectionForm M FormSpace k) : Prop :=
  ∀ A ∈ K, P.IsBoundedAt A (T.fadingNorm U) B Ω

variable {P : Perturbation F} {K K' : Set (M → FormSpace)} {U U' : ℕ → Set M} {B B' : ℝ≥0}
  {k l : ℕ} {Ω Ω₁ : SectionForm M FormSpace k} {Ω' : SectionForm M FormSpace l}
  {A : M → FormSpace} {p p' : (M → FormSpace) → ℝ≥0∞}

namespace IsBoundedAt

/-- Larger sizes and a larger bound. -/
theorem mono (h : P.IsBoundedAt A p B Ω) (hp : ∀ a, p a ≤ p' a) (hB : B ≤ B') :
    P.IsBoundedAt A p' B' Ω := fun b hb => (h b hb).trans
  (mul_le_mul' (ENNReal.coe_le_coe.2 hB) (Finset.prod_le_prod' fun _ _ => hp _))

/-- Sums. -/
theorem add (h : P.IsBoundedAt A p B Ω) (h' : P.IsBoundedAt A p B' Ω₁) :
    P.IsBoundedAt A p (B + B') (Ω + Ω₁) := fun b hb => by
  rw [ENNReal.coe_add, add_mul]
  exact (enorm_add_le _ _).trans (add_le_add (h b hb) (h' b hb))

/-- **Products.** -/
theorem wedge (h : P.IsBoundedAt A p B Ω) (h' : P.IsBoundedAt A p B' Ω') :
    P.IsBoundedAt A p ((k + l).factorial * (B * B')) (Ω.wedge Ω') := fun b hb => by
  let p' (i : Fin (k + l)) : ℝ≥0∞ := p fun x => toForm ((b i).2.1 x)
  have h1 (σ : Equiv.Perm (Fin (k + l))) :
      ‖Ω A (fun i x => toForm ((b (σ (i.castAdd l))).2.1 x)) *
        Ω' A (fun i x => toForm ((b (σ (i.natAdd k))).2.1 x))‖ₑ ≤ B * B' * ∏ i, p' i := by
    rw [← Equiv.prod_comp σ p', Fin.prod_univ_add, enorm_mul, mul_mul_mul_comm]
    exact mul_le_mul' (h _ fun i => hb _) (h' _ fun i => hb _)
  have h2 : ‖((k.factorial : ℝ) * l.factorial)⁻¹‖ₑ ≤ 1 := by
    rw [Real.enorm_eq_ofReal (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
    exact_mod_cast Nat.mul_pos k.factorial_pos l.factorial_pos
  rw [SectionForm.wedge_apply, enorm_mul]
  refine (mul_le_of_le_one_left' h2).trans ((enorm_sum_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (B * B' * ∏ i, p' i) fun σ _ => ?_).trans_eq ?_))
  · rw [enorm_mul]
    refine (mul_le_of_le_one_left' (le_of_eq ?_)).trans (h1 σ)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h3 | h3 <;> simp [h3]
  · rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    push_cast
    rfl

/-- **The value of a form on an orthonormal basis** of the tangent space is small if one unit vector
is small. -/
theorem enorm_le [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {C : ℝ≥0∞}
    (hΩ : P.IsBoundedAt A p B Ω) (hp : ∀ w ∈ P.problem.tangentSpace ((), A),
      p (fun x => toForm (w.2.1 x)) ≤ C * eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume)
    {b : Fin k → Unit × F.imaginaryForms.smoothSections} (hb : P.problem.IsFrameAt ((), A) b) :
    ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤ B * C ^ k ∧
      ∀ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 →
        ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤
          B * (C ^ (k - 1) * p fun x => toForm (w.2.1 x)) := by
  obtain ⟨e, heb, heV, he⟩ := exists_isometry_tangentSpace hb
  let p' (v : EuclideanSpace ℝ (Fin k)) : ℝ≥0∞ := p fun x => toForm ((e v).2.1 x)
  have he' (v : EuclideanSpace ℝ (Fin k)) :
      eLpNorm (fun x => toForm ((e v).2.1 x)) 2 T.volume = ‖v‖ₑ := by
    rw [QuaternionBundle.eLpNorm_toForm_smoothSection, ← enorm_norm, he, enorm_norm]
  have heV' (v : EuclideanSpace ℝ (Fin k)) : e v ∈ P.problem.tangentSpace ((), A) :=
    heV ▸ LinearMap.mem_range_self e v
  have hp' (v : EuclideanSpace ℝ (Fin k)) (hv : ‖v‖ = 1) : p' v ≤ C :=
    (hp _ (heV' v)).trans_eq (by rw [he', ← enorm_norm, hv, enorm_one, mul_one])
  let g : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] M → FormSpace :=
    LinearMap.snd ℝ Unit (M → FormSpace) ∘ₗ Problem.direction ∘ₗ e
  have hg (w : Fin k → EuclideanSpace ℝ (Fin k)) :
      ‖(Ω A).compLinearMap g w‖ₑ ≤ B * ∏ i, p' (w i) :=
    hΩ (fun i => e (w i)) fun i => heV' (w i)
  have hgb : (Ω A).compLinearMap g (EuclideanSpace.basisFun (Fin k) ℝ) =
      Ω A fun i x => toForm ((b i).2.1 x) := by
    refine congrArg (Ω A) (funext fun i => ?_)
    show (fun x => toForm ((e (EuclideanSpace.basisFun (Fin k) ℝ i)).2.1 x)) = _
    rw [heb]
  refine ⟨?_, fun w hw hw1 => ?_⟩
  · rw [← hgb]
    refine (hg _).trans (mul_le_mul_right ((Finset.prod_le_prod' fun i _ => hp' _ ?_).trans_eq
      (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])) _)
    exact (EuclideanSpace.basisFun (Fin k) ℝ).norm_eq_one i
  · obtain ⟨v, rfl⟩ := heV.ge hw
    have hv : ‖v‖ = 1 := by
      rw [he', ← enorm_norm, Real.enorm_eq_ofReal (norm_nonneg v)] at hw1
      exact ENNReal.ofReal_eq_one.1 hw1
    have h := enorm_alternating_le_of_small (EuclideanSpace.basisFun (Fin k) ℝ)
      ((Ω A).compLinearMap g) hp' hg hv le_rfl
    rwa [hgb] at h

end IsBoundedAt

/-- It suffices to consider vectors of norm at most one. -/
theorem isFormBound_of_le_one (h : ∀ A ∈ K, ∀ b : Fin k → Unit × F.imaginaryForms.smoothSections,
    (∀ i, b i ∈ P.problem.tangentSpace ((), A)) →
      (∀ i, T.fadingNorm U (fun x => toForm ((b i).2.1 x)) ≤ 1) →
        ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤ B) : P.IsFormBound K U B Ω := fun A hA b hb =>
  enorm_alternating_le_of_le_one (Ω A)
    (S := {v | ∃ w ∈ P.problem.tangentSpace ((), A), (fun x => toForm (w.2.1 x)) = v})
    (fun c _ ⟨w, hw, hv⟩ => ⟨c • w, Submodule.smul_mem _ _ hw, hv ▸ rfl⟩) (T.fadingNorm_smul U)
    (fun _ ⟨w, _, hv⟩ => hv ▸ ne_top_of_le_ne_top
      ((QuaternionBundle.eLpNorm_toForm_smoothSection _).trans_ne enorm_ne_top)
        (T.fadingNorm_le_eLpNorm _ _))
    (fun v hv hv1 => by
      choose w hw hv using hv
      obtain rfl : (fun i x => toForm ((w i).2.1 x)) = v := funext hv
      exact h A hA w hw hv1)
    fun i => ⟨b i, hb i, rfl⟩

namespace IsFormBound

/-- Fewer solutions, larger sets and a larger bound. -/
theorem mono (h : P.IsFormBound K U B Ω) (hK : K' ⊆ K) (hU : ∀ n, U n ⊆ U' n) (hB : B ≤ B') :
    P.IsFormBound K' U' B' Ω := fun A hA =>
  (h A (hK hA)).mono (fun _ => T.fadingNorm_mono hU) hB

/-- **Products.** -/
theorem wedge (h : P.IsFormBound K U B Ω) (h' : P.IsFormBound K U B' Ω') :
    P.IsFormBound K U ((k + l).factorial * (B * B')) (Ω.wedge Ω') := fun A hA =>
  (h A hA).wedge (h' A hA)

/-- **The value of a form on an orthonormal basis** of the tangent space is small if one unit vector
is small where the form sees it. -/
theorem enorm_le [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    (hΩ : P.IsFormBound K U B Ω) {A : M → FormSpace} (hA : A ∈ K)
    {b : Fin k → Unit × F.imaginaryForms.smoothSections} (hb : P.problem.IsFrameAt ((), A) b) :
    ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤ B ∧
      ∀ w ∈ P.problem.tangentSpace ((), A), eLpNorm (fun x => toForm (w.2.1 x)) 2 T.volume = 1 →
        ‖Ω A fun i x => toForm ((b i).2.1 x)‖ₑ ≤
          B * T.fadingNorm U fun x => toForm (w.2.1 x) := by
  simpa using (hΩ A hA).enorm_le (C := 1) (fun w _ => by
    rw [one_mul]
    exact T.fadingNorm_le_eLpNorm _ _) hb

end IsFormBound

end Perturbation

end FurtherProofs.InstantonKnot
