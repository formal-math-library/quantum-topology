/-
The fused form of handles and conjugacy classes.
-/
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.LevelPairing

/-!
# The fused form of handles and punctures

Fusing a list of pieces, each a two-form and a map to the group, gives the sum of the forms and
half the pairing along the word.  For the pullbacks of the fused doubles by `(aᵢ, bᵢ)` and forms on
the punctures this is half the pairing along the word of handles and punctures plus these forms.

## Main results

* `LieGroup.OrthogonalStructure.fusedForm`: the iterated fusion.
* `LieGroup.fusedForm_toBilin`: its values.
* `LieGroup.fusedForm_handles_punctures`: the values for handles and punctures.
-/

open Set Function QuasiHamiltonian
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] [LieGroup I ∞ G]
  {F K : Type w} {M : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M]

variable (J) in
/-- The iterated fusion of pieces `(σₖ, Φₖ)`, from the right. -/
def OrthogonalStructure.fusedForm (m : OrthogonalStructure I G) :
    List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G)) →
      (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ
  | [] => 0
  | q :: T => m.fusionForm J (q.1 + fusedForm m T) q.2 (T.map Prod.snd).prod

variable {m : OrthogonalStructure I G}

/-- The iterated fusion is the sum of the other terms and half the pairing along the word. -/
theorem fusedForm_toBilin {x : M} {v w : TangentSpace J x}
    (T : List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × List (M → G) × ℝ))
    (hd : ∀ q ∈ T, ∀ f ∈ q.2.1, MDifferentiableAt J I f x)
    (hσ : ∀ q ∈ T, (q.1 x).toBilin v w = 2⁻¹ * m.momentPairing J q.2.1 x v w + q.2.2) :
    (m.fusedForm J (T.map fun q => (q.1, q.2.1.prod)) x).toBilin v w =
      2⁻¹ * m.momentPairing J (T.map fun q => q.2.1).flatten x v w +
        (T.map fun q => q.2.2).sum := by
  induction T with
  | nil =>
    simp [OrthogonalStructure.fusedForm, OrthogonalStructure.momentPairing, wordPairing]
  | cons q T ih =>
    have ih' := ih (fun q' hq => hd q' (List.mem_cons_of_mem _ hq))
      fun q' hq => hσ q' (List.mem_cons_of_mem _ hq)
    have hq := hσ q (by simp)
    simp only [List.map_cons, OrthogonalStructure.fusedForm, List.map_map, Function.comp_def,
      List.flatten_cons, List.sum_cons]
    have e : (T.map fun q => q.2.1.prod).prod = ((T.map fun q => q.2.1).flatten).prod := by
      rw [List.prod_flatten, List.map_map]
      rfl
    rw [e]
    refine fusionForm_toBilin_prod (hd q (by simp)) (fun f hf => ?_) ?_
    · simp only [List.mem_flatten, List.mem_map] at hf
      obtain ⟨_, ⟨q', hq', rfl⟩, hf⟩ := hf
      exact hd q' (List.mem_cons_of_mem _ hq') f hf
    · have hadd : ((q.1 + m.fusedForm J (T.map fun q => (q.1, q.2.1.prod))) x).toBilin v w =
          (q.1 x).toBilin v w +
            (m.fusedForm J (T.map fun q => (q.1, q.2.1.prod)) x).toBilin v w := by
        simp [ContinuousAlternatingMap.toBilin_apply]
      rw [hadd, hq, ih']
      ring

variable {g r : ℕ} {a b : Fin g → M → G} {c : Fin r → M → G} {x : M}

variable (m) in
/-- The pieces of the fusion product of doubles and conjugacy classes. -/
def handlePuncturePieces (a b : Fin g → M → G) (c : Fin r → M → G)
    (τ : Fin r → (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) :
    List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × (M → G)) :=
  (List.ofFn fun i => (Manifold.pullback J (I.prod I) (fun y => (a i y, b i y)) m.doubleTwoForm,
    fun y => a i y * b i y * (a i y)⁻¹ * (b i y)⁻¹)) ++ List.ofFn fun j => (τ j, c j)

/-- The iterated fusion of pulled back doubles and of forms on the punctures. -/
theorem fusedForm_handles_punctures (hda : ∀ i, MDifferentiableAt J I (a i) x)
    (hdb : ∀ i, MDifferentiableAt J I (b i) x) (hdc : ∀ j, MDifferentiableAt J I (c j) x)
    (τ : Fin r → (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) (v w : TangentSpace J x) :
    (m.fusedForm J (handlePuncturePieces m a b c τ) x).toBilin v w =
      2⁻¹ * m.momentPairing J (handleLetters a b ++ List.ofFn c) x v w +
        ∑ j, (τ j x).toBilin v w := by
  have hinv : ∀ {f : M → G}, MDifferentiableAt J I f x → MDifferentiableAt J I f⁻¹ x :=
    fun hf => ((contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)).comp x hf
  let T : List (((x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ) × List (M → G) × ℝ) :=
    (List.ofFn fun i => (Manifold.pullback J (I.prod I) (fun y => (a i y, b i y)) m.doubleTwoForm,
      [a i, b i, (a i)⁻¹, (b i)⁻¹], (0 : ℝ))) ++
    List.ofFn fun j => (τ j, [c j], (τ j x).toBilin v w)
  have eT : T.map (fun q => (q.1, q.2.1.prod)) = handlePuncturePieces m a b c τ := by
    simp [T, handlePuncturePieces, List.map_ofFn, Function.comp_def, Pi.mul_def, Pi.inv_def,
      mul_assoc]
  have h := fusedForm_toBilin (m := m) (x := x) (v := v) (w := w) T ?_ ?_
  · have hc1 : (List.ofFn fun j => [c j]).flatten = List.ofFn c := by
      rw [show (fun j => [c j]) = (fun f : M → G => [f]) ∘ c from rfl, ← List.map_ofFn,
        ← List.flatMap_def, List.flatMap_singleton']
    rw [eT] at h
    rw [h]
    simp [T, hc1, handleLetters, List.map_ofFn, Function.comp_def, List.sum_ofFn,
      List.flatten_append]
  · simp only [T, List.mem_append, List.mem_ofFn]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) f hf <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    · rcases hf with rfl | rfl | rfl | rfl
      exacts [hda i, hdb i, hinv (hda i), hinv (hdb i)]
    · exact hf ▸ hdc j
  · simp only [T, List.mem_append, List.mem_ofFn]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · have hf : MDifferentiableAt J (I.prod I) (fun y => (a i y, b i y)) x :=
        (hda i).prodMk (hdb i)
      have hp : (Manifold.pullback J (I.prod I) (fun y => (a i y, b i y))
          m.doubleTwoForm x).toBilin v w = (m.doubleTwoForm (a i x, b i x)).toBilin
            (mfderiv J (I.prod I) (fun y => (a i y, b i y)) x v)
            (mfderiv J (I.prod I) (fun y => (a i y, b i y)) x w) := by
        rw [ContinuousAlternatingMap.toBilin_apply, Manifold.pullback_apply,
          ContinuousAlternatingMap.toBilin_apply]
        exact congrArg _ (funext fun k => by fin_cases k <;> rfl)
      rw [hp, doubleTwoForm_toBilin, ← momentPairing_map_comp (f := fun y => (a i y, b i y))
        (fun Φ hΦ => ?_) hf]
      · simp [handleLetters, Function.comp_def, Pi.inv_def]
      · simp only [handleLetters, List.ofFn_succ, List.ofFn_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hΦ
        rcases hΦ with rfl | rfl | rfl | rfl
        exacts [mdifferentiableAt_fst, mdifferentiableAt_snd,
          (contMDiffAt_fst.inv).mdifferentiableAt (n := ∞) (by simp),
          (contMDiffAt_snd.inv).mdifferentiableAt (n := ∞) (by simp)]
    · simp [OrthogonalStructure.momentPairing]

end LieGroup

end
