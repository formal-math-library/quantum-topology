/-
Paths of frames which change only near one point at a time.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.Path

/-!
# Paths of frames in small steps

Two frames with one orientation which are rotations of each other outside of a compact set are
joined, up to a rotation at each point, by finitely many paths of frames.  Each path only changes
the frame on the support of one member of a partition of unity.

## Main result

* `FurtherProofs.PropertyP.exists_isFramePath_of_partition`
-/

open scoped Manifold ContDiff Matrix Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Two frames which are rotations of each other outside of `K` are joined by finitely many paths
in small steps**, up to a rotation at each point.  The last frame does not depend on the steps. -/
theorem exists_isFramePath_of_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {e f : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
    (he : IsLocalFrameOn I E ∞ e univ) (hf : IsLocalFrameOn I E ∞ f univ) {K : Set M}
    (hK : ∀ x ∉ K, frameMatrix he f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (hdet : ∀ x, 0 < (frameMatrix he f x).det) (ht : IsTwist e q) (ht' : IsTwist f q) :
    ∃ (e' : Fin 4 → (x : M) → TangentSpace I x) (he' : IsLocalFrameOn I E ∞ e' univ),
      IsTwist e' q ∧ (∀ x ∉ K, ∀ i, e i x = e' i x) ∧ (∀ x, (frameMatrix he e' x).PosDef) ∧
      (∀ x, frameMatrix he' f x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧
      ∀ {n : ℕ} {χ : Fin n → M → ℝ}, (∀ j, ContMDiff I 𝓘(ℝ) ∞ (χ j) ∧ (∀ x, 0 ≤ χ j x) ∧
        ∀ (g : G) x, χ j (g • x) = χ j x) → (∀ x, ∑ j, χ j x ≤ 1) → (∀ x ∈ K, ∑ j, χ j x = 1) →
        ∃ g : ℕ → Fin 4 → (x : M) → TangentSpace I x, g 0 = e ∧ g n = e' ∧
          ∀ j : Fin n, ∃ (p : ℝ → Fin 4 → (x : M) → TangentSpace I x)
            (hj : IsLocalFrameOn I E ∞ (g j) univ), IsFramePath hj p (tsupport (χ j)) ∧
              p 0 = g j ∧ p 1 = g (j + 1) ∧ ∀ t, IsTwist (p t) q := by
  obtain ⟨P, hP, hPA, hPeq, hP1⟩ := exists_positivePart he hf
  have hPg : ∀ (g : G) x, P (g • x) = P x := fun g x => hPeq _ _ (ht.frameMatrix_smul ht' he g x)
  have he' : IsLocalFrameOn I E ∞ (frameBetween e P fun _ => 1) univ :=
    isLocalFrameOn_frameBetween he hP (fun x => (hPA x).1) contMDiff_const fun _ => by simp
  have hP' : ∀ x, frameMatrix he (frameBetween e P fun _ => 1) x = P x := fun x => by
    rw [frameMatrix_frameBetween he, sub_self, zero_smul, zero_add, one_smul]
  refine ⟨frameBetween e P fun _ => 1, he', ht.frameBetween hPg fun _ _ => rfl,
    fun x hx i => (frameBetween_of_eq_one (hP1 x (hK x hx)) i).symm,
    fun x => (hP' x).symm ▸ (hPA x).1, fun x =>
      frameMatrix_mem_specialOrthogonalGroup he he' (hdet x) (by rw [hP']; exact (hPA x).1)
        (by rw [hP']; exact (hPA x).2), fun {n χ} hχ h1 hK1 => ?_⟩
  -- the sum of the first `j` functions, and `t` times the next one
  set φ := Real.smoothTransition
  set S : ℕ → M → ℝ := fun j x => ∑ i : Fin n, if (i : ℕ) < j then χ i x else 0 with hS
  have hSs : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (S j) := fun j => contMDiff_finsetSum fun i _ => by
    split_ifs
    exacts [(hχ i).1, contMDiff_const]
  have hSg : ∀ j (g : G) x, S j (g • x) = S j x := fun j g x => by simp only [hS, (hχ _).2.2 g x]
  have hS0 : ∀ j x, 0 ≤ S j x := fun j x => Finset.sum_nonneg fun i _ => by
    split_ifs
    exacts [(hχ i).2.1 x, le_rfl]
  have hSn : ∀ j x, S j x ≤ 1 := fun j x => (Finset.sum_le_sum fun i _ => by
    split_ifs
    exacts [le_rfl, (hχ i).2.1 x]).trans (h1 x)
  have hSj : ∀ (j : Fin n) x, S (j + 1) x = S j x + χ j x := fun j x => by
    have h2 : χ j x = ∑ i, if i = j then χ i x else 0 := by simp
    rw [h2, hS, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h.ne, Fin.lt_def.1 h, Nat.lt_succ_of_lt (Fin.lt_def.1 h)]
    · simp [h]
    · simp [h.ne', (Fin.lt_def.1 h).not_gt, (Nat.succ_le_of_lt (Fin.lt_def.1 h)).not_gt]
  have hfr : ∀ j, IsLocalFrameOn I E ∞ (frameBetween e P (S j)) univ := fun j =>
    isLocalFrameOn_frameBetween he hP (fun x => (hPA x).1) (hSs j) fun x => ⟨hS0 j x, hSn j x⟩
  refine ⟨fun j => frameBetween e P (S j), funext fun i => funext fun x =>
    frameBetween_of_eq_zero (by simp [hS]) i, funext fun i => funext fun x => ?_, fun j => ?_⟩
  · by_cases hx : x ∈ K
    · have h3 : S n x = 1 := by simpa [hS] using hK1 x hx
      simp only [frameBetween, h3]
    · exact (frameBetween_of_eq_one (hP1 x (hK x hx)) i).trans
        (frameBetween_of_eq_one (hP1 x (hK x hx)) i).symm
  · have hp : IsFramePath he (fun t => frameBetween e P fun x => S j x + φ t * χ j x) univ :=
      isFramePath_frameBetween he hP (fun x => (hPA x).1) (fun x hx => (hx (mem_univ x)).elim)
        (((hSs j).comp contMDiff_snd).add
          ((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).mul
            ((hχ j).1.comp contMDiff_snd))) fun t x =>
        ⟨add_nonneg (hS0 j x) (mul_nonneg (Real.smoothTransition.nonneg t) ((hχ j).2.1 x)),
          (add_le_add_right (mul_le_of_le_one_left ((hχ j).2.1 x)
            (Real.smoothTransition.le_one t)) _).trans (hSj j x ▸ hSn (j + 1) x)⟩
    refine ⟨fun t => frameBetween e P fun x => S j x + φ t * χ j x, hfr j,
      ⟨hp.isLocalFrameOn, fun i k => ?_, fun t i x hx => ?_⟩, funext fun i => funext fun x => ?_,
        funext fun i => funext fun x => ?_, fun t => ?_⟩
    · refine (ContMDiff.sum (t := Finset.univ) fun l _ => (hp.contMDiff i l).mul
        ((Manifold.contMDiff_frameMatrix (hfr j) he l k).comp contMDiff_snd)).congr fun y => ?_
      rw [← frameMatrix_mul (hfr j) he, Matrix.mul_apply]
      rfl
    · simp only [frameBetween, image_eq_zero_of_notMem_tsupport hx, mul_zero, add_zero]
    · simp [frameBetween, φ, Real.smoothTransition.zero]
    · simp only [frameBetween, φ, Real.smoothTransition.one, one_mul, hSj]
    · exact ht.frameBetween hPg fun g x => by rw [hSg, (hχ j).2.2]

end FurtherProofs.PropertyP
