/-
Almost every perturbation of a family of knots makes two critical values of the height cross
each other at nonzero relative speed.
-/
import Canon.Lemmas.Kontsevich.Invariance.PertHeight
import Canon.Lemmas.Reidemeister.Smooth.Generic
import Canon.Lemmas.Reidemeister.Smooth.MovingCurve

/-!
# Two critical values cross at nonzero relative speed

In a family of knots perturbed by a polynomial field, damped in the time, two critical points of
the height at one time, at two different points of the circle and at one height, are the zeros
of the system `Reidemeister.Smooth.critLevelCritSys` of three linear equations on the jets of
the perturbed plane curves at two points.  The system is onto and has as many equations as
unknowns (the time and the two parameters), so that for almost every perturbation all its zeros
at the times strictly between `0` and `1` are nondegenerate.

At a nondegenerate zero the two critical values move at different speeds
(`Kontsevich.Invariance.deriv_time_ne_of_injective_fderiv`): the derivative of the difference of
the two values in the directions of the two parameters vanishes at critical points, so that, if
the two speeds were equal, the derivative of the system would take its values in a plane.  Hence
for almost every perturbation two critical values that meet at a time strictly between `0` and
`1` cross each other at nonzero relative speed (`Kontsevich.Invariance.ae_pertHeight_pair`).
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Reidemeister.Smooth

noncomputable section

namespace Kontsevich

namespace Invariance

/-- **Two critical values at a nondegenerate zero move at different speeds.**  For a jointly
smooth moving function `h`, the map which records, at a time and two parameters, the derivatives
of `h` at the two parameters and the difference of the two values has, at two critical points
`s`, `s'` of `h u`, a derivative whose last component is the difference of the derivatives in the
time of the two values, times the increment of the time.  If the derivative of the map is
injective there, the two derivatives in the time are different. -/
theorem deriv_time_ne_of_injective_fderiv {h : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ ∞ fun q : ℝ × ℝ => h q.1 q.2) {u s s' : ℝ}
    (h1 : deriv (h u) s = 0) (h2 : deriv (h u) s' = 0)
    (hinj : Function.Injective (fderiv ℝ (fun x : ℝ × ℝ × ℝ =>
      (deriv (h x.1) x.2.1, deriv (h x.1) x.2.2, h x.1 x.2.1 - h x.1 x.2.2)) (u, s, s'))) :
    deriv (fun v => h v s) u ≠ deriv (fun v => h v s') u := by
  intro heq
  set Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x =>
    (deriv (h x.1) x.2.1, deriv (h x.1) x.2.2, h x.1 x.2.1 - h x.1 x.2.2)
  have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ => deriv (h q.1) q.2 := contDiff_deriv_moving hh
  have p1 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.1) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have p2 : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1, x.2.2) :=
    contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd)
  have hΨs : ContDiff ℝ ∞ Ψ :=
    (hd.comp p1).prodMk ((hd.comp p2).prodMk (contDiff_diffMap hh hh))
  have hΨd : HasFDerivAt Ψ (fderiv ℝ Ψ (u, s, s')) (u, s, s') :=
    (hΨs.differentiable (by simp) _).hasFDerivAt
  let P : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have h3 : HasFDerivAt (diffMap h h) (P.comp (fderiv ℝ Ψ (u, s, s'))) (u, s, s') :=
    P.hasFDerivAt.comp (u, s, s') hΨd
  have hzero : ∀ w, (fderiv ℝ Ψ (u, s, s') w).2.2 = 0 := by
    rintro ⟨a, b, c⟩
    have e : (fderiv ℝ Ψ (u, s, s') (a, b, c)).2.2 =
        fderiv ℝ (diffMap h h) (u, s, s') (a, b, c) := by
      rw [h3.fderiv]
      rfl
    have e1 : timeDeriv h u s = timeDeriv h u s' := heq
    rw [e, fderiv_diffMap_apply hh hh, e1, h1, h2]
    simp
  have hsurj : Function.Surjective (fderiv ℝ Ψ (u, s, s')) :=
    (LinearMap.injective_iff_surjective (f := (fderiv ℝ Ψ (u, s, s')).toLinearMap)).1 hinj
  obtain ⟨w, hw⟩ := hsurj (0, 0, 1)
  have h0 := hzero w
  rw [hw] at h0
  exact one_ne_zero h0

variable {F : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **Almost every perturbation makes critical values cross at nonzero relative speed.**  For a
jointly smooth family `F` of knots and almost every coefficient vector `p` of the polynomial
field, at every time strictly between `0` and `1` two critical points of the perturbed height
at different points of the circle and at one height have critical values that move at different
speeds: the derivatives in the time of the perturbed height at the two parameters are
different. -/
theorem ae_pertHeight_pair (hF : ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 0 q.2) {S D : ℕ}
    (hS : 42 < S) (hD : 23 ≤ D)
    (μ : Measure (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) [μ.IsAddHaarMeasure] :
    ∀ᵐ p ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ s s', deriv (pertHeight S D p F u) s = 0 →
      deriv (pertHeight S D p F u) s' = 0 →
      pertHeight S D p F u s = pertHeight S D p F u s' →
      (¬ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) →
      deriv (fun v => pertHeight S D p F v s) u ≠
        deriv (fun v => pertHeight S D p F v s') u := by
  have hS2 : 2 * ((2 : ℕ).choose 2 + 2) < S := by norm_num [Nat.choose]; omega
  have hD2 : 4 * 2 ≤ D + 1 := by omega
  have hθ : ∀ _ : Fin 1, ContDiff ℝ ∞ fun q : ℝ × ℝ => timeCut q.1 := fun _ =>
    contDiff_timeCut.comp contDiff_fst
  filter_upwards [ae_nondegenerate_linSystem (θ := fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
    (F := fun u i t => F u i t) (c := fun u i t => vert (F u i t 2)) hS2 hD2 hθ
    (contDiff_knotFamily hF) (contDiff_vert_knotFamily hF) (by simp) critLevelCritSys
    surjective_critLevelCritSys μ] with p hp u hu s s' h1 h2 h3 hne
  have hgood : GoodPts (fun u (_ : Fin 1) (_ : ℝ) => timeCut u) (fun u i t => F u i t)
      (fun _ : Fin 2 => (0 : Fin 1)) (u, ![s, s']) := by
    refine goodPts_of_mem_Ioo F hu _ _ fun l l' hll => ?_
    rintro ⟨n, hn⟩
    fin_cases l <;> fin_cases l'
    · exact hll rfl
    · refine hne ⟨n, ?_⟩
      simpa using hn
    · refine hne ⟨-n, ?_⟩
      have hn' : s' - s = n * (2 * Real.pi) := by simpa using hn
      push_cast
      linarith
    · exact hll rfl
  have hval : ∀ x : ℝ × (Fin 2 → ℝ),
      critLevelCritSys (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
        (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ => 0) x) =
      (deriv (pertHeight S D p F x.1) (x.2 0), deriv (pertHeight S D p F x.1) (x.2 1),
        pertHeight S D p F x.1 (x.2 0) - pertHeight S D p F x.1 (x.2 1)) := by
    intro x
    have e0 : ((0 : Fin 4) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 4) : ℕ) = 1 := rfl
    have e : ∀ J : Fin 2 → Fin 4 → EuclideanSpace ℝ (Fin 2),
        critLevelCritSys J = (hgtL (J 0 1), hgtL (J 1 1), hgtL (J 0 0) - hgtL (J 1 0)) :=
      fun J => by simp [critLevelCritSys, jetCoord_apply]
    rw [e, hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF, hgtL_jets_pertCurve hF,
      hgtL_jets_pertCurve hF, e0, e1, iteratedDeriv_one, iteratedDeriv_zero]
  have hinj := hp (fun _ => 0) (u, ![s, s']) ⟨hgood, mem_univ _⟩
    (by rw [hval]; simp [h1, h2, h3])
  refine deriv_time_ne_of_injective_fderiv (contDiff_pertHeight hF S D p) h1 h2 ?_
  refine injective_fderiv_of_forall_eq
    (g := fun x => critLevelCritSys (jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u)
      (fun u i t => F u i t) (fun u i t => vert (F u i t 2)) p) (fun _ => 0) x))
    (ContinuousLinearMap.id ℝ _) timeParamsTwo Function.injective_id injective_timeParamsTwo
    (u, s, s') ?_ ?_ ?_
  · have hj : ContDiff ℝ ∞ fun x : ℝ × (Fin 2 → ℝ) =>
        jets (pertCurve S D (fun u (_ : Fin 1) (_ : ℝ) => timeCut u) (fun u i t => F u i t)
          (fun u i t => vert (F u i t 2)) p) (fun _ => 0) x :=
      (contDiff_jets_pertCurve S D hθ (contDiff_knotFamily hF) (contDiff_vert_knotFamily hF)
        (fun _ : Fin 2 => (0 : Fin 1))).comp (contDiff_const.prodMk contDiff_id)
    exact (critLevelCritSys.contDiff.comp hj).differentiable (by simp) _
  · intro z
    rw [timeParamsTwo_apply, hval]
    simp
  · rw [timeParamsTwo_apply]
    exact hinj

end Invariance

end Kontsevich

end
