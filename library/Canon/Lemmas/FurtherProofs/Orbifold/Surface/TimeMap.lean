/-
Maps of cylinders over orbifolds which change only the time.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Between
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Agree
import Canon.Lemmas.FurtherProofs.Orbifold.Partition

/-!
# Changes of the time which depend on the point

A map of the product of the line with an orbifold which changes only the time, and increases with
it, keeps the orientation and the bundles over the orbifold.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_agreesAlong_time`
-/

open scoped Manifold ContDiff Topology
open Set

namespace FurtherProofs

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {u : ℝ × M → ℝ} {p : ℝ × M}

/-- The derivative by the time. -/
private theorem mfderiv_time (hu : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) u p) :
    (mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) u p : ℝ × E →L[ℝ] ℝ) (1, 0) =
      deriv (fun t => u (t, p.2)) p.1 := by
  let L : ℝ × E →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) u p
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun t => (t, p.2)) p.1
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) :=
    (hasMFDerivAt_id p.1).prodMk (hasMFDerivAt_const p.2 p.1)
  have h2 : HasFDerivAt (fun t => u (t, p.2))
      (L.comp ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E))) p.1 :=
    (hu.hasMFDerivAt.comp p.1 h1).hasFDerivAt
  exact h2.hasDerivAt.deriv.symm

/-- A linear map which changes only the time is bijective. -/
private theorem bijective_prod_snd {L : ℝ × E →L[ℝ] ℝ} (h : L (1, 0) ≠ 0) :
    Function.Bijective fun v : ℝ × E => (L v, v.2) := by
  have h1 (v : ℝ × E) : L v = v.1 * L (1, 0) + L (0, v.2) := by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  refine ⟨fun v w hvw => ?_, fun v => ⟨((v.1 - L (0, v.2)) / L (1, 0), v.2), Prod.ext ?_ rfl⟩⟩
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hvw
    replace h3 : v.2 = w.2 := h3
    replace h2 : L v = L w := h2
    rw [h1, h1 w, h3, add_left_inj] at h2
    exact Prod.ext (mul_right_cancel₀ h h2) h3
  · show L _ = _
    rw [h1, div_mul_cancel₀ _ h, sub_add_cancel]

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Changes of the time have smooth inverses. -/
theorem isLocalDiffeomorphAt_time (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u)
    (h0 : 0 < deriv (fun t => u (t, p.2)) p.1) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ℝ × M => (u p, p.2)) p := by
  have h1 := (hu.mdifferentiable (by simp)) p
  have h2 := (h1.hasMFDerivAt.prodMk (hasMFDerivAt_snd p)).mfderiv
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun q => (hu.prodMk contMDiff_snd) q) ?_
  rw [h2]
  exact bijective_prod_snd ((mfderiv_time h1).trans_ne h0.ne')

open InstantonKnot (cylinderFrame sum_smul_cylinderFrame) in
/-- Changes of the time keep the orientation. -/
private theorem isPositive_time {n : ℕ} (T : InstantonKnot.MetricFrame I M n)
    {j : OpenPartialHomeomorph (ℝ × M) (ℝ × M)} (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ u)
    (h0 : ∀ p : ℝ × M, 0 < deriv (fun t => u (t, p.2)) p.1) (hj : ⇑j = fun p => (u p, p.2)) :
    T.cylinder.IsPositive T.cylinder j where
  contMDiffOn := by
    rw [hj]
    exact (hu.prodMk contMDiff_snd).contMDiffOn
  contMDiffOn_symm q hq := by
    have h1 := isLocalDiffeomorphAt_time hu (h0 (j.symm q))
    rw [← hj] at h1
    have h2 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1
      ((Diffeomorph.refl _ (ℝ × M) ∞).isLocalDiffeomorph _)
      (j.eventually_left_inverse (j.map_target hq))
    rw [j.right_inv hq] at h2
    exact h2.contMDiffAt.contMDiffWithinAt
  exists_matrix p _ := by
    let L : ℝ × E →L[ℝ] ℝ := mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) u p
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of (Fin.cons (Fin.cons (L (1, 0)) 0)
      fun i => Fin.cons (L (0, T.frame i p.2)) ((1 : Matrix _ _ ℝ) i))
    have h1 := hu.mdifferentiable (by simp) p
    refine ⟨C, ?_, fun i => ?_⟩
    · have h2 : C.submatrix Fin.succ (Fin.succAbove 0) = 1 := rfl
      rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h2]
      have h3 : 0 < L (1, 0) := (h0 p).trans_eq (mfderiv_time h1).symm
      simpa [C] using h3
    rw [hj]
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p))
      (h1.hasMFDerivAt.prodMk (hasMFDerivAt_snd p)).mfderiv).trans ?_
    refine Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · rfl
    · show (0 : E) = ∑ l, (0 : ℝ) • (T.frame l p.2 : E)
      exact (Finset.sum_eq_zero fun l _ => zero_smul ℝ (T.frame l p.2 : E)).symm
    · rfl
    · show (T.frame i p.2 : E) = ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l • (T.frame l p.2 : E)
      simp [Matrix.one_apply]

end

namespace Orbifold.MetricBundle

open InstantonKnot.Join OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {K : Type*}
  [TopologicalSpace K] [OrbifoldSpace I K] {n : ℕ} {S : MetricFrame I K n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The cylinder agrees with itself** along a map which changes only the time and increases with
it. -/
theorem exists_agreesAlong_time (F : MetricBundle S V) {u : ℝ × K → ℝ}
    (hu : IsSmoothFunction (𝓘(ℝ, ℝ).prod I) u)
    (h0 : ∀ p : ℝ × K, 0 < _root_.deriv (fun t => u (t, p.2)) p.1) :
    ∃ j : OpenPartialHomeomorph (ℝ × K) (ℝ × K), j.source = univ ∧ (∀ p, j p = (u p, p.2)) ∧
      F.cylinder.AgreesAlong F.cylinder j := by
  rcases isEmpty_or_nonempty K with hK | hK
  · exact ⟨.refl _, rfl, fun p => isEmptyElim p.2, .refl F.cylinder⟩
  have hu' : Continuous u := IsSmoothFunction.continuous hu
  have hm (y : K) : StrictMono fun t => u (t, y) := strictMono_of_deriv_pos fun t => h0 (t, y)
  let v (q : ℝ × Cover I K) : ℝ := u (q.1, proj q.2)
  have : Nonempty (Cover I K) := hK.map lift
  have hv : Continuous v := ContMDiff.continuous hu
  let j := (isOpenEmbedding_time hu' hm).toOpenPartialHomeomorph _
  let e := (isOpenEmbedding_time hv fun y => hm (proj y)).toOpenPartialHomeomorph _
  have h1 : S.cover.cylinder.IsPositive S.cover.cylinder e :=
    isPositive_time S.cover hu (fun q => h0 (q.1, proj q.2)) rfl
  have h2 (p : ℝ × K) : OrbifoldSpace.IsLift (I := 𝓘(ℝ, ℝ).prod I) (I' := 𝓘(ℝ, ℝ).prod I) j p e :=
    ⟨h1.contMDiffOn, h1.contMDiffOn_symm, mem_univ _,
      Prod.ext (congrArg (fun x => u (p.1, x)) (proj_lift p.2)) rfl, fun _ => mem_univ _,
      fun _ => rfl, fun _ => Iff.rfl⟩
  have h3 (k l) (q : ℝ × Cover I K) (hk : q.2 ∈ S.cover.source k) (hl : q.2 ∈ S.cover.source l) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun q => F.cover.change k l q.2) q :=
    (F.cover.contMDiffAt_change hk hl).comp q contMDiffAt_snd
  exact ⟨j, rfl, fun _ => rfl, fun p _ => ⟨_, h2 p, h1⟩, fun p _ => ⟨_, fun _ => .refl ℝ V, h2 p,
    fun k l q _ => h3 k l q, fun _ _ => rfl⟩⟩

end Orbifold.MetricBundle

end FurtherProofs
