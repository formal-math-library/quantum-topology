/-
Regular perturbations over an orbifold by series of cylinder functions, in a trivialisation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideExists
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CriticalKernel
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.RegularCombination
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Onto

/-!
# Series of cylinder functions which are regular perturbations

Let the critical connections of a perturbed Chern-Simons function over an orbifold have no parallel
sections.  Then series of cylinder functions over a trivialised part, with coefficients that decay
as fast as one likes, make the critical connections non-degenerate and the trajectories regular.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide.eq_zero_of_hessian`: cylinder
  functions detect the kernels of the extended Hessians.
* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide.exists_regular_series`: regular
  series.
-/

open scoped Manifold Quaternion NNReal RealInnerProductSpace
open Set MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide

open OrbifoldSpace

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [T2Space X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  {V : F.Trivialization e} {S : SliceTerm F}

/-- The one-forms in the kernel of the extended Hessian at a critical connection without parallel
sections are seen by cylinder functions. -/
theorem eq_zero_of_hessian (h : V.IsWide) {𝓕 : Set (SliceTerm F)}
    (h𝓕 : ∀ D : CylinderData U, ∃ R ∈ 𝓕, ∀ a, F.IsConnection a →
      R.function a = D.eval e (V.connection a)) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : S.IsCritical a)
    (h0 : ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 → f = 0)
    {u : SmoothSection F.imaginaryPairs} (hu : S.hessian ha.1 u = 0)
    (h1 : ∀ R ∈ 𝓕, ∫ x, ⟪R.toFun a x, (u x).1.snd⟫ ∂T.volume = 0) : u = 0 := by
  obtain ⟨h2, h3⟩ := ha.covForm_eq_zero hu
  have h4 := h0 _ (isSmooth_imaginaryPairs.1 u.isSmooth).1 (fun x => (u x).2.1) h2
  have hb := isConnection_snd u
  have h5 : (fun x => (u x).1.snd) = 0 := by
    by_contra h6
    obtain ⟨D, hD⟩ := h.exists_deriv_eval_ne_zero ha.1 h0 hb (funext fun x =>
      (S.hessian_formPair_fst ha.1 hb x).symm.trans
        (congrArg (fun v : SmoothSection F.imaginaryPairs => (v x).1.fst) h3)) h6
    obtain ⟨R, hR, hR1⟩ := h𝓕 D
    refine hD ?_
    have h7 := R.hasDerivAt_function 0 (ha.1.line hb)
    have h8 (x : X) : deriv (fun s : ℝ => (a + s • fun x => (u x).1.snd) x) 0 = (u x).1.snd :=
      (((hasDerivAt_id (0 : ℝ)).smul_const ((u x).1.snd)).const_add (a x)).deriv.trans
        (one_smul ℝ _)
    simp only [h8, zero_smul, add_zero, h1 R hR] at h7
    refine Eq.trans (congrArg (deriv · 0) (funext fun s => ?_)) h7.deriv
    rw [hR1 _ ((ha.1.line hb).isConnection s)]
    exact congrArg (D.eval e) (V.connection_add_smul _ _ _).symm
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  exacts [congrFun h4 x, congrFun h5 x]

/-- **Regular perturbations exist.**  If the critical connections have no parallel sections, some
series of cylinder functions over the part, with coefficients as small as one likes, makes them
non-degenerate and the linearised equation onto along all trajectories. -/
theorem exists_regular_series [IsNearlyDouble (𝓡 3) X] [ConnectedSpace X]
    [SecondCountableTopology X] (h : V.IsWide) (hS : S.IsSmoothTerm)
    (h0 : ∀ a, S.IsCritical a → ∀ f, F.IsSmooth f → (∀ x, (f x).re = 0) → F.covForm a f = 0 →
      f = 0) :
    ∃ D : ℕ → CylinderData U, ∀ B : ℕ → ℝ≥0, ∃ (c : ℕ → ℝ) (P : SliceTerm F),
      (Summable fun i => ‖c i‖₊ * B i) ∧ P.IsSmoothTerm ∧ P.IsRegular ∧
      (∀ a, F.IsConnection a → HasSum (fun i => c i * (D i).eval e (V.connection a))
        (P.function a - S.function a)) ∧
      ∀ α β a (ha : P.IsTrajectory α β a), P.IsOntoAlong ha.isFlowLine.isConnectionPath := by
  let 𝓕 : Set (SliceTerm F) := {R | R.IsSmoothTerm ∧ ∃ D : CylinderData U, ∀ a, F.IsConnection a →
    R.function a = D.eval e (V.connection a)}
  obtain ⟨k, R, hR, r, hr, h1⟩ := SliceTerm.exists_isRegular (𝓕 := 𝓕) (fun R h => h.1)
    fun a ha u hu h1 => h.eq_zero_of_hessian (fun D => by
      obtain ⟨R, hR, hD⟩ := V.exists_sliceTerm D
      exact ⟨R, ⟨hR.1, D, hD⟩, hD⟩) ha (h0 a ha) hu h1
  obtain ⟨c, Q, -, hQ, hQr, hQS⟩ := h1 S hS (fun A hA => by simp [hr.le, mul_nonneg]) 1 one_pos
  choose D hD using fun j => (hR j).2
  obtain ⟨D', B', hD'⟩ := h.exists_isRegularWith_empty hQr hQ
  let app {α : Type} (f : Fin k → α) (g : ℕ → α) (i : ℕ) : α :=
    if hi : i < k then f ⟨i, hi⟩ else g (i - k)
  have h2 {α : Type} (f : Fin k → α) (g : ℕ → α) (i : ℕ) : app f g (i + k) = g i := by
    simp [app]
  have h3 {α : Type} (f : Fin k → α) (g : ℕ → α) (i : Fin k) : app f g i = f i := by
    simp [app]
  refine ⟨app D D', fun B => ?_⟩
  obtain ⟨δ, hδ, s, hs, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  have hB (b : ℕ → ℝ≥0) (hb : ∀ i, b i ≤ B' i + B (i + k)) :
      Summable fun i => δ i / (1 + B' i + B (i + k)) * b i := by
    refine NNReal.summable_of_le (fun i => ?_) hs.summable
    rw [div_mul_eq_mul_div]
    refine div_le_of_le_mul₀ zero_le zero_le (mul_le_mul' le_rfl ((hb i).trans ?_))
    rw [add_assoc]
    exact le_add_self
  obtain ⟨c', W, hc, hW, hW1, hr, -, hreg⟩ := hD' (fun i => δ i / (1 + B' i + B (i + k)))
    (fun i => by have := hδ i; positivity) (hB B' fun i => le_self_add)
  refine ⟨app c c', Q + W, (NNReal.summable_nat_add_iff k).1 ?_,
    SliceTerm.isSmoothTerm_ofField (hQ.add hW), hr, fun a ha => ?_,
    fun α β a ha => ha.isOntoAlong finrank_euclideanSpace_fin hr hreg⟩
  · simp only [h2]
    exact NNReal.summable_of_le (fun i => mul_le_mul' (by exact_mod_cast hc i) le_rfl)
      (hB (fun i => B (i + k)) fun i => le_add_self)
  · have h4 := (hasSum_nat_add_iff (f := fun i => app c c' i *
      (app D D' i).eval e (V.connection a)) k).1 (by simpa only [h2] using hW1 a ha)
    rw [Finset.sum_range] at h4
    simp only [h3, ← hD _ a ha] at h4
    rwa [SliceTerm.add_function, hQS a, add_assoc, add_sub_cancel_left, add_comm (∑ j, _)]

end FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide
