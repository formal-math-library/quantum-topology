/-
The nearest one among the weak transforms of a connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.CovariantProjection
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Minimiser

/-!
# The nearest transform of a connection

Among the weak transforms `A + b` of a connection for which `b` has bounded norm in `L⁴` there is
one for which the norm of `b` in `L²` is least.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakTransform F A₀ A b u`: the weak gauge
  transformation `u` carries `A₀` to `A + b`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isWeakTransform_le`: the nearest transform.
-/

open scoped Quaternion ENNReal
open MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (ae_mem_of_convergesInMean im_eq_self isClosed_re_eq_zero)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {T : MetricFrame I M n}

/-- The weak gauge transformation `u` carries the connection `A₀` to the sum of `A` and the square
integrable imaginary form `b`. -/
structure IsWeakTransform (F : QuaternionBundle T) (A₀ A b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (u : M → ℍ[ℝ]) : Prop where
  memLp : MemLp b 2 T.volume
  re_eq_zero (x : M) (i : Fin n) : (b x i).re = 0
  isWeakGauge : F.IsWeakGauge A₀ (fun x => A x + b x) u

variable {F : QuaternionBundle T} {A₀ A b₀ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u₀ : M → ℍ[ℝ]}
  [I.Boundaryless] [T2Space M]

/-- The trivial gauge transformation. -/
theorem isWeakTransform_one (hb : MemLp b₀ 2 T.volume) (h0 : ∀ x i, (b₀ x i).re = 0) :
    F.IsWeakTransform (fun x => A x + b₀ x) A b₀ 1 where
  memLp := hb
  re_eq_zero := h0
  isWeakGauge := ⟨fun _ => norm_one, isSmooth_one.isLocalJet.congr (ae_eq_refl _)
    (ae_of_all _ fun x => by
      ext i : 1
      simp [deriv_one])⟩

variable [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
/-- **The nearest transform**: there is a transform with least norm in `L²` among those with a bound
of the norm in `L⁴`. -/
theorem exists_isWeakTransform_le
    (hA₀ : ∀ K : Set M, IsCompact K → MemLp A₀ 2 (T.volume.restrict K))
    (hA : ∀ K : Set M, IsCompact K → MemLp A 2 (T.volume.restrict K)) {δ : ℝ≥0∞}
    (h₀ : F.IsWeakTransform A₀ A b₀ u₀) (hδ : eLpNorm b₀ 4 T.volume ≤ δ) :
    ∃ b u, F.IsWeakTransform A₀ A b u ∧ eLpNorm b 4 T.volume ≤ δ ∧
      ∀ b' u', F.IsWeakTransform A₀ A b' u' → eLpNorm b' 4 T.volume ≤ δ →
        eLpNorm b 2 T.volume ≤ eLpNorm b' 2 T.volume := by
  set μ := T.volume
  set S : Set ℝ≥0∞ := {r | ∃ b u, F.IsWeakTransform A₀ A b u ∧ eLpNorm b 4 μ ≤ δ ∧
    eLpNorm b 2 μ = r}
  obtain ⟨r, hr, hlim, hrS⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, b₀, u₀, h₀, hδ, rfl⟩
    (OrderBot.bddBelow S)
  choose b u hbu hb4 hbr using hrS
  obtain ⟨φ, w, p, v, hφ, hw, hp, -, hv⟩ := exists_weakGauge_limit hA₀ hA
    (fun k => (hbu k).memLp) (R := (eLpNorm (b 0) 2 μ).toNNReal) (fun k => by
      rw [ENNReal.coe_toNNReal (hbu 0).memLp.eLpNorm_ne_top, hbr, hbr]
      exact hr (Nat.zero_le k)) fun k => (hbu k).isWeakGauge
  -- an imaginary representative of the limit
  have hpp : p =ᵐ[μ] fun x => WithLp.toLp 2 fun i => (p x i).im := by
    filter_upwards [ae_mem_of_convergesInMean two_ne_zero hp (isClosed_re_eq_zero n) fun k x i =>
      Finset.sum_induction _ (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => (a i).re = 0)
        (fun a c ha hc => by rw [PiLp.add_apply, Quaternion.re_add, ha, hc, add_zero]) rfl
        fun m _ => by
          rw [PiLp.smul_apply, Quaternion.re_smul, (hbu (φ m)).re_eq_zero, smul_zero]] with x hx
    ext i : 1
    exact (im_eq_self (hx i)).symm
  have hle : ∀ {r C : ℝ≥0∞} (N : ℕ), 1 ≤ r → (∀ k, N ≤ k → eLpNorm (b (φ k)) r μ ≤ C) →
      eLpNorm (fun x => WithLp.toLp 2 fun i => (p x i).im) r μ ≤ C := fun {r C} N h1 hC => by
    rw [← eLpNorm_congr_ae hpp]
    refine eLpNorm_le_of_convergesInMean two_ne_zero hp ?_
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (hw k).eLpNorm_sum_le h1 (fun k => (hbu (φ k)).memLp.1) fun m hm => hC m (hk.trans hm)
  refine ⟨_, v, ⟨hp.2.1.ae_eq hpp, fun x i => Quaternion.re_im _, hv _ hpp⟩,
    hle 0 (by norm_num) fun k _ => hb4 _, fun b' u' h' hδ' => ?_⟩
  refine le_trans (ge_of_tendsto' hlim fun N => ?_) (sInf_le ⟨b', u', h', hδ', rfl⟩)
  refine hle N one_le_two fun k hk => ?_
  rw [hbr]
  exact hr (hk.trans (hφ.id_le k))

end FurtherProofs.Orbifold.QuaternionBundle
