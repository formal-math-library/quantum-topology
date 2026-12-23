/-
The kernel of a contact form along closed orbits.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Flow
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Degenerate linearised return maps

On the kernel of the form the exterior derivative is a non-degenerate pairing on a plane.  If a
power of a linear map preserving it fixes a non-zero vector, then the map has an eigenvalue `1`
or `-1`, or its trace is one of countably many numbers.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.eigen_or_trace`.
-/

open Set Filter Topology Polynomial
open scoped ContDiff InnerProductSpace

noncomputable section

namespace GaugeAnalysis.ReebGeneric

/-- The traces of plane maps of finite order without real eigenvalues: the roots of the Chebyshev
polynomials `S n`. -/
def exceptionalTraces : Set ℝ := ⋃ n : ℕ, {t | (Chebyshev.S ℝ (n : ℤ)).eval t = 0}

theorem countable_exceptionalTraces : exceptionalTraces.Countable := by
  refine countable_iUnion fun n => (Polynomial.finite_setOfPred_isRoot fun h => ?_).countable
  have h2 := Chebyshev.S_eval_two ℝ (n : ℤ)
  rw [h, eval_zero] at h2
  norm_cast at h2

namespace ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) (G : SmoothFun E) {z : E} {T : ℝ}

/-- The vector `v` is tangent at `z` and annihilated by the form. -/
def InKernel (z v : E) : Prop := C.Tangent z v ∧ C.form z v = 0

/-- The exterior derivative of the form as a bilinear map. -/
def curv (z : E) : E →L[ℝ] E →L[ℝ] ℝ := fderiv ℝ C.form z - (fderiv ℝ C.form z).flip

omit [FiniteDimensional ℝ E] in
theorem curv_apply (z u v : E) : C.curv z u v = formDeriv C.form z u v := by
  simp [curv, formDeriv]

omit [FiniteDimensional ℝ E] in
theorem curv_swap (z u v : E) : C.curv z u v = -C.curv z v u := by
  rw [curv_apply, curv_apply, formDeriv_swap]

omit [FiniteDimensional ℝ E] in
theorem curv_self (z u : E) : C.curv z u u = 0 := by
  simp [curv_apply, formDeriv]

omit [FiniteDimensional ℝ E] in
theorem contDiff_curv : ContDiff ℝ ∞ C.curv := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ C.form) := C.contDiff_form.fderiv_right (by simp)
  have hfl : ContDiff ℝ ∞ (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ) := LinearIsometryEquiv.contDiff _
  have hflip : ContDiff ℝ ∞ fun z => (fderiv ℝ C.form z).flip := hfl.comp hd
  exact hd.sub hflip

omit [FiniteDimensional ℝ E] in
theorem inKernel_smul {v : E} (r : ℝ) (hv : C.InKernel z v) : C.InKernel z (r • v) :=
  ⟨C.tangent_smul r hv.1, by simp [hv.2]⟩

omit [FiniteDimensional ℝ E] in
theorem inKernel_add {u v : E} (hu : C.InKernel z u) (hv : C.InKernel z v) :
    C.InKernel z (u + v) :=
  ⟨C.tangent_add hu.1 hv.1, by simp [hu.2, hv.2]⟩

omit [FiniteDimensional ℝ E] in
theorem inKernel_sub {u v : E} (hu : C.InKernel z u) (hv : C.InKernel z v) :
    C.InKernel z (u - v) :=
  ⟨C.tangent_sub hu.1 hv.1, by simp [hu.2, hv.2]⟩

theorem curv_base (hz : z ∈ C.carrier) {v : E} (hv : C.Tangent z v) :
    C.curv z (C.base z) v = 0 := by
  rw [curv_apply]; exact (C.base_spec hz).2 v hv

theorem eq_zero_of_curv (hz : z ∈ C.carrier) {u : E} (hu : C.InKernel z u)
    (h : ∀ v, C.InKernel z v → C.curv z u v = 0) : u = 0 := by
  refine C.eq_zero z hz u hu.1 hu.2 fun v hv => ?_
  have h1 := h (v - C.form z v • C.base z) ⟨C.tangent_sub hv (C.tangent_smul _ (C.tangent_base hz)),
    by simp [(C.base_spec hz).1]⟩
  rw [map_sub, map_smul, C.curv_swap z u (C.base z), C.curv_base hz hu.1] at h1
  simpa [← curv_apply] using h1

/-- Two vectors of the kernel with non-zero pairing are coordinates on it. -/
theorem eq_smul_add_smul (hz : z ∈ C.carrier) {e₁ e₂ x : E} (h₁ : C.InKernel z e₁)
    (h₂ : C.InKernel z e₂) (hw : C.curv z e₁ e₂ ≠ 0) (hx : C.InKernel z x) :
    x = (C.curv z x e₂ / C.curv z e₁ e₂) • e₁ + (C.curv z e₁ x / C.curv z e₁ e₂) • e₂ := by
  set R : Submodule ℝ E := (fderiv ℝ C.proj z).range with hR
  have hmem : ∀ {v : E}, C.Tangent z v → v ∈ R := fun hv => ⟨_, hv⟩
  have hb := C.tangent_base hz
  let f : Fin 3 → R := ![⟨C.base z, hmem hb⟩, ⟨e₁, hmem h₁.1⟩, ⟨e₂, hmem h₂.1⟩]
  have hf : LinearIndependent ℝ f := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have e : g 0 • C.base z + g 1 • e₁ + g 2 • e₂ = 0 := by
      simpa [f, Fin.sum_univ_three] using congrArg Subtype.val hg
    have g0 : g 0 = 0 := by
      simpa [h₁.2, h₂.2, (C.base_spec hz).1] using congrArg (C.form z) e
    have g1 : g 1 = 0 := by
      have := congrArg (fun v => C.curv z v e₂) e
      simpa [g0, C.curv_self, hw] using this
    have g2 : g 2 = 0 := by
      have := congrArg (fun v => C.curv z e₁ v) e
      simpa [g0, C.curv_self, hw] using this
    intro i
    fin_cases i
    · exact g0
    · exact g1
    · exact g2
  have htop := hf.span_eq_top_of_card_eq_finrank
    (by rw [Fintype.card_fin]; exact (C.finrank_tangent z hz).symm)
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (htop ▸ Submodule.mem_top : (⟨x, hmem hx.1⟩ : R) ∈ Submodule.span ℝ (Set.range f))
  have e : g 0 • C.base z + g 1 • e₁ + g 2 • e₂ = x := by
    simpa [f, Fin.sum_univ_three] using congrArg Subtype.val hg
  have g0 : g 0 = 0 := by
    simpa [h₁.2, h₂.2, hx.2, (C.base_spec hz).1] using congrArg (C.form z) e
  rw [g0, zero_smul, zero_add] at e
  subst e
  simp [C.curv_self, hw]

theorem exists_curv_ne (hz : z ∈ C.carrier) {u : E} (hu : C.InKernel z u) (h0 : u ≠ 0) :
    ∃ v, C.InKernel z v ∧ C.curv z u v ≠ 0 := by
  by_contra h
  push Not at h
  exact h0 (C.eq_zero_of_curv hz hu h)

omit [FiniteDimensional ℝ E] in
theorem formDeriv_scaled_kernel {u v : E} (hu : C.form z u = 0) (hv : C.form z v = 0) :
    formDeriv (C.scaled G) z u v = Real.exp (G z) * C.curv z u v := by
  rw [C.formDeriv_scaled G.smooth, hu, hv, curv_apply]; ring

omit [FiniteDimensional ℝ E] in
theorem scaled_eq_zero_iff (G : E → ℝ) (v : E) : C.scaled G z v = 0 ↔ C.form z v = 0 := by
  simp [scaled, Real.exp_ne_zero]

theorem inKernel_flow (hz : z ∈ C.carrier) {v : E} (hv : C.InKernel z v) (t : ℝ) :
    C.InKernel (C.flow G t z) (C.flowDeriv G t z v) := by
  refine ⟨C.tangent_flow G hz hv.1 t, (C.scaled_eq_zero_iff G _).1 ?_⟩
  rw [C.scaled_flow G hz hv.1 t, C.scaled_eq_zero_iff]
  exact hv.2

theorem curv_flow (hz : z ∈ C.carrier) {u v : E} (hu : C.InKernel z u) (hv : C.InKernel z v)
    (t : ℝ) :
    Real.exp (G (C.flow G t z)) *
        C.curv (C.flow G t z) (C.flowDeriv G t z u) (C.flowDeriv G t z v) =
      Real.exp (G z) * C.curv z u v := by
  rw [← C.formDeriv_scaled_kernel G hu.2 hv.2, ← C.formDeriv_scaled_kernel G
    (C.inKernel_flow G hz hu t).2 (C.inKernel_flow G hz hv t).2]
  exact C.formDeriv_scaled_flow G hz hu.1 hv.1 t

theorem inKernel_return (hz : z ∈ C.carrier) (hp : C.flow G T z = z) {v : E}
    (hv : C.InKernel z v) : C.InKernel z (C.flowDeriv G T z v) := by
  simpa [hp] using C.inKernel_flow G hz hv T

theorem curv_return (hz : z ∈ C.carrier) (hp : C.flow G T z = z) {u v : E}
    (hu : C.InKernel z u) (hv : C.InKernel z v) :
    C.curv z (C.flowDeriv G T z u) (C.flowDeriv G T z v) = C.curv z u v := by
  have h := C.curv_flow G hz hu hv T
  rw [hp] at h
  exact mul_left_cancel₀ (Real.exp_ne_zero _) h

/-- If a multiple of a period has a degenerate linearised return map, then the linearised return
map of that period has an eigenvalue `±1` or an exceptional trace. -/
theorem eigen_or_trace (hz : z ∈ C.carrier) (hp : C.flow G T z = z) {v : E}
    (hv : C.InKernel z v) (hv0 : v ≠ 0) {k : ℕ} (hk : k ≠ 0)
    (hfix : (C.flowDeriv G T z ^ k) v = v) :
    (∃ w, C.InKernel z w ∧ w ≠ 0 ∧
        ∃ l : ℝ, (l = 1 ∨ l = -1) ∧ C.flowDeriv G T z w = l • w) ∨
      ((∀ w, C.InKernel z w → w ≠ 0 →
          ∀ l : ℝ, (l = 1 ∨ l = -1) → C.flowDeriv G T z w ≠ l • w) ∧
        ∃ t ∈ exceptionalTraces, ∀ x y, C.InKernel z x → C.InKernel z y →
          C.curv z (C.flowDeriv G T z x) y + C.curv z x (C.flowDeriv G T z y) =
            t * C.curv z x y) := by
  by_cases heig : ∃ w, C.InKernel z w ∧ w ≠ 0 ∧
      ∃ l : ℝ, (l = 1 ∨ l = -1) ∧ C.flowDeriv G T z w = l • w
  · exact Or.inl heig
  right
  push Not at heig
  refine ⟨heig, ?_⟩
  set A := C.flowDeriv G T z
  have hA : ∀ {x}, C.InKernel z x → C.InKernel z (A x) := fun hx => C.inKernel_return G hz hp hx
  obtain ⟨e, he, hw⟩ := C.exists_curv_ne hz hv hv0
  set w := C.curv z v e
  obtain ⟨t, ht⟩ : ∃ t, t = (C.curv z (A v) e + C.curv z v (A e)) / w := ⟨_, rfl⟩
  have htr : ∀ x y, C.InKernel z x → C.InKernel z y →
      C.curv z (A x) y + C.curv z x (A y) = t * C.curv z x y := by
    intro x y hx hy
    rw [C.eq_smul_add_smul hz hv he hw hx, C.eq_smul_add_smul hz hv he hw hy]
    generalize C.curv z x e / C.curv z v e = a
    generalize C.curv z v x / C.curv z v e = b
    generalize C.curv z y e / C.curv z v e = c
    generalize C.curv z v y / C.curv z v e = d
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, C.curv_self,
      C.curv_swap z e v, C.curv_swap z e (A v), C.curv_swap z e (A e), C.curv_swap z (A e) v,
      C.curv_swap z v (A v)]
    rw [ht]
    field_simp
    ring
  have hsq : ∀ {x}, C.InKernel z x → A (A x) = t • A x - x := by
    intro x hx
    refine sub_eq_zero.1 (C.eq_zero_of_curv hz (C.inKernel_sub (hA (hA hx))
      (C.inKernel_sub (C.inKernel_smul t (hA hx)) hx)) fun y hy => ?_)
    have h1 := htr y (A x) hy (hA hx)
    rw [C.curv_return G hz hp hy hx] at h1
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
    rw [C.curv_swap z (A (A x)) y, C.curv_swap z (A x) y, C.curv_swap z x y]
    linarith
  have hpow : ∀ n : ℕ, (A ^ n) v = (Chebyshev.S ℝ ((n : ℤ) - 1)).eval t • A v -
      (Chebyshev.S ℝ ((n : ℤ) - 2)).eval t • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_sub, map_smul, map_smul, hsq hv]
      have h := Chebyshev.S_eq ℝ (n : ℤ)
      rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) - 2 = (n : ℤ) - 1 by push_cast; ring, h]
      simp only [eval_sub, eval_mul, eval_X]
      module
  refine ⟨t, ?_, htr⟩
  set u := (Chebyshev.S ℝ ((k : ℤ) - 1)).eval t
  by_cases hu : u = 0
  · refine mem_iUnion.2 ⟨k - 1, ?_⟩
    show (Chebyshev.S ℝ ((k - 1 : ℕ) : ℤ)).eval t = 0
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hk)]
    exact_mod_cast hu
  exfalso
  set μ := ((Chebyshev.S ℝ ((k : ℤ) - 2)).eval t + 1) / u
  have hμ : A v = μ • v := by
    have h := hpow k
    rw [hfix] at h
    have e' : u • A v = ((Chebyshev.S ℝ ((k : ℤ) - 2)).eval t + 1) • v := by
      rw [add_smul, one_smul]; exact (sub_eq_iff_eq_add'.1 h.symm)
    rw [← inv_smul_smul₀ hu (A v), e', smul_smul, inv_mul_eq_div]
  have hμk : ∀ n : ℕ, (A ^ n) v = μ ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hμ, smul_smul, pow_succ]
  have hone : μ ^ k = 1 := by
    have h := hμk k
    rw [hfix] at h
    exact smul_left_injective ℝ hv0 (h.symm.trans (one_smul ℝ v).symm)
  rcases (pow_eq_one_iff_of_ne_zero hk).1 hone with h | ⟨h, -⟩
  · exact heig v hv hv0 μ (Or.inl h) hμ
  · exact heig v hv hv0 μ (Or.inr h) hμ

/-- The trace identity is carried along the orbit. -/
theorem trace_shift (hz : z ∈ C.carrier) (hp : C.flow G T z = z) {t : ℝ}
    (htr : ∀ x y, C.InKernel z x → C.InKernel z y →
      C.curv z (C.flowDeriv G T z x) y + C.curv z x (C.flowDeriv G T z y) = t * C.curv z x y)
    (s : ℝ) {x y : E} (hx : C.InKernel (C.flow G s z) x) (hy : C.InKernel (C.flow G s z) y) :
    C.curv (C.flow G s z) (C.flowDeriv G T (C.flow G s z) x) y +
        C.curv (C.flow G s z) x (C.flowDeriv G T (C.flow G s z) y) =
      t * C.curv (C.flow G s z) x y := by
  set z' := C.flow G s z
  have hz' : z' ∈ C.carrier := C.flow_mem G hz s
  have key : ∀ {x}, C.InKernel z' x → ∃ x₀, C.InKernel z x₀ ∧ C.flowDeriv G s z x₀ = x := by
    intro x hx
    refine ⟨C.flowDeriv G (-s) z' x, ?_, ?_⟩
    · simpa [z', C.flow_neg_flow] using C.inKernel_flow G hz' hx (-s)
    · have h := C.flowDeriv_neg_apply G (-s) z' x
      rwa [neg_neg, show C.flow G (-s) z' = z from C.flow_neg_flow G s z] at h
  obtain ⟨x₀, hx₀, rfl⟩ := key hx
  obtain ⟨y₀, hy₀, rfl⟩ := key hy
  have hcomm : ∀ u, C.flowDeriv G T z' (C.flowDeriv G s z u) =
      C.flowDeriv G s z (C.flowDeriv G T z u) := fun u => by
    rw [← ContinuousLinearMap.comp_apply, ← C.flowDeriv_add, add_comm T s, C.flowDeriv_add, hp]
    rfl
  have h1 := C.curv_flow G hz (C.inKernel_return G hz hp hx₀) hy₀ s
  have h2 := C.curv_flow G hz hx₀ (C.inKernel_return G hz hp hy₀) s
  have h3 := C.curv_flow G hz hx₀ hy₀ s
  refine mul_left_cancel₀ (Real.exp_ne_zero (G z')) ?_
  rw [hcomm, hcomm, mul_add, h1, h2, ← mul_add, htr x₀ y₀ hx₀ hy₀, mul_left_comm, ← h3,
    mul_left_comm]

end ContactModel

end GaugeAnalysis.ReebGeneric
