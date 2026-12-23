import Canon.Lemmas.Subfactor.Intermediate.Expectation
import Canon.Lemmas.Subfactor.TraceExpectationChoice
import Canon.Published.Subfactor.TraceBasis

/-!
# Pimsner–Popa bases of the algebras between two levels of a Jones tower

`Published.Subfactor.IsTraceBasis tr S R E b` says that one family `b` is a Pimsner–Popa basis of an
algebra `R` over a smaller algebra `S`: every `x` in `R` is `∑ i, b i * E (star (b i) * x)`.
`Subfactor.Intermediate.IsBasis T tr k Q a b` says that two families `a`, `b` form a basis over
`T k` of an algebra `Q` between the levels `T k` and `T (k + 1)` of a Jones tower: every `x` in `Q`
is `∑ i, a i * E (b i * x)`. So the Pimsner–Popa bases of `Q` over `T k` are the pairs of a family
and its adjoints, and there are other pairs.

## Main results

* `Published.Links.TraceBasis.isBasis_star_iff_isTraceBasis`: in a Jones tower a family and its
  adjoints form a basis exactly when the family is a Pimsner–Popa basis.
* `Published.Links.TraceBasis.isTraceBasis_iff`: the same for any description of the conditional
  expectation.
* `Published.Links.TraceBasis.exists_isBasis_ne_star`: an algebra with a basis has one that is not
  formed by a family and its adjoints.
-/

open Subfactor Subfactor.Tower

namespace Published.Links.TraceBasis

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : StarSubalgebra ℂ B} {k n : ℕ}
  {ι : Type*} [Fintype ι] {b : ι → B}

/-- In a Jones tower `Subfactor.Tower.cexp` is, on every algebra `Q` between `T k` and `T (k + 1)`,
the conditional expectation onto `T k` that preserves the trace. -/
theorem isTraceExpectation_cexp_of_le (hT : IsAlgebraicJonesTower T e tr) (hk : T k ≤ Q)
    (hQ : Q ≤ T (k + 1)) : IsTraceExpectation tr (T k) Q (cexp T tr k) :=
  have h := isTraceExpectation_cexp hT k
  ⟨hk, fun x hx => h.apply_mem x (hQ hx), fun a ha b hb => h.tr_mul_comm a (hQ ha) b (hQ hb),
    fun y hy => h.tr_star_mul_self_pos y (hQ hy)⟩

/-- **Bases of an intermediate algebra.** In a Jones tower, a finite family `b` and its adjoints
form a basis of a star-algebra `Q` over the level `T k` in the sense of
`Subfactor.Intermediate.IsBasis` exactly when `Q` is contained in `T (k + 1)` and `b` is a basis of
`Q` over `T k` in the sense of `Published.Subfactor.IsTraceBasis`, for the conditional expectation
onto `T k`. The family has any finite index type `ι`; the bijection `σ` counts it, as the first
notion asks for families on `Fin n`. -/
theorem isBasis_star_iff_isTraceBasis (hT : IsAlgebraicJonesTower T e tr) (σ : Fin n ≃ ι) :
    Intermediate.IsBasis T tr k Q (fun i => b (σ i)) (fun i => star (b (σ i))) ↔
      Q ≤ T (k + 1) ∧ Published.Subfactor.IsTraceBasis tr (T k) Q (cexp T tr k) b := by
  have hsum (x : B) : ∑ i, b (σ i) * cexp T tr k (star (b (σ i)) * x) =
      ∑ i, b i * cexp T tr k (star (b i) * x) :=
    σ.sum_comp fun i => b i * cexp T tr k (star (b i) * x)
  constructor
  · intro h
    exact ⟨h.le_right, isTraceExpectation_cexp_of_le hT h.le_left h.le_right,
      σ.forall_congr_right.1 h.left_mem, fun x hx => (hsum x).symm.trans (h.expand x hx)⟩
  · rintro ⟨hQ, h⟩
    exact ⟨h.isTraceExpectation.le, hQ, fun i => h.mem (σ i), fun i => star_mem (h.mem (σ i)),
      fun x hx => (hsum x).trans (h.sum_mul_apply x hx)⟩

/-- Let `Q` be contained in the level `T (k + 1)` of a Jones tower. For every map `E`, a finite
family is a basis of `Q` over `T k` in the sense of `Published.Subfactor.IsTraceBasis` exactly when
`E` is the conditional expectation of `Q` onto `T k` that preserves the trace and the family and its
adjoints form a basis in the sense of `Subfactor.Intermediate.IsBasis`. -/
theorem isTraceBasis_iff (hT : IsAlgebraicJonesTower T e tr) (hQ : Q ≤ T (k + 1)) {E : B → B}
    (σ : Fin n ≃ ι) :
    Published.Subfactor.IsTraceBasis tr (T k) Q E b ↔
      IsTraceExpectation tr (T k) Q E ∧
        Intermediate.IsBasis T tr k Q (fun i => b (σ i)) (fun i => star (b (σ i))) := by
  rw [isBasis_star_iff_isTraceBasis hT σ]
  have key (hE : IsTraceExpectation tr (T k) Q E) (hb : ∀ i, b i ∈ Q) {x : B} (hx : x ∈ Q) :
      ∑ i, b i * E (star (b i) * x) = ∑ i, b i * cexp T tr k (star (b i) * x) :=
    Finset.sum_congr rfl fun i _ => by
      have hm := mul_mem (star_mem (hb i)) hx
      have hc := (isTraceExpectation_cexp_of_le hT hE.le hQ).apply_mem _ hm
      rw [hE.apply_eq_of_forall_tr_mul hm hc.1 hc.2]
  constructor
  · intro h
    exact ⟨h.isTraceExpectation, hQ,
      isTraceExpectation_cexp_of_le hT h.isTraceExpectation.le hQ, h.mem,
      fun x hx => (key h.isTraceExpectation h.mem hx).symm.trans (h.sum_mul_apply x hx)⟩
  · rintro ⟨hE, -, h⟩
    exact ⟨hE, h.mem, fun x hx => (key hE h.mem hx).trans (h.sum_mul_apply x hx)⟩

/-- If an algebra `Q` between two levels of a Jones tower has a basis in the sense of
`Subfactor.Intermediate.IsBasis`, it has one that is not formed by a family and its adjoints. -/
theorem exists_isBasis_ne_star (hT : IsAlgebraicJonesTower T e tr) {a b : Fin n → B}
    (h : Intermediate.IsBasis T tr k Q a b) :
    ∃ a' b' : Fin n → B, Intermediate.IsBasis T tr k Q a' b' ∧ b' ≠ fun i => star (a' i) := by
  by_cases hab : b = fun i => star (a i)
  · have hQ : ∀ i, b i ∈ T (k + 1) := fun i => h.le_right (h.right_mem i)
    refine ⟨fun i => (2 : ℂ) • a i, fun i => (2 : ℂ)⁻¹ • b i, ⟨h.le_left, h.le_right,
      fun i => Q.smul_mem (h.left_mem i) _, fun i => Q.smul_mem (h.right_mem i) _,
      fun x hx => ?_⟩, fun h1 => ?_⟩
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans (h.expand x hx)
      rw [smul_mul_assoc _ (b i) x, cexp_smul hT _ (mul_mem (hQ i) (h.le_right hx)),
        smul_mul_smul_comm, mul_inv_cancel₀ two_ne_zero, one_smul]
    · have h2 : ∀ i, b i = 0 := fun i => by
        have h3 : (2 : ℂ)⁻¹ • b i = star ((2 : ℂ) • a i) := congrFun h1 i
        rw [star_smul, ← congrFun hab i, ← sub_eq_zero, ← sub_smul] at h3
        refine (smul_eq_zero.1 h3).resolve_left ?_
        norm_num
      have h4 : (1 : B) = 0 := by
        rw [← h.expand 1 (one_mem Q)]
        refine Finset.sum_eq_zero fun i _ => ?_
        have h5 : a i = 0 := by rw [← star_star (a i), ← congrFun hab i, h2 i, star_zero]
        rw [h5, zero_mul]
      have h5 := congrArg tr h4
      rw [hT.tr_one, map_zero] at h5
      exact one_ne_zero h5
  · exact ⟨a, b, h, hab⟩

end Published.Links.TraceBasis
