import Canon.Lemmas.GarsideBaxter.Borel.Finiteness
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Series of operators that are polynomial on every graded piece

Let the series `∑ X m z^m` of operators intertwine the pencils `A o + z^{s o} B o` with the pencils
`A' o + z^{s o} B' o`, `s o ≤ 1`, and send `x` to a polynomial. If the words in the pencils applied
to `x` span at every `z ≠ 0` and respect a grading with finite-dimensional pieces, every element
of a piece times a power of `z` is a combination with polynomial coefficients of these words, so
the series sends it to a polynomial.

## Main statements

* `GarsideBaxter.Transfer.exists_X_pow_smul_mem`: the power of `z`.
* `GarsideBaxter.Transfer.exists_eventually_zero_of_generates`.
-/

open Polynomial TensorProduct

namespace GarsideBaxter.Transfer

variable {T : Type*} [AddCommGroup T] [Module ℂ T]

/-- The value at `c` of a polynomial with coefficients in `T`. -/
noncomputable def polyEval (c : ℂ) : ℂ[X] ⊗[ℂ] T →ₗ[ℂ] T :=
  TensorProduct.lift ((LinearMap.lsmul ℂ T).comp (aeval c).toLinearMap)

/-- The value of a monomial. -/
@[simp]
theorem polyEval_tmul (c : ℂ) (p : ℂ[X]) (t : T) : polyEval c (p ⊗ₜ t) = p.eval c • t := by
  simp [polyEval, coe_aeval_eq_eval]

/-- Values are multiplicative in the scalar. -/
theorem polyEval_smul (c : ℂ) (p : ℂ[X]) (f : ℂ[X] ⊗[ℂ] T) :
    polyEval c (p • f) = p.eval c • polyEval c f := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul r t => rw [TensorProduct.smul_tmul', smul_eq_mul, polyEval_tmul, polyEval_tmul, eval_mul,
      mul_smul]
  | add f g hf hg => rw [smul_add, map_add, map_add, hf, hg, smul_add]

/-- An ideal with no zero off `0` contains a power of the variable. -/
theorem exists_X_pow_mem {J : Ideal ℂ[X]} (hJ : ∀ c : ℂ, c ≠ 0 → ∃ p ∈ J, p.eval c ≠ 0) :
    ∃ k : ℕ, (X : ℂ[X]) ^ k ∈ J := by
  obtain ⟨p, hp⟩ := (IsPrincipalIdealRing.principal J).principal
  have hdvd : ∀ r ∈ J, p ∣ r := fun r hr =>
    Ideal.mem_span_singleton.1 (by rw [hp] at hr; exact hr)
  have hp0 : p ≠ 0 := fun h => by
    obtain ⟨r, hr, hr1⟩ := hJ 1 one_ne_zero
    rw [h] at hdvd
    exact hr1 (by rw [zero_dvd_iff.1 (hdvd r hr), eval_zero])
  obtain ⟨r, hr, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  rw [map_zero, sub_zero] at hr hnd
  have hdeg : r.degree = 0 := by
    by_contra hd
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root r hd
    have hc0 : c ≠ 0 := fun h => hnd (X_dvd_iff.2 (by simpa [coeff_zero_eq_eval_zero, h] using hc))
    obtain ⟨s, hs, hs1⟩ := hJ c hc0
    obtain ⟨t, rfl⟩ := hdvd s hs
    exact hs1 (by rw [eval_mul, hr, eval_mul, hc, mul_zero, zero_mul])
  obtain ⟨a, ha⟩ := isUnit_iff_degree_eq_zero.2 hdeg
  refine ⟨p.rootMultiplicity 0, ?_⟩
  have hpJ : p ∈ J := by
    rw [hp]
    exact Submodule.mem_span_singleton_self p
  rw [show (X : ℂ[X]) ^ p.rootMultiplicity 0 = (↑a⁻¹ : ℂ[X]) * p by
    conv_rhs => rw [hr]
    rw [mul_left_comm, ← ha, Units.inv_mul, mul_one]]
  exact J.mul_mem_left _ hpJ

section words

variable {ι κ : Type*} {A B : ι → Module.End ℂ T} {s : ι → ℕ}

variable (A B s) in
/-- The pencil `A o + z^{s o} B o` on polynomials with coefficients in `T`. -/
noncomputable def polyPencil (o : ι) : Module.End ℂ[X] (ℂ[X] ⊗[ℂ] T) :=
  (A o).baseChange ℂ[X] + (X : ℂ[X]) ^ s o • (B o).baseChange ℂ[X]

/-- The value of a pencil. -/
theorem polyEval_polyPencil (c : ℂ) (o : ι) (f : ℂ[X] ⊗[ℂ] T) :
    polyEval c (polyPencil A B s o f) = (A o + c ^ s o • B o) (polyEval c f) := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul p t =>
    simp [polyPencil, polyEval_smul, smul_comm (eval c p)]
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

variable {U : κ → Submodule ℂ T} (hind : iSupIndep U) (σ : ι → κ → κ)
  (hA : ∀ o k, ∀ t ∈ U k, A o t ∈ U (σ o k) ∧ B o t ∈ U (σ o k))
  {x : T} {k₀ : κ} (hx : x ∈ U k₀)
  (hgen : ∀ c : ℂ, c ≠ 0 → Submodule.span ℂ (Set.range fun l : List ι =>
    (l.map fun o => A o + c ^ s o • B o).prod x) = ⊤)

include hind hA hx hgen

/-- **Up to a power of `z` every element of a graded piece is a combination with polynomial
coefficients of the words** applied to the generator. -/
theorem exists_X_pow_smul_mem {k : κ} [FiniteDimensional ℂ (U k)] {u : T} (hu : u ∈ U k) :
    ∃ n : ℕ, ((X : ℂ[X]) ^ n) • ((1 : ℂ[X]) ⊗ₜ[ℂ] u) ∈
      Submodule.span ℂ[X] (Set.range fun l : List ι =>
        (l.map (polyPencil A B s)).prod (1 ⊗ₜ x)) := by
  classical
  set w : List ι → ℂ[X] ⊗[ℂ] T := fun l => (l.map (polyPencil A B s)).prod (1 ⊗ₜ x)
  set M := Submodule.span ℂ[X] (Set.range w)
  let deg : List ι → κ := fun l => l.foldr σ k₀
  let G : κ → Submodule ℂ[X] (ℂ[X] ⊗[ℂ] T) := fun k => (U k).baseChange ℂ[X]
  have hwG : ∀ l, w l ∈ G (deg l) := fun l => by
    induction l with
    | nil => simpa [w, G, deg] using Submodule.tmul_mem_baseChange_of_mem (1 : ℂ[X]) hx
    | cons o l ih =>
      have hmap : G (deg l) ≤ (G (σ o (deg l))).comap (polyPencil A B s o) := by
        rw [show G (deg l) = _ from Submodule.baseChange_eq_span (A := ℂ[X]) (p := U (deg l)),
          Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        simp only [SetLike.mem_coe, Submodule.mem_comap, polyPencil, LinearMap.add_apply,
          LinearMap.smul_apply, TensorProduct.mk_apply, LinearMap.baseChange_tmul]
        exact add_mem (Submodule.tmul_mem_baseChange_of_mem 1 (hA o _ t ht).1)
          (Submodule.smul_mem _ _ (Submodule.tmul_mem_baseChange_of_mem 1 (hA o _ t ht).2))
      simpa [w, deg] using hmap ih
  have hval : ∀ (c : ℂ) l, polyEval c (w l) = (l.map fun o => A o + c ^ s o • B o).prod x :=
    fun c l => by
      induction l with
      | nil => simp [w]
      | cons o l ih =>
        simp only [w, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢
        rw [polyEval_polyPencil, ih]
  set d := Module.finrank ℂ (U k)
  set b := Module.finBasis ℂ (U k)
  set e : Fin d → ℂ[X] ⊗[ℂ] T := fun j => 1 ⊗ₜ (b j : T)
  have hGk : G k ≤ Submodule.span ℂ[X] (Set.range e) := by
    rw [show G k = _ from Submodule.baseChange_eq_span (A := ℂ[X]) (p := U k), Submodule.span_le]
    rintro _ ⟨t, ht, rfl⟩
    have hsum : (t : T) = ∑ j, b.repr ⟨t, ht⟩ j • (b j : T) :=
      (congrArg Subtype.val (b.sum_repr ⟨t, ht⟩)).symm.trans
        (by simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul])
    rw [SetLike.mem_coe, TensorProduct.mk_apply, hsum, TensorProduct.tmul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [TensorProduct.tmul_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  suffices hJ : ∀ c : ℂ, c ≠ 0 → ∃ p : ℂ[X], (∀ j, p • e j ∈ M) ∧ p.eval c ≠ 0 by
    set J : Ideal ℂ[X] := ⨅ j, M.comap (LinearMap.toSpanSingleton ℂ[X] _ (e j))
    obtain ⟨n, hn⟩ := exists_X_pow_mem (J := J) fun c hc => by
      obtain ⟨p, hp, hp'⟩ := hJ c hc
      exact ⟨p, Submodule.mem_iInf _ |>.2 hp, hp'⟩
    refine ⟨n, ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ[X]).1
      (hGk (Submodule.tmul_mem_baseChange_of_mem (1 : ℂ[X]) hu))
    rw [← ha, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_comm]
    exact Submodule.smul_mem _ _ ((Submodule.mem_iInf _).1 hn j)
  intro c hc
  -- lifts of the basis of the piece
  set F : κ → Submodule ℂ T := fun k' =>
    Submodule.span ℂ {t | ∃ l, deg l = k' ∧ t = polyEval c (w l)}
  have hGU : ∀ k', ∀ f ∈ G k', polyEval c f ∈ U k' := fun k' f hf => by
    rw [show G k' = (U k').baseChange ℂ[X] from rfl, Submodule.baseChange_eq_span] at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨t, ht, rfl⟩ := hf
      simpa using ht
    | zero => simp
    | add f g _ _ hf hg => rw [map_add]; exact add_mem hf hg
    | smul p f _ hf => rw [polyEval_smul]; exact Submodule.smul_mem _ _ hf
  have hFU : ∀ k', F k' ≤ U k' := fun k' => Submodule.span_le.2 <| by
    rintro _ ⟨l, rfl, rfl⟩
    exact hGU _ _ (hwG l)
  have hFtop : ⨆ k', F k' = ⊤ := top_unique <| (hgen c hc).ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨l, rfl⟩
    exact Submodule.mem_iSup_of_mem (deg l) (Submodule.subset_span ⟨l, rfl, (hval c l).symm⟩)
  have hlift : ∀ j, ∃ f ∈ M ⊓ G k, polyEval c f = (b j : T) := fun j => by
    suffices h : ∀ t ∈ F k, ∃ f ∈ M ⊓ G k, polyEval c f = t from
      h _ (Borel.le_of_iSupIndep_of_iSup_eq_top hind hFU hFtop k (b j).2)
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨l, rfl, rfl⟩ := ht
      exact ⟨w l, ⟨Submodule.subset_span ⟨l, rfl⟩, hwG l⟩, rfl⟩
    | zero => exact ⟨0, zero_mem _, map_zero _⟩
    | add t t' _ _ ht ht' =>
      obtain ⟨f, hf, rfl⟩ := ht
      obtain ⟨f', hf', rfl⟩ := ht'
      exact ⟨f + f', add_mem hf hf', map_add _ f f'⟩
    | smul r t _ ht =>
      obtain ⟨f, hf, rfl⟩ := ht
      exact ⟨C r • f, Submodule.smul_mem _ _ hf, by rw [polyEval_smul, eval_C]⟩
  choose f hf hfc using hlift
  choose P hP using fun j =>
    (Submodule.mem_span_range_iff_exists_fun ℂ[X]).1 (hGk (hf j).2)
  set Q : Matrix (Fin d) (Fin d) ℂ[X] := Matrix.of P
  have hQc : Q.map (evalRingHom c) = 1 := by
    ext j i
    have h1 : ∑ i, (P j i).eval c • b i = b j := Subtype.ext <| by
      rw [← hfc j, ← hP j, map_sum]
      simp [e, polyEval_smul]
    have h2 := congrArg (fun t => b.repr t i) h1
    simpa [Q, Matrix.one_apply, Finsupp.single_apply] using h2
  refine ⟨Q.det, fun i => ?_, ?_⟩
  · have hdet : Q.det • e i = ∑ j, Q.adjugate i j • f j := by
      calc Q.det • e i = ∑ l, ((Q.adjugate * Q) i l) • e l := by
            simp [Matrix.adjugate_mul, Matrix.one_apply, ite_smul]
        _ = ∑ j, Q.adjugate i j • f j := by
            simp only [Matrix.mul_apply, Finset.sum_smul, ← hP, Finset.smul_sum, smul_smul, Q,
              Matrix.of_apply]
            exact Finset.sum_comm
    rw [hdet]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hf j).1
  · rw [← coe_evalRingHom, RingHom.map_det, RingHom.mapMatrix_apply, hQc, Matrix.det_one]
    exact one_ne_zero

omit hind hA hx hgen

/-- The series `∑ Y a z^a` applied to a polynomial with coefficients in `T`. -/
noncomputable def seriesApply (Y : ℕ → Module.End ℂ T) : ℂ[X] ⊗[ℂ] T →ₗ[ℂ] ℕ → T :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun p t m => ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, p.coeff a.2 • Y a.1 t)
    (fun p p' t => funext fun m => by simp [add_smul, Finset.sum_add_distrib])
    (fun r p t => funext fun m => by simp [mul_smul, Finset.smul_sum])
    (fun p t t' => funext fun m => by simp [smul_add, Finset.sum_add_distrib])
    (fun r p t => funext fun m => by simp [Finset.smul_sum, smul_comm r])

/-- The value of the series on a monomial. -/
theorem seriesApply_tmul (Y : ℕ → Module.End ℂ T) (p : ℂ[X]) (t : T) (m : ℕ) :
    seriesApply Y (p ⊗ₜ t) m =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m, p.coeff a.2 • Y a.1 t := rfl

/-- Multiplication by the variable delays by one. -/
theorem seriesApply_X_smul (Y : ℕ → Module.End ℂ T) (f : ℂ[X] ⊗[ℂ] T) (m : ℕ) :
    seriesApply Y ((X : ℂ[X]) • f) (m + 1) = seriesApply Y f m := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul p t =>
    rw [TensorProduct.smul_tmul', seriesApply_tmul, seriesApply_tmul,
      Finset.Nat.sum_antidiagonal_succ']
    simp [coeff_X_mul]
  | add f g hf hg => rw [smul_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hf, hg]

/-- The constant term after multiplication by the variable. -/
theorem seriesApply_X_smul_zero (Y : ℕ → Module.End ℂ T) (f : ℂ[X] ⊗[ℂ] T) :
    seriesApply Y ((X : ℂ[X]) • f) 0 = 0 := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul p t => rw [TensorProduct.smul_tmul', seriesApply_tmul]; simp
  | add f g hf hg => rw [smul_add, map_add, Pi.add_apply, hf, hg, add_zero]

variable {A' B' : ι → Module.End ℂ T} {Y : ℕ → Module.End ℂ T}
  (h₀ : ∀ o, s o = 0 → ∀ m, Y m * A o + Y m * B o = A' o * Y m + B' o * Y m)
  (h₁ : ∀ o, s o ≠ 0 → s o = 1 ∧ Y 0 * A o = A' o * Y 0 ∧
    ∀ m, Y (m + 1) * A o + Y m * B o = A' o * Y (m + 1) + B' o * Y m)

include h₀ h₁

/-- The series carries a pencil to the other pencil. -/
theorem seriesApply_polyPencil (o : ι) (f : ℂ[X] ⊗[ℂ] T) (m : ℕ) :
    seriesApply Y (polyPencil A B s o f) m = A' o (seriesApply Y f m) +
      if s o ≤ m then B' o (seriesApply Y f (m - s o)) else 0 := by
  induction f using TensorProduct.induction_on with
  | zero => simp
  | tmul p t =>
    rw [polyPencil, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
      LinearMap.baseChange_tmul, map_add, Pi.add_apply]
    by_cases hs : s o = 0
    · rw [hs, pow_zero, one_smul, if_pos m.zero_le, Nat.sub_zero]
      simp only [seriesApply_tmul, map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add]
      refine Finset.sum_congr rfl fun a _ => congrArg _ ?_
      simpa using LinearMap.congr_fun (h₀ o hs a.1) t
    · obtain ⟨hs1, hz, hsucc⟩ := h₁ o hs
      rw [hs1, pow_one]
      rcases m with _ | m
      · rw [seriesApply_X_smul_zero, if_neg (by omega), add_zero, add_zero]
        simp only [seriesApply_tmul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_smul]
        exact congrArg _ (by simpa using LinearMap.congr_fun hz t)
      · rw [seriesApply_X_smul, if_pos (by omega), Nat.add_sub_cancel]
        simp only [seriesApply_tmul, Finset.Nat.sum_antidiagonal_succ, map_add, map_sum, map_smul,
          add_assoc, ← Finset.sum_add_distrib, ← smul_add]
        refine congrArg₂ (· + ·) (congrArg _ (by simpa using LinearMap.congr_fun hz t))
          (Finset.sum_congr rfl fun a _ => congrArg _ ?_)
        simpa using LinearMap.congr_fun (hsucc a.1) t
  | add f g hf hg =>
    simp only [map_add, Pi.add_apply, hf, hg]
    split_ifs <;> abel

include hind hA hx hgen

/-- **Every element of a graded piece goes to a polynomial** when the generator does. -/
theorem exists_eventually_zero_of_generates (hY : ∀ m, 0 < m → Y m x = 0) {k : κ}
    [FiniteDimensional ℂ (U k)] {u : T} (hu : u ∈ U k) : ∃ N, ∀ m, N < m → Y m u = 0 := by
  obtain ⟨n, hn⟩ := exists_X_pow_smul_mem hind σ hA hx hgen hu
  have hwords : ∀ l : List ι, ∃ N, ∀ m, N < m →
      seriesApply Y ((l.map (polyPencil A B s)).prod (1 ⊗ₜ x)) m = 0 := fun l => by
    induction l with
    | nil =>
      refine ⟨0, fun m hm => ?_⟩
      simp only [List.map_nil, List.prod_nil, Module.End.one_apply, seriesApply_tmul]
      refine Finset.sum_eq_zero fun a ha => ?_
      rcases Nat.eq_zero_or_pos a.2 with h | h
      · rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
        rw [hY a.1 (by omega), smul_zero]
      · rw [coeff_one, if_neg h.ne', zero_smul]
    | cons o l ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N + s o, fun m hm => ?_⟩
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
        seriesApply_polyPencil h₀ h₁, hN m (by omega), map_zero, zero_add, if_pos (by omega),
        hN _ (by omega), map_zero]
  have hall : ∀ f ∈ Submodule.span ℂ[X] (Set.range fun l : List ι =>
      (l.map (polyPencil A B s)).prod (1 ⊗ₜ[ℂ] x)),
        ∃ N, ∀ m, N < m → seriesApply Y f m = 0 := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨l, rfl⟩ := hf
      exact hwords l
    | zero => exact ⟨0, fun m _ => by simp⟩
    | add f g _ _ hf hg =>
      obtain ⟨N, hN⟩ := hf
      obtain ⟨N', hN'⟩ := hg
      exact ⟨N + N', fun m hm => by
        rw [map_add, Pi.add_apply, hN m (by omega), hN' m (by omega), add_zero]⟩
    | smul p f _ hf =>
      induction p using Polynomial.induction_on with
      | C r =>
        obtain ⟨N, hN⟩ := hf
        exact ⟨N, fun m hm => by
          rw [← algebraMap_eq, algebraMap_smul, map_smul, Pi.smul_apply, hN m hm, smul_zero]⟩
      | add p p' hp hp' =>
        obtain ⟨N, hN⟩ := hp
        obtain ⟨N', hN'⟩ := hp'
        exact ⟨N + N', fun m hm => by
          rw [add_smul, map_add, Pi.add_apply, hN m (by omega), hN' m (by omega), add_zero]⟩
      | monomial j r hj =>
        obtain ⟨N, hN⟩ := hj
        refine ⟨N + 1, fun m hm => ?_⟩
        obtain ⟨m, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [pow_succ, ← mul_assoc, mul_comm, mul_smul, seriesApply_X_smul, hN m (by omega)]
  obtain ⟨N, hN⟩ := hall _ hn
  refine ⟨N, fun m hm => ?_⟩
  have h := hN (m + n) (by omega)
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, seriesApply_tmul,
    Finset.sum_eq_single (m, n) (fun a ha hne => ?_) (fun hne => absurd (by simp) hne)] at h
  · simpa using h
  · rw [Finset.HasAntidiagonal.mem_antidiagonal] at ha
    rw [coeff_X_pow, if_neg (fun h2 => hne (Prod.ext (by omega) h2)), zero_smul]

end words

end GarsideBaxter.Transfer
