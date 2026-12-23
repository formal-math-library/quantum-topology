/-
Two affine charts of a complex variety.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ZariskiDensity
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.RegularChart

/-!
# Two affine charts of a complex variety

## Main results

* `FurtherNotions.IsRegularChart.exists_fraction`: a function that is regular at a point is, in every
  chart around it, a quotient of polynomials whose denominator vanishes outside of a given Zariski
  open set around the point.
* `FurtherNotions.IsRegularChart.isAlgebraicSet_diagonal`: a Hausdorff variety is separated.
-/

open MvPolynomial Set Topology

namespace FurtherNotions.IsRegularChart

variable {M : Type} [TopologicalSpace M] {R : (M → ℂ) → M → Prop} {U U' : Set M} {n n' : ℕ}
  {f : M → Fin n → ℂ} {f' : M → Fin n' → ℂ} (h : IsRegularChart R U f)

include h

/-- The polynomials in the coordinates of a chart are regular. -/
theorem isRegularAt_eval {x : M} (hx : x ∈ U) (P : MvPolynomial (Fin n) ℂ) :
    R (fun y => eval (f y) P) x :=
  (h.2.2.2 x hx _).2 ⟨P, 1, by simp, fun y _ => by simp⟩

/-- The sets that contain a chart around a point are Zariski open around the point. -/
theorem isRegularAt_indicator {x : M} (hx : x ∈ U) {O : Set M} (hO : U ⊆ O) :
    R (O.indicator 1) x :=
  (h.2.2.2 x hx _).2 ⟨1, 1, by simp, fun y hy => by simp [hO hy]⟩

/-- A function that is regular at a point is a quotient of polynomials in the coordinates.  The
denominator vanishes outside of a Zariski open set around the point. -/
theorem exists_fraction {x : M} (hx : x ∈ U) {z : M → ℂ} (hz : R z x) {O : Set M} (hxO : x ∈ O)
    (hO : R (O.indicator 1) x) : ∃ P Q : MvPolynomial (Fin n) ℂ, eval (f x) Q ≠ 0 ∧
      ∀ y ∈ U, eval (f y) Q * z y = eval (f y) P ∧ (y ∉ O → eval (f y) Q = 0) := by
  obtain ⟨P, Q, hQ, hP⟩ := (h.2.2.2 x hx z).1 hz
  obtain ⟨P', Q', hQ', hP'⟩ := (h.2.2.2 x hx _).1 hO
  refine ⟨P' * P, P' * Q, ?_, fun y hy => ⟨?_, fun hyO => ?_⟩⟩
  · rw [map_mul, ← hP' x hx, indicator_of_mem hxO, Pi.one_apply, mul_one]
    exact mul_ne_zero hQ' hQ
  · rw [map_mul, map_mul, mul_assoc, hP y hy]
  · rw [map_mul, ← hP' y hy, indicator_of_notMem hyO, mul_zero, zero_mul]

/-- **A Hausdorff variety is separated**: a polynomial in the coordinates of two charts vanishes on
the diagonal and not at a pair of different points. -/
theorem exists_eval_ne_zero [T2Space M] (h' : IsRegularChart R U' f') {p q : M} (hp : p ∈ U)
    (hq : q ∈ U') (hpq : p ≠ q) : ∃ P : MvPolynomial (Fin n ⊕ Fin n') ℂ,
      eval (Sum.elim (f p) (f' q)) P ≠ 0 ∧ ∀ y ∈ U ∩ U', eval (Sum.elim (f y) (f' y)) P = 0 := by
  by_contra! hP
  let G := (fun y => Sum.elim (f y) (f' y)) '' (U ∩ U')
  -- the diagonal is a difference of two algebraic sets
  have hG : {v | (∀ P ∈ {P | ∀ v ∈ G, eval v P = 0}, eval v P = 0) ∧
      ∃ P ∈ rename Sum.inl '' {P | ∀ y ∈ U, y ∉ U' → eval (f y) P = 0}, eval v P ≠ 0} ⊆ G := by
    rintro v ⟨hv, _, ⟨P, hPU, rfl⟩, hvP⟩
    obtain ⟨S, hS⟩ := h.2.2.1
    obtain ⟨x, hx, hxv⟩ : v ∘ Sum.inl ∈ f '' U := hS ▸ fun Q hQ => by
      rw [← eval_rename]
      refine hv _ ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [eval_rename, Sum.elim_comp_inl]
      exact (hS ▸ mem_image_of_mem f hy.1) Q hQ
    have hx' : x ∈ U' := by_contra fun hx' => hvP (by rw [eval_rename, ← hxv, hPU x hx hx'])
    refine ⟨x, ⟨hx, hx'⟩, funext (Sum.rec (congrFun hxv) fun i => ?_)⟩
    obtain ⟨P, Q, hQ, hPQ⟩ := h.exists_fraction hx (h'.isRegularAt_eval hx' (X i)) hx'
      (h'.isRegularAt_indicator hx' subset_rfl)
    have := hv (rename Sum.inl Q * X (Sum.inr i) - rename Sum.inl P) (by
      rintro _ ⟨y, hy, rfl⟩
      simpa [eval_rename, sub_eq_zero] using (hPQ y hy.1).1)
    rw [map_sub, map_mul, eval_rename, eval_rename, eval_X, ← hxv, ← (hPQ x hx).1, eval_X,
      sub_eq_zero] at this
    exact (mul_left_cancel₀ hQ this).symm
  have hmem : Sum.elim (f p) (f' q) ∈ closure G := by
    refine closure_mono hG (FurtherTheory.mem_closure_of_forall_eval_eq_zero fun P hP' => ?_)
    by_contra h0
    obtain ⟨y, hy, hyP⟩ := hP P h0
    obtain ⟨_, Q, hQ, hQU⟩ := h.exists_fraction hy.1 (h.isRegularAt_eval hy.1 0) hy.2
      (h'.isRegularAt_indicator hy.2 subset_rfl)
    exact hyP (hP' _ (fun S hS => hS _ ⟨y, hy, rfl⟩)
      ⟨_, ⟨Q, fun x hx => (hQU x hx).2, rfl⟩, by rwa [eval_rename, Sum.elim_comp_inl]⟩)
  obtain ⟨A, B, hA, hB, hpA, hqB, hAB⟩ := t2_separation hpq
  obtain ⟨A', hA', hAf⟩ := h.2.1.isOpen_iff.1 (hA.preimage continuous_subtype_val)
  obtain ⟨B', hB', hBf⟩ := h'.2.1.isOpen_iff.1 (hB.preimage continuous_subtype_val)
  obtain ⟨_, ⟨hvA, hvB⟩, y, hy, rfl⟩ := mem_closure_iff.1 hmem
    {v | v ∘ Sum.inl ∈ A' ∧ v ∘ Sum.inr ∈ B'}
    ((hA'.preimage (by fun_prop)).inter (hB'.preimage (by fun_prop)))
    ⟨(Set.ext_iff.1 hAf ⟨p, hp⟩).2 hpA, (Set.ext_iff.1 hBf ⟨q, hq⟩).2 hqB⟩
  exact hAB.le_bot ⟨(Set.ext_iff.1 hAf ⟨y, hy.1⟩).1 hvA, (Set.ext_iff.1 hBf ⟨y, hy.2⟩).1 hvB⟩

/-- **The diagonal is algebraic** in the product of two charts of a Hausdorff variety. -/
theorem isAlgebraicSet_diagonal [T2Space M] (h' : IsRegularChart R U' f') :
    AffineVariety.IsAlgebraicSet ((fun x => Sum.elim (f x) (f' x)) '' (U ∩ U')) := by
  refine isAlgebraicSet_of_separating fun v hv => ?_
  by_cases hp : v ∘ Sum.inl ∈ f '' U
  · by_cases hq : v ∘ Sum.inr ∈ f' '' U'
    · obtain ⟨p, hp, hpv⟩ := hp
      obtain ⟨q, hq, hqv⟩ := hq
      have hpq : p ≠ q := by
        rintro rfl
        exact hv ⟨p, ⟨hp, hq⟩, (congrArg₂ Sum.elim hpv hqv).trans (Sum.elim_comp_inl_inr v)⟩
      obtain ⟨P, hP, hPU⟩ := h.exists_eval_ne_zero h' hp hq hpq
      refine ⟨P, by rwa [hpv, hqv, Sum.elim_comp_inl_inr] at hP, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact hPU y hy
    · obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem h'.2.2.1 hq
      refine ⟨rename Sum.inr P, by rwa [eval_rename], ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [eval_rename, Sum.elim_comp_inr]
      exact hPU _ ⟨y, hy.2, rfl⟩
  · obtain ⟨P, hP, hPU⟩ := exists_eval_ne_zero_of_notMem h.2.2.1 hp
    refine ⟨rename Sum.inl P, by rwa [eval_rename], ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [eval_rename, Sum.elim_comp_inl]
    exact hPU _ ⟨y, hy.1, rfl⟩

end FurtherNotions.IsRegularChart
