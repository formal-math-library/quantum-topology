/-
Rational functions with given zeros and poles.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FibreLimit
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.RationalMap

/-!
# Rational functions with given zeros and poles

A rational function of degree `d` is determined by its `d` poles, its `d` zeros and a point where it
has the value `1`.  These are the first `2 d + 1` marked points of a sphere that is marked by the
fibres over `∞`, `0` and `1`.  All fibres with `d` points depend on them holomorphically.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.place`: the numbers of the marked points in the fibres.
* `GromovWitten.FixedMaps.StableMap.markedMap`: the rational function.

## Main results

* `GromovWitten.FixedMaps.StableMap.IsFibreMap.apply_eq_markedMap`: every map of the sphere with
  marked fibres over `∞`, `0` and `1` is a rational function.
* `GromovWitten.FixedMaps.StableMap.exists_differentiableAt_marks`: the other fibres.
-/

open Function Set Filter Topology StableMappingClass.Moduli OnePoint Polynomial
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.StableMap

variable {d : ℕ}

/-- The number of the point `j` of the fibre over the point `q i`. -/
abbrev place (i : Fin 3) (j : Fin d) : Fin (0 + 3 * d) :=
  Fin.natAdd 0 (finProdFinEquiv (i, j))

/-- Every marked point belongs to a fibre. -/
theorem exists_place_eq (k : Fin (0 + 3 * d)) : ∃ i j, place i j = k := by
  obtain ⟨⟨i, j⟩, h⟩ := finProdFinEquiv.surjective (k.cast (Nat.zero_add _))
  exact ⟨i, j, by rw [place, h]; ext; simp⟩

theorem place_injective {i i' : Fin 3} {j j' : Fin d} (h : place i j = place i' j') :
    i = i' ∧ j = j' := by
  simpa using finProdFinEquiv.injective (Fin.natAdd_injective _ _ h)

/-- The first `2 d + 1` marked points are two fibres and a point of the third. -/
theorem place_lt_iff {i : Fin 3} {j : Fin d} :
    (place i j : ℕ) < 2 * d + 1 ↔ i ≠ 2 ∨ (j : ℕ) = 0 := by
  have := j.2
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  all_goals simp; try omega

variable {hd : 0 < d} {s t : Fin (0 + 3 * d) → ℂ}

/-- The polynomial whose zeros are the points of the fibre `i`, with a factor for which it does not
change at the first point of the third fibre when `i` and `k` are exchanged. -/
def fibrePolynomial (hd : 0 < d) (s : Fin (0 + 3 * d) → ℂ) (i k : Fin 3) : ℂ[X] :=
  C (∏ j, (s (place 2 ⟨0, hd⟩) - s (place k j))) * Lagrange.nodal Finset.univ fun j => s (place i j)

theorem eval_fibrePolynomial (i k : Fin 3) (z : ℂ) : (fibrePolynomial hd s i k).eval z =
    (∏ j, (s (place 2 ⟨0, hd⟩) - s (place k j))) * ∏ j, (z - s (place i j)) := by
  rw [fibrePolynomial, eval_C_mul, Lagrange.eval_nodal]

/-- **The rational function with given zeros and poles**: the first fibre lies over `∞`, the second
one over `0` and the first point of the third one over `1`. -/
def markedMap (hd : 0 < d) (s : Fin (0 + 3 * d) → ℂ) : OnePoint ℂ → OnePoint ℂ :=
  rationalMap d (fibrePolynomial hd s 1 0) (fibrePolynomial hd s 0 1)

/-- Different points give a fraction. -/
theorem isFraction_markedMap (hs : Injective s) :
    IsFraction d (fibrePolynomial hd s 1 0) (fibrePolynomial hd s 0 1) := by
  have hne {i k : Fin 3} (hik : i ≠ k) (j l : Fin d) : s (place i j) ≠ s (place k l) :=
    fun h => hik (place_injective (hs h)).1
  have h0 {k : Fin 3} (hk : 2 ≠ k) : ∏ j, (s (place 2 ⟨0, hd⟩) - s (place k j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => sub_ne_zero.2 (hne hk _ _)
  refine ⟨(natDegree_C_mul_le _ _).trans (by simp), (natDegree_C_mul_le _ _).trans (by simp),
    fun z => ?_, Or.inl ?_⟩
  · rw [← not_and_or, eval_fibrePolynomial, eval_fibrePolynomial, mul_eq_zero, mul_eq_zero,
      or_iff_right (h0 (by decide)), or_iff_right (h0 (by decide)), Finset.prod_eq_zero_iff,
      Finset.prod_eq_zero_iff]
    rintro ⟨⟨j, -, hj⟩, l, -, hl⟩
    exact hne (by decide : (1 : Fin 3) ≠ 0) j l ((sub_eq_zero.1 hj).symm.trans (sub_eq_zero.1 hl))
  · rw [fibrePolynomial, coeff_C_mul, coeff_nodal, mul_one]
    exact h0 (by decide)

/-- The values at the given points. -/
theorem markedMap_apply (hs : Injective s) {i : Fin 3} {j : Fin d}
    (hij : (place i j : ℕ) < 2 * d + 1) : markedMap hd s (s (place i j)) = standardTriple i := by
  have h := (isFraction_markedMap (hd := hd) hs).eval_ne_zero (s (place i j))
  have h0 (i k : Fin 3) (j : Fin d) : (fibrePolynomial hd s i k).eval (s (place i j)) = 0 := by
    rw [eval_fibrePolynomial]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _))
  rw [markedMap, rationalMap_coe]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · rw [h0 0 1]
    exact if_pos rfl
  · rw [h0 1 0, ratio_of_ne (h.resolve_left (not_not.2 (h0 1 0 j))), zero_div]
    rfl
  · obtain rfl : j = ⟨0, hd⟩ := Fin.ext ((place_lt_iff.1 hij).resolve_left (not_not.2 rfl))
    have h1 : (fibrePolynomial hd s 1 0).eval (s (place 2 ⟨0, hd⟩)) =
        (fibrePolynomial hd s 0 1).eval (s (place 2 ⟨0, hd⟩)) := by
      rw [eval_fibrePolynomial, eval_fibrePolynomial, mul_comm]
    rw [h1, or_self] at h
    rw [h1, ratio_of_ne h, div_self h]
    rfl

theorem finite_ncard_markedMap (hs : Injective s) :
    {q | (markedMap hd s ⁻¹' {q}).ncard ≠ d}.Finite :=
  (isFraction_markedMap hs).finite_ncard_ne hd (t := fun j => s (place 0 j))
    (fun j k hjk => (place_injective (hs hjk)).2)
    fun j => markedMap_apply hs (place_lt_iff.2 (.inl (by decide)))

/-- The fibre over `∞`. -/
theorem markedMap_eq_infty_iff (hs : Injective s) {x : OnePoint ℂ} :
    markedMap hd s x = ∞ ↔ ∃ j, (s (place 0 j) : OnePoint ℂ) = x := by
  rw [← mem_singleton_iff, ← mem_preimage, markedMap, (isFraction_markedMap hs).preimage_eq hd
    (t := fun j => s (place 0 j)) (q := ∞) (fun j k hjk => (place_injective (hs hjk)).2)
    fun j => markedMap_apply hs (place_lt_iff.2 (.inl (by decide))), mem_range]

/-- **A map of the sphere with marked fibres** over `∞`, `0` and `1` is a rational function. -/
theorem IsFibreMap.apply_eq_markedMap {C : StableNodalCurve 0 (0 + 3 * d)}
    {φ : C.carrier → OnePoint ℂ} (h : IsFibreMap C standardTriple φ) (hC : C.nodes = 0)
    {e : RiemannSurface.Biholomorph (OnePoint ℂ) C.carrier} (hs : Injective s)
    (hm : ∀ k, C.mark k = e.toEquiv (s k)) (x : OnePoint ℂ) :
    φ (e.toEquiv x) = markedMap hd s x := by
  classical
  have hR := isFraction_markedMap (hd := hd) hs
  have hfib (i) (y) : φ y = standardTriple i ↔ ∃ j, e.toEquiv (s (place i j)) = y := by
    simp only [← hm]
    exact Set.ext_iff.1 (h.preimage_eq i) y
  have hinf (y : OnePoint ℂ) : φ (e.toEquiv y) = ∞ ↔ markedMap hd s y = ∞ := by
    rw [markedMap_eq_infty_iff hs]
    exact (hfib 0 _).trans (exists_congr fun j => e.toEquiv.injective.eq_iff)
  -- the coordinate of the rational function
  let G (y : C.carrier) : ℂ := coordinate (markedMap hd s (e.toEquiv.symm y))
  have hGe (y : OnePoint ℂ) : G (e.toEquiv y) = coordinate (markedMap hd s y) := by simp [G]
  have hG : HasMarkPoles C (fun _ => 1) (fun k => if φ (C.mark k) = ∞ then 1 else 0) G := by
    refine ⟨fun _ => one_pos, fun y hy => ?_, fun k hk => ?_, fun k => (hC ▸ k).elim0⟩
    · refine (mdifferentiableAt_coordinate (hR.mdifferentiable _) fun h1 => ?_).comp y
        (e.mdifferentiable_invFun y)
      have h2 := (hinf _).2 h1
      rw [Equiv.apply_symm_apply] at h2
      obtain ⟨j, rfl⟩ := (hfib 0 y).1 h2
      exact hy _ (by rw [hm, if_pos h2]; exact one_ne_zero) (hm (place 0 j))
    · obtain ⟨j, hj⟩ := (hfib 0 _).1 (show φ (C.mark k) = ∞ by simpa using hk)
      rw [← hj, ← order_comp_biholomorph]
      simp only [hGe]
      exact hR.order_eq_neg_one hd (t := fun j => s (place 0 j))
        (fun j k hjk => (place_injective (hs hjk)).2)
        (fun j => markedMap_apply hs (place_lt_iff.2 (.inl (by decide)))) j
  obtain ⟨c, hc⟩ := h.exists_eq_mul (i := 0) (j := 1) rfl (coe_ne_infty 0) hG
    (fun k hk => by simpa using hk) fun y hy => by
      obtain ⟨j, rfl⟩ := (hfib 1 y).1 hy
      rw [hGe, markedMap_apply hs (place_lt_iff.2 (.inl (by decide)))]
      rfl
  have hc1 : c = 1 := by
    have h1 := (hfib 2 _).2 ⟨⟨0, hd⟩, rfl⟩
    have h2 := hc _ (by rw [h1]; exact coe_ne_infty 1)
    rw [hGe, markedMap_apply hs (place_lt_iff.2 (.inr rfl)), h1] at h2
    simpa [standardTriple] using h2.symm
  by_cases hx : φ (e.toEquiv x) = ∞
  · rw [hx, (hinf x).1 hx]
  · have h1 := hc _ hx
    rw [hGe, hc1, one_mul] at h1
    rw [← coe_coordinate hx, ← coe_coordinate ((hinf x).not.1 hx), h1]
    simp [standardTriple]

/-! ### Parameters -/

section Family

variable {E : Type*} [NormedAddCommGroup E] {b : E}

/-- Different values of finitely many continuous functions stay different. -/
theorem eventually_injective {ι : Type*} [Finite ι] {T : E → ι → ℂ}
    (hT : ∀ k, ContinuousAt (fun x => T x k) b) (h : Injective (T b)) :
    ∀ᶠ x in 𝓝 b, Injective (T x) := by
  have h1 : ∀ᶠ x in 𝓝 b, ∀ k l, k ≠ l → T x k ≠ T x l := eventually_all.2 fun k =>
    eventually_all.2 fun l => eventually_imp_distrib_left.2 fun hkl =>
      ((hT k).ne_iff_eventually_ne (hT l)).1 (h.ne hkl)
  exact h1.mono fun x hx k l hkl => by_contra fun h => hx k l h hkl

variable [NormedSpace ℂ E] {s : E → Fin (0 + 3 * d) → ℂ}

theorem analyticAt_fibrePolynomial (hs : ∀ k, AnalyticAt ℂ (fun x => s x k) b) (i k : Fin 3)
    (z : ℂ) : AnalyticAt ℂ (fun x : E × ℂ => (fibrePolynomial hd (s x.1) i k).eval x.2) (b, z) := by
  have h1 (k) : AnalyticAt ℂ (fun x : E × ℂ => s x.1 k) (b, z) :=
    (hs k).comp_of_eq analyticAt_fst rfl
  simp only [eval_fibrePolynomial]
  exact (Finset.analyticAt_fun_prod _ fun j _ => (h1 _).fun_sub (h1 _)).fun_mul
    (Finset.analyticAt_fun_prod _ fun j _ => analyticAt_snd.fun_sub (h1 _))

/-- **The values depend holomorphically on parameters** when the given zeros and poles do, also
after a Möbius transformation. -/
theorem exists_analyticAt_smul_markedMap (hs : ∀ k, AnalyticAt ℂ (fun x => s x k) b)
    (hsb : Injective (s b)) (A : GL (Fin 2) ℂ) {w : ℂ} (hw : A • markedMap hd (s b) w ≠ ∞) :
    ∃ H : E × ℂ → ℂ, AnalyticAt ℂ H (b, w) ∧
      ∀ᶠ x in 𝓝 (b, w), A • markedMap hd (s x.1) (x.2 : ℂ) = (H x : OnePoint ℂ) := by
  have hP := analyticAt_fibrePolynomial (hd := hd) hs
  have h (k : Fin 2) := (analyticAt_const (v := A k 0)).fun_mul (hP 1 0 w) |>.fun_add
    ((analyticAt_const (v := A k 1)).fun_mul (hP 0 1 w))
  have hA {x : E × ℂ} (hx : Injective (s x.1)) := smul_ratio A
    ((isFraction_markedMap (hd := hd) hx).eval_ne_zero x.2)
  have h0 := fun h0 => hw ((hA (x := (b, w)) hsb).trans (if_pos h0))
  refine ⟨_, (h 0).fun_div (h 1) h0, ?_⟩
  filter_upwards [(h 1).continuousAt.eventually_ne h0, continuousAt_fst.eventually
    (eventually_injective (fun k => (hs k).continuousAt) hsb)] with x hx hx'
  exact (hA hx').trans (ratio_of_ne hx)

/-- **The points of three fibres depend holomorphically on parameters** when the given zeros and
poles do. -/
theorem exists_differentiableAt_marks [CompleteSpace E]
    (hs : ∀ k, AnalyticAt ℂ (fun x => s x k) b) (hsb : Injective (s b)) (ht : Injective t)
    {q : Fin 3 → OnePoint ℂ} (hq : ∀ i j, markedMap hd (s b) (t (place i j)) = q i) :
    ∃ T : E → Fin (0 + 3 * d) → ℂ, T b = t ∧
      (∀ᶠ x in 𝓝 b, (∀ k, DifferentiableAt ℂ (fun x => T x k) x) ∧ Injective (T x) ∧
        ∀ i, markedMap hd (s x) ⁻¹' {q i} = range fun j => (T x (place i j) : OnePoint ℂ)) ∧
      ∀ i j, ∀ᶠ x in 𝓝 (b, t (place i j)),
        markedMap hd (s x.1) (x.2 : ℂ) = q i ↔ T x.1 (place i j) = x.2 := by
  have h : ∀ᶠ x in 𝓝 b,
      IsFraction d (fibrePolynomial hd (s x) 1 0) (fibrePolynomial hd (s x) 0 1) :=
    (eventually_injective (fun k => (hs k).continuousAt) hsb).mono fun x => isFraction_markedMap
  have key (k) : ∃ T : E → ℂ, AnalyticAt ℂ T b ∧ T b = t k ∧ ∀ i j, place i j = k →
      ∀ᶠ x in 𝓝 (b, t k), markedMap hd (s x.1) (x.2 : ℂ) = q i ↔ T x.1 = x.2 := by
    obtain ⟨i, j, rfl⟩ := exists_place_eq k
    obtain ⟨T, h1, h2, h3⟩ := exists_analyticAt_fibre h (analyticAt_fibrePolynomial hs 1 0)
      (analyticAt_fibrePolynomial hs 0 1) hd (t := fun j => t (place i j))
      (fun j j' hj => (place_injective (ht hj)).2) (hq i) j
    refine ⟨T, h1, h2, fun i' j' hij => ?_⟩
    obtain ⟨rfl, rfl⟩ := place_injective hij
    exact h3
  choose T hT hTb hTq using key
  have h1 : ∀ᶠ x in 𝓝 b, Injective fun k => T k x :=
    eventually_injective (fun k => (hT k).continuousAt) (by simpa only [hTb] using ht)
  have h2 : ∀ᶠ x in 𝓝 b, ∀ i j, markedMap hd (s x) (T (place i j) x) = q i :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h3 : Tendsto (fun x => (x, T (place i j) x)) (𝓝 b) (𝓝 (b, t (place i j))) :=
        tendsto_id.prodMk_nhds (hTb (place i j) ▸ (hT _).continuousAt)
      exact (h3.eventually (hTq _ i j rfl)).mono fun x hx => hx.2 rfl
  refine ⟨fun x k => T k x, funext hTb, ?_, fun i j => hTq _ i j rfl⟩
  filter_upwards [h, h1, h2, eventually_all.2 fun k => (hT k).eventually_analyticAt] with
    x hx hx1 hx2 hx3
  exact ⟨fun k => (hx3 k).differentiableAt, hx1, fun i => hx.preimage_eq hd
    (fun j j' hj => (place_injective (hx1 hj)).2) (hx2 i)⟩

end Family

end GromovWitten.FixedMaps.StableMap
