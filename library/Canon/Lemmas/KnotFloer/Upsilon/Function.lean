/-
The function Υ of a finitely generated complex: existence, uniqueness, piecewise linearity and
its value at zero.
-/
import Canon.Lemmas.Analysis.PiecewiseLinearSelection
import Canon.Lemmas.KnotFloer.Upsilon.Infinity
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.Order.Lattice

/-!
# The function Υ of a complex with finitely many generators

In each Maslov grading `CFK^∞` of a finitely generated complex has finitely many basis elements.
So the least level `ν(t)` with a class in grading zero is the least, over finitely many sets of
basis elements, of the largest level in the set: a continuous selection of finitely many affine
functions of `t`.  At `t = 0` the level is the power of `U`, and `ν(0) = 0` when the top class of
`CF⁻` is in grading zero and is killed by no power of `U`.

## Main results

* `KnotFloer.IsUpsilon.exists_least_level`: `ν` exists and is such a selection.
* `KnotFloer.IsUpsilon.existsUnique_isFunctionOfComplex`: existence and uniqueness.
* `KnotFloer.IsUpsilon.IsFunctionOfComplex.mem_piecewiseLinearFunctions`: piecewise linearity.
* `KnotFloer.IsUpsilon.IsFunctionOfComplex.apply_zero`: the value at zero.
* `KnotFloer.IsUpsilon.IsFunctionOfComplex.apply_zero_of_minus`: the same, from the top class of
  `CF⁻`.
-/

open HeegaardFloer MvPolynomial

namespace KnotFloer.IsUpsilon

variable {G : Type*}
  {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
    (G →₀ MvPolynomial (Fin 1) (ZMod 2))} {M : G → ℤ} {A : G → Fin 1 → ℚ}

/-- The level is affine in `t`. -/
theorem level_eq_affine (A : G → Fin 1 → ℚ) (t : ℝ) (e : G × ℤ) :
    IsUpsilon.level A t e = (A e.1 0 : ℝ) / 2 * t + (e.2 : ℝ) := by
  rw [IsUpsilon.level]; ring

/-- Finitely many generators give finitely many basis elements in each grading. -/
theorem finite_setOf_degree_eq [Finite G] (M : G → ℤ) (d : ℤ) :
    {e : G × ℤ | IsUpsilon.degree M e = d}.Finite := by
  refine (Set.finite_range fun x : G => (x, (d - M x) / 2)).subset fun e he => ?_
  obtain ⟨x, i⟩ := e
  simp only [Set.mem_setOf_eq, IsUpsilon.degree] at he
  exact ⟨x, Prod.ext rfl (show (d - M x) / 2 = i by omega)⟩

/-- A level above a level with a class has a class. -/
theorem HasClassBelow.mono {t s s' : ℝ} (h : IsUpsilon.HasClassBelow δ M A t s) (hs : s ≤ s') :
    IsUpsilon.HasClassBelow δ M A t s' := by
  obtain ⟨c, hc, h'⟩ := h
  exact ⟨c, Finsupp.supported_mono (fun e (he : _ ∧ _) => And.intro he.1 (he.2.trans hs)) hc, h'⟩

/-- **The least level `ν`.**  If some cycle of grading zero is not a boundary, a continuous function
`ν` takes at every `t` the level of some basis element of grading zero and is the least level with
a class. -/
theorem exists_least_level [Finite G]
    (h : ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e : G × ℤ | IsUpsilon.degree M e = 0},
      IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ)) :
    ∃ ν : ℝ → ℝ, Continuous ν ∧
      (∀ t, ∃ e, IsUpsilon.degree M e = 0 ∧ ν t = IsUpsilon.level A t e) ∧
      ∀ t s, IsUpsilon.HasClassBelow δ M A t s ↔ ν t ≤ s := by
  classical
  set D := (finite_setOf_degree_eq M 0).toFinset
  set F := D.powerset.filter fun S => S.Nonempty ∧ ∃ c : G × ℤ →₀ ZMod 2,
    c.support ⊆ S ∧ IsUpsilon.infDifferential δ c = 0 ∧
      c ∉ LinearMap.range (IsUpsilon.infDifferential δ) with hFdef
  have key : ∀ c : G × ℤ →₀ ZMod 2, (∀ e ∈ c.support, IsUpsilon.degree M e = 0) →
      IsUpsilon.infDifferential δ c = 0 → c ∉ LinearMap.range (IsUpsilon.infDifferential δ) →
      c.support ∈ F := fun c hc h1 h2 => Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 fun e he => by simpa [D] using hc e he,
      Finsupp.support_nonempty_iff.2 fun h0 => h2 (h0 ▸ zero_mem _), c, subset_rfl, h1, h2⟩
  obtain ⟨c₀, hc₀, hd₀, hr₀⟩ := h
  have hF : F.attach.Nonempty :=
    ⟨⟨c₀.support, key c₀ (fun e he => hc₀ he) hd₀ hr₀⟩, Finset.mem_attach _ _⟩
  have hne : ∀ S : F, (S : Finset (G × ℤ)).Nonempty := fun S => (Finset.mem_filter.1 S.2).2.1
  have hD : ∀ S : F, ∀ e ∈ (S : Finset (G × ℤ)), IsUpsilon.degree M e = 0 := fun S e he => by
    simpa [D] using Finset.mem_powerset.1 (Finset.mem_filter.1 S.2).1 he
  refine ⟨fun t => F.attach.inf' hF fun S => (S : Finset (G × ℤ)).sup' (hne S)
    fun e => IsUpsilon.level A t e, ?_, fun t => ?_, fun t s => ?_⟩
  · refine Continuous.finset_inf'_apply hF fun S _ =>
      Continuous.finset_sup'_apply (hne S) fun e _ => ?_
    simp only [level_eq_affine]
    fun_prop
  · obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' hF fun S : F =>
      (S : Finset (G × ℤ)).sup' (hne S) fun e => IsUpsilon.level A t e
    obtain ⟨e, he, he'⟩ := Finset.exists_mem_eq_sup' (hne S) fun e => IsUpsilon.level A t e
    exact ⟨e, hD S e he, hS.trans he'⟩
  · constructor
    · rintro ⟨c, hc, h1, h2⟩
      exact le_trans (Finset.inf'_le _ (Finset.mem_attach _
        ⟨c.support, key c (fun e he => (hc he).1) h1 h2⟩))
        (Finset.sup'_le _ _ fun e he => (hc he).2)
    · intro hs
      obtain ⟨S, -, hS⟩ := (Finset.inf'_le_iff hF).1 hs
      obtain ⟨-, c, hcS, h1, h2⟩ := (Finset.mem_filter.1 S.2).2
      exact ⟨c, fun e he => ⟨hD S e (hcS he),
        ((Finset.sup'_le_iff _ _).1 hS e (hcS he))⟩, h1, h2⟩

/-- The function of a complex is unique. -/
theorem IsFunctionOfComplex.unique {f g : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f) (hg : IsUpsilon.IsFunctionOfComplex δ M A g) :
    f = g := by
  funext t
  have := (hf t).unique (hg t)
  linarith

/-- A level `ν` with “class below `s` iff `ν ≤ s`” is the least level with a class. -/
theorem isLeast_of_forall_iff {t ν : ℝ}
    (h : ∀ s, IsUpsilon.HasClassBelow δ M A t s ↔ ν ≤ s) :
    IsLeast {s | IsUpsilon.HasClassBelow δ M A t s} ν :=
  ⟨(h ν).2 le_rfl, fun s hs => (h s).1 hs⟩

/-- A complex with finitely many generators and a class in grading zero has exactly one function. -/
theorem existsUnique_isFunctionOfComplex [Finite G] (A : G → Fin 1 → ℚ)
    (h : ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e : G × ℤ | IsUpsilon.degree M e = 0},
      IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ)) :
    ∃! f, IsUpsilon.IsFunctionOfComplex δ M A f := by
  obtain ⟨ν, -, -, hν⟩ := exists_least_level (A := A) h
  refine ⟨fun t => -2 * ν t, fun t => ?_, fun g hg => IsFunctionOfComplex.unique hg fun t => ?_⟩ <;>
  · rw [show -(-2 * ν t) / 2 = ν t by ring]
    exact isLeast_of_forall_iff (hν (t : ℝ))

/-- A function of a complex comes with a class in grading zero. -/
theorem IsFunctionOfComplex.exists_class {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f) :
    ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2) {e : G × ℤ | IsUpsilon.degree M e = 0},
      IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ) := by
  obtain ⟨c, hc, h⟩ := (hf ⟨0, by simp⟩).1
  exact ⟨c, Finsupp.supported_mono (fun _ he => he.1) hc, h⟩

/-- **Piecewise linearity.** -/
theorem IsFunctionOfComplex.mem_piecewiseLinearFunctions [Finite G]
    {f : Set.Icc (0 : ℝ) 2 → ℝ} (hf : IsUpsilon.IsFunctionOfComplex δ M A f) :
    f ∈ piecewiseLinearFunctions 0 2 := by
  classical
  obtain ⟨ν, hcont, hsel, hν⟩ := exists_least_level (A := A) hf.exists_class
  have hf' : f = fun t : Set.Icc (0 : ℝ) 2 => -2 * ν t := by
    funext t
    have := (hf t).unique (isLeast_of_forall_iff (hν (t : ℝ)))
    linarith
  rw [hf']
  refine mem_piecewiseLinearFunctions_of_selection
    (continuous_const.mul (hcont.comp continuous_subtype_val))
    ((finite_setOf_degree_eq M 0).toFinset.image fun e => (-(A e.1 0 : ℝ), -2 * (e.2 : ℝ)))
    fun t => ?_
  obtain ⟨e, he, hte⟩ := hsel t
  refine ⟨_, Finset.mem_image_of_mem _ ((finite_setOf_degree_eq M 0).mem_toFinset.2 he), ?_⟩
  simp only [hte, level_eq_affine]
  ring

/-- At `t = 0` the function is `0`, when some class of grading zero has all its powers of `U`
non-negative and none has them all positive. -/
theorem IsFunctionOfComplex.apply_zero {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f)
    (hlow : ∃ c ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ e.2 ≤ 0},
      IsUpsilon.infDifferential δ c = 0 ∧ c ∉ LinearMap.range (IsUpsilon.infDifferential δ))
    (hhigh : ∀ c ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ e.2 ≤ -1},
      IsUpsilon.infDifferential δ c = 0 → c ∈ LinearMap.range (IsUpsilon.infDifferential δ)) :
    f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 := by
  have hν : IsLeast {s | IsUpsilon.HasClassBelow δ M A 0 s} 0 := by
    constructor
    · obtain ⟨c, hc, h⟩ := hlow
      refine ⟨c, Finsupp.supported_mono (fun e (he : _ ∧ _) => And.intro he.1 ?_) hc, h⟩
      rw [level_eq_affine, mul_zero, zero_add]
      exact_mod_cast he.2
    · rintro s ⟨c, hc, hd, hr⟩
      by_contra hs
      refine hr (hhigh c (fun e he => ⟨(hc he).1, ?_⟩) hd)
      have h2 := (hc he).2
      rw [level_eq_affine, mul_zero, zero_add] at h2
      have : (e.2 : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith
      have : e.2 < 0 := by exact_mod_cast this
      omega
  have := (hf ⟨0, Set.left_mem_Icc.2 zero_le_two⟩).unique hν
  linarith

/-- A cycle of positive grading of `CF⁻` that bounds gives the same in `CFK^∞`: if all of them
bound, no class of grading zero has all powers of `U` positive. -/
theorem mem_range_of_minus
    (h : ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ)
    {c : G × ℤ →₀ ZMod 2}
    (hc : c ∈ Finsupp.supported (ZMod 2) (ZMod 2)
      {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ e.2 ≤ -1})
    (hd : IsUpsilon.infDifferential δ c = 0) :
    c ∈ LinearMap.range (IsUpsilon.infDifferential δ) := by
  obtain ⟨c', rfl⟩ := exists_infTerms_eq (-1) c fun e he => (hc he).2
  rw [infDifferential_eq_infMap] at hd ⊢
  rw [infMap_infTerms, ← map_zero (infTerms (G := G) (-1))] at hd
  obtain ⟨b, hb⟩ := h 2 two_pos c' (mem_maslovPiece_iff.2 fun y k hk => by
    have := (hc (Finsupp.mem_support_iff.2 (show infTerms (-1) c' (y, -1 - (k 0 : ℤ)) ≠ 0 by
      rwa [infTerms_apply_sub]))).1
    simp only [IsUpsilon.degree] at this
    omega) (infTerms_injective _ hd)
  exact ⟨infTerms (-1) b, by rw [infMap_infTerms, hb]⟩

/-- A cycle of grading zero of `CF⁻` that no power of `U` makes a boundary is a class of
`CFK^∞` with all powers of `U` non-negative. -/
theorem exists_class_of_minus {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)}
    (hc : c ∈ maslovPiece M 0) (hd : δ c = 0)
    (hU : ∀ k : Fin 1 →₀ ℕ, monomial k (1 : ZMod 2) • c ∉ LinearMap.range δ) :
    ∃ c' ∈ Finsupp.supported (ZMod 2) (ZMod 2)
        {e : G × ℤ | IsUpsilon.degree M e = 0 ∧ e.2 ≤ 0},
      IsUpsilon.infDifferential δ c' = 0 ∧
        c' ∉ LinearMap.range (IsUpsilon.infDifferential δ) := by
  rw [infDifferential_eq_infMap]
  refine ⟨infTerms 0 c, fun e he => ?_, by rw [infMap_infTerms, hd, map_zero], ?_⟩
  · obtain ⟨k, hk, hk'⟩ := exists_of_infTerms_apply_ne_zero (Finsupp.mem_support_iff.1 he)
    have := mem_maslovPiece_iff.1 hc e.1 k hk'
    constructor
    · simp only [IsUpsilon.degree]; omega
    · omega
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ e ∈ b.support, e.2 ≤ (n : ℤ) :=
      ⟨b.support.sup fun e => e.2.toNat, fun e he => le_trans (Int.self_le_toNat _)
        (Int.ofNat_le.2 (Finset.le_sup (f := fun e : G × ℤ => e.2.toNat) he))⟩
    obtain ⟨b', rfl⟩ := exists_infTerms_eq (n : ℤ) b hn
    refine hU (Finsupp.single 0 n) ⟨b', infTerms_injective (n : ℤ) ?_⟩
    rw [infTerms_monomial_smul, one_smul, Finsupp.single_eq_same, sub_self, ← hb, infMap_infTerms]

/-- The value at zero from the top class of `CF⁻`: it is in grading zero and no power of `U`
kills it. -/
theorem IsFunctionOfComplex.apply_zero_of_minus {f : Set.Icc (0 : ℝ) 2 → ℝ}
    (hf : IsUpsilon.IsFunctionOfComplex δ M A f)
    (htop : ∀ e : ℤ, 0 < e → ∀ c ∈ maslovPiece M e, δ c = 0 → c ∈ LinearMap.range δ)
    {c : G →₀ MvPolynomial (Fin 1) (ZMod 2)} (hc : c ∈ maslovPiece M 0) (hd : δ c = 0)
    (hU : ∀ k : Fin 1 →₀ ℕ, monomial k (1 : ZMod 2) • c ∉ LinearMap.range δ) :
    f ⟨0, Set.left_mem_Icc.2 zero_le_two⟩ = 0 :=
  hf.apply_zero (exists_class_of_minus hc hd hU) fun _ h h' => mem_range_of_minus htop h h'

end KnotFloer.IsUpsilon
