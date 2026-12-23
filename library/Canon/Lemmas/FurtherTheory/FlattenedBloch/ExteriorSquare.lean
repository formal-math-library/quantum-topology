/-
The exterior squares of the additive and of the multiplicative group of `ℂ`.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.PreBlochValue
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The exterior squares `ℂ ∧ ℂ` and `ℂˣ ∧ ℂˣ` over `ℤ`

The wedge of two complex numbers vanishes exactly when they are linearly dependent over `ℚ`. The
map `w₁ ∧ w₂ ↦ -2 (exp w₁ ∧ exp w₂)` from `ℂ ∧ ℂ` to `ℂˣ ∧ ℂˣ` is surjective, and its kernel
consists of the wedges `u ∧ π i`.

## Main definitions and results

* `FurtherTheory.FlattenedBlochGroup.wedge`, `ofAlternating`: the wedge and the maps from it.
* `FurtherTheory.FlattenedBlochGroup.wedge_eq_zero_iff`: dependence over `ℚ`.
* `FurtherTheory.FlattenedBlochGroup.expSquare`: the map to `ℂˣ ∧ ℂˣ`.
* `FurtherTheory.FlattenedBlochGroup.expSquare_surjective`, `expSquare_eq_zero_iff`.
-/

noncomputable section

namespace FurtherTheory.FlattenedBlochGroup

open Complex Additive DecoratedSimplex

open scoped Real

section General

variable {M G : Type*} [AddCommGroup M] [AddCommGroup G]

/-- The wedge of two elements of an abelian group, as a biadditive map. -/
def wedge : M →+ M →+ ⋀[ℤ]^2 M :=
  AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => exteriorPower.ιMulti ℤ 2 ![a, b])
    fun b b' => Subtype.ext (by simp [Matrix.vecTail, mul_add]))
    fun a a' => AddMonoidHom.ext fun b => Subtype.ext (by simp [Matrix.vecTail, add_mul])

/-- The wedge evaluated. -/
theorem wedge_apply (a b : M) : wedge a b = exteriorPower.ιMulti ℤ 2 ![a, b] :=
  rfl

/-- The wedge of an element with itself vanishes. -/
theorem wedge_self (a : M) : wedge a a = 0 :=
  Subtype.ext (by simp [wedge_apply, Matrix.vecTail])

/-- The wedge is antisymmetric. -/
theorem wedge_swap (a b : M) : wedge a b = -wedge b a := by
  have h := wedge_self (a + b)
  simp only [map_add, AddMonoidHom.add_apply, wedge_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The homomorphism from the exterior square given by an alternating biadditive map. -/
def ofAlternating (B : M →+ M →+ G) (h : ∀ a, B a a = 0) : ⋀[ℤ]^2 M →+ G :=
  (exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v : Fin 2 → M => B (v 0) (v 1)
      map_update_add' := fun v i a b => by fin_cases i <;> simp
      map_update_smul' := fun v i r a => by fin_cases i <;> simp
      map_eq_zero_of_eq' := fun v i j hv hne => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | skip
        · simp only [Fin.zero_eta, Fin.mk_one] at hv ⊢
          rw [hv, h]
        · simp only [Fin.zero_eta, Fin.mk_one] at hv ⊢
          rw [hv, h] }).toAddMonoidHom

/-- Its value at a wedge. -/
theorem ofAlternating_wedge (B : M →+ M →+ G) (h : ∀ a, B a a = 0) (a b : M) :
    ofAlternating B h (wedge a b) = B a b :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

/-- Homomorphisms from the exterior square agree when they agree on the wedges. -/
theorem wedge_hom_ext {f g : ⋀[ℤ]^2 M →+ G} (h : ∀ a b, f (wedge a b) = g (wedge a b)) : f = g := by
  have : f.toIntLinearMap = g.toIntLinearMap := exteriorPower.linearMap_ext <|
    AlternatingMap.ext fun v => by
      have e : v = ![v 0, v 1] := funext fun i => by fin_cases i <;> rfl
      rw [e]
      exact h _ _
  exact AddMonoidHom.ext fun x => LinearMap.congr_fun this x

end General

/-- The wedge of two complex numbers over `ℤ` vanishes exactly when they are linearly dependent
over `ℚ`. -/
theorem wedge_eq_zero_iff {a b : ℂ} (hb : b ≠ 0) : wedge a b = 0 ↔ ∃ r : ℚ, a = r * b := by
  constructor
  · intro h
    by_contra hr
    have ha : a ∉ Submodule.span ℚ {b} := fun hm => by
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
      exact hr ⟨r, Rat.smul_def r b⟩
    obtain ⟨f, hfa, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
    have hfb : f b = 0 := by
      have : f b ∈ (Submodule.span ℚ {b}).map f :=
        Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self b)
      rwa [hf, Submodule.mem_bot] at this
    obtain ⟨g, hgb⟩ : ∃ g : Module.Dual ℚ ℂ, g b ≠ 0 := by
      by_contra! hg
      exact hb ((Module.forall_dual_apply_eq_zero_iff ℚ b).1 hg)
    let B : ℂ →+ ℂ →+ ℚ := AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun v => f u * g v - f v * g u) fun v w => by simp only [map_add]; ring)
      fun u v => AddMonoidHom.ext fun w => by
        simp only [map_add, AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; ring
    have hB := ofAlternating_wedge B (fun u => sub_self _) a b
    rw [h, map_zero] at hB
    have : f a * g b - f b * g a = 0 := hB.symm
    rw [hfb, zero_mul, sub_zero] at this
    exact mul_ne_zero hfa hgb this
  · rintro ⟨r, rfl⟩
    have hd : (r.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r.den_ne_zero
    have h₁ : (r : ℂ) * b = r.num • (b / r.den) := by
      rw [zsmul_eq_mul, Rat.cast_def]
      ring
    have h₂ : b = r.den • (b / r.den) := by
      rw [nsmul_eq_mul, mul_div_cancel₀ _ hd]
    rw [h₁]
    nth_rewrite 2 [h₂]
    rw [map_zsmul, map_nsmul, AddMonoidHom.zsmul_apply, wedge_self, smul_zero, smul_zero]

/-- The exterior square of `ℂ` has no element of order two. -/
theorem wedge_two_smul_injective {y z : ⋀[ℤ]^2 ℂ} (h : (2 : ℤ) • y = (2 : ℤ) • z) : y = z := by
  have two : ∀ a : ℂ, a = (2 : ℤ) • (a / 2) := fun a => by
    rw [zsmul_eq_mul]; push_cast; ring
  let half : ⋀[ℤ]^2 ℂ →+ ⋀[ℤ]^2 ℂ :=
    ofAlternating (AddMonoidHom.mk' (fun a => wedge (a / 2)) fun a b => by
      rw [add_div, map_add]) fun a => by
        show wedge (a / 2) a = 0
        nth_rewrite 2 [two a]
        rw [map_zsmul, wedge_self, smul_zero]
  have hh : half.comp (zsmulAddGroupHom 2) = AddMonoidHom.id _ := wedge_hom_ext fun a b => by
    show half ((2 : ℤ) • wedge a b) = wedge a b
    rw [map_zsmul, ofAlternating_wedge]
    show (2 : ℤ) • wedge (a / 2) b = wedge a b
    nth_rewrite 2 [two a]
    rw [map_zsmul, AddMonoidHom.zsmul_apply]
  exact (DFunLike.congr_fun hh y).symm.trans ((congrArg half h).trans (DFunLike.congr_fun hh z))

/-- The homomorphism `w₁ ∧ w₂ ↦ -2 (exp w₁ ∧ exp w₂)` to the exterior square of the units. -/
def expSquare : ⋀[ℤ]^2 ℂ →+ ⋀[ℤ]^2 (Additive ℂˣ) :=
  ofAlternating ((-2 : ℤ) • expWedge) fun a => by
    rw [AddMonoidHom.zsmul_apply, AddMonoidHom.zsmul_apply, expWedge_self, smul_zero]

/-- The value at a wedge. -/
theorem expSquare_wedge (a b : ℂ) : expSquare (wedge a b) =
    (-2 : ℤ) • wedge (expUnit a) (expUnit b) :=
  ofAlternating_wedge _ _ _ _

/-- A unit is the exponential of its principal logarithm. -/
theorem expUnit_log (t : Additive ℂˣ) : expUnit (log t.toMul) = t :=
  Additive.toMul.injective (Units.ext (exp_log t.toMul.ne_zero))

/-- A logarithm of a unit is its principal logarithm plus a multiple of `2 π i`. -/
theorem exists_eq_log_expUnit (a : ℂ) :
    ∃ k : ℤ, log (expUnit a).toMul = a + k • (2 * (π * I)) := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
    (show exp (log (exp a)) = exp a from exp_log (exp_ne_zero a))
  exact ⟨k, hk.trans (by rw [zsmul_eq_mul]; ring)⟩

/-- Every element of `ℂˣ ∧ ℂˣ` is a value. -/
theorem expSquare_surjective : Function.Surjective expSquare := by
  have h : QuotientAddGroup.mk' expSquare.range = 0 := wedge_hom_ext fun s t => by
    refine (QuotientAddGroup.eq_zero_iff _).2 ⟨wedge (-(log s.toMul / 2)) (log t.toMul), ?_⟩
    rw [expSquare_wedge, expUnit_log, ← AddMonoidHom.zsmul_apply, ← map_zsmul, ← map_zsmul]
    congr 2
    rw [zsmul_eq_mul, show ((-2 : ℤ) : ℂ) * -(log s.toMul / 2) = log s.toMul by push_cast; ring,
      expUnit_log]
  exact fun y => (QuotientAddGroup.eq_zero_iff y).1 (DFunLike.congr_fun h y)

/-- A homomorphism from `ℂ ∧ ℂ` that kills the wedges with `π i` factors through the
exponentials. -/
theorem exists_comp_exp {G : Type*} [AddCommGroup G] (q : ⋀[ℤ]^2 ℂ →+ G)
    (h₁ : ∀ u, q (wedge u (π * I)) = 0) : ∃ f : ⋀[ℤ]^2 (Additive ℂˣ) →+ G,
      ∀ a b, f (wedge (expUnit a) (expUnit b)) = q (wedge a b) := by
  have h₂ : ∀ u : ℂ, q (wedge (π * I) u) = 0 := fun u => by
    rw [wedge_swap, map_neg, h₁, neg_zero]
  have hper : ∀ (a b : ℂ) (k l : ℤ),
      q (wedge (a + k • (2 * (π * I))) (b + l • (2 * (π * I)))) = q (wedge a b) := fun a b k l => by
    have e : ∀ k : ℤ, k • (2 * (π * I : ℂ)) = (2 * k) • (π * I : ℂ) := fun k => by
      simp only [zsmul_eq_mul]; push_cast; ring
    simp only [e, map_add, AddMonoidHom.add_apply, map_zsmul, AddMonoidHom.zsmul_apply, h₁, h₂,
      smul_zero, add_zero]
  have hadd : ∀ s t : Additive ℂˣ, ∃ k : ℤ,
      log (s + t).toMul = log s.toMul + log t.toMul + k • (2 * (π * I)) := fun s t => by
    obtain ⟨k, hk⟩ := exists_eq_log_expUnit (log s.toMul + log t.toMul)
    rw [map_add, expUnit_log, expUnit_log] at hk
    exact ⟨k, hk⟩
  let B : Additive ℂˣ →+ Additive ℂˣ →+ G :=
    AddMonoidHom.mk' (fun s => AddMonoidHom.mk'
      (fun t => q (wedge (log s.toMul) (log t.toMul))) fun t t' => by
        obtain ⟨k, hk⟩ := hadd t t'
        have := hper (log s.toMul) (log t.toMul + log t'.toMul) 0 k
        rw [zero_smul, add_zero, ← hk] at this
        rw [this, map_add, map_add]) fun s s' => AddMonoidHom.ext fun t => by
          obtain ⟨k, hk⟩ := hadd s s'
          have := hper (log s.toMul + log s'.toMul) (log t.toMul) k 0
          rw [zero_smul, add_zero, ← hk, map_add wedge, AddMonoidHom.add_apply, map_add q] at this
          exact this
  have hB : ∀ s, B s s = 0 := fun s => (congrArg q (wedge_self _)).trans (map_zero q)
  refine ⟨ofAlternating B hB, fun a b => ?_⟩
  obtain ⟨k, hk⟩ := exists_eq_log_expUnit a
  obtain ⟨l, hl⟩ := exists_eq_log_expUnit b
  have := hper a b k l
  rw [← hk, ← hl] at this
  rw [ofAlternating_wedge]
  exact this

/-- The kernel consists of the wedges with `π i`. -/
theorem expSquare_eq_zero_iff (y : ⋀[ℤ]^2 ℂ) : expSquare y = 0 ↔ ∃ u : ℂ, y = wedge u (π * I) := by
  constructor
  · intro hy
    set N : AddSubgroup (⋀[ℤ]^2 ℂ) := (wedge.flip (π * I : ℂ)).range with hN
    obtain ⟨f, hf⟩ := exists_comp_exp (QuotientAddGroup.mk' N) fun u =>
      (QuotientAddGroup.eq_zero_iff _).2 ⟨u, rfl⟩
    have hB : f.comp expSquare = (QuotientAddGroup.mk' N).comp (zsmulAddGroupHom (-2)) :=
      wedge_hom_ext fun a b => by
        rw [AddMonoidHom.comp_apply, expSquare_wedge, map_zsmul, hf]
        exact (map_zsmul (QuotientAddGroup.mk' N) (-2) (wedge a b)).symm
    have h := DFunLike.congr_fun hB y
    rw [AddMonoidHom.comp_apply, hy, map_zero, eq_comm] at h
    obtain ⟨u, hu⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    refine ⟨-(u / 2), wedge_two_smul_injective ?_⟩
    rw [← AddMonoidHom.zsmul_apply, ← map_zsmul, zsmul_eq_mul,
      show ((2 : ℤ) : ℂ) * -(u / 2) = -u by push_cast; ring, map_neg, AddMonoidHom.neg_apply]
    rw [show wedge u (π * I) = (-2 : ℤ) • y from hu, neg_smul, neg_neg]
  · rintro ⟨u, rfl⟩
    have h : expUnit ((-2 : ℤ) • (π * I)) = 0 := Additive.toMul.injective (Units.ext (by
      show exp ((-2 : ℤ) • (π * I)) = 1
      rw [zsmul_eq_mul, exp_eq_one_iff]
      exact ⟨-1, by push_cast; ring⟩))
    rw [expSquare_wedge, ← map_zsmul, ← map_zsmul, h, map_zero]

end FurtherTheory.FlattenedBlochGroup

end
