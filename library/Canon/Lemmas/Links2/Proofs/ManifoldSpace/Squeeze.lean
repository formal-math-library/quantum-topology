/-
Confined submanifolds squeezed into a strip.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.Delooping.Reparam
import Canon.CobordismProgram.Stabilisation.Proofs.LoopInduction
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Squeezing confined submanifolds

In the proofs the submanifolds of `ℝ^N` that are scanned are bounded in the coordinates from `k` on,
locally uniformly over the other coordinates and the parameters.  Officially they lie in
`ℝ^k × (-1, 1)^(N - k)`.  The submanifolds of the second kind are among those of the first kind, and
squeezing the last axes to the interval `(-1, 1)` shows that this inclusion is a weak equivalence.

## Main results

* `Published2.Links.ManifoldSpace.isWeakEquivalence_inclHom_stripClass`
-/

open CategoryTheory CobordismProgram.Delooping CobordismProgram.Submanifolds Set
open scoped ContDiff Topology unitInterval

noncomputable section

namespace Published2.Links.ManifoldSpace

/-- The region where squeezing of strength `t` is defined. -/
def squeezeDomain : Set (ℝ × ℝ) := {q | |q.2 * q.1| < 1}

/-- Squeezing of strength `t`: pulling back along the function `y ↦ y / (1 - t² y²)`, which maps the
interval `(-1 / t, 1 / t)` onto the line. -/
def squeeze (q : ℝ × ℝ) : ℝ := q.1 / (1 - (q.2 * q.1) ^ 2)

theorem one_sub_sq_pos {q : ℝ × ℝ} (hq : q ∈ squeezeDomain) : 0 < 1 - (q.2 * q.1) ^ 2 :=
  sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hq)

theorem abs_squeeze_le_iff {q : ℝ × ℝ} (hq : q ∈ squeezeDomain) {C : ℝ} :
    |squeeze q| ≤ C ↔ |q.1| ≤ C * (1 - (q.2 * q.1) ^ 2) := by
  have h := one_sub_sq_pos hq
  rw [squeeze, abs_div, abs_of_pos h, div_le_iff₀ h]

theorem abs_le_abs_squeeze {q : ℝ × ℝ} (hq : q ∈ squeezeDomain) : |q.1| ≤ |squeeze q| :=
  ((abs_squeeze_le_iff hq).1 le_rfl).trans
    (mul_le_of_le_one_right (abs_nonneg _) (sub_le_self _ (sq_nonneg _)))

/-- Squeezing is a change of height. -/
theorem isHeightChange_squeeze : IsHeightChange squeezeDomain squeeze where
  isOpen := isOpen_lt (by fun_prop) continuous_const
  contDiffOn := contDiffOn_fst.div (by fun_prop) fun q hq => (one_sub_sq_pos hq).ne'
  deriv_pos q hq := by
    have hpos := one_sub_sq_pos hq
    have h1 : HasDerivAt (fun y => 1 - (q.2 * y) ^ 2) (-(2 * (q.2 * q.1) * q.2)) q.1 := by
      simpa using (((hasDerivAt_id q.1).const_mul q.2).pow 2).const_sub 1
    have h : HasDerivAt (fun y => squeeze (y, q.2)) _ q.1 :=
      HasDerivAt.fun_div (hasDerivAt_id' q.1) h1 hpos.ne'
    rw [h.deriv]
    refine div_pos ?_ (pow_pos hpos 2)
    have h2 : 1 * (1 - (q.2 * q.1) ^ 2) - q.1 * -(2 * (q.2 * q.1) * q.2) =
        1 + (q.2 * q.1) ^ 2 := by ring
    rw [h2]
    positivity
  isClosed C := by
    have h : {q | q ∈ squeezeDomain ∧ |squeeze q| ≤ C} =
        {q : ℝ × ℝ | |q.2 * q.1| ≤ 1} ∩ {q | |q.1| ≤ C * (1 - (q.2 * q.1) ^ 2)} := by
      ext q
      constructor
      · exact fun ⟨hq, hC⟩ => ⟨(le_of_lt hq : |q.2 * q.1| ≤ 1), (abs_squeeze_le_iff hq).1 hC⟩
      · rintro ⟨hq, hC⟩
        have hq' : |q.2 * q.1| < 1 := lt_of_le_of_ne hq fun h1 => by
          have h2 : |q.1| ≤ C * (1 - |q.2 * q.1| ^ 2) := by rwa [sq_abs]
          rw [h1, one_pow, sub_self, mul_zero, abs_nonpos_iff] at h2
          simp [h2] at h1
        exact ⟨hq', (abs_squeeze_le_iff hq').2 hC⟩
    rw [h]
    exact (isClosed_le (by fun_prop) continuous_const).inter
      (isClosed_le (by fun_prop) (by fun_prop))
  bounded C t₀ := ⟨C, .of_forall fun _ _ hy hC => (abs_le_abs_squeeze hy).trans hC⟩

variable {N : ℕ}

/-- The families of submanifolds of `ℝ^N` confined from `k` on that have all coordinates from `l` on
in `(-1, 1)`. -/
def stripClass (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d k l : ℕ) : FamilyClass (Member D) :=
  (confinedClass D d k).sub fun μ => ∀ e ∈ carrier μ, ∀ j : Fin N, l ≤ j → |e j| < 1

variable {D : FieldKind (EuclideanSpace ℝ (Fin N))} {d k l : ℕ}

/-- Squeezing the axis `i` keeps a member between the hyperplanes. -/
theorem abs_lt_of_mem_reparam {i : Fin N} {t : ℝ} {μ : Member D}
    (hμ : ∀ e ∈ carrier μ, ∀ j : Fin N, l ≤ j → |e j| < 1) {e : EuclideanSpace ℝ (Fin N)}
    (he : e ∈ carrier (reparam i squeezeDomain squeeze t μ)) (j : Fin N) (hj : l ≤ j) :
    |e j| < 1 := by
  obtain ⟨h1, h2⟩ := mem_carrier_reparam.1 he
  have h := hμ _ h2 j hj
  by_cases hji : j = i
  · subst hji
    rw [changeCoord_self] at h
    exact (abs_le_abs_squeeze h1).trans_lt h
  · rwa [changeCoord_of_ne i squeeze hji] at h

/-- Squeezing one axis is a weak equivalence. -/
theorem isWeakEquivalence_stripClass_succ (i : Fin N) (hk : k ≤ i) :
    Canon.IsWeakEquivalence (FamilyClass.inclHom (F := stripClass D d k i)
      (G := stripClass D d k (i + 1))
      fun _ hv => ⟨hv.1, fun x e he j hj => hv.2 x e he j ((Nat.le_succ _).trans hj)⟩) := by
  have hmem {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {v : P → Member D}
      (hv : (confinedClass D d k).IsMember v) {f : P' → P} (hf : Continuous f) {τ : P' → ℝ}
      (hτ : Continuous τ) :
      (confinedClass D d k).IsMember fun s => reparam i squeezeDomain squeeze (τ s) (v (f s)) :=
    isMember_reparam isHeightChange_squeeze hk hv hf hτ
  have hone {μ : Member D} (hμ : ∀ e ∈ carrier μ, ∀ j : Fin N, (i : ℕ) + 1 ≤ j → |e j| < 1)
      {e : EuclideanSpace ℝ (Fin N)} (he : e ∈ carrier (reparam i squeezeDomain squeeze 1 μ))
      (j : Fin N) (hj : (i : ℕ) ≤ j) : |e j| < 1 := by
    obtain rfl | hij := eq_or_ne j i
    · have h : |1 * e j| < 1 := (mem_carrier_reparam.1 he).1
      rwa [one_mul] at h
    · exact abs_lt_of_mem_reparam hμ he j
        (Nat.lt_of_le_of_ne hj fun h => hij (Fin.ext h.symm))
  have hzero (μ : Member D) : reparam i squeezeDomain squeeze 0 μ = μ :=
    reparam_of_eq_id (fun y => by simp [squeezeDomain]) fun y => by simp [squeeze]
  let W : Member D → I → Member D := fun μ t => reparam i squeezeDomain squeeze (1 - t) μ
  have hτ (P : Type) [TopologicalSpace P] : Continuous fun p : P × I => 1 - (p.2 : ℝ) := by
    fun_prop
  refine .of_homotopy_inverse _ ((stripClass D d k (i + 1)).pushHom (stripClass D d k i)
    (reparam i squeezeDomain squeeze 1) fun v hv =>
      ⟨hmem hv.1 continuous_id continuous_const, fun x e he => hone (hv.2 x) he⟩) ?_ ?_
  · exact FamilyClass.pushHomotopy (F := stripClass D d k i) (G := stripClass D d k i)
      (f := reparam i squeezeDomain squeeze 1) (g := id)
      (fun v hv => ⟨hmem hv.1 continuous_id continuous_const,
        fun x e he => abs_lt_of_mem_reparam (hv.2 x) he⟩) (fun _ hv => hv) W
      (fun {P} _ v hv => ⟨hmem hv.1 continuous_fst (hτ P),
        fun p e he => abs_lt_of_mem_reparam (hv.2 p.1) he⟩)
      (fun v _ x => by simp [W]) (fun v _ x => by simp [W, hzero])
  · exact FamilyClass.pushHomotopy (F := stripClass D d k (i + 1)) (G := stripClass D d k (i + 1))
      (f := reparam i squeezeDomain squeeze 1) (g := id)
      (fun v hv => ⟨hmem hv.1 continuous_id continuous_const,
        fun x e he => abs_lt_of_mem_reparam (hv.2 x) he⟩) (fun _ hv => hv) W
      (fun {P} _ v hv => ⟨hmem hv.1 continuous_fst (hτ P),
        fun p e he => abs_lt_of_mem_reparam (hv.2 p.1) he⟩)
      (fun v _ x => by simp [W]) (fun v _ x => by simp [W, hzero])

/-- **Squeezing.**  The confined submanifolds with all coordinates from `l` on in `(-1, 1)` form a
space weakly equivalent to that of all confined ones. -/
theorem isWeakEquivalence_inclHom_stripClass (D : FieldKind (EuclideanSpace ℝ (Fin N))) (d : ℕ)
    (hkl : k ≤ l) : Canon.IsWeakEquivalence (FamilyClass.inclHom (F := stripClass D d k l)
      (G := confinedClass D d k) fun _ hv => hv.1) := by
  obtain ⟨m, hm⟩ : ∃ m, N ≤ l + m := ⟨N, Nat.le_add_left N l⟩
  induction m generalizing l with
  | zero =>
    have : IsIso (FamilyClass.inclHom (F := stripClass D d k l) (G := confinedClass D d k)
        fun _ hv => hv.1) :=
      FamilyClass.isIso_pushHom id id _ (fun v hv => ⟨hv, fun x e he j hj =>
        absurd (j.2.trans_le hm) (not_lt.2 hj)⟩) (fun _ _ _ => rfl) fun _ _ _ => rfl
    exact .of_isIso _
  | succ m ih =>
    by_cases hl : l < N
    · have h1 := isWeakEquivalence_stripClass_succ (D := D) (d := d) ⟨l, hl⟩ hkl
      have h2 := ih (hkl.trans (Nat.le_succ l)) (by omega)
      convert h1.comp h2 using 1
      ext L v
      rfl
    · exact ih hkl (by omega)

end Published2.Links.ManifoldSpace
