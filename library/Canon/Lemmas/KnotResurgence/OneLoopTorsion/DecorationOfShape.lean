/-
Decorations of the shapes of a developing map.
-/
import Canon.Lemmas.Combinatorics.DartPotential
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.Decoration
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The decoration of a developing map

The ideal vertices of a developing map have spinors in the frame of the base point, and the
holonomy of a crossing carries those of a side to multiples of those glued to them.  Around a
cusp loop the squares of the multipliers have the inverse of the holonomy of the loop as product,
so for complete shapes the spinors can be scaled to make their squares parallel.

## Main results

* `TuraevViro.GluedTetrahedra.exists_decoration`: the decoration, with the holonomies of the
  crossings as transitions and the shapes as ratios of its products of areas.
-/

noncomputable section

open Finset Matrix Equiv Hyperbolic Hyperbolic.Spinor Hyperbolic.UpperHalfSpace
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups OnePoint LinearAlgebra.Projectivization

namespace TuraevViro.GluedTetrahedra

/-- Spinors over the ideal vertices `∞, 0, 1, z`. -/
def stdSpinor (z : ℂ) : Fin 4 → Fin 2 → ℂ :=
  ![![1, 0], ![0, 1], ![1, 1], ![z, 1]]

theorem stdSpinor_ne_zero (z : ℂ) (a : Fin 4) : stdSpinor z a ≠ 0 := fun h => by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  fin_cases a <;> simp [stdSpinor] at h0 h1

theorem equivProjectivization_idealVertices (z : ℂ) (a : Fin 4) :
    OnePoint.equivProjectivization ℂ (idealVertices z a) =
      Projectivization.mk ℂ (stdSpinor z a) (stdSpinor_ne_zero z a) := by
  fin_cases a <;> rfl

theorem mulVec_ne_zero (g : SL(2, ℂ)) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v ≠ 0 := fun h =>
  hv (Matrix.eq_zero_of_mulVec_eq_zero (by rw [Matrix.SpecialLinearGroup.det_coe]; exact
      one_ne_zero) h)

/-- Equal images of ideal vertices have proportional spinors. -/
theorem exists_smul_of_moebiusAtInfinity {A B : SL(2, ℂ)} {z z' : ℂ} {a b : Fin 4}
    (h : moebiusAtInfinity A (idealVertices z a) = moebiusAtInfinity B (idealVertices z' b)) :
    ∃ l : ℂ, l ≠ 0 ∧ (A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor z a =
      l • ((B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor z' b) := by
  have h' := congrArg (OnePoint.equivProjectivization ℂ) h
  simp only [moebiusAtInfinity, OnePoint.equivProjectivization_smul,
    equivProjectivization_idealVertices, Projectivization.smul_mk] at h'
  obtain ⟨l, hl⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).1 h'
  exact ⟨l, l.ne_zero, hl.symm⟩

/-- The side of the truncation triangle at `a` between its corners at `b` and `c`, for spinors
`v`, as a complex number. -/
def spinorSide (v : Fin 4 → Fin 2 → ℂ) (a b c : Fin 4) : ℂ :=
  omega (v b) (v c) / (omega (v a) (v b) * omega (v a) (v c))

theorem omega_stdSpinor_ne_zero {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) {a b : Fin 4} (h : a ≠ b) :
    omega (stdSpinor z a) (stdSpinor z b) ≠ 0 := by
  fin_cases a <;> fin_cases b <;>
    simp_all [stdSpinor, omega, sub_eq_zero, eq_comm (a := (1 : ℂ))]

theorem spinorSide_stdSpinor {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) (π : Perm (Fin 4)) :
    spinorSide (stdSpinor z) (π 0) (π 1) (π 2) =
      edgeParameters z (leadingEdge π).parameterIndex ^ (-(Perm.sign π : ℤ)) *
        spinorSide (stdSpinor z) (π 0) (π 1) (π 3) := by
  have h1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have h1'' : z - 1 ≠ 0 := sub_ne_zero.2 h1
  have h := IdealDeveloping.ordering_mem π
  generalize hu : (π 0, π 1, π 2, π 3, (Perm.sign π : ℤ), (leadingEdge π).parameterIndex) = u at h
  fin_cases h <;> simp only [Prod.mk.injEq] at hu <;> obtain ⟨e0, e1, e2, e3, es, ei⟩ := hu <;>
    simp [e0, e1, e2, e3, es, ei, spinorSide, stdSpinor, omega, edgeParameters] <;> field_simp <;>
    first | ring1 | simp

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The darts of the cusps: a vertex of a tetrahedron with a side at it. -/
abbrev CuspDart : Type :=
  {x : T.Tet × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2}

variable {T}

/-- The dart from the other side. -/
def CuspDart.rev (d : T.CuspDart) : T.CuspDart :=
  ⟨((T.neighbourSide d.1.1 d.1.2.2).1, T.gluingPerm d.1.1 d.1.2.2 d.1.2.1,
    (T.neighbourSide d.1.1 d.1.2.2).2), fun h => d.2 ((T.gluingPerm _ _).injective
      (h.trans (T.gluingPerm_apply_self _ _).symm))⟩

theorem CuspDart.rev_rev : Function.Involutive (CuspDart.rev (T := T)) := fun d => by
  refine Subtype.ext ?_
  simp [CuspDart.rev, T.neighbourSide_neighbourSide, T.gluingPerm_neighbourSide]

theorem CuspDart.rev_ne (d : T.CuspDart) : CuspDart.rev d ≠ d := fun h => by
  refine T.neighbourSide_ne d.1.1 d.1.2.2 (Prod.ext ?_ ?_)
  · exact congrArg (fun x : T.CuspDart => x.1.1) h
  · exact congrArg (fun x : T.CuspDart => x.1.2.2) h

theorem exists_perm_dart : ∀ a c b : Fin 4, a ≠ c → a ≠ b → c ≠ b →
    ∃ π : Perm (Fin 4), π 0 = a ∧ π 2 = c ∧ π 3 = b := by
  decide +kernel

theorem exists_perm_cuspDart {n : ℕ} {d : Fin (n + 1) → T.CuspDart}
    (hsrc : ∀ i, ((CuspDart.rev (d i)).1.1, (CuspDart.rev (d i)).1.2.1) =
      ((d (i + 1)).1.1, (d (i + 1)).1.2.1))
    (hred : ∀ i, d (i + 1) ≠ CuspDart.rev (d i)) (i : Fin (n + 1)) :
    ∃ π : Perm (Fin 4), π 0 = (d i).1.2.1 ∧ π 2 = (CuspDart.rev (d (i - 1))).1.2.2 ∧
      π 3 = (d i).1.2.2 := by
  have hs := hsrc (i - 1)
  rw [sub_add_cancel] at hs
  obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hs
  refine exists_perm_dart _ _ _ (e2 ▸ (CuspDart.rev (d (i - 1))).2) (d i).2 fun h => hred (i - 1) ?_
  rw [sub_add_cancel]
  exact Subtype.ext (Prod.ext e1.symm (Prod.ext e2.symm h.symm))

/-- The loop of a cyclically reduced closed walk of darts. -/
def cuspDartLoop (hI : ∀ t a, T.ideal t a) {n : ℕ} (d : Fin (n + 1) → T.CuspDart)
    (hsrc : ∀ i, ((CuspDart.rev (d i)).1.1, (CuspDart.rev (d i)).1.2.1) =
      ((d (i + 1)).1.1, (d (i + 1)).1.2.1))
    (hred : ∀ i, d (i + 1) ≠ CuspDart.rev (d i)) : T.CuspLoop where
  n := n
  step i := ((d i).1.1, (exists_perm_cuspDart hsrc hred i).choose)
  ideal_step _ := hI _ _
  tet_step_succ i := by
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hsrc i
    obtain ⟨-, h2, -⟩ := (exists_perm_cuspDart hsrc hred (i + 1)).choose_spec
    obtain ⟨-, -, h3⟩ := (exists_perm_cuspDart hsrc hred i).choose_spec
    rw [h3, h2.trans (congrArg (fun j => (CuspDart.rev (d j)).1.2.2) (add_sub_cancel_right i 1)),
      ← e1]
    rfl
  vertex_step_succ i := by
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ hsrc i
    obtain ⟨h0', -, -⟩ := (exists_perm_cuspDart hsrc hred (i + 1)).choose_spec
    obtain ⟨h0, -, h3⟩ := (exists_perm_cuspDart hsrc hred i).choose_spec
    rw [h0, h0', h3, ← e2]
    rfl

/-- Scaled spinors whose side vectors around every cusp loop turn by the shapes have trivial
product of multipliers around it. -/
theorem prod_multiplier_eq_one {z : T.Tet → ℂ} (hz : T.IsCompleteShape z)
    (v : T.Tet → Fin 4 → Fin 2 → ℂ) (hne : ∀ t a b, a ≠ b → omega (v t a) (v t b) ≠ 0)
    (hv : ∀ t (π : Perm (Fin 4)), spinorSide (v t) (π 0) (π 1) (π 2) =
      edgeParameters (z t) (leadingEdge π).parameterIndex ^ (-(Perm.sign π : ℤ)) *
        spinorSide (v t) (π 0) (π 1) (π 3))
    (l : T.CuspDart → ℂ)
    (hl : ∀ (d : T.CuspDart) b c, b ≠ d.1.2.2 → c ≠ d.1.2.2 →
      spinorSide (v (T.neighbourSide d.1.1 d.1.2.2).1) (T.gluingPerm d.1.1 d.1.2.2 d.1.2.1)
          (T.gluingPerm d.1.1 d.1.2.2 b) (T.gluingPerm d.1.1 d.1.2.2 c) =
        l d * spinorSide (v d.1.1) d.1.2.1 b c)
    (n : ℕ) (d : Fin (n + 1) → T.CuspDart)
    (hsrc : ∀ i, ((CuspDart.rev (d i)).1.1, (CuspDart.rev (d i)).1.2.1) =
      ((d (i + 1)).1.1, (d (i + 1)).1.2.1))
    (hred : ∀ i, d (i + 1) ≠ CuspDart.rev (d i)) : ∏ i, l (d i) = 1 := by
  let L : T.CuspLoop := cuspDartLoop hz.1.1 d hsrc hred
  let π : Fin (n + 1) → Perm (Fin 4) := fun i => (exists_perm_cuspDart hsrc hred i).choose
  have hπ := fun i => (exists_perm_cuspDart hsrc hred i).choose_spec
  have h0 : ∀ i, π i 0 = (d i).1.2.1 := fun i => (hπ i).1
  have h3 : ∀ i, π i 3 = (d i).1.2.2 := fun i => (hπ i).2.2
  let F : Fin (n + 1) → ℂ := fun i =>
    ((Perm.sign (π i) : ℤ) : ℂ) * spinorSide (v (d i).1.1) (π i 0) (π i 1) (π i 3)
  have hF : ∀ i, F (i + 1) = l (d i) *
      edgeParameters (z (d i).1.1) (leadingEdge (π i)).parameterIndex ^ (-(Perm.sign (π i) : ℤ)) *
        F i := by
    intro i
    have ht := congrArg Prod.fst (L.tet_step_succ i)
    have hb := congrArg Prod.snd (L.tet_step_succ i)
    have ha := L.vertex_step_succ i
    simp only [L, cuspDartLoop] at ht hb ha
    change (d (i + 1)).1.1 = (T.neighbourSide (d i).1.1 (π i 3)).1 at ht
    change π (i + 1) 2 = (T.neighbourSide (d i).1.1 (π i 3)).2 at hb
    change π (i + 1) 0 = T.gluingPerm (d i).1.1 (π i 3) (π i 0) at ha
    set σ := T.gluingPerm (d i).1.1 (π i 3) with hσ
    rw [← T.gluingPerm_apply_self] at hb
    have hτ := IdealDeveloping.transition_cases ((σ * π i)⁻¹ * π (i + 1))
      (by rw [Perm.mul_apply, ha]; exact (σ * π i).symm_apply_apply 0)
      (by rw [Perm.mul_apply, hb]; exact (σ * π i).symm_apply_apply 3)
    have hval : ∀ j, π (i + 1) j = σ (π i (((σ * π i)⁻¹ * π (i + 1)) j)) := fun j =>
      ((σ * π i).apply_symm_apply _).symm
    have hsign : Perm.sign (π (i + 1)) =
        Perm.sign σ * Perm.sign (π i) * Perm.sign ((σ * π i)⁻¹ * π (i + 1)) := by
      rw [← Perm.sign_mul, ← Perm.sign_mul, mul_inv_cancel_left]
    have hside : spinorSide (v (T.neighbourSide (d i).1.1 (π i 3)).1) (σ (π i 0)) (σ (π i 1))
        (σ (π i 2)) = l (d i) * spinorSide (v (d i).1.1) (π i 0) (π i 1) (π i 2) := by
      simp only [hσ, h0, h3]
      exact hl (d i) _ _ (h3 i ▸ (π i).injective.ne (by decide))
        (h3 i ▸ (π i).injective.ne (by decide))
    have hswap : ∀ t a b c, spinorSide (v t) a c b = -spinorSide (v t) a b c := fun t a b c => by
      rw [spinorSide, spinorSide, omega_swap (v t b) (v t c), mul_comm (omega (v t a) (v t c)),
        neg_div]
    simp only [F, ht, ha]
    rw [hv (d i).1.1 (π i)] at hside
    rcases hτ with ⟨e1, e3, es⟩ | ⟨e1, e3, es⟩
    · rw [hsign, es, hz.1.sign_gluingPerm, hval 1, hval 3, e1, e3]
      push_cast
      linear_combination ((Perm.sign (π i) : ℤ) : ℂ) * hside
    · rw [hsign, es, hz.1.sign_gluingPerm, hval 1, hval 3, e1, e3, hswap]
      push_cast
      linear_combination ((Perm.sign (π i) : ℤ) : ℂ) * hside
  have hF0 : ∏ i, F i ≠ 0 := prod_ne_zero_iff.2 fun i _ => mul_ne_zero
    (Int.cast_ne_zero.2 (Units.ne_zero _)) (div_ne_zero
      (hne _ _ _ ((π i).injective.ne (by decide))) (mul_ne_zero
        (hne _ _ _ ((π i).injective.ne (by decide))) (hne _ _ _ ((π i).injective.ne (by decide)))))
  have hshift : ∏ i, F (i + 1) = ∏ i, F i := Equiv.prod_comp (Equiv.addRight 1) F
  rw [prod_congr rfl fun i _ => hF i, prod_mul_distrib, prod_mul_distrib] at hshift
  have hL := hz.2.2.2 L
  rw [IdealDeveloping.holonomy_eq_prod L (fun t => (hz.2.1 t).1) fun t => (hz.2.1 t).2] at hL
  have hL' : ∏ i, edgeParameters (z (d i).1.1) (leadingEdge (π i)).parameterIndex ^
      (-(Perm.sign (π i) : ℤ)) = 1 := hL
  rw [hL', mul_one] at hshift
  exact mul_eq_right₀ hF0 |>.1 hshift

/-- **The decoration of spinors over the vertices of fitting translates**, for complete shapes:
matrices `g` place the standard spinors and transitions carry them to multiples of those glued to
them. -/
theorem exists_decoration_of_fit {z : T.Tet → ℂ} (hz : T.IsCompleteShape z)
    (g : T.Tet → SL(2, ℂ)) (trans : T.Tet → Fin 4 → SL(2, ℂ))
    (hinv : ∀ t b, trans (T.neighbourSide t b).1 (T.neighbourSide t b).2 = (trans t b)⁻¹)
    (hex : ∀ t a b, a ≠ b → ∃ l : ℂ, l ≠ 0 ∧
      (trans t b : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          ((g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor (z t) a) =
        l • ((g (T.neighbourSide t b).1 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ
          stdSpinor (z (T.neighbourSide t b).1) (T.gluingPerm t b a))) :
    ∃ D : T.Decoration, D.trans = trans ∧
      (∀ t a, ∃ k : ℂ, k ≠ 0 ∧
        D.v t a = k • ((g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor (z t) a)) ∧
      ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2) := by
  classical
  let v₀ : T.Tet → Fin 4 → Fin 2 → ℂ := fun t a =>
    (g t : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ stdSpinor (z t) a
  have hv0 : ∀ t a, v₀ t a ≠ 0 := fun t a => mulVec_ne_zero _ (stdSpinor_ne_zero _ _)
  have hom : ∀ t a b, omega (v₀ t a) (v₀ t b) = omega (stdSpinor (z t) a) (stdSpinor (z t) b) :=
    fun t a b => omega_mulVec _ _ _
  have hne : ∀ t a b, a ≠ b → omega (v₀ t a) (v₀ t b) ≠ 0 := fun t a b h => by
    rw [hom]
    exact omega_stdSpinor_ne_zero (hz.2.1 t).1 (hz.2.1 t).2 h
  have hmul : ∀ (B C : SL(2, ℂ)) (u : Fin 2 → ℂ), ((B * C : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
      *ᵥ u = (B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((C : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) :=
    fun B C u => by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
  have hex' : ∀ d : T.CuspDart, ∃ l : ℂ, l ≠ 0 ∧
      (trans d.1.1 d.1.2.2 : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀ d.1.1 d.1.2.1 =
        l • v₀ (CuspDart.rev d).1.1 (CuspDart.rev d).1.2.1 := fun d =>
    hex d.1.1 d.1.2.1 d.1.2.2 d.2
  choose l hl hle using hex'
  have hlrev : ∀ d, l (CuspDart.rev d) * l d = 1 := fun d => by
    have h1 := hle (CuspDart.rev d)
    rw [CuspDart.rev_rev d, show trans (CuspDart.rev d).1.1 (CuspDart.rev d).1.2.2 =
      (trans d.1.1 d.1.2.2)⁻¹ from hinv _ _] at h1
    have h2 := congrArg (fun u => ((trans d.1.1 d.1.2.2)⁻¹ : SL(2, ℂ)).1 *ᵥ u) (hle d)
    simp only [Matrix.mulVec_smul, ← hmul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_mulVec, h1, smul_smul] at h2
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (hv0 d.1.1 d.1.2.1)
    have h3 := congrFun h2 i
    rw [Pi.smul_apply, smul_eq_mul] at h3
    exact mul_right_cancel₀ hi (by rw [mul_comm (l _)]; linear_combination -h3)
  have hred : ∀ (n : ℕ) (d : Fin (n + 1) → T.CuspDart),
      (∀ i, ((CuspDart.rev (d i)).1.1, (CuspDart.rev (d i)).1.2.1) =
        ((d (i + 1)).1.1, (d (i + 1)).1.2.1)) →
      (∀ i, d (i + 1) ≠ CuspDart.rev (d i)) →
      ∏ i, Units.mk0 (l (d i) ^ 2) (pow_ne_zero _ (hl _)) = 1 := by
    intro n d hs hb
    refine Units.ext ?_
    simp only [Units.coe_prod, Units.val_mk0, Units.val_one]
    refine prod_multiplier_eq_one hz v₀ hne (fun t π => ?_) (fun d => l d ^ 2)
      (fun d b c hb hc => ?_) n d hs hb
    · simp only [spinorSide, hom]
      exact spinorSide_stdSpinor (hz.2.1 t).1 (hz.2.1 t).2 π
    · have hw : ∀ (x y : T.CuspDart), y.1.1 = x.1.1 → y.1.2.2 = x.1.2.2 →
          omega (v₀ x.1.1 x.1.2.1) (v₀ x.1.1 y.1.2.1) = l x * l y *
            omega (v₀ (T.neighbourSide x.1.1 x.1.2.2).1 (T.gluingPerm x.1.1 x.1.2.2 x.1.2.1))
              (v₀ (T.neighbourSide x.1.1 x.1.2.2).1 (T.gluingPerm x.1.1 x.1.2.2 y.1.2.1)) := by
        intro x y ht hb'
        have ex := hle x
        have ey := hle y
        rw [ht, hb'] at ey
        rw [← omega_mulVec (trans x.1.1 x.1.2.2), ex, ey]
        simp only [CuspDart.rev, ht, hb', omega, Pi.smul_apply, smul_eq_mul]
        ring
      have hab := hw d ⟨(d.1.1, b, d.1.2.2), hb⟩ rfl rfl
      have hac := hw d ⟨(d.1.1, c, d.1.2.2), hc⟩ rfl rfl
      have hbc := hw ⟨(d.1.1, b, d.1.2.2), hb⟩ ⟨(d.1.1, c, d.1.2.2), hc⟩ rfl rfl
      have := hl d
      have := hl ⟨(d.1.1, b, d.1.2.2), hb⟩
      have := hl ⟨(d.1.1, c, d.1.2.2), hc⟩
      simp only [spinorSide]
      rw [hab, hac, hbc]
      field_simp
  obtain ⟨p, hp⟩ := Combinatorics.exists_dartPotential
    (src := fun d : T.CuspDart => (d.1.1, d.1.2.1)) CuspDart.rev_rev CuspDart.rev_ne
    (μ := fun d => Units.mk0 (l d ^ 2) (pow_ne_zero _ (hl _)))
    (fun d => eq_inv_of_mul_eq_one_left (Units.ext (by
      simp [← mul_pow, hlrev d]))) hred
  have hc : ∀ x, ∃ c : ℂ, c ^ 2 = p x := fun x => IsAlgClosed.exists_pow_nat_eq _ two_pos
  choose c hc using hc
  have hc0 : ∀ x, c x ≠ 0 := fun x h => (p x).ne_zero (by rw [← hc x, h, zero_pow two_ne_zero])
  have hsq : ∀ (k : ℂ) u, sqVec (k • u) = k ^ 2 • sqVec u := fun k u => by
    ext i
    fin_cases i <;> simp [sqVec] <;> ring
  have hsmul : ∀ (k k' : ℂ) u u', omega (k • u) (k' • u') = k * k' * omega u u' :=
      fun k k' u u' => by
    simp only [omega, Pi.smul_apply, smul_eq_mul]
    ring
  let D : T.Decoration :=
    { v := fun t a => c (t, a) • v₀ t a
      trans := trans
      omega_ne := fun t a b h => by
        rw [hsmul]
        exact mul_ne_zero (mul_ne_zero (hc0 _) (hc0 _)) (hne t a b h)
      parallel := fun t b a h => by
        have e := hle ⟨(t, a, b), h⟩
        have e' := hp ⟨(t, a, b), h⟩
        simp only [CuspDart.rev] at e e'
        rw [adjoint_sqVec, Matrix.mulVec_smul, e, smul_smul, hsq, hsq, mul_pow, hc, hc, e',
          Units.val_mul, Units.val_mk0] }
  refine ⟨D, rfl, fun t a => ⟨c (t, a), hc0 _, rfl⟩, fun t => ?_⟩
  have := hz.2.1 t
  have h0 := hc0 (t, 0); have h1 := hc0 (t, 1); have h2 := hc0 (t, 2); have h3 := hc0 (t, 3)
  simp only [Decoration.pairProd, Decoration.w, D, hsmul, hom, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  simp [stdSpinor, omega]
  field_simp

/-- **The decoration of a developing map of complete shapes.** -/
theorem exists_decoration {z : T.Tet → ℂ} (hz : T.IsCompleteShape z) {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hdev : T.HasDevelopingHolonomy z ρ) :
    ∃ (γ : ∀ t, Path.Homotopic.Quotient x₀ (T.centre t)) (D : T.Decoration),
      (∀ f, (D.trans (T.side (f, false)).1 (T.side (f, false)).2 :
          Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = ρ (T.crossingLoop γ f)) ∧
      (∀ t b, D.trans (T.neighbourSide t b).1 (T.neighbourSide t b).2 = (D.trans t b)⁻¹) ∧
      ∀ t, z t = -(D.pairProd t 1 / D.pairProd t 2) := by
  classical
  obtain ⟨-, γ, g, hA⟩ := hdev
  choose A hAρ hfit using hA
  let trans : T.Tet → Fin 4 → SL(2, ℂ) := fun t b =>
    if (T.side.symm (t, b)).2 then (A (T.side.symm (t, b)).1)⁻¹ else A (T.side.symm (t, b)).1
  have hinv : ∀ t b, trans (T.neighbourSide t b).1 (T.neighbourSide t b).2 = (trans t b)⁻¹ := by
    intro t b
    obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
    obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
    cases i <;> simp [trans, neighbourSide_side_false, neighbourSide_side_true]
  have hmul : ∀ (B C : SL(2, ℂ)) (u : Fin 2 → ℂ), ((B * C : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ)
      *ᵥ u = (B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ((C : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ u) :=
    fun B C u => by rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mulVec_mulVec]
  obtain ⟨D, hD, -, hshape⟩ := exists_decoration_of_fit hz g trans hinv fun t a b hab => by
    obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
    obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
    cases i
    · obtain ⟨l, hl, e⟩ := exists_smul_of_moebiusAtInfinity (hfit f a hab)
      refine ⟨l, hl, ?_⟩
      rw [hmul] at e
      simp only [trans, neighbourSide_side_false, gluingPerm_side_false, Prod.mk.eta,
        Equiv.symm_apply_apply, Bool.false_eq_true, if_false]
      exact e
    · obtain ⟨l, hl, e⟩ := exists_smul_of_moebiusAtInfinity (hfit f ((T.perm f).symm a) fun h =>
        hab (by rw [← T.perm_apex f, ← h, Equiv.apply_symm_apply]))
      rw [Equiv.apply_symm_apply, hmul] at e
      refine ⟨l⁻¹, inv_ne_zero hl, ?_⟩
      have e' := congrArg (fun u => ((A f)⁻¹ : SL(2, ℂ)).1 *ᵥ u) e
      simp only [Matrix.mulVec_smul, ← hmul, ← mul_assoc, inv_mul_cancel, one_mul] at e'
      simp only [trans, neighbourSide_side_true, gluingPerm_side_true, Prod.mk.eta,
        Equiv.symm_apply_apply, if_true]
      rw [e', smul_smul, inv_mul_cancel₀ hl, one_smul, hmul]
  refine ⟨γ, D, fun f => ?_, fun t b => by rw [hD]; exact hinv t b, hshape⟩
  simpa [hD, trans] using hAρ f

end TuraevViro.GluedTetrahedra

end
