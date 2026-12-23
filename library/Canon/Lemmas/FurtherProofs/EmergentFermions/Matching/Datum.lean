import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Trivialisation
import Canon.Lemmas.StatementNotions.Supercohomology.Extension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Associahedron

/-!
# Scalars of pentagonators from cocycles

A supercohomology cocycle on a group, which a central involution and right translations change by
fermion parity alone, and bits whose coboundary is its Majorana layer give the cochains of an
associator and the scalars of a pentagonator of a fermion delooping. The laws of the cocycle are the
laws of the scalars.

## Main definitions

* `FurtherProofs.EmergentFermions.IsShiftInvariant`: the invariance of the cocycle.
* `FurtherProofs.EmergentFermions.IsDatum`: the cochains and scalars belong to the cocycle.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

theorem closedFermion_closed {ι : Type} {i : ι → ι → ZMod 2} {t n : ι → ι → ι → ZMod 2}
    {β : ι → ι → ι → ι → ZMod 2} (ht : ∀ a b c d, t b c d + t a c d + t a b d + t a b c = 0)
    (hi : ∀ p q r, n p q r = i q r + i p r + i p q)
    (hβ : ∀ a b c d e, β b c d e + β a c d e + β a b d e + β a b c e + β a b c d =
      fermionCoboundary t n a b c d e) (a b c d e : ι) :
    closedFermion i t n β b c d e + closedFermion i t n β a c d e + closedFermion i t n β a b d e +
      closedFermion i t n β a b c e + closedFermion i t n β a b c d = 0 := by
  have h := hβ a b c d e
  have h1 := ht a b c d
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [closedFermion, fermionCoboundary, hi] at *
  linear_combination h + i d e * h1 + (i d e * (i c d + i b d + i b c + i a d + i a c + i a b) +
    (t a b c + (i b c + i a c + i a b)) * (i c e + i c d)) * h2

theorem sign_eq_root (e : ZMod 2) : sign e = (root (2 * (2 * lift e)) : ℂˣ) := by
  obtain rfl | rfl := bit_cases e
  · simp [lift, root_zero]
  · rw [← neg_one_pow_val]
    simp [ZMod.val_one]

theorem pairScalar_eq_root (e a b b' : ZMod 2) :
    pairScalar e a b b' = (root (pairRoot e a b b') : ℂˣ) := by
  rw [pairScalar, pairRoot, sign_eq_root, root_sub, Units.val_div_eq_div_val]
  obtain h | h := bit_cases (e * b * b')
  · simp [h, lift, root_zero]
  · rw [h, ← imaginaryUnit_pow_val]
    simp [ZMod.val_one, imaginaryUnit]

theorem mul_root_eq {a b c d e f : ℂˣ} {E X n₀ n₁ n₂ n₃ n₄ n₅ : ZMod 8}
    (h : a / b * c / d * e / f = root E) (h' : E + (n₀ - n₁ + n₂ - n₃ + n₄ - n₅) = X) :
    a * root n₀ * (c * root n₂) * (e * root n₄) =
      root X * (b * root n₁ * (d * root n₃) * (f * root n₅)) := by
  rw [← h', root_add, ← h, root_sub, root_add, root_sub, root_add, root_sub]
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_div]
  abel

variable {K : Type} [Group K] {c : CentralInvolution K}

/-- The bits of the steps between elements of a group. -/
def stepBit (i : K → ZMod 2) (k l : K) : ZMod 2 := i (k * l⁻¹)

variable (c) in
/-- A cocycle on a group that right translations and the involution change by fermion parity
alone. -/
structure IsShiftInvariant (z : Supersimplex K) : Prop where
  pullback_shift {κ : Type} (v : κ → K) (f : κ → ZMod 2) (g : K) :
    ∃ r, pullback (fun a => c.shift (f a) (v a * g)) z = translate r (pullback v z)

theorem CentralInvolution.shift_inv (e : ZMod 2) (k : K) : (c.shift e k)⁻¹ = c.shift e k⁻¹ :=
  inv_eq_of_mul_eq_one_right (by
    rw [c.shift_mul_shift, mul_inv_cancel, CharTwo.add_self_eq_zero, c.shift_zero])

namespace IsShiftInvariant

variable {z : Supersimplex K} (hz : IsShiftInvariant c z)
include hz

theorem majorana (e₁ e₂ e₃ : ZMod 2) (k l m g : K) :
    z.majorana (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g)) =
      z.majorana k l m := by
  obtain ⟨r, h⟩ := hz.pullback_shift ![k, l, m] ![e₁, e₂, e₃] g
  exact congrArg (fun y => y.majorana 0 1 2) h

theorem twist (e₁ e₂ e₃ : ZMod 2) (k l m g : K) :
    Supercocycle.twist z.parity (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g)) =
      Supercocycle.twist z.parity k l m := by
  obtain ⟨r, h⟩ := hz.pullback_shift ![k, l, m] ![e₁, e₂, e₃] g
  refine (congrArg (fun y => Supercocycle.twist y.parity 0 1 2) h).trans ?_
  exact congrFun (congrFun (congrFun (twist_add _ r) 0) 1) 2

theorem fermion (e₁ e₂ e₃ e₄ : ZMod 2) (k l m n g : K) :
    z.fermion (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g))
      (c.shift e₄ (n * g)) = z.fermion k l m n := by
  obtain ⟨r, h⟩ := hz.pullback_shift ![k, l, m, n] ![e₁, e₂, e₃, e₄] g
  exact congrArg (fun y => y.fermion 0 1 2 3) h

theorem phase (e₁ e₂ e₃ e₄ e₅ : ZMod 2) (k l m n o g : K) :
    z.phase (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g)) (c.shift e₄ (n * g))
      (c.shift e₅ (o * g)) = z.phase k l m n o := by
  obtain ⟨r, h⟩ := hz.pullback_shift ![k, l, m, n, o] ![e₁, e₂, e₃, e₄, e₅] g
  exact congrArg (fun y => y.phase 0 1 2 3 4) h

end IsShiftInvariant

/-- The cochains of an associator and the scalars of a pentagonator that belong to a cocycle on a
group and to bits whose coboundary is the Majorana layer. -/
structure IsDatum (z : Supersimplex K) (i : K → ZMod 2) (x : AssociatorCochain c)
    (L : K → K → K → K → ℂˣ) : Prop where
  bit_shift (e : ZMod 2) (k : K) : i (c.shift e k) = i k + e
  majorana : z.majorana = Supercocycle.twist (stepBit i)
  twist (k l g : K) : x.twist k l =
    Supercocycle.twist z.parity (k * (l * g)) (l * g) g + z.majorana (k * (l * g)) (l * g) g
  charge (k l m g : K) : x.charge k l m =
    closedFermion (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion
      (k * (l * (m * g))) (l * (m * g)) (m * g) g
  phase (k l m n g : K) : L k l m n =
    z.phase (k * (l * (m * (n * g)))) (l * (m * (n * g))) (m * (n * g)) (n * g) g *
      root (trivialisationRoot (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion
        (k * (l * (m * (n * g)))) (l * (m * (n * g))) (m * (n * g)) (n * g) g)

namespace IsDatum

variable {z : Supersimplex K} {i : K → ZMod 2} {x : AssociatorCochain c}
  {L : K → K → K → K → ℂˣ} (h : IsDatum z i x L)
include h

theorem majorana_apply (k l m : K) :
    z.majorana k l m = stepBit i l m + stepBit i k m + stepBit i k l :=
  congrFun (congrFun (congrFun h.majorana k) l) m

theorem twist_apply (k l m : K) : x.twist (k * l⁻¹) (l * m⁻¹) =
    Supercocycle.twist z.parity k l m + z.majorana k l m := by
  simpa using h.twist (k * l⁻¹) (l * m⁻¹) m

theorem charge_apply (k l m n : K) :
    x.charge (k * l⁻¹) (l * m⁻¹) (m * n⁻¹) =
      closedFermion (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion k l m n := by
  simpa using h.charge (k * l⁻¹) (l * m⁻¹) (m * n⁻¹) n

theorem phase_apply (k l m n o : K) :
    L (k * l⁻¹) (l * m⁻¹) (m * n⁻¹) (n * o⁻¹) = z.phase k l m n o * root
      (trivialisationRoot (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion
        k l m n o) := by
  simpa using h.phase (k * l⁻¹) (l * m⁻¹) (m * n⁻¹) (n * o⁻¹) o

omit h in
theorem shift_mul_inv_shift (e e' : ZMod 2) (k l g : K) :
    c.shift e (k * g) * (c.shift e' (l * g))⁻¹ = c.shift (e + e') (k * l⁻¹) := by
  rw [c.shift_inv, c.shift_mul_shift]
  simp

theorem stepBit_shift (e e' : ZMod 2) (k l g : K) :
    stepBit i (c.shift e (k * g)) (c.shift e' (l * g)) = stepBit i k l + (e + e') := by
  rw [stepBit, shift_mul_inv_shift, h.bit_shift, stepBit]

theorem majorana_shift (e₁ e₂ e₃ : ZMod 2) (k l m g : K) :
    z.majorana (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g)) =
      z.majorana k l m := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  simp only [h.majorana_apply, h.stepBit_shift]
  linear_combination (e₁ + e₂ + e₃) * h2

theorem twist_shift (e₁ e₂ e₃ : ZMod 2) (k l m g : K) :
    Supercocycle.twist z.parity (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g)) =
      Supercocycle.twist z.parity k l m := by
  have h1 := h.twist_apply (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g))
  rw [shift_mul_inv_shift, shift_mul_inv_shift, x.twist_shift, h.twist_apply,
    h.majorana_shift] at h1
  exact (add_right_cancel h1).symm

theorem fermion_shift (e₁ e₂ e₃ e₄ : ZMod 2) (k l m n g : K) :
    z.fermion (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g))
      (c.shift e₄ (n * g)) = z.fermion k l m n := by
  have h1 := h.charge_apply (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g))
    (c.shift e₄ (n * g))
  rw [shift_mul_inv_shift, shift_mul_inv_shift, shift_mul_inv_shift, x.charge_shift,
    h.charge_apply, h.twist_apply] at h1
  simp only [closedFermion, h.twist_shift, h.majorana_shift, h.stepBit_shift] at h1
  linear_combination -h1

/-- The scalars of a pentagonator change as they should under the involution exactly if the phases
do not change. -/
theorem exists_phase_shift (e₁ e₂ e₃ e₄ e₅ : ZMod 2) (k l m n o g : K) :
    let a := x.charge (k * l⁻¹) (l * m⁻¹) (m * n⁻¹) +
      x.twist (k * l⁻¹) (l * m⁻¹) * (e₃ + e₄)
    ∃ r : ℂˣ, (L (c.shift (e₁ + e₂) (k * l⁻¹)) (c.shift (e₂ + e₃) (l * m⁻¹))
        (c.shift (e₃ + e₄) (m * n⁻¹)) (c.shift (e₄ + e₅) (n * o⁻¹)) : ℂ) *
        (sign ((e₄ + e₅) * a) * pairScalar (e₄ + e₅) (x.charge (k * l⁻¹) (l * n⁻¹) (n * o⁻¹))
          (x.twist (k * l⁻¹) (l * n⁻¹)) (x.twist (l * m⁻¹) (m * n⁻¹)) *
          sign ((e₄ + e₅) * a * (x.twist (k * l⁻¹) (l * n⁻¹) + x.twist (l * m⁻¹) (m * n⁻¹)))) =
        z.phase (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g))
          (c.shift e₄ (n * g)) (c.shift e₅ (o * g)) * r ∧
      (L (k * l⁻¹) (l * m⁻¹) (m * n⁻¹) (n * o⁻¹) : ℂ) *
        (sign ((e₃ + e₄) * x.charge (k * m⁻¹) (m * n⁻¹) (n * o⁻¹) *
            x.twist (k * l⁻¹) (l * m⁻¹)) *
          pairScalar (e₄ + e₅) (x.charge (k * m⁻¹) (m * n⁻¹) (n * o⁻¹))
            (x.twist (k * m⁻¹) (m * n⁻¹)) (x.twist (k * l⁻¹) (l * m⁻¹))) =
        z.phase k l m n o * r := by
  intro a
  let v : Fin 7 → K := ![k, l, m, n, o, k, k]
  let f : Fin 7 → ZMod 2 := ![e₁, e₂, e₃, e₄, e₅, 0, 0]
  let y := pullback v z
  have h1 := trivialisationRoot_shift (i := fun a b => stepBit i (v a) (v b))
    (i' := fun a b => stepBit i (v a) (v b) + (f a + f b)) (f := f)
    (twist_closed y.parity) (fun a b d => h.majorana_apply (v a) (v b) (v d))
    (fun a b => rfl) y.coboundary_fermion id
  have h2 := h.phase_apply (c.shift e₁ (k * g)) (c.shift e₂ (l * g)) (c.shift e₃ (m * g))
    (c.shift e₄ (n * g)) (c.shift e₅ (o * g))
  have h3 := h.phase_apply k l m n o
  simp only [shift_mul_inv_shift, trivialisationRoot, closedFermion, h.twist_shift,
    h.majorana_shift, h.fermion_shift, h.stepBit_shift] at h2
  refine ⟨_, Eq.trans ?_ (congrArg (fun r => (z.phase (c.shift e₁ (k * g)) (c.shift e₂ (l * g))
    (c.shift e₃ (m * g)) (c.shift e₄ (n * g)) (c.shift e₅ (o * g)) : ℂ) * (root r : ℂˣ)) h1), ?_⟩
  · rw [root_add, Units.val_mul, ← mul_assoc (z.phase _ _ _ _ _ : ℂ), ← Units.val_mul]
    refine congrArg₂ (fun u v : ℂ => u * v) (congrArg Units.val h2) ?_
    rw [sign_eq_root, sign_eq_root, pairScalar_eq_root, ← Units.val_mul, ← Units.val_mul,
      ← root_add, ← root_add]
    simp only [a, h.charge_apply, h.twist_apply]
    rfl
  · rw [root_add, Units.val_mul, ← mul_assoc (z.phase _ _ _ _ _ : ℂ), ← Units.val_mul]
    refine congrArg₂ (fun u v : ℂ => u * v) (congrArg Units.val h3) ?_
    rw [sign_eq_root, pairScalar_eq_root, ← Units.val_mul, ← root_add]
    simp only [h.charge_apply, h.twist_apply]
    rfl

theorem congr {z' : Supersimplex K}
    (h₁ : Supercocycle.twist z'.parity = Supercocycle.twist z.parity)
    (h₂ : z'.majorana = z.majorana) (h₃ : z'.fermion = z.fermion) (h₄ : z'.phase = z.phase) :
    IsDatum z' i x L := by
  obtain ⟨a, b, d, e, f⟩ := h
  rw [← h₁, ← h₂] at d
  rw [← h₁, ← h₂, ← h₃] at e f
  rw [← h₂] at b
  rw [← h₄] at f
  exact ⟨a, b, d, e, f⟩

theorem isCocycle : x.IsCocycle := by
  intro k l m p
  let A := closedFermion (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion
  have h1 := closedFermion_closed (twist_closed z.parity) h.majorana_apply z.coboundary_fermion
    (k * (l * (m * p))) (l * (m * p)) (m * p) p 1
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h.charge k l m p, h.charge k (l * m) p 1, h.charge l m p 1, h.charge (k * l) m p 1,
    h.charge k l (m * p) 1]
  simp only [mul_assoc, mul_one]
  linear_combination h1 - (A (k * (l * (m * p))) (m * p) p 1 +
    A (k * (l * (m * p))) (l * (m * p)) (m * p) 1) * h2

theorem isPentagonScalar (hz : IsShiftInvariant c z) :
    FermionDelooping.IsPentagonScalar x L := by
  intro e₁ e₂ e₃ e₄ k l m p
  obtain ⟨r, h1, h2⟩ := h.exists_phase_shift (e₁ + (e₂ + (e₃ + e₄))) (e₂ + (e₃ + e₄)) (e₃ + e₄)
    e₄ 0 (k * (l * (m * p))) (l * (m * p)) (m * p) p 1 1
  rw [hz.phase, ← h2] at h1
  simpa [mul_assoc, CharTwo.add_cancel_right] using h1

theorem isShiftInvariant (hL : FermionDelooping.IsPentagonScalar x L) : IsShiftInvariant c z := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  refine ⟨fun {κ} v f g => ?_⟩
  let t a b := z.parity (c.shift (f a) (v a * g)) (c.shift (f b) (v b * g)) + z.parity (v a) (v b)
  have ht (a b d : κ) : t b d + t a d + t a b = 0 := by
    have h1 := h.twist_shift (f a) (f b) (f d) (v a) (v b) (v d) g
    simp only [Supercocycle.twist, t] at *
    linear_combination h1 +
      (z.parity (v b) (v d) + z.parity (v a) (v d) + z.parity (v a) (v b)) * h2
  obtain hκ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty κ
  · exact ⟨0, Supersimplex.ext (funext isEmptyElim) (funext isEmptyElim) (funext isEmptyElim)
      (funext isEmptyElim)⟩
  refine ⟨fun a => t a o, Supersimplex.ext ?_ ?_ ?_ ?_⟩ <;> funext a b
  · change z.parity (c.shift (f a) (v a * g)) (c.shift (f b) (v b * g)) =
      z.parity (v a) (v b) + (t a o + t b o)
    linear_combination ht a b o - (z.parity (v a) (v b) + t a o + t b o) * h2
  · exact funext fun d => h.majorana_shift _ _ _ _ _ _ _
  · exact funext fun d => funext fun e => h.fermion_shift _ _ _ _ _ _ _ _ _
  · funext d e k
    obtain ⟨r, h3, h4⟩ := h.exists_phase_shift (f a) (f b) (f d) (f e) (f k) (v a) (v b) (v d)
      (v e) (v k) g
    have h5 := hL (f a + f b) (f b + f d) (f d + f e) (f e + f k) (v a * (v b)⁻¹) (v b * (v d)⁻¹)
      (v d * (v e)⁻¹) (v e * (v k)⁻¹)
    have hm (p q r : K) : p * q⁻¹ * (q * r⁻¹) = p * r⁻¹ := by simp [mul_assoc]
    simp only [hm] at h5
    exact Units.ext (mul_right_cancel₀ r.ne_zero (h3.symm.trans (h5.trans h4)))

theorem isAssociahedronScalar : FermionDelooping.IsAssociahedronScalar x L := by
  intro k l m p q
  let w : Fin 7 → K :=
    ![k * (l * (m * (p * q))), l * (m * (p * q)), m * (p * q), p * q, q, 1, 1]
  have h1 := trivialisationRoot_coboundary (i := stepBit i) (twist_closed z.parity)
    h.majorana_apply z.coboundary_fermion w
  have h2 := z.coboundary_phase (w 0) (w 1) (w 2) (w 3) (w 4) (w 5)
  rw [phaseCoboundary_eq_root] at h2
  have p0 := h.phase l m p q 1
  have p1 := h.phase (k * l) m p q 1
  have p2 := h.phase k (l * m) p q 1
  have p3 := h.phase k l (m * p) q 1
  have p4 := h.phase k l m (p * q) 1
  have p5 := h.phase k l m p q
  have a1 := h.charge (k * l * m) p q 1
  have a2 := h.charge k l m (p * q)
  have a3 := h.charge k (l * m * p) q 1
  have a4 := h.charge l m p q
  have a5 := h.charge k l (m * (p * q)) 1
  have a6 := h.charge m p q 1
  have b1 := h.twist k l (m * (p * q))
  simp only [mul_assoc, mul_one] at p0 p1 p2 p3 p4 p5 a1 a2 a3 a4 a5 a6 b1
  rw [mul_assoc k l m, mul_assoc l m p, p0, p1, p2, p3, p4, p5, a1, a2, a3, a4, a5, a6, b1, add_mul,
    ← add_assoc, sign_eq_root]
  exact_mod_cast mul_root_eq h2 h1

end IsDatum

theorem div_root_eq {a b c d e f : ℂˣ} {E X n₀ n₁ n₂ n₃ n₄ n₅ : ZMod 8}
    (h : a * c * e = root X * (b * d * f)) (h' : E + (n₀ - n₁ + n₂ - n₃ + n₄ - n₅) = X) :
    a / root n₀ / (b / root n₁) * (c / root n₂) / (d / root n₃) * (e / root n₄) / (f / root n₅) =
      root E := by
  have h1 : a / b * c / d * e / f = root X := by
    rw [← mul_inv_eq_iff_eq_mul] at h
    rw [← h]
    refine Additive.ofMul.injective ?_
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  rw [← eq_sub_iff_add_eq] at h'
  rw [h', root_sub, ← h1, root_sub, root_add, root_sub, root_add, root_sub]
  refine Additive.ofMul.injective ?_
  simp only [ofMul_mul, ofMul_div]
  abel

/-- Cochains of an associator with scalars that obey the laws come from a cocycle. -/
theorem exists_isDatum {x : AssociatorCochain c} {L : K → K → K → K → ℂˣ} (hx : x.IsCocycle)
    (hL : FermionDelooping.IsAssociahedronScalar x L) {i : K → ZMod 2}
    (hi : ∀ e k, i (c.shift e k) = i k + e) : ∃ z, IsDatum z i x L := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  have hm (k l m : K) : k * l⁻¹ * (l * m⁻¹) = k * m⁻¹ := by simp [mul_assoc]
  let n := Supercocycle.twist (stepBit i)
  let b k l m := x.twist (k * l⁻¹) (l * m⁻¹)
  let t k l m := b k l m + n k l m
  let β k l m o := x.charge (k * l⁻¹) (l * m⁻¹) (m * o⁻¹) + b k l m * stepBit i m o
  let N := trivialisationRoot (stepBit i) t n β
  have hn := twist_closed (stepBit i)
  have hb (k l m o : K) : b l m o + b k m o + b k l o + b k l m = 0 := by
    have h1 := hx.twist (k * l⁻¹) (l * m⁻¹) (m * o⁻¹)
    simp only [hm] at h1
    linear_combination h1 + (b k m o + b k l m) * h2
  have ht (k l m o : K) : t l m o + t k m o + t k l o + t k l m = 0 := by
    linear_combination hb k l m o + hn k l m o
  have hγ : Supercocycle.twist (fun k l => t k l 1) = t := by
    funext k l m
    change t l m 1 + t k m 1 + t k l 1 = t k l m
    linear_combination ht k l m 1 - t k l m * h2
  have hβ (k l m o q : K) : β l m o q + β k m o q + β k l o q + β k l m q + β k l m o =
      fermionCoboundary t n k l m o q := by
    have h1 := hx (k * l⁻¹) (l * m⁻¹) (m * o⁻¹) (o * q⁻¹)
    simp only [hm] at h1
    change _ = (b k l m + n k l m + n k l m) *
      (stepBit i o q + stepBit i m q + stepBit i m o)
    linear_combination h1 + stepBit i o q * hb k l m o + (x.charge (k * m⁻¹) (m * o⁻¹) (o * q⁻¹) +
      x.charge (k * l⁻¹) (l * m⁻¹) (m * q⁻¹) - b k l m * stepBit i o q - n k l m *
        (stepBit i o q + stepBit i m q + stepBit i m o)) * h2
  have hA : closedFermion (stepBit i) t n β =
      fun k l m o => x.charge (k * l⁻¹) (l * m⁻¹) (m * o⁻¹) := by
    funext k l m o
    simp only [closedFermion, β, t]
    linear_combination (b k l m * stepBit i m o + n k l m * stepBit i m o) * h2
  obtain ⟨z, hz₁, hz₂, hz₃, hz₄⟩ : ∃ z : Supersimplex K, Supercocycle.twist z.parity = t ∧
      z.majorana = n ∧ z.fermion = β ∧ z.phase = fun k l m o q =>
        L (k * l⁻¹) (l * m⁻¹) (m * o⁻¹) (o * q⁻¹) / root (N k l m o q) := by
    refine ⟨{
      parity := fun k l => t k l 1
      twistCocycle := _
      twist_coboundary := twist_closed _
      twistCocycle_eq := rfl
      majorana := n
      fermion := β
      phase := _
      majorana_coboundary := hn
      fermion_coboundary := ?_
      phase_coboundary := ?_ }, hγ, rfl, rfl, rfl⟩ <;> rw [hγ]
    · exact hβ
    · intro k l m o q r
      rw [phaseCoboundary_eq_root]
      have h1 := trivialisationRoot_coboundary (i := stepBit i) (n := n) ht (fun _ _ _ => rfl) hβ
        ![k, l, m, o, q, r, r]
      have h3 := hL (k * l⁻¹) (l * m⁻¹) (m * o⁻¹) (o * q⁻¹) (q * r⁻¹)
      simp only [hm] at h3
      refine div_root_eq (Units.ext (h3.trans ?_)) h1
      rw [sign_eq_root, hA]
      refine congrArg (fun e => ((root (2 * (2 * lift e)) : ℂˣ) : ℂ) * _) ?_
      simp only [cupOneSelf, t, b, Matrix.cons_val]
      linear_combination -n k l m * x.charge (m * o⁻¹) (o * q⁻¹) (q * r⁻¹) * h2
  have hg (k l : K) : k * l * l⁻¹ = k := mul_inv_cancel_right k l
  refine ⟨z, hi, hz₂, fun k l g => ?_, fun k l m g => ?_, fun k l m o g => ?_⟩
  · have h1 : b (k * (l * g)) (l * g) g = x.twist k l := by simp only [b, hg]
    rw [hz₁, hz₂]
    linear_combination -h1 - n (k * (l * g)) (l * g) g * h2
  · rw [hz₁, hz₂, hz₃, hA]
    simp only [hg]
  · rw [hz₁, hz₂, hz₃, hz₄]
    simp only [hg]
    exact (div_mul_cancel _ _).symm

theorem IsShiftInvariant.exists_isDatum {z : Supersimplex K} (hz : IsShiftInvariant c z)
    {i : K → ZMod 2} (hi : ∀ e k, i (c.shift e k) = i k + e)
    (hn : z.majorana = Supercocycle.twist (stepBit i)) :
    ∃ (x : AssociatorCochain c) (L : K → K → K → K → ℂˣ), IsDatum z i x L := by
  let B k l m := Supercocycle.twist z.parity k l m + z.majorana k l m
  let A := closedFermion (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion
  let N := trivialisationRoot (stepBit i) (Supercocycle.twist z.parity) z.majorana z.fermion
  have hs (k l g : K) : stepBit i (k * g) (l * g) = stepBit i k l := by simp [stepBit]
  have ht (k l m g : K) : Supercocycle.twist z.parity (k * g) (l * g) (m * g) =
      Supercocycle.twist z.parity k l m := by
    simpa using hz.twist 0 0 0 k l m g
  have hm (k l m g : K) : z.majorana (k * g) (l * g) (m * g) = z.majorana k l m := by
    simpa using hz.majorana 0 0 0 k l m g
  have hf (k l m n g : K) : z.fermion (k * g) (l * g) (m * g) (n * g) = z.fermion k l m n := by
    simpa using hz.fermion 0 0 0 0 k l m n g
  have hB (k l m g : K) : B (k * g) (l * g) (m * g) = B k l m := by
    simp only [B, ht, hm]
  have hA (k l m n g : K) : A (k * g) (l * g) (m * g) (n * g) = A k l m n := by
    simp only [A, closedFermion, ht, hm, hf, hs]
  have hN (k l m n o g : K) : N (k * g) (l * g) (m * g) (n * g) (o * g) = N k l m n o := by
    simp only [N, trivialisationRoot, closedFermion, hs, ht, hm, hf]
  let x : AssociatorCochain c :=
    { twist := fun k l => B (k * l) l 1
      charge := fun k l m => A (k * (l * m)) (l * m) m 1
      twist_shift := fun e e' k l => by
        have h1 := hz.twist (e + e') e' 0 (k * l) l 1 1
        have h2 := hz.majorana (e + e') e' 0 (k * l) l 1 1
        simp only [mul_one, c.shift_zero] at h1 h2
        simp only [c.shift_mul_shift, B, h1, h2]
      charge_shift := fun e e' e'' k l m => by
        have h1 := hz.fermion (e + (e' + e'')) (e' + e'') e'' 0 (k * (l * m)) (l * m) m 1 1
        have h2 := hz.twist (e + (e' + e'')) (e' + e'') e'' (k * (l * m)) (l * m) m 1
        have h3 := hz.majorana (e + (e' + e'')) (e' + e'') e'' (k * (l * m)) (l * m) m 1
        have h4 := hB (k * l) l 1 m
        have h5 : stepBit i (c.shift e'' m) 1 = stepBit i m 1 + e'' := by simp [stepBit, hi]
        simp only [mul_one, one_mul, c.shift_zero, mul_assoc] at h1 h2 h3 h4
        simp only [c.shift_mul_shift, A, closedFermion, h1, h2, h3, h5]
        rw [← h4]
        ring }
  refine ⟨x, fun k l m n => z.phase (k * (l * (m * n))) (l * (m * n)) (m * n) n 1 *
    root (N (k * (l * (m * n))) (l * (m * n)) (m * n) n 1), hi, hn, fun k l g => ?_,
    fun k l m g => ?_, fun k l m n g => ?_⟩
  · have h := hB (k * l) l 1 g
    simp only [mul_assoc, one_mul] at h
    exact h.symm
  · have h := hA (k * (l * m)) (l * m) m 1 g
    simp only [mul_assoc, one_mul] at h
    exact h.symm
  · have h1 := hz.phase 0 0 0 0 0 (k * (l * (m * n))) (l * (m * n)) (m * n) n 1 g
    have h2 := hN (k * (l * (m * n))) (l * (m * n)) (m * n) n 1 g
    simp only [c.shift_zero, mul_assoc, one_mul] at h1 h2
    rw [h1]
    exact congrArg (fun n => _ * root n) h2.symm

end FurtherProofs.EmergentFermions
