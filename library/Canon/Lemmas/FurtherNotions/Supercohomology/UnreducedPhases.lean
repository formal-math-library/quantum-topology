import Canon.Lemmas.StatementNotions.Supercohomology.Extension

/-!
# The exponents in the law of the phases are reduced modulo two

The coboundary of the phases of a supercohomology cocycle contains powers of the imaginary unit,
whose exponents are sums of values of the lower layers.  Wang and Gu reduce these sums modulo two.
Without the reduction the law is inconsistent: there are lower layers over which it has no solution,
although the law with the reduction has one.
-/

open StatementNotions Supercocycle Supersimplex

namespace FurtherNotions.Supercohomology

/-- The coboundary of the phases with sums of zeros and ones as exponents of the imaginary unit, in
place of their remainders modulo two. -/
noncomputable def unreducedPhaseCoboundary {ι : Type} (t : ι → ι → ι → ZMod 2)
    (n : ι → ι → ι → ι → ZMod 2) (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) : ℂˣ :=
  (-1) ^ (t a b c * n c d e f + cupOneSelf n a b c d e f + cupTwo n q a b c d e f +
      t a b d * q b c d e f).val *
    (-1) ^ (q a c d e f * q a b c d f +
      t a c d * (q a b c e f + q a b c d f + q a b c d e)).val *
    imaginaryUnit ^ ((q a b c e f).val * (q a b c d e).val) *
    (-imaginaryUnit) ^
      (((q b c d e f).val + (q a c d e f).val + (q a b d e f).val) * (q a b c d f).val)

/-- The sign by which the two forms of the law differ. -/
theorem unreducedPhaseCoboundary_eq {ι : Type} (t : ι → ι → ι → ZMod 2)
    (n : ι → ι → ι → ι → ZMod 2) (q : ι → ι → ι → ι → ι → ZMod 2) (a b c d e f : ι) :
    unreducedPhaseCoboundary t n q a b c d e f = phaseCoboundary t n q a b c d e f *
      (-1) ^ ((q b c d e f * q a c d e f + q a c d e f * q a b d e f + q a b d e f * q b c d e f) *
        q a b c d f).val := by
  have h1 (x y : ZMod 2) : x.val * y.val = (x * y).val := by
    revert x y
    decide
  have h2 (x y z w : ZMod 2) : (x.val + y.val + z.val) * w.val =
      ((x + y + z) * w).val + 2 * ((x * y + y * z + z * x) * w).val := by
    revert x y z w
    decide
  rw [unreducedPhaseCoboundary, phaseCoboundary, h1, h2, pow_add, pow_mul, neg_sq, imaginaryUnit_sq,
    ← mul_assoc]

/-- Over every Majorana layer on a non-empty set of vertices there is a cocycle. -/
theorem exists_majorana_eq {ι : Type} [Nonempty ι] (p : ι → ι → ZMod 2) (m : ι → ι → ι → ZMod 2)
    (hm : ∀ a b c d, m b c d + m a c d + m a b d + m a b c = 0) :
    ∃ x : Supersimplex ι, x.parity = p ∧ x.majorana = m := by
  obtain ⟨k⟩ := ‹Nonempty ι›
  obtain ⟨n, hn⟩ : ∃ n : ι → ι → ι → ι → ZMod 2, ∀ a b c d e,
      n b c d e + n a c d e + n a b d e + n a b c e + n a b c d =
        fermionCoboundary (twist p) m a b c d e := by
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    refine ⟨fermionCoboundary (twist p) m k, fun a b c d e => ?_⟩
    linear_combination fermionCoboundary_closed (twist_closed p) hm k a b c d e -
      h2 (fermionCoboundary (twist p) m a b c d e)
  have hc := phaseCoboundary_closed (twist_closed p) hm hn
  generalize hu : phaseCoboundary (twist p) n (fermionCoboundary (twist p) m) = u at hc
  let y (v : Fin 6 → ι) : Additive ℂˣ := .ofMul (u (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
  have hy (v : Fin 7 → ι) : Cochain.coboundary y v = 0 := by
    rw [Cochain.eta_seven v, Cochain.coboundary_five]
    exact hc (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
  refine ⟨{
    parity := p
    twistCocycle := _
    twist_coboundary := twist_closed _
    twistCocycle_eq := rfl
    majorana := m
    fermion := n
    phase := fun a b c d e => (y (Fin.cons k ![a, b, c, d, e])).toMul
    majorana_coboundary := hm
    fermion_coboundary := hn
    phase_coboundary := fun a b c d e f => ?_ }, rfl, rfl⟩
  have h := Cochain.coboundary_cons y k ![a, b, c, d, e, f]
  rw [hy, sub_zero, Cochain.coboundary_four] at h
  rw [hu]
  exact h

/-- Without the reduction of the exponents the law of the phases is inconsistent: the Majorana and
fermion layers of some cocycle have no phases that satisfy it. -/
theorem exists_forall_ne_unreducedPhaseCoboundary : ∃ x : Supersimplex (ZMod 2),
    ¬ ∃ ν : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → ℂˣ, ∀ a b c d e f,
      ν b c d e f / ν a c d e f * ν a b d e f / ν a b c e f * ν a b c d f / ν a b c d e =
        unreducedPhaseCoboundary (twist x.parity) x.fermion
          (fermionCoboundary (twist x.parity) x.majorana) a b c d e f := by
  obtain ⟨x, hp, hm⟩ := exists_majorana_eq (ι := ZMod 2) (fun _ _ => 0) (twist (· * ·))
    (twist_closed _)
  refine ⟨x, fun ⟨ν, hν⟩ => ?_⟩
  let q (a b c d e : ZMod 2) : ZMod 2 := twist (· * ·) a b c * twist (· * ·) c d e
  have hq : fermionCoboundary (twist x.parity) x.majorana = q := by
    funext a b c d e
    simp [fermionCoboundary, hp, hm, q, twist]
  let g (a b c d e f : ZMod 2) : ZMod 2 :=
    (q b c d e f * q a c d e f + q a c d e f * q a b d e f + q a b d e f * q b c d e f) *
      q a b c d f
  let r (v : Fin 5 → ZMod 2) : Additive ℂˣ :=
    .ofMul (ν (v 0) (v 1) (v 2) (v 3) (v 4) / x.phase (v 0) (v 1) (v 2) (v 3) (v 4))
  have hr (a b c d e f : ZMod 2) : Cochain.coboundary r ![a, b, c, d, e, f] =
      .ofMul ((-1) ^ (g a b c d e f).val) := by
    rw [Cochain.coboundary_four]
    have h := congrArg₂ (· / ·) (hν a b c d e f) (x.coboundary_phase a b c d e f)
    simp only [unreducedPhaseCoboundary_eq, mul_div_cancel_left, hq] at h
    refine Eq.trans ?_ (congrArg Additive.ofMul h)
    have key (a b c d e f a' b' c' d' e' f' : Additive ℂˣ) :
        a - a' - (b - b') + (c - c') - (d - d') + (e - e') - (f - f') =
          a - b + c - d + e - f - (a' - b' + c' - d' + e' - f') := by abel
    exact key _ _ _ _ _ _ _ _ _ _ _ _
  have h := Cochain.coboundary_coboundary r ![0, 1, 1, 0, 1, 1, 0]
  rw [Cochain.coboundary_five] at h
  simp only [hr] at h
  have h0 : g 1 1 0 1 1 0 = 0 ∧ g 0 1 0 1 1 0 = 0 ∧ g 0 1 1 1 1 0 = 1 ∧ g 0 1 1 0 1 0 = 0 ∧
      g 0 1 1 0 1 1 = 0 := by decide
  simp only [h0] at h
  have h' : (-1 : ℂˣ) ^ 0 / (-1) ^ 0 * (-1) ^ 0 / (-1) ^ 1 * (-1) ^ 0 / (-1) ^ 0 * (-1) ^ 0 = 1 := h
  norm_num [Units.ext_iff] at h'

end FurtherNotions.Supercohomology
