/-
Loops in lens spaces and their lifts.
-/
import Canon.Lemmas.Covering.LoopLines
import Canon.Lemmas.FloerLinks.Greene.DualClass
import Canon.Lemmas.Manifold3.LensSpace.SmoothModel

/-!
# Loops in lens spaces

A loop of period `2π` in the lens space `L(p, q)` lifts to a line in the 3-sphere which a deck
transformation `(z, w) ↦ (ζ ^ a z, ζ ^ (q a) w)` moves along itself, and the loop is determined up
to free homotopy by the number `a` modulo `p`.

## Main results

* `FurtherTheorems.BergeKnots.exists_line`: every loop has such a line.
* `FurtherTheorems.BergeKnots.exists_homotopy`: the loops of two lines with one `a` are freely
  homotopic.
* `FurtherTheorems.BergeKnots.modEq_of_homotopy`: freely homotopic loops have one `a` modulo `p`.
* `FurtherTheorems.BergeKnots.rightPoint_add`, `FurtherTheorems.BergeKnots.leftPoint_add`: the numbers `a`
  of the loops that run along the two cores.
-/

open Metric Topology Manifold3 Manifold3.ComplexSphere
open scoped unitInterval Real

noncomputable section

namespace FurtherTheorems.BergeKnots

/-- The deck transformation `(z, w) ↦ (ζ ^ a z, ζ ^ (q a) w)` of the lens space `L(p, q)`. -/
abbrev turn (p : ℕ) (q a : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  rot (Circle.exp (2 * π / p) ^ a) (Circle.exp (2 * π / p) ^ (q * a)) x

variable {p : ℕ} {q : ℤ}

/-- A periodic map is one of the circle. -/
theorem exists_circleMap {X : Type*} [TopologicalSpace X] {γ : ℝ → X} (hγ : Continuous γ)
    (hper : Function.Periodic γ (2 * π)) : ∃ c : C(Circle, X), ∀ t, c (Circle.exp t) = γ t := by
  have hq : IsQuotientMap Circle.exp :=
    Circle.isAddQuotientCoveringMap_exp.isOpenQuotientMap.isQuotientMap
  have hf : Function.FactorsThrough (⟨γ, hγ⟩ : C(ℝ, X)) Circle.exp := fun a b h => by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 h
    exact hper.int_mul m b
  exact ⟨hq.lift _ hf, fun t => DFunLike.congr_fun (hq.lift_comp _ hf) t⟩

/-- Deck transformations do not change the point of the lens space. -/
theorem mk_turn (a : ℤ) (x : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    LensSpace.mk p q (turn p q a x) = LensSpace.mk p q x :=
  ((LensSpace.mk_eq_mk_iff p q _ _).2 ⟨a, rfl, rfl⟩).symm

/-- The sphere covers the lens space. -/
theorem isQuotientCoveringMap (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) :
    @IsQuotientCoveringMap _ _ _ _ (LensSpace.mk p q) (Subgroup.zpowers (Circle.exp (2 * π / p))) _
      (cyclicMulAction (Circle.exp (2 * π / p)) q) :=
  isQuotientCoveringMap_of_cyclic isQuotientMap_quotient_mk'
    (Circle.isPrimitiveRoot_exp_two_pi_div p hp.ne') hp hq (LensSpace.mk_eq_mk_iff p q)

/-- Every loop of period `2π` is the image of a line. -/
theorem exists_line (hp : 0 < p) (hq : IsCoprime (p : ℤ) q) {γ : ℝ → LensSpace p q}
    (hγ : Continuous γ) (hper : Function.Periodic γ (2 * π)) :
    ∃ (Γ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) (a : ℤ), Continuous Γ ∧
      (∀ t, LensSpace.mk p q (Γ t) = γ t) ∧ ∀ t, Γ (t + 2 * π) = turn p q a (Γ t) := by
  let _ := cyclicMulAction (Circle.exp (2 * π / p)) q
  obtain ⟨c, hc⟩ := exists_circleMap hγ hper
  obtain ⟨L, ⟨_, a, rfl⟩, hL, hLa, hLc⟩ := (isQuotientCoveringMap hp hq).exists_loopLine c
  refine ⟨fun t => L (t / (2 * π)), a, hL.comp (by fun_prop), fun t => ?_, fun t => ?_⟩
  · refine (hLc _).trans ((congrArg (fun x => c (Circle.exp x)) ?_).trans (hc t))
    field_simp
  · refine (congrArg L (show (t + 2 * π) / (2 * π) = t / (2 * π) + 1 by field_simp)).trans
      ((hLa _).trans ?_)
    show rot (Circle.exp (2 * π / p) ^ a) ((Circle.exp (2 * π / p) ^ a) ^ q) _ = _
    rw [← zpow_mul, mul_comm a q]

/-- The loops of two lines that are moved by one deck transformation are freely homotopic. -/
theorem exists_homotopy (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {Γ Δ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} {a : ℤ} (hΓ : Continuous Γ)
    (hΔ : Continuous Δ) (hΓa : ∀ t, Γ (t + 2 * π) = turn p q a (Γ t))
    (hΔa : ∀ t, Δ (t + 2 * π) = turn p q a (Δ t)) :
    ∃ F : C(I × ℝ, LensSpace p q), (∀ t, F (0, t) = LensSpace.mk p q (Γ t)) ∧
      (∀ t, F (1, t) = LensSpace.mk p q (Δ t)) ∧ ∀ s t, F (s, t + 2 * π) = F (s, t) := by
  let _ := cyclicMulAction (Circle.exp (2 * π / p)) q
  have := simplyConnectedSpace
  have hcov := isQuotientCoveringMap hp hq
  have hper : ∀ {Λ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1},
      (∀ t, Λ (t + 2 * π) = turn p q a (Λ t)) →
        Function.Periodic (fun t => LensSpace.mk p q (Λ t)) (2 * π) := fun h t =>
    (congrArg (LensSpace.mk p q) (h t)).trans (mk_turn a _)
  obtain ⟨c, hc⟩ := exists_circleMap (hcov.isCoveringMap.continuous.comp hΓ) (hper hΓa)
  obtain ⟨d, hd⟩ := exists_circleMap (hcov.isCoveringMap.continuous.comp hΔ) (hper hΔa)
  have hsmul : ∀ {Λ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1},
      (∀ t, Λ (t + 2 * π) = turn p q a (Λ t)) → ∀ t, Λ (2 * π * (t + 1)) =
        (⟨Circle.exp (2 * π / p) ^ a, a, rfl⟩ : Subgroup.zpowers (Circle.exp (2 * π / p))) •
          Λ (2 * π * t) := fun h t => by
    rw [mul_add, mul_one, h]
    show _ = rot (Circle.exp (2 * π / p) ^ a) ((Circle.exp (2 * π / p) ^ a) ^ q) _
    rw [← zpow_mul, mul_comm a q]
  obtain ⟨H⟩ := hcov.homotopic_of_loopLines (c := c) (c' := d) (L := fun t => Γ (2 * π * t))
    (L' := fun t => Δ (2 * π * t)) (hΓ.comp (by fun_prop)) (hsmul hΓa) (fun t => (hc _).symm)
    (hΔ.comp (by fun_prop)) (hsmul hΔa) fun t => (hd _).symm
  refine ⟨H.toContinuousMap.comp (.prodMap (.id I) Circle.exp),
    fun t => (H.apply_zero _).trans (hc t), fun t => (H.apply_one _).trans (hd t),
    fun s t => congrArg (fun x => H (s, x)) ?_⟩
  exact Circle.periodic_exp t

/-- Freely homotopic loops have lines that are moved by one deck transformation. -/
theorem modEq_of_homotopy (hp : 0 < p) (hq : IsCoprime (p : ℤ) q)
    {Γ Δ : ℝ → sphere (0 : EuclideanSpace ℂ (Fin 2)) 1} {a b : ℤ} (hΓ : Continuous Γ)
    (hΔ : Continuous Δ) (hΓa : ∀ t, Γ (t + 2 * π) = turn p q a (Γ t))
    (hΔb : ∀ t, Δ (t + 2 * π) = turn p q b (Δ t)) (F : C(I × ℝ, LensSpace p q))
    (h0 : ∀ t, F (0, t) = LensSpace.mk p q (Γ t)) (h1 : ∀ t, F (1, t) = LensSpace.mk p q (Δ t))
    (hF : ∀ s t, F (s, t + 2 * π) = F (s, t)) : a ≡ b [ZMOD p] :=
  FloerLinks.Greene.HasExponent.modEq_of_homotopy isQuotientMap_quotient_mk' hp hq
    (LensSpace.mk_eq_mk_iff p q) F F.continuous
    (fun s => (congrArg (fun t => F (s, t)) (zero_add _)).symm.trans (hF s 0))
    ⟨⟨Γ, hΓ⟩, fun t _ => (h0 t).symm, by simpa using hΓa 0⟩
    ⟨⟨Δ, hΔ⟩, fun t _ => (h1 t).symm, by simpa using hΔb 0⟩

/-- The point `(0, exp (i t))` of the circle `z = 0`. -/
def rightPoint (t : ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[0, Complex.exp (t * Complex.I)], by
    simp [EuclideanSpace.norm_eq, Complex.norm_exp_ofReal_mul_I]⟩

/-- The point `(exp (i t), 0)` of the circle `w = 0`. -/
def leftPoint (t : ℝ) : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[Complex.exp (t * Complex.I), 0], by
    simp [EuclideanSpace.norm_eq, Complex.norm_exp_ofReal_mul_I]⟩

/-- The circle `z = 0` is continuous. -/
@[fun_prop]
theorem continuous_rightPoint : Continuous rightPoint := by
  unfold rightPoint
  fun_prop

/-- The circle `w = 0` is continuous. -/
@[fun_prop]
theorem continuous_leftPoint : Continuous leftPoint := by
  unfold leftPoint
  fun_prop

/-- Turning a circle by `k` of its `p` parts. -/
theorem exp_add (k : ℤ) (t : ℝ) : (Circle.exp (k * (t + 2 * π) / p) : ℂ) =
    (Circle.exp (2 * π / p) ^ k : Circle) * (Circle.exp (k * t / p) : ℂ) := by
  rw [← Circle.exp_zsmul, ← Circle.coe_mul, ← Circle.exp_add, zsmul_eq_mul]
  congr 2
  ring

/-- The line that runs over `k` times the core `z = 0` is moved by `b`, where `q b` is `k`. -/
theorem rightPoint_add {b k : ℤ} (h : q * b ≡ k [ZMOD p]) (t : ℝ) :
    rightPoint (k * (t + 2 * π) / p) = turn p q b (rightPoint (k * t / p)) := by
  refine (rot_eq_iff.2 ⟨by simp [rightPoint], ?_⟩).symm
  rw [zpow_eq_zpow_of_modEq (Circle.exp_two_pi_div_pow_self p) h]
  exact exp_add k t

/-- The line that runs over `k` times the core `w = 0` is moved by `k`. -/
theorem leftPoint_add (k : ℤ) (t : ℝ) :
    leftPoint (k * (t + 2 * π) / p) = turn p q k (leftPoint (k * t / p)) :=
  (rot_eq_iff.2 ⟨exp_add k t, by simp [leftPoint]⟩).symm

end FurtherTheorems.BergeKnots

end
