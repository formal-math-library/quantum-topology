import Canon.Lemmas.FurtherProofs.ClosedPositivity.OrbitLoop
import Canon.Lemmas.FurtherProofs.ClosedPositivity.OrbitProducts
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Values of arcs

Let `Φ` be a multiplicative value of classes of paths of a space `X`, for instance in the
fundamental group. A map `f` from a simply connected space to `X`, for instance a curve, then has a
value for any two points: that of the image of the paths from the one to the other.

## Main definitions and results

* `IsPathCharacter Φ`: `Φ` is multiplicative;
* `arcValue Φ f a b`: the value of `f` from `a` to `b`;
* `exists_isPathCharacter`: a value in the fundamental group that distinguishes all classes;
* `isConj_arcValue`: homotopic closed curves have conjugate values;
* `arcValue_orbitLoop`: the value of the closed curve of an orbit.
-/

noncomputable section

open Function Surface
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace FurtherProofs.ClosedPositivity

variable {X : Type*} [TopologicalSpace X]

/-- `Φ` takes the composition of classes of paths to the product in `G`. -/
def IsPathCharacter {G : Type*} [Mul G] (Φ : ∀ {a b : X}, Quotient a b → G) : Prop :=
  ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c), Φ (p.trans q) = Φ p * Φ q

/-- A multiplicative value of paths in the fundamental group which distinguishes all classes. -/
theorem exists_isPathCharacter [PathConnectedSpace X] (x₀ : X) :
    ∃ Φ : ∀ {a b : X}, Quotient a b → FundamentalGroup X x₀, IsPathCharacter Φ ∧
      (∀ {a b : X} (p q : Quotient a b), Φ p = Φ q → p = q) ∧
        ∀ p : Quotient x₀ x₀, Φ p = (FundamentalGroup.fromPath p)⁻¹ := by
  obtain ⟨β, hβ⟩ : ∃ β : ∀ a : X, Quotient x₀ a, β x₀ = Path.Homotopic.Quotient.refl x₀ :=
    ⟨fun a => (mk (PathConnectedSpace.somePath x₀ x₀)).symm.trans
      (mk (PathConnectedSpace.somePath x₀ a)), Path.Homotopic.Quotient.symm_trans _⟩
  have hcancel : ∀ {a b c : X} (p : Quotient a b) (q : Quotient b c),
      p.symm.trans (p.trans q) = q := fun p q => by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  have hsymm : ∀ {a b : X} (p : Quotient a b), p.symm.symm = p := fun p => by
    induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
  refine ⟨@fun a b p => FundamentalGroup.fromPath ((β b).trans (p.symm.trans (β a).symm)),
    @fun a b c p q => ?_, @fun a b p q h => ?_, fun p => ?_⟩
  · have h : (p.trans q).symm = q.symm.trans p.symm := by
      induction p using Path.Homotopic.Quotient.ind with | mk γ => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk δ => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
        Path.trans_symm]
    change Path.Homotopic.Quotient.trans _ _ = Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.trans _ _) (Path.Homotopic.Quotient.trans _ _)
    simp only [h, Path.Homotopic.Quotient.trans_assoc, hcancel]
  · have h1 := congrArg (fun r => ((β b).symm.trans r).trans (β a)) h
    simp only [FundamentalGroup.fromPath, FundamentalGroup.fromArrow, hcancel,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl] at h1
    rw [← hsymm p, h1, hsymm]
  · have h : (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ := by
      rw [← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm]
    change Path.Homotopic.Quotient.trans _ _ = p.symm
    rw [hβ, h, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]

variable {E E' G : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] [TopologicalSpace E']
  [SimplyConnectedSpace E'] [Group G] (Φ : ∀ {a b : X}, Quotient a b → G)

/-- The value of the map `f` from `a` to `b`: that of the image of any path. -/
def arcValue (f : C(E, X)) (a b : E) : G := Φ ((mk (PathConnectedSpace.somePath a b)).map f)

omit [Group G] in
/-- The value of a path in `X` that is the image of a path from `a` to `b`. -/
theorem arcValue_eq (f : C(E, X)) {a b : E} (g : Path a b) {x y : X} {p : Path x y}
    (h : ∀ u, p u = f (g u)) : Φ (mk p) = arcValue Φ f a b := by
  obtain rfl : f a = x := by simpa using (h 0).symm
  obtain rfl : f b = y := by simpa using (h 1).symm
  have e : p = g.map f.continuous := Path.ext (funext h)
  rw [arcValue, e, Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic g _)]

omit [Group G] in
/-- The value of a composite. -/
theorem arcValue_comp (f : C(E, X)) (g : C(E', E)) (a b : E') :
    arcValue Φ (f.comp g) a b = arcValue Φ f (g a) (g b) := by
  rw [arcValue, ← Path.Homotopic.Quotient.mk_map]
  exact arcValue_eq Φ f ((PathConnectedSpace.somePath a b).map g.continuous) fun _ => rfl

variable {Φ} (hΦ : IsPathCharacter Φ)
include hΦ

/-- Values are multiplicative. -/
theorem arcValue_mul (f : C(E, X)) (a b c : E) :
    arcValue Φ f a b * arcValue Φ f b c = arcValue Φ f a c := by
  refine (hΦ _ _).symm.trans ?_
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans]
  refine arcValue_eq Φ f ((PathConnectedSpace.somePath a b).trans (PathConnectedSpace.somePath b c))
    fun u => ?_
  rw [← Path.map_trans]
  rfl

/-- The value from a point to itself is trivial. -/
theorem arcValue_self (f : C(E, X)) (a : E) : arcValue Φ f a a = 1 :=
  mul_eq_left.1 (arcValue_mul hΦ f a a a)

/-- The value in the other direction. -/
theorem arcValue_symm (f : C(E, X)) (a b : E) : arcValue Φ f b a = (arcValue Φ f a b)⁻¹ :=
  eq_inv_of_mul_eq_one_right ((arcValue_mul hΦ f a b a).trans (arcValue_self hΦ f a))

/-- The values of a constant map are trivial. -/
theorem arcValue_const (z : X) (a b : E) : arcValue Φ (.const E z) a b = 1 :=
  (arcValue_comp Φ (.const E z) (.const E a) a b).trans (arcValue_self hΦ _ a)

/-- **Homotopic closed curves have conjugate values.** -/
theorem isConj_arcValue {f g : C(ℝ, X)} (h : LoopHomotopic f g) :
    IsConj (arcValue Φ f 0 1) (arcValue Φ g 0 1) := by
  obtain ⟨H, hH, h0, h1, hp⟩ := h
  let K : C(ℝ × ℝ, X) := ⟨H, hH⟩
  have hf : f = K.comp ⟨fun t => (0, t), by fun_prop⟩ := ContinuousMap.ext fun t => (h0 t).symm
  have hg : g = K.comp ⟨fun t => (1, t), by fun_prop⟩ := ContinuousMap.ext fun t => (h1 t).symm
  have hside : arcValue Φ K (0, 0) (1, 0) = arcValue Φ K (0, 1) (1, 1) := by
    have e : K.comp ⟨fun u : ℝ => (u, (0 : ℝ)), by fun_prop⟩ =
        K.comp ⟨fun u : ℝ => (u, (1 : ℝ)), by fun_prop⟩ :=
      ContinuousMap.ext fun u => (hp u 0).symm.trans (congrArg (fun t => H (u, t)) (zero_add 1))
    exact (arcValue_comp Φ K _ 0 1).symm.trans
      ((congrArg (fun k : C(ℝ, X) => arcValue Φ k 0 1) e).trans (arcValue_comp Φ K _ 0 1))
  rw [hf, hg, arcValue_comp, arcValue_comp]
  refine isConj_iff.2 ⟨(arcValue Φ K (0, 0) (1, 0))⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul, hside]
  refine (arcValue_mul hΦ K (0, 0) (0, 1) (1, 1)).trans ?_
  rw [← hside]
  exact (arcValue_mul hΦ K (0, 0) (1, 0) (1, 1)).symm

/-- **The value of the closed curve of an orbit** is the product of the values of its arcs. -/
theorem arcValue_orbitLoop {H : Type*} [Finite H] {σ : Equiv.Perm H} {Q : H → C(ℝ, X)}
    (h : ∀ d, Q d 1 = Q (σ d) 0) {d : H} {γ : C(ℝ, X)}
    (hγ : ∀ u, γ u = orbitLoop σ (fun d => Q d) d u) :
    arcValue Φ γ 0 1 = turn σ (fun d => arcValue Φ (Q d) 0 1) d := by
  have hp : 0 < minimalPeriod σ d :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  have hp' : (minimalPeriod σ d : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have key : ∀ n : ℕ, arcValue Φ γ 0 (n / minimalPeriod σ d) =
      orbitProd σ (fun d => arcValue Φ (Q d) 0 1) n d := fun n => by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_div]
      exact arcValue_self hΦ γ 0
    | succ n ih =>
      rw [orbitProd_add, ← ih, ← arcValue_mul hΦ γ 0 (n / minimalPeriod σ d)]
      congr 1
      let g : Path ((n : ℝ) / minimalPeriod σ d) ((n + 1 : ℕ) / minimalPeriod σ d) :=
        ⟨⟨fun u => (n + u) / minimalPeriod σ d, by fun_prop⟩, by simp, by simp⟩
      let g' : Path (0 : ℝ) 1 := ⟨⟨fun u => u, by fun_prop⟩, rfl, rfl⟩
      refine (arcValue_eq Φ γ g (p := g'.map (Q (σ^[n] d)).continuous) fun u => ?_).symm.trans
        ((arcValue_eq Φ _ g' fun _ => rfl).trans (mul_one _).symm)
      have hu : (minimalPeriod σ d : ℝ) * g u = (n : ℤ) + (u : ℝ) := mul_div_cancel₀ _ hp'
      rw [hγ, orbitLoop, hu, Int.floor_intCast_add, Int.fract_intCast_add]
      rcases u.2.2.eq_or_lt with h1 | h1
      · rw [h1, Int.floor_one, Int.fract_one, add_comm, zpow_one_add, Equiv.Perm.mul_apply,
          zpow_natCast, ← Equiv.Perm.iterate_eq_pow, ← h]
        exact congrArg _ h1
      · rw [Int.floor_eq_zero_iff.2 ⟨u.2.1, h1⟩, Int.fract_eq_self.2 ⟨u.2.1, h1⟩, add_zero,
          zpow_natCast, ← Equiv.Perm.iterate_eq_pow]
        rfl
  have h1 := key (minimalPeriod σ d)
  rwa [div_self hp'] at h1

end FurtherProofs.ClosedPositivity
