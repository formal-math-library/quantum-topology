/-
The signs of linear equations on a punctured surface that coherent signs of operators give.
-/
import Canon.Lemmas.FloerApplications.Taubes.Systems.ComplexBorders
import Canon.Lemmas.FloerApplications.Taubes.Systems.ComplexClasses

/-!
# The signs of linear equations on a punctured surface

Coherent signs of the operators over a punctured surface give signs of the linear equations there
that are uniquely solvable with further unknowns and equations.  The products of the signs are
relative signs, the signs do not change along paths, and complex linear equations have the sign one.

## Main definition

* `FarFloer.Taubes.SurfaceEnds.signBy W τ c S`: the sign of a system.

## Main results

* `FarFloer.Taubes.SurfaceEnds.AreSigns.mul_eq_sign`: **products of signs.**
* `FarFloer.Taubes.SurfaceEnds.AreSigns.exists_of_norm_sub_le`: **signs do not change.**
* `FarFloer.Taubes.SurfaceEnds.signBy_eq_one`: **complex linear systems.**
-/

universe u

open Complex EmbeddedContact Function MeasureTheory
open FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP (comp_mem_approximable isInvertible_of_norm_sub_lt
  mem_approximable_comp)
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  [T2Space v.Domain] {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- Complex linear equations have complex linear limits. -/
theorem _root_.EmbeddedContact.HasEndLoops.apply_I_mul (h : HasEndLoops σ l A B)
    (hB : ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, B z (I • q) = I * B z q) {p : v.Domain}
    (hp : p ∈ v.punctures) (hA : Periodic (A p) 1) (t : ℝ) (w : ℂ) :
    A p t (I * w) = I * A p t w := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  rw [zero_add]
  have hε' : 0 < ε / (2 * (‖w‖ + 1)) := by positivity
  obtain ⟨R, hR⟩ := exists_endMap (σ p) ((h p hp _ hε').and (eventually_mem_interior p))
  have h1 : R < σ p * (⟨σ p * (R + 1), t⟩ : ℂ).re := by
    have h1 : ((σ p : ℤ) : ℝ) * (σ p : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self (σ p)
    dsimp only
    rw [← mul_assoc, h1, one_mul]
    exact lt_add_one R
  obtain ⟨h2, -, h3, h4⟩ := hR _ h1
  obtain ⟨n, hn⟩ := exists_endCoordinate_endMap h2
  have h5 : A p (endCoordinate v p (σ p) (endMap v p (σ p) ⟨σ p * (R + 1), t⟩)).im = A p t := by
    rw [hn]
    refine (congrArg (A p) ?_).trans (hA.sub_int_mul_eq n)
    simp
  rw [h5] at h3
  have h6 := h3 (w, 0)
  have h7 := h3 (I • (w, 0))
  rw [hB _ h4] at h7
  set e := endTurn v p (σ p) (l p) (endMap v p (σ p) ⟨σ p * (R + 1), t⟩)
  set b := B (endMap v p (σ p) ⟨σ p * (R + 1), t⟩) (w, 0)
  have h8 : A p t (I * w) - I * A p t w =
      e * (I * b) + A p t (I • (w, (0 : ℂ × ℂ))).1 - I * (e * b + A p t (w, (0 : ℂ × ℂ)).1) := by
    have h8 : (I • (w, (0 : ℂ × ℂ))).1 = I * w := rfl
    rw [h8]
    ring
  have h9 : ‖I • (w, (0 : ℂ × ℂ))‖ = ‖w‖ := by
    rw [norm_smul, norm_I, one_mul, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg w)]
  have h10 : ‖(w, (0 : ℂ × ℂ))‖ = ‖w‖ := by
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg w)]
  rw [h9] at h7
  rw [h10] at h6
  rw [h8]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, one_mul]
  have h11 : ε / (2 * (‖w‖ + 1)) * (‖w‖ + 1) = ε / 2 := by field_simp
  linarith

variable [IsManifold 𝓘(ℂ) ω v.Domain] {Y : v.Domain → ℂ} {hY : IsSurfaceField v σ l Y}
  {S S' : SurfaceSystem v} {κ κ' : ℝ}

namespace SurfaceSystem.IsRegular

theorem isEndTerm (h : S.IsRegular hY κ) : IsEndTerm σ l S.limit S.term :=
  ⟨h.isBoundedTerm, fun z hz P => h.norm_le z P hz, h.hasEndLoops⟩

/-- The limits of a regular system. -/
def loops (h : S.IsRegular hY κ) (k : v.punctures) : Loop :=
  ⟨S.limit k, h.isSymmetricLoop k k.2, h.isNondegeneratePotential k k.2⟩

end SurfaceSystem.IsRegular

variable {m n : ℕ} {f f' : Fin m → v.Domain → ℂ} {g g' : Fin n → v.Domain → ℂ}

/-- The operators of systems that differ little. -/
private theorem norm_operator_sub_le (hB : IsBoundedTerm v B) (hB' : IsBoundedTerm v B') {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ z ∈ v.interior, ‖B' z - B z‖ ≤ ε)
    (hf : ∀ i, ‖squareVector hY (f' i) - squareVector hY (f i)‖ ≤ ε)
    (hg : ∀ i, ‖squareVector hY (g' i) - squareVector hY (g i)‖ ≤ ε) :
    ‖SurfaceSystem.operator ⟨B', A, m, n, f', g'⟩ hY hB' -
      SurfaceSystem.operator ⟨B, A, m, n, f, g⟩ hY hB‖ ≤ (m + 1) * ε := by
  refine norm_borderedBy_sub_le hε (ContinuousLinearMap.opNorm_le_bound _ hε fun K =>
    norm_termOperator_sub_le hB' hB hε h K) hf fun j => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun K => ?_
  have h1 : (squareForm hY (g' j) - squareForm hY (g j)) K = ⟪squareVector hY (g' j) -
      squareVector hY (g j), (MetricBundle.trivial (surfaceMetric hY) ℂ).jetValue K⟫ :=
    (inner_sub_left (𝕜 := ℝ) (squareVector hY (g' j)) (squareVector hY (g j)) _).symm
  rw [h1]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hg j) (MetricBundle.norm_jetValue_le K)
    (norm_nonneg _) hε)

namespace SurfaceEnds

variable [CompactSpace v.Domain] {R₀ : ℝ} (W : SurfaceEnds hY R₀)
  (τ : (v.punctures → Loop) → principalOperators hY →
    BorderFunction (MetricBundle.trivial W.metric ℂ).jets (Lp ℂ 2 W.metric.volume)) (c : ℤ)

open Classical in
/-- The sign of a system, from the signs `τ` of the operators with limits at the ends. -/
def signBy (S : SurfaceSystem v) : ℤ :=
  if h : ∃ κ, S.IsRegular hY κ then
    c * τ h.choose_spec.loops h.choose_spec.isEndTerm.principal
      (carried W.jets W.squares (S.operator hY h.choose_spec.isBoundedTerm))
  else 0

variable {τ c}

omit [CompactSpace v.Domain] in
theorem signBy_eq (h : S.IsRegular hY κ) : W.signBy τ c S = c * τ h.loops h.isEndTerm.principal
    (carried W.jets W.squares (S.operator hY h.isBoundedTerm)) :=
  dif_pos ⟨κ, h⟩

theorem corner_carried_mem (h : S.IsRegular hY κ) :
    corner (carried W.jets W.squares (S.operator hY h.isBoundedTerm)) ∈
      W.limitClass h.loops (h.isEndTerm.principal (hY := hY)).1 := by
  rw [W.corner_carried_operator]
  exact W.read_mem_limitClass h.isEndTerm fun _ => rfl

variable {W} {σ₀ : (ℝ → ℂ →L[ℝ] ℂ) → (ℝ → ℂ →L[ℝ] ℂ) →
    BorderFunction CylinderSobolev CylinderSquare} {d : (ℝ → ℂ →L[ℝ] ℂ) → ZMod 2}
  {R : Type*} [LinearOrder R] {r : v.Domain → R} (hτ : W.AreSigns σ₀ d r τ)

namespace AreSigns

include hτ

/-- **Products of signs** are relative signs. -/
theorem mul_eq_sign (hc : c * c = 1) (h : S.IsRegular hY κ) (h' : S'.IsRegular hY κ')
    (hl : ∀ p ∈ v.punctures, S.limit p = S'.limit p)
    (ht : ∀ z ∈ v.interior, ∀ P, S.term z (0, P) = S'.term z (0, P)) :
    W.signBy τ c S * W.signBy τ c S' =
      sign (S.operator hY h.isBoundedTerm) (S'.operator hY h'.isBoundedTerm) := by
  have h1 : h.loops = h'.loops := funext fun k => Subtype.ext (hl k k.2)
  have h2 : h.isEndTerm.principal (hY := hY) = h'.isEndTerm.principal (hY := hY) :=
    Subtype.ext (termOperator_congr h.isEndTerm.firstOrder.isBoundedTerm
      h'.isEndTerm.firstOrder.isBoundedTerm fun z hz =>
        ContinuousLinearMap.ext fun q => ht z hz q.2)
  have h3 := W.corner_carried_mem h
  have h4 := W.corner_carried_mem h'
  rw [← h1, ← h2] at h4
  have h5 := ((hτ.orientsMoving h.loops).orients h.isEndTerm.principal).mul_eq_sign h3 h4
    (isInvertible_carried h.isInvertible) (isInvertible_carried h'.isInvertible)
  rw [W.signBy_eq h, W.signBy_eq h', ← h1, ← h2, mul_mul_mul_comm, hc, one_mul, h5]
  have h6 := comp_mem_approximable W.squares.symm.toContinuousLinearMap
    (mem_approximable_comp (((hτ.orientsMoving h.loops).isOperatorClass
      h.isEndTerm.principal).sub_mem h3 h4) W.jets.toContinuousLinearMap)
  refine sign_comp_prodMap h.isInvertible h'.isInvertible ?_ ⟨W.jets.symm, rfl⟩ ⟨W.squares, rfl⟩
  convert h6 using 1
  ext1 K
  simp [corner_carried]

/-- **The sign does not change** along a segment of invertible operators. -/
private theorem eq_of_segment (h : SurfaceSystem.IsRegular ⟨B, A, m, n, f, g⟩ hY κ)
    (h' : SurfaceSystem.IsRegular ⟨B', A, m, n, f', g'⟩ hY κ')
    (hi : ∀ R ∈ segment ℝ (SurfaceSystem.operator ⟨B, A, m, n, f, g⟩ hY h.isBoundedTerm)
      (SurfaceSystem.operator ⟨B', A, m, n, f', g'⟩ hY h'.isBoundedTerm), R.IsInvertible) :
    W.signBy τ c ⟨B', A, m, n, f', g'⟩ = W.signBy τ c ⟨B, A, m, n, f, g⟩ := by
  have h0 : IsEndTerm σ l A B := h.isEndTerm
  have h0' : IsEndTerm σ l A B' := h'.isEndTerm
  set S := SurfaceSystem.operator ⟨B, A, m, n, f, g⟩ hY h.isBoundedTerm with hS
  set S' := SurfaceSystem.operator ⟨B', A, m, n, f', g'⟩ hY h'.isBoundedTerm with hS'
  let w (t : unitInterval) : principalOperators hY := (h0.segment h0' t.2).principal
  have h1 : Continuous w := by
    refine continuous_induced_rng.2 ?_
    have h1 : Subtype.val ∘ w = fun t : unitInterval => (1 - t.1) • (h0.principal (hY := hY)).1 +
        t.1 • (h0'.principal (hY := hY)).1 := funext (h0.principal_segment h0')
    rw [h1]
    fun_prop
  let T (t : unitInterval) := carried W.jets W.squares ((1 - t.1) • S + t.1 • S')
  have h2 : Continuous T := continuous_const.clm_comp (.clm_comp (by fun_prop) continuous_const)
  have h3 := ((hτ.orientsMoving h.loops).comap h1).eq_of_continuous h2 (fun t => ?_)
    (fun t => ?_) 1 0
  · have h4 : w 0 = h0.principal := Subtype.ext ((h0.principal_segment h0' 0).trans (by simp))
    have h5 : w 1 = h0'.principal := Subtype.ext ((h0.principal_segment h0' 1).trans (by simp))
    have h6 : T 0 = carried W.jets W.squares S := by simp [T]
    have h7 : T 1 = carried W.jets W.squares S' := by simp [T]
    rw [h4, h5, h6, h7] at h3
    rw [W.signBy_eq h, W.signBy_eq h']
    exact congrArg (c * ·) h3
  · have h4 : corner (T t) = W.read (termOperator hY (h0.segment h0' t.2).isBoundedTerm) := by
      have h4 : termOperator hY (h0.segment h0' t.2).isBoundedTerm = (1 - t.1) • corner S +
          t.1 • corner S' := by
        rw [hS, hS', SurfaceSystem.operator, SurfaceSystem.operator, corner_borderedBy,
          corner_borderedBy]
        exact termOperator_segment h0.isBoundedTerm h0'.isBoundedTerm t.1
      rw [h4]
      exact corner_carried _
    rw [h4]
    exact W.read_mem_limitClass (h0.segment h0' t.2) fun _ => rfl
  · exact isInvertible_carried (hi _ (segment_eq_image ℝ S S' ▸ ⟨t.1, t.2, rfl⟩))

/-- **The sign does not change** if the system changes little. -/
theorem exists_of_norm_sub_le (m n : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ ε > 0,
    ∀ (A : v.Domain → ℝ → ℂ →L[ℝ] ℂ) (B B' : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ)
    (f f' : Fin m → v.Domain → ℂ) (g g' : Fin n → v.Domain → ℂ),
      SurfaceSystem.IsRegular ⟨B, A, m, n, f, g⟩ hY κ →
      IsBoundedTerm v B' → (∀ z ∈ v.interior, ∀ P, ‖B' z (0, P)‖ ≤ 1 / 4 * ‖P‖) →
      HasEndLoops σ l A B' → (∀ z ∈ v.interior, ‖B' z - B z‖ ≤ ε) →
      (∀ i, ‖squareVector hY (f' i) - squareVector hY (f i)‖ ≤ ε) →
      (∀ i, ‖squareVector hY (g' i) - squareVector hY (g i)‖ ≤ ε) →
      SurfaceSystem.IsRegular ⟨B', A, m, n, f', g'⟩ hY (κ / 2) ∧
        W.signBy τ c ⟨B', A, m, n, f', g'⟩ = W.signBy τ c ⟨B, A, m, n, f, g⟩ := by
  refine ⟨κ / (2 * (m + 1)), by positivity, fun A B B' f f' g g' h hB' h1 h2 h3 h4 h5 => ?_⟩
  have h6 := norm_operator_sub_le (A := A) h.isBoundedTerm hB' (by positivity) h3 h4 h5
  have h7 : (m + 1) * (κ / (2 * (m + 1))) = κ / 2 := by field_simp
  rw [h7] at h6
  set S := SurfaceSystem.operator ⟨B, A, m, n, f, g⟩ hY h.isBoundedTerm with hS
  set S' := SurfaceSystem.operator ⟨B', A, m, n, f', g'⟩ hY hB' with hS'
  have h8 : ∀ R ∈ segment ℝ S S', R.IsInvertible := fun R hR => by
    refine isInvertible_of_norm_sub_lt h.isInvertible h.le_norm
      (lt_of_le_of_lt ?_ (half_lt_self hκ))
    exact mem_closedBall_iff_norm.1 ((convex_closedBall S (κ / 2)).segment_subset
      (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_iff_norm.2 h6) hR)
  have h9 : SurfaceSystem.IsRegular ⟨B', A, m, n, f', g'⟩ hY (κ / 2) := by
    refine ⟨hB', fun z P hz => h1 z hz P, h.isSymmetricLoop, h.isNondegeneratePotential, h2, h.even,
      h8 S' (right_mem_segment ℝ S S'), half_pos hκ, fun x => ?_⟩
    have h9 := (S' - S).le_of_opNorm_le h6 x
    have h10 := norm_sub_norm_le (S x) (S' x)
    rw [norm_sub_rev] at h10
    have h11 := h.le_norm x
    rw [sub_apply] at h9
    linarith
  exact ⟨h9, hτ.eq_of_segment h h9 h8⟩

end AreSigns

/-- **Complex linear systems** have the sign one. -/
theorem signBy_eq_one (hm : ∀ x (L : principalOperators hY),
      (∀ k t z, (x k).1 t (I * z) = I * (x k).1 t z) →
        L.1 ∘L jetsI (surfaceMetric hY) = squareI (surfaceMetric hY) ∘L L.1 →
          IsMultiple c (W.limitClass x L.1) (τ x L)
            (complexSigns (jetsI W.metric) (squareI W.metric)))
    {b : ValueBorder v.Domain} (h : S.IsRegular hY κ)
    (hS : ∀ z ∈ v.interior, ∀ q : ℂ × ℂ × ℂ, S.term z (I • q) = I * S.term z q)
    (hb : S.border = b.double) : W.signBy τ c S = 1 := by
  have h1 := hm h.loops h.isEndTerm.principal (fun k t w =>
    h.hasEndLoops.apply_I_mul hS k.2 (h.isSymmetricLoop k k.2).periodic t w)
    (termOperator_comp_jetsI hY h.isEndTerm.firstOrder.isBoundedTerm fun z hz q => by
      rw [firstOrder_apply, firstOrder_apply, ← hS z hz]
      exact congrArg _ (Prod.ext (smul_zero I).symm rfl)) _ (W.corner_carried_mem h)
        (isInvertible_carried h.isInvertible)
  rw [W.signBy_eq h, ← h1]
  obtain ⟨B, A, b'⟩ := S
  obtain rfl : b' = b.double := hb
  have h2 := isInvertible_carried (a := W.jets) (b := W.squares) h.isInvertible
  rw [SurfaceSystem.operator, carried_borderedBy] at h2 ⊢
  have hd {k : ℕ} (i : Fin k) (x : Fin 2) : (finProdFinEquiv (i, x)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, x))
  have hr {k : ℕ} (i : Fin k) (x : Fin 2) : (finProdFinEquiv (i, x)).modNat = x :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, x))
  refine complexSigns_borderedBy (jetsI_comp_self _) (squareI_comp_self _)
    (W.read_comp_jetsI (termOperator_comp_jetsI hY h.isBoundedTerm hS)) (fun i => ?_)
      (fun i => ?_) h2
  · have h3 : squareVector hY (b.double.unknown (finProdFinEquiv (i, (1 : Fin 2)))) =
        squareI (surfaceMetric hY)
          (squareVector hY (b.double.unknown (finProdFinEquiv (i, (0 : Fin 2))))) := by
      rw [← squareVector_I_mul]
      simp [ValueBorder.double, hd, hr]
    exact (congrArg W.squares h3).trans (W.squares_squareI _)
  · have h3 : squareForm hY (b.double.equation (finProdFinEquiv (i, (1 : Fin 2)))) =
        -(squareForm hY (b.double.equation (finProdFinEquiv (i, (0 : Fin 2)))) ∘L
          jetsI (surfaceMetric hY)) := by
      rw [← squareForm_I_mul]
      simp [ValueBorder.double, hd, hr]
    refine ContinuousLinearMap.ext fun J => ?_
    obtain ⟨K, rfl⟩ := W.jets.surjective J
    have h4 : jetsI (surfaceMetric hY) (jetsI (surfaceMetric hY) K) = -K :=
      DFunLike.congr_fun (jetsI_comp_self _) K
    simp [h3, ← W.jets_jetsI, h4]

end SurfaceEnds

end FarFloer.Taubes
