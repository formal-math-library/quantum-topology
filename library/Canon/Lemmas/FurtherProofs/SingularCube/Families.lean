/-
Maps made of the numbers of complete families.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.OfMatrices
import Canon.Lemmas.FurtherProofs.SingularCube.TimesSigns

/-!
# Maps made of the numbers of complete families

The events between the elements of a partial order have times.  The families over the spaces of
the times have numbers, which are matrices, and the boundary of such a matrix is the sum over the
faces of the space.

## Main result

* `FurtherProofs.SingularCube.exists_sum_comp_eq_of_isCut`: the sums of the products of the
  matrices, after a change of signs.
-/

open Module Finset

noncomputable section

namespace FurtherProofs.SingularCube

/-- **The maps of complete families.**  The pairs `u < v` of a partial order have events `C v u`,
and for `u < w < v` these are first those of `v` and `w` and then those of `w` and `u`.  After a
change of signs the matrices `K` and the differentials `d` are maps `f`.  If the boundary of the
matrix `K v u` of the family over the times of the events and a matrix `D` are the sum over its
faces, oriented as faces, then the products of the maps from `v` to `u` add up to `± D`.  The
orientations determine the changed signs `s` up to signs of the elements. -/
theorem exists_sum_comp_eq_of_isCut {V : Type*} [Fintype V] [DecidableEq V] [PartialOrder V]
    [OrderTop V] [DecidableLT V] {E : Type} [Fintype E] [DecidableEq E] {C : V → V → Finset E}
    (hC : ∀ ⦃v w u⦄, u < w → w < v → IsCut (C v w) (C w u) (C v u)) {r : V → ℕ}
    (hr : ∀ ⦃v u⦄, u < v → (C v u).Nonempty ∧ r v = r u + (C v u).card) {G : V → Type*}
    [∀ v, Fintype (G v)] {d : ∀ v, G v → G v → ℤ} (hd : ∀ v x y, ∑ s, d v x s * d v s y = 0)
    (K : ∀ v u, G v → G u → ℤ) {θ : V → V → V → ℤˣ}
    (hθ : ∀ ⦃v w w' u⦄, u < w' → w' < w → w < v →
      θ v w u * θ w w' u = θ v w' u * θ v w w') (b : ℤˣ) :
    ∃ (f : ∀ v u, (G v →₀ ℤ) →+ (G u →₀ ℤ)) (s : V → V → ℤˣ),
      (∀ v, f v v = (-1 : ℤ) ^ r v • ofMatrix (d v)) ∧ (∀ v u, ¬u ≤ v → f v u = 0) ∧
      (∀ v u, u < v → f v u = (s v u : ℤ) • ofMatrix (K v u)) ∧
      (∀ ⦃v w u⦄ (h : u < w) (h' : w < v),
        (s v w * s w u * s v u : ℤ) = (-1) ^ r u * b * θ v w u * (hC h h').sign) ∧
      (∀ v, ∑ w, (f w v).comp (f v w) = 0) ∧
      ∀ v u, u < v → ∀ D : G v → G u → ℤ,
        (∀ x y, let n := finrank ℝ (Times (C v u))
          ∑ w : {w // u < w ∧ w < v},
              (hC w.2.1 w.2.2).sign * (θ v w u * ∑ s, K v w x s * K w u s y) =
            b * (-1) ^ n * (∑ s, d v x s * K v u s y +
              (-1) ^ (n + 1) * ∑ s, K v u x s * d u s y) + D x y) →
        ∃ s : ℤˣ, ∑ w, (f w u).comp (f v w) = (s : ℤ) • ofMatrix D := by
  let σ (v w u : V) : ℤˣ :=
    if h : u < w ∧ w < v then ⟨(hC h.1 h.2).sign, (hC h.1 h.2).sign, (hC h.1 h.2).sign_mul_self,
      (hC h.1 h.2).sign_mul_self⟩ else 1
  have hσ {v w u : V} (h1 : u < w) (h2 : w < v) : (σ v w u : ℤ) = (hC h1 h2).sign := by
    simp [σ, h1, h2]
  obtain ⟨f, s, h1, h2, h3, hs, h4, h5⟩ := exists_sum_comp_eq r hd K
    (fun v w u => b * θ v w u * σ v w u)
    fun v w w' u huw' hw'w hwv => by
      have e : σ v w u * σ w w' u = (-1) ^ (r w' + r u) * (σ v w' u * σ v w w') := by
        refine Units.ext ?_
        push_cast
        rw [hσ (huw'.trans hw'w) hwv, hσ huw' hw'w, hσ huw' (hw'w.trans hwv), hσ hw'w hwv,
          (hC hw'w hwv).sign_mul_sign (hC huw' (hw'w.trans hwv)) (hC huw' hw'w)
            (hC (huw'.trans hw'w) hwv), (hr huw').2, add_right_comm, pow_add _ (r u + r u),
          Even.neg_one_pow ⟨r u, rfl⟩, one_mul]
      calc _ = b * b * (θ v w u * θ w w' u) * (σ v w u * σ w w' u) := by ac_rfl
        _ = _ := by
          rw [e, hθ huw' hw'w hwv]
          ac_rfl
  refine ⟨f, s, h1, h2, h3, fun v w u h h' => ?_, h4,
    fun v u huv D hK => h5 v u huv D b fun x y => ?_⟩
  · have h6 := congrArg Units.val (hs h h')
    push_cast at h6
    rw [h6, hσ h h', mul_assoc, mul_assoc, mul_assoc]
  have hb : (b * b : ℤ) = 1 := congrArg Units.val (Int.units_mul_self b)
  have h5 := hK x y
  have h6 := finrank_times (hr huv).1
  set n := finrank ℝ (Times (C v u))
  have h7 : ((-1) ^ n * (-1) ^ n : ℤ) = 1 := by rw [← pow_add, Even.neg_one_pow ⟨n, rfl⟩]
  rw [sum_subtype (p := fun w => u < w ∧ w < v) _ (by simp), (hr huv).2, ← h6,
    show r u + (n + 1) + r u + 1 = n + 2 * (r u + 1) by ring, pow_add, pow_mul, neg_one_sq, one_pow,
    mul_one]
  calc _ = b * ∑ w : {w // u < w ∧ w < v},
        (hC w.2.1 w.2.2).sign * (θ v w u * ∑ s, K v w x s * K w u s y) := by
        rw [mul_sum]
        refine sum_congr rfl fun w _ => ?_
        push_cast
        rw [hσ w.2.1 w.2.2]
        ring
    _ = _ := by
        rw [h5]
        linear_combination (-1) ^ n * (∑ s, d v x s * K v u s y +
          (-1) ^ (n + 1) * ∑ s, K v u x s * d u s y) * hb - (∑ s, K v u x s * d u s y) * h7

end FurtherProofs.SingularCube
