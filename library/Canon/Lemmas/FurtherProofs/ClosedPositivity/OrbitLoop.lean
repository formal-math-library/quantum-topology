/-
Closed curves that run through the arcs of an orbit.
-/
import Canon.Lemmas.FurtherProofs.ClosedPositivity.CrossingMap
import Canon.Lemmas.Surface.LoopHomotopic
import Canon.Lemmas.Surface.NormalCurve.Reparam
import Canon.Lemmas.Surface.NormalCurve.ReverseHomotopy
import Canon.Lemmas.Surface.NormalCurve.Strips

/-!
# The closed curve through the arcs of an orbit

Let every element `d` of a finite set carry an arc `Q d` of a space, which ends where the arc of
`σ d` begins, for a permutation `σ`.  The arcs of the orbit of `d` form a closed curve.  A family of
such arcs gives a free homotopy, and the curve is simple if the arcs meet in their ends only.  On a
circle of a state the arc of the other end of an edge is the same arc run backwards; so the closed
curve does not depend on the dart with which it begins, up to its direction.

## Main results

* `FurtherProofs.ClosedPositivity.continuous_orbitLoop`, `periodic_orbitLoop`
* `FurtherProofs.ClosedPositivity.loopHomotopic_orbitLoop`
* `FurtherProofs.ClosedPositivity.exists_eq_add_of_orbitLoop_eq`
* `FurtherProofs.ClosedPositivity.unorientedHomotopic_orbitLoop`
-/

open Set Surface Function

noncomputable section

namespace FurtherProofs.ClosedPositivity

/-! ### Free homotopy of curves without direction -/

section Unoriented

variable {X : Type*} [TopologicalSpace X] {γ γ' γ'' : ℝ → X}

/-- Freely homotopic curves are so without direction. -/
theorem _root_.Surface.LoopHomotopic.unoriented (h : LoopHomotopic γ γ') :
    UnorientedHomotopic γ γ' :=
  ⟨1, Or.inl rfl, by simpa using h⟩

/-- Free homotopy without direction is symmetric. -/
theorem UnorientedHomotopic.symm (h : UnorientedHomotopic γ γ') : UnorientedHomotopic γ' γ := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  have h1 := h.symm.comp_mul hε
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  simpa [← mul_assoc, hεε] using h1

/-- Free homotopy without direction is transitive. -/
theorem UnorientedHomotopic.trans (h : UnorientedHomotopic γ γ')
    (h' : UnorientedHomotopic γ' γ'') : UnorientedHomotopic γ γ'' := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hδ, h'⟩ := h'
  refine ⟨δ * ε, ?_, ?_⟩
  · rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl <;> norm_num
  · simpa [mul_assoc] using h.trans (h'.comp_mul hε)

end Unoriented

/-! ### Orbits -/

variable {H X : Type*} {σ : Equiv.Perm H} {Q : H → ℝ → X} {d : H}

/-- Two powers of a permutation have the same value exactly if the exponents differ by a multiple
of the period. -/
theorem zpow_apply_eq_iff (σ : Equiv.Perm H) (d : H) (k l : ℤ) :
    (σ ^ k) d = (σ ^ l) d ↔ (minimalPeriod σ d : ℤ) ∣ k - l := by
  have h : (σ ^ (k - l)) d = d ↔ (minimalPeriod σ d : ℤ) ∣ k - l :=
    MulAction.zpow_smul_eq_iff_minimalPeriod_dvd (a := σ) (b := d) (n := k - l)
  rw [← h, show k = l + (k - l) by ring, zpow_add, Equiv.Perm.mul_apply, add_sub_cancel_left]
  exact (σ ^ l).injective.eq_iff

/-- The closed curve of an orbit has period one. -/
theorem periodic_orbitLoop : Periodic (orbitLoop σ Q d) 1 := fun u => by
  have h : (minimalPeriod σ d * (u + 1) : ℝ) =
      minimalPeriod σ d * u + (minimalPeriod σ d : ℤ) := by
    push_cast
    ring
  rw [orbitLoop, h, Int.floor_add_intCast, Int.fract_add_intCast,
    (zpow_apply_eq_iff σ d _ ⌊(minimalPeriod σ d : ℝ) * u⌋).2 (by simp), orbitLoop]

/-- The product of two involutions is inverted by the first of them. -/
theorem apply_zpow_apply {α β : H → H} (hα : Involutive α) (hβ : Involutive β)
    (hσ : ∀ d, σ d = β (α d)) (l : ℤ) (d : H) : α ((σ ^ l) d) = (σ ^ (-l)) (α d) := by
  have h : hα.toPerm * σ * (hα.toPerm)⁻¹ = σ⁻¹ := by
    rw [eq_inv_iff_mul_eq_one]
    ext d
    change α (σ (α (σ d))) = d
    rw [hσ, hσ, hα, hβ, hα]
  have h1 := congrArg (fun τ : Equiv.Perm H => τ (α d))
    (conj_zpow (i := l) (a := hα.toPerm) (b := σ))
  rw [h] at h1
  simpa [hα _] using h1.symm

/-- **Two involutions without fixed points.**  An orbit of their product does not contain both ends
of a pair of the first. -/
theorem zpow_apply_ne {α β : H → H} (hα : Involutive α) (hβ : Involutive β) (hα' : ∀ d, α d ≠ d)
    (hβ' : ∀ d, β d ≠ d) (hσ : ∀ d, σ d = β (α d)) (d : H) (k : ℤ) : (σ ^ k) d ≠ α d := by
  intro h
  have h3 := apply_zpow_apply hα hβ hσ
  obtain ⟨l, rfl | rfl⟩ := k.even_or_odd'
  · refine hα' ((σ ^ l) d) ?_
    rw [h3, ← h, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2
    ring
  · refine hβ' (α ((σ ^ l) d)) ?_
    rw [← hσ, h3, ← h, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_one_add]
    congr 2
    ring

variable [TopologicalSpace X]

/-- The closed curves of the orbits of a family of arcs form a continuous family. -/
theorem continuous_orbitLoop_family {T : Type*} [TopologicalSpace T] {Q : H → T × ℝ → X}
    (hQ : ∀ d, ContinuousOn (Q d) (univ ×ˢ Icc 0 1)) (h : ∀ d τ, Q d (τ, 1) = Q (σ d) (τ, 0))
    (d : H) : Continuous fun q : T × ℝ => orbitLoop σ (fun d u => Q d (q.1, u)) d q.2 := by
  have h1 : ∀ j : ℤ, ContinuousOn (fun q : T × ℝ => Q ((σ ^ j) d) (q.1, q.2 - j))
      (univ ×ˢ Icc (j : ℝ) ((j + 1 : ℤ) : ℝ)) := fun j => by
    refine (hQ _).comp (by fun_prop) fun q hq => ⟨mem_univ _, ?_⟩
    obtain ⟨-, h1, h2⟩ := hq
    push_cast at h2
    exact ⟨by simpa using h1, by simp only; linarith⟩
  obtain ⟨G, hG, hGQ⟩ := exists_continuous_of_strips (U := T) (m := 1) (t := fun j : ℤ => (j : ℝ))
    one_pos Int.cast_strictMono (fun j => by push_cast; ring) _ h1 fun j τ => by
      simp only [Int.cast_add, Int.cast_one, add_sub_cancel_left, sub_self]
      rw [h, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
  have h2 : (fun q : T × ℝ => orbitLoop σ (fun d u => Q d (q.1, u)) d q.2) =
      fun q => G (q.1, minimalPeriod σ d * q.2) := by
    funext q
    rw [hGQ ⌊(minimalPeriod σ d : ℝ) * q.2⌋ q.1 _
      ⟨Int.floor_le _, by push_cast; exact (Int.lt_floor_add_one _).le⟩, orbitLoop, Int.fract]
  rw [h2]
  exact hG.comp (by fun_prop)

/-- The closed curve of an orbit is continuous. -/
theorem continuous_orbitLoop (hQ : ∀ d, ContinuousOn (Q d) (Icc 0 1)) (h : ∀ d, Q d 1 = Q (σ d) 0)
    (d : H) : Continuous (orbitLoop σ Q d) := by
  have h1 := continuous_orbitLoop_family (T := Unit) (Q := fun d q => Q d q.2) (σ := σ)
    (fun d => (hQ d).comp (by fun_prop) fun q hq => hq.2) (fun d _ => h d) d
  exact h1.comp (f := fun u : ℝ => ((), u)) (by fun_prop)

/-- **A family of arcs gives a free homotopy** of the closed curves of an orbit. -/
theorem loopHomotopic_orbitLoop {Q : H → ℝ × ℝ → X}
    (hQ : ∀ d, ContinuousOn (Q d) (univ ×ˢ Icc 0 1)) (h : ∀ d τ, Q d (τ, 1) = Q (σ d) (τ, 0))
    (d : H) : LoopHomotopic (orbitLoop σ (fun d u => Q d (0, u)) d)
      (orbitLoop σ (fun d u => Q d (1, u)) d) :=
  ⟨_, continuous_orbitLoop_family hQ h d, fun _ => rfl, fun _ => rfl,
    fun _ t => periodic_orbitLoop t⟩

omit [TopologicalSpace X] in
/-- **The closed curve of an orbit is simple** if its arcs meet in the points which they have to
have in common only. -/
theorem exists_eq_add_of_orbitLoop_eq [Finite H]
    (hinj : ∀ k l : ℤ, ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
      Q ((σ ^ k) d) t = Q ((σ ^ l) d) t' → (σ ^ k) d = (σ ^ l) d ∧ t = t') {u u' : ℝ}
    (h : orbitLoop σ Q d u = orbitLoop σ Q d u') : ∃ k : ℤ, u' = u + k := by
  have hp : 0 < minimalPeriod σ d :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  obtain ⟨h1, h2⟩ := hinj _ _ _ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ _
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ h
  obtain ⟨k, hk⟩ := (zpow_apply_eq_iff σ d _ _).1 h1.symm
  refine ⟨k, ?_⟩
  have hk' : ((⌊(minimalPeriod σ d : ℝ) * u'⌋ : ℤ) : ℝ) - ⌊(minimalPeriod σ d : ℝ) * u⌋ =
      minimalPeriod σ d * k := by exact_mod_cast hk
  rw [Int.fract, Int.fract] at h2
  have hp' : (0 : ℝ) < minimalPeriod σ d := by exact_mod_cast hp
  have h3 : (minimalPeriod σ d : ℝ) * u' = minimalPeriod σ d * (u + k) := by linarith
  exact mul_left_cancel₀ hp'.ne' h3

omit [TopologicalSpace X] in
/-- The points of the closed curve of an orbit are those of its arcs. -/
theorem range_orbitLoop [Finite H] (h : ∀ d, Q d 1 = Q (σ d) 0) :
    range (orbitLoop σ Q d) = ⋃ k : ℤ, Q ((σ ^ k) d) '' Icc 0 1 := by
  have hp : 0 < minimalPeriod σ d :=
    minimalPeriod_pos_of_mem_periodicPts (σ.injective.mem_periodicPts d)
  have hp' : (0 : ℝ) < minimalPeriod σ d := by exact_mod_cast hp
  refine Subset.antisymm ?_ (iUnion_subset fun k => ?_)
  · rintro _ ⟨u, rfl⟩
    exact mem_iUnion.2 ⟨_, _, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, rfl⟩
  · have key : ∀ k : ℤ, ∀ t ∈ Ico (0 : ℝ) 1, Q ((σ ^ k) d) t ∈ range (orbitLoop σ Q d) := by
      intro k t ht
      refine ⟨(k + t) / minimalPeriod σ d, ?_⟩
      have h1 : ⌊(k : ℝ) + t⌋ = k := by
        rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.2 ht, add_zero]
      rw [orbitLoop, mul_div_cancel₀ _ hp'.ne', h1, Int.fract, h1, add_sub_cancel_left]
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h1 | rfl
    · exact key k t ⟨ht.1, h1⟩
    · rw [h, ← Equiv.Perm.mul_apply, ← zpow_one_add]
      exact key _ 0 ⟨le_rfl, one_pos⟩

omit [TopologicalSpace X] in
/-- The closed curve which begins with the second arc. -/
theorem orbitLoop_apply_next [Finite H] (u : ℝ) :
    orbitLoop σ Q (σ d) u = orbitLoop σ Q d (u + 1 / minimalPeriod σ d) := by
  have hd := σ.injective.mem_periodicPts d
  have hp' : (minimalPeriod σ d : ℝ) ≠ 0 := by
    exact_mod_cast (minimalPeriod_pos_of_mem_periodicPts hd).ne'
  rw [orbitLoop, minimalPeriod_apply hd, orbitLoop, mul_add, mul_one_div_cancel hp',
    Int.floor_add_one, Int.fract_add_one, zpow_add_one, Equiv.Perm.mul_apply]

omit [TopologicalSpace X] in
/-- The closed curve which begins with the first arc run backwards. -/
theorem orbitLoop_apply_involution [Finite H] {α β : H → H} (hα : Involutive α)
    (hβ : Involutive β) (hσ : ∀ d, σ d = β (α d)) (h : ∀ d, Q d 1 = Q (σ d) 0)
    (hQα : ∀ d u, Q (α d) u = Q d (1 - u)) (u : ℝ) :
    orbitLoop σ Q (α d) u = orbitLoop σ Q d (1 / minimalPeriod σ d - u) := by
  have hd := σ.injective.mem_periodicPts d
  have hp' : (minimalPeriod σ d : ℝ) ≠ 0 := by
    exact_mod_cast (minimalPeriod_pos_of_mem_periodicPts hd).ne'
  have h1 : ∀ l : ℤ, (σ ^ l) (α d) = α ((σ ^ (-l)) d) := fun l => by
    rw [apply_zpow_apply hα hβ hσ, neg_neg]
  have h2 : minimalPeriod σ (α d) = minimalPeriod σ d := by
    refine Nat.dvd_antisymm ?_ ?_
    · have h3 := (zpow_apply_eq_iff σ (α d) (minimalPeriod σ d) 0).1 (by
        rw [h1, h1, (zpow_apply_eq_iff σ d _ (-0)).2 (by simp)])
      exact Int.natCast_dvd_natCast.1 (by simpa using h3)
    · have h3 := (zpow_apply_eq_iff σ d (-minimalPeriod σ (α d)) (-0)).1 (hα.injective (by
        rw [← h1, ← h1, (zpow_apply_eq_iff σ (α d) _ 0).2 (by simp)]))
      exact Int.natCast_dvd_natCast.1 (by simpa using h3)
  have h4 : (minimalPeriod σ d : ℝ) * (1 / minimalPeriod σ d - u) = 1 - minimalPeriod σ d * u := by
    rw [mul_sub, mul_one_div_cancel hp']
  rw [orbitLoop, orbitLoop, h2, h4, h1, hQα]
  set v := (minimalPeriod σ d : ℝ) * u
  rcases (Int.fract_nonneg v).eq_or_lt with h0 | h0
  · have hv : v = (⌊v⌋ : ℤ) := by rw [Int.fract] at h0; linarith
    have e1 : ⌊1 - v⌋ = -⌊v⌋ + 1 := by
      rw [hv, Int.floor_intCast, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [← h0, sub_zero, h, ← Equiv.Perm.mul_apply, ← zpow_one_add, Int.fract, e1]
    rw [add_comm 1 (-⌊v⌋)]
    congr 1
    push_cast
    linarith
  · have e1 : ⌊1 - v⌋ = -⌊v⌋ := by
      have h5 := Int.fract_lt_one v
      rw [Int.fract] at h0 h5
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [Int.fract, Int.fract, e1]
    congr 1
    push_cast
    ring

/-- **The closed curve of a circle does not depend on the dart**: if the arcs of the pairs of an
involution `α` are the same arcs run backwards, and `σ` is `α` followed by an involution `β`, then
the closed curves of all members of a class are freely homotopic, forwards or backwards. -/
theorem unorientedHomotopic_orbitLoop [Finite H] {α β : H → H} (hα : Involutive α)
    (hβ : Involutive β) (hσ : ∀ d, σ d = β (α d)) (hQ : ∀ d, ContinuousOn (Q d) (Icc 0 1))
    (h : ∀ d, Q d 1 = Q (σ d) 0) (hQα : ∀ d u, Q (α d) u = Q d (1 - u)) {d d' : H}
    (hd : StateCircles.circleSetoid α β d d') :
    UnorientedHomotopic (orbitLoop σ Q d) (orbitLoop σ Q d') := by
  have hshift : ∀ d (c : ℝ),
      LoopHomotopic (fun u => orbitLoop σ Q d (u + c)) (orbitLoop σ Q d) := fun d c =>
    LoopHomotopic.comp_reparam (continuous_orbitLoop hQ h d) periodic_orbitLoop (by fun_prop)
      fun s => by ring
  have hrev : ∀ d, UnorientedHomotopic (orbitLoop σ Q (α d)) (orbitLoop σ Q d) := fun d => by
    refine ⟨-1, Or.inr rfl, ?_⟩
    have h1 := (hshift d (1 / minimalPeriod σ d)).comp_mul (ε := -1) (Or.inr rfl)
    have h2 : (fun s => orbitLoop σ Q d (-1 * s + 1 / minimalPeriod σ d)) =
        orbitLoop σ Q (α d) := by
      funext u
      rw [orbitLoop_apply_involution hα hβ hσ h hQα]
      congr 1
      ring
    rwa [h2] at h1
  induction hd with
  | rel d d' hd =>
    rcases hd with rfl | rfl
    · exact (hrev d).symm
    · have h1 : orbitLoop σ Q (β d) =
          fun u => orbitLoop σ Q (α d) (u + 1 / minimalPeriod σ (α d)) := by
        funext u
        rw [← orbitLoop_apply_next, hσ, hα]
      rw [h1]
      exact ((hshift _ _).unoriented.trans (hrev d)).symm
  | refl d => exact (LoopHomotopic.refl (continuous_orbitLoop hQ h d) periodic_orbitLoop).unoriented
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end FurtherProofs.ClosedPositivity
