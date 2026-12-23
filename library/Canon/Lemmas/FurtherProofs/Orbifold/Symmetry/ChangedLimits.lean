/-
Sums over limits modulo automorphisms in which one limit is changed.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.MovedLimits

/-!
# Sums over limits in which one limit is changed

Boundary formulas for solutions with given limits contain sums over one changed limit.  Modulo
automorphisms of the bundle such a sum is a sum over orbits at one end.  This is algebra: the
automorphisms act freely on the classes of critical connections of each end.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.orbitSum_update`
-/

open scoped Quaternion
open Function Equiv

noncomputable section

namespace FurtherProofs.Orbifold

section Algebra

/-- Sums over an orbit of a group of permutations which acts freely. -/
theorem sum_orbit {X R : Type*} [AddCommMonoid R] [Fintype X] {B : Subgroup (Perm X)}
    [Fintype B] (hB : ∀ b ∈ B, ∀ x, b x = x → b = 1) {O : Type*} [DecidableEq O] {o : X → O}
    (ho : ∀ x y, o x = o y ↔ ∃ b ∈ B, b x = y) (x : X) (f : X → R) :
    ∑ y, (if o y = o x then f y else 0) = ∑ b : B, f (b.1 x) := by
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun b _ => b.1 x) (fun b _ => ?_) (fun b _ c _ h => ?_)
    (fun y hy => ?_) fun b _ => rfl).symm
  · simpa using ((ho _ _).2 ⟨b.1, b.2, rfl⟩).symm
  · exact (inv_mul_eq_one.1 (Subtype.ext (hB (c⁻¹ * b).1 (c⁻¹ * b).2 x
      (Perm.inv_eq_iff_eq.2 h)))).symm
  · obtain ⟨b, hb, h⟩ := (ho _ _).1 (Finset.mem_filter.1 hy).2.symm
    exact ⟨⟨b, hb⟩, Finset.mem_univ _, h⟩

variable {κ : Type*} [Finite κ] {S O : κ → Type*} [∀ j, Finite (S j)] [∀ j, Finite (O j)]
  {R : Type*} [CommRing R] {B : ∀ j, Subgroup (Perm (S j))}
  (hB : ∀ j, ∀ b ∈ B j, ∀ x, b x = x → b = 1) {o : ∀ j, S j → O j}
  (ho : ∀ j x y, o j x = o j y ↔ ∃ b ∈ B j, b x = y) {A : Subgroup (∀ j, Perm (S j))}
  (hA : ∀ a ∈ A, ∀ j, a j ∈ B j) {r : Setoid (∀ j, S j)}
  (hr : ∀ x y, r x y ↔ ∃ a ∈ A, ∀ j, a j (x j) = y j)
  {f : (∀ j, S j) → R} (hf : ∀ x y, r x y → f x = f y) {k : κ}
  {t : (∀ j, S j) → S k → R}
  (ht : ∀ x x' y b, (∀ j, o j (x j) = o j (x' j)) → b ∈ B k → b (x k) = x' k → t x y = t x' (b y))
include hB ho hA hr hf ht

open Classical in
/-- Sums over the orbits of `A` of functions in which one coordinate is changed. -/
private theorem sum_update (x : ∀ j, S j) :
    ∑ᶠ q : Quotient r, (if ∀ j, o j (q.out j) = o j (x j) then
      ∑ᶠ y, t q.out y * f (update q.out k y) else 0) =
    ∑ᶠ c, (∑ᶠ y, if o k y = c then t x y else 0) * ∑ᶠ q : Quotient r,
      if ∀ j, o j (q.out j) = update (fun j => o j (x j)) k c j then f q.out else 0 := by
  have (j : κ) := Fintype.ofFinite (S j)
  have (j : κ) := Fintype.ofFinite (O j)
  have := Fintype.ofFinite (Quotient r)
  have := Fintype.ofFinite (B k)
  simp only [finsum_eq_sum_of_fintype]
  -- the representatives
  have h1 (z : ∀ j, S j) : ∃ a ∈ A, ∀ j, a j (z j) = (⟦z⟧ : Quotient r).out j :=
    (hr _ _).1 (r.symm (Quotient.mk_out z))
  choose a ha h1 using h1
  let Φ (p : Quotient r × S k) : Quotient r × S k :=
    (⟦update p.1.out k p.2⟧, a (update p.1.out k p.2) k (p.1.out k))
  have h2 (p : Quotient r × S k) (j : κ) : update (Φ p).1.out k (Φ p).2 j =
      a (update p.1.out k p.2) j (p.1.out j) := by
    obtain rfl | hj := eq_or_ne j k
    · simp [Φ]
    · rw [update_of_ne hj, ← h1, update_of_ne hj]
  have h3 (p : Quotient r × S k) : r p.1.out (update (Φ p).1.out k (Φ p).2) :=
    (hr _ _).2 ⟨_, ha _, fun j => (h2 p j).symm⟩
  have h4 : Involutive Φ := fun p => by
    set z := update p.1.out k p.2
    set w := update (Φ p).1.out k (Φ p).2
    have h5 : (⟦w⟧ : Quotient r) = p.1 := (Quotient.sound (r.symm (h3 p))).trans p.1.out_eq
    have h6 (j : κ) : a w j (a z j (p.1.out j)) = p.1.out j := by
      rw [← h2, h1, h5]
    have h7 : a w k * a z k = 1 := hB k _ (mul_mem (hA _ (ha _) k) (hA _ (ha _) k)) _ (h6 k)
    refine Prod.ext h5 ?_
    show a w k ((Φ p).1.out k) = p.2
    rw [← h1 z, ← Perm.mul_apply, h7]
    simp [z]
  have h5 (q : Quotient r) : (∑ y, if ∀ j, o j (update q.out k y j) = o j (x j) then
      t (update q.out k y) (q.out k) else 0) = ∑ c, (∑ y, if o k y = c then t x y else 0) *
        if ∀ j, o j (q.out j) = update (fun j => o j (x j)) k c j then 1 else 0 := by
    set z := q.out
    have h6 (y : S k) : (∀ j, o j (update z k y j) = o j (x j)) ↔
        o k y = o k (x k) ∧ ∀ j ≠ k, o j (z j) = o j (x j) := by
      refine ⟨fun h => ⟨by simpa using h k, fun j hj => by simpa [hj] using h j⟩, fun h j => ?_⟩
      obtain rfl | hj := eq_or_ne j k
      · simpa using h.1
      · simpa [hj] using h.2 j hj
    have h7 (c : O k) : (∀ j, o j (z j) = update (fun j => o j (x j)) k c j) ↔
        o k (z k) = c ∧ ∀ j ≠ k, o j (z j) = o j (x j) := by
      refine ⟨fun h => ⟨by simpa using h k, fun j hj => by simpa [hj] using h j⟩, fun h j => ?_⟩
      obtain rfl | hj := eq_or_ne j k
      · simpa using h.1
      · simpa [hj] using h.2 j hj
    simp only [h6, h7]
    by_cases h8 : ∀ j ≠ k, o j (z j) = o j (x j)
    · simp only [and_iff_left h8, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
      rw [sum_orbit (hB k) (ho k), sum_orbit (hB k) (ho k), ← Equiv.sum_comp (Equiv.inv (B k))]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h9 := ht x (update z k (b⁻¹.1 (x k))) (b.1 (z k)) b⁻¹.1 (fun j => Eq.symm ?_) b⁻¹.2
        (update_self k _ z).symm
      · rw [h9]
        simp
      · exact (h6 _).2 ⟨((ho k _ _).2 ⟨_, b⁻¹.2, rfl⟩).symm, h8⟩ j
    · simp [h8]
  calc
    _ = ∑ p : Quotient r × S k, if ∀ j, o j (p.1.out j) = o j (x j) then
        t p.1.out p.2 * f (update p.1.out k p.2) else 0 := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    _ = ∑ p : Quotient r × S k, (if ∀ j, o j (update p.1.out k p.2 j) = o j (x j) then
        t (update p.1.out k p.2) (p.1.out k) else 0) * f p.1.out := by
      refine (Equiv.sum_comp h4.toPerm _).symm.trans (Finset.sum_congr rfl fun p _ => ?_)
      show (if ∀ j, o j ((Φ p).1.out j) = o j (x j) then
        t (Φ p).1.out (Φ p).2 * f (update (Φ p).1.out k (Φ p).2) else 0) = _
      have h6 (j : κ) : o j (update p.1.out k p.2 j) = o j ((Φ p).1.out j) :=
        (ho j _ _).2 ⟨_, hA _ (ha _) j, h1 _ j⟩
      rw [← hf _ _ (h3 p), ht (update p.1.out k p.2) (Φ p).1.out (p.1.out k) _ h6 (hA _ (ha _) k)
        (h1 _ k), ite_mul, zero_mul]
      simp only [h6]
      rfl
    _ = _ := by
      obtain ⟨T, hT⟩ : ∃ T : O k → R, ∀ c, (∑ y, if o k y = c then t x y else 0) = T c :=
        ⟨_, fun _ => rfl⟩
      simp only [hT] at h5 ⊢
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, h5]
      simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_comm]

end Algebra

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

namespace QuaternionBundle.Ends

variable {W : F.Ends N ε} {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  (hG : ∀ k, (N k).IsUniformGroup (G k))
include hG

variable (W) in
/-- Limits correspond if a permutation by automorphisms carries them to each other. -/
private theorem exists_limitSetoid_iff : ∃ A : Subgroup (∀ k, Perm (N k).CriticalClass),
    (∀ a ∈ A, ∀ k, a k ∈ (N k).permutations (G k)) ∧
      ∀ x y, W.limitSetoid G x y ↔ ∃ a ∈ A, ∀ k, a k (x k) = y k := by
  let A : Subgroup (∀ k, Perm (N k).CriticalClass) :=
    { carrier := {a | (∀ k, a k ∈ (N k).permutations (G k)) ∧
        ∀ x, W.limitSetoid G x fun k => a k (x k)}
      one_mem' := ⟨fun _ => one_mem _, fun x => .refl x⟩
      mul_mem' := fun ha hb => ⟨fun k => mul_mem (ha.1 k) (hb.1 k), fun x =>
        (hb.2 x).trans _ _ _ (ha.2 _)⟩
      inv_mem' := fun {a} ha => ⟨fun k => inv_mem (ha.1 k), fun x => by
        have h1 := ha.2 fun k => (a k).symm (x k)
        simp only [apply_symm_apply] at h1
        exact h1.symm⟩ }
  refine ⟨A, fun a ha => ha.1, fun x y => ⟨fun h => ?_, fun ⟨a, ha, h⟩ => funext h ▸ ha.2 x⟩⟩
  induction h with
  | rel x y h =>
    obtain ⟨A, hA, B, hB, U, hU, b, h, rfl⟩ := h
    obtain ⟨p, hp, h1⟩ := exists_permutations hG hU
    refine ⟨p, ⟨hp, fun x' => ?_⟩, congrFun (eq_of_mem_withLimits (h1 b h x A hA) hB)⟩
    obtain ⟨A', hA'⟩ := W.nonempty_withLimits x'
    exact .rel _ _ ⟨A', hA', _, h1 b h x' A' hA', U, hU, b, h, rfl⟩
  | refl x => exact ⟨1, one_mem _, fun k => rfl⟩
  | symm x y _ h =>
    obtain ⟨a, ha, h⟩ := h
    exact ⟨a⁻¹, inv_mem ha, fun k => (a k).symm_apply_eq.2 (h k).symm⟩
  | trans x y z _ _ h h' =>
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨b, hb, h'⟩ := h'
    exact ⟨b * a, mul_mem hb ha, fun k => (congrArg (b k) (h k)).trans (h' k)⟩

variable (hN : ∀ k, (N k).IsMorse)
include hN

open Classical in
/-- **Sums over limits** of functions in which one limit is changed. -/
theorem orbitSum_update [Finite κ] {R : Type*} [CommRing R] {f : (∀ k, (N k).CriticalClass) → R}
    (hf : ∀ x y, W.limitSetoid G x y → f x = f y) {k : κ}
    {t : (∀ j, (N j).CriticalClass) → (N k).CriticalClass → R}
    (ht : ∀ x x' y y', (∀ j, SliceDatum.orbit (G j) (x j) = SliceDatum.orbit (G j) (x' j)) →
      (∃ u ∈ G k, ∃ c, ∃ h : (N k).bundle.IsTurn (N k).bundle u c,
        SliceDatum.Carries h (x k) (x' k) ∧ SliceDatum.Carries h y y') → t x y = t x' y')
    (x : ∀ k, (N k).CriticalClass) :
    W.orbitSum G (fun x => ∑ᶠ y, t x y * f (update x k y)) (fun j => SliceDatum.orbit (G j) (x j)) =
      ∑ᶠ o, (∑ᶠ y, if SliceDatum.orbit (G k) y = o then t x y else 0) *
        W.orbitSum G f (update (fun j => SliceDatum.orbit (G j) (x j)) k o) := by
  have (j : κ) : Finite (N j).CriticalClass := (hN j).finite
  have (j : κ) : Finite ((N j).Orbit (G j)) := Quot.finite _
  obtain ⟨A, hA, hr⟩ := exists_limitSetoid_iff W hG
  refine sum_update (fun j b hb x hx => (hG j).eq_one_of_apply_eq hb hx)
    (fun j x y => (hG j).orbit_eq_iff) hA hr hf (fun x x' y b ho hb hx => ht x x' y _ ho ?_) x
  obtain ⟨u, hu, c, h, hb⟩ := hb
  exact ⟨u, hu, c, h, hx ▸ hb _, hb y⟩

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
