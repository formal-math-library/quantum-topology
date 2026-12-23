/-
Small circles, one after the other.
-/
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Dotted
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.LabelProduct

/-!
# Extensions by circles

A sequence of spaces with dots begins with the space of one circle, and each is an extension of the
one before in two ways, with the sign of the new dot changed.  If the circles can be exchanged, the
spaces have bases of labellings of circles.

The two extensions show that the first two dots commute and have equal squares, and the exchanges
carry this to all pairs.  The squares vanish.  For two circles, this follows from three circles: the
cubes of the three dots have values in a line, on which the exchanges act by multiples, so they are
equal.  For more circles, it holds because all dots vanish on the highest degree alone.

## Main result

* `SeidelSmith.DottedSpace.hasCircles_of_isExtension`
-/

namespace SeidelSmith

open Function

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

/-- A relation of the first two numbers that exchanges of neighbours preserve holds for all pairs of
different numbers. -/
theorem rel_of_swap {P : ℕ → ℕ → Prop} {c : ℕ} (h : P 0 1)
    (hP : ∀ k < c, ∀ i j, P i j → P (Equiv.swap k (k + 1) i) (Equiv.swap k (k + 1) j)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ c) : P i j := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have h1 : ∀ i < j, P i (j + 1) := fun i hi => by
      simpa [Equiv.swap_apply_of_ne_of_ne hi.ne (show i ≠ j + 1 by omega)] using
        hP j (by omega) i j (ih hi (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hi | rfl
    · exact h1 i hi
    · cases i with
      | zero => exact h
      | succ i =>
        simpa [Equiv.swap_apply_of_ne_of_ne (show i + 2 ≠ i by omega) (show i + 2 ≠ i + 1 by omega)]
          using hP i (by omega) i (i + 2) (h1 i (by omega))

namespace DottedSpace

variable {F : Type} [Field F] {V W : DottedSpace F} {s k : ℤ} {ε : F}

/-! ### Homogeneous elements -/

/-- The homogeneous components are linear maps. -/
theorem exists_component (V : DottedSpace F) : ∃ π : ℤ → V.carrier →ₗ[F] V.carrier,
    (∀ k x, π k x ∈ V.part k) ∧ (∀ k, ∀ x ∈ V.part k, π k x = x) ∧
      ∀ k j, k ≠ j → ∀ x ∈ V.part j, π k x = 0 := by
  let _ := V.isInternal.chooseDecomposition
  exact ⟨fun k => (V.part k).subtype ∘ₗ DirectSum.component F ℤ (V.part ·) k ∘ₗ
    (DirectSum.decomposeLinearEquiv V.part).toLinearMap, fun k x => Subtype.coe_prop _,
    fun k x hx => DirectSum.decompose_of_mem_same _ hx,
    fun k j hkj x hx => DirectSum.decompose_of_mem_ne _ hx hkj.symm⟩

/-- The coordinates of a homogeneous element for a homogeneous basis. -/
theorem repr_eq_zero {ι : Type*} (z : Module.Basis ι F V.carrier) {d : ι → ℤ}
    (hz : ∀ i, z i ∈ V.part (d i)) {x : V.carrier} (hx : x ∈ V.part k) {i : ι} (hi : d i ≠ k) :
    z.repr x i = 0 := by
  obtain ⟨π, -, h₁, h₂⟩ := V.exists_component
  have key : z.coord i ∘ₗ π k = 0 := z.ext fun j => by
    rcases eq_or_ne k (d j) with rfl | hk
    · simp [h₁ _ _ (hz j), show j ≠ i by rintro rfl; exact hi rfl]
    · simp [h₂ k _ hk _ (hz j)]
  simpa [h₁ k x hx] using congr($key x)

/-- A homogeneous value of a map of a fixed degree is the value of a homogeneous element. -/
theorem exists_mem_part_apply_eq {f : V.carrier →ₗ[F] W.carrier}
    (hf : ∀ k, ∀ x ∈ V.part k, f x ∈ W.part (k + s)) {x : V.carrier} (hx : f x ∈ W.part (k + s)) :
    ∃ y ∈ V.part k, f y = f x := by
  obtain ⟨π, h₀, h₁, h₂⟩ := V.exists_component
  obtain ⟨π', -, h₁', h₂'⟩ := W.exists_component
  refine ⟨π k x, h₀ k x, Eq.trans ?_ (h₁' _ _ hx)⟩
  refine Submodule.iSup_induction V.part (motive := fun x => f (π k x) = π' (k + s) (f x))
    (V.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top) (fun j x hx => ?_) (by simp)
    fun x y hx hy => by simp [hx, hy]
  rcases eq_or_ne k j with rfl | hkj
  · rw [h₁ k x hx, h₁' _ _ (hf k x hx)]
  · rw [h₂ k j hkj x hx, map_zero, h₂' (k + s) (j + s) (by simpa using hkj) _ (hf j x hx)]

/-- The maps of an extension, on the homogeneous parts. -/
theorem IsExtension.exists_maps (h : V.IsExtension W ε) :
    ∃ (φ : W.carrier →ₗ[F] V.carrier) (ψ : V.carrier →ₗ[F] W.carrier), Injective φ ∧
      (∀ k, (∀ w ∈ W.part (k + 1), ∃ v ∈ V.part k, ψ v = w) ∧ ∀ v ∈ V.part k,
        ψ v ∈ W.part (k + 1) ∧ (ψ v = 0 → ∃ w ∈ W.part (k - 1), φ w = v)) ∧
      (∀ v, ψ (V.dot 0 v) = ε • W.dot 0 (ψ v)) ∧
      ∀ p, (∀ w, V.dot (p + 2) (φ w) = φ (W.dot p w)) ∧
        ∀ v, ψ (V.dot (p + 2) v) = W.dot p (ψ v) := by
  obtain ⟨φ, ψ, ⟨hi, hs, he⟩, hd, ⟨-, h0⟩, h1⟩ := h
  refine ⟨φ, ψ, hi, fun k => ⟨fun w hw => ?_, fun v hv => ⟨(hd k).2 v hv, fun hv' => ?_⟩⟩, h0, h1⟩
  · obtain ⟨v, rfl⟩ := hs w
    exact exists_mem_part_apply_eq (fun k => (hd k).2) hw
  · obtain ⟨w, rfl⟩ : v ∈ LinearMap.range φ := he ▸ hv'
    exact exists_mem_part_apply_eq (fun k => (hd k).1) (k := k - 1) (by simpa using hv)

/-! ### Two circles -/

/-- The first two dots of an extension commute and have equal squares. -/
theorem IsExtension.dot_zero_two (h2 : (2 : F) ≠ 0) (h : V.IsExtension W 1)
    (h' : V.IsExtension W (-1)) :
    Commute (V.dot 0) (V.dot 2) ∧ V.dot 0 ^ 2 = V.dot 2 ^ 2 ∧
      (W.dot 0 ^ 2 = 0 → V.dot 2 ^ 3 = 0) := by
  have key : ∀ ε, V.IsExtension W ε → ∀ v, V.dot 0 (V.dot 0 v - ε • V.dot 2 v) =
      -ε • V.dot 2 (V.dot 0 v - ε • V.dot 2 v) ∧
        (W.dot 0 ^ 2 = 0 → V.dot 2 (V.dot 2 (V.dot 0 v - ε • V.dot 2 v)) = 0) := by
    rintro ε ⟨φ, ψ, ⟨-, -, he⟩, -, ⟨h0, h0'⟩, h1⟩ v
    obtain ⟨w, hw⟩ : V.dot 0 v - ε • V.dot 2 v ∈ LinearMap.range φ := by
      rw [he, LinearMap.mem_ker]
      simp [h0', (h1 0).2]
    rw [← hw, h0, (h1 0).1, (h1 0).1]
    exact ⟨rfl, fun hW => by simpa [sq] using congr(φ ($hW w))⟩
  have h3 : ∀ v, V.dot 0 (V.dot 2 v) = V.dot 2 (V.dot 0 v) ∧
      V.dot 0 (V.dot 0 v) = V.dot 2 (V.dot 2 v) ∧
        (W.dot 0 ^ 2 = 0 → V.dot 2 (V.dot 2 (V.dot 2 v)) = 0) := fun v => by
    have h4 := key 1 h v
    have h5 := key (-1) h' v
    simp only [map_sub, map_smul] at h4 h5
    refine ⟨smul_right_injective _ h2 ?_, smul_right_injective _ h2 ?_, fun hW =>
      smul_right_injective _ h2 ?_⟩ <;> dsimp only
    · linear_combination (norm := module) h5.1 - h4.1
    · linear_combination (norm := module) h4.1 + h5.1
    · linear_combination (norm := module) h5.2 hW - h4.2 hW
  exact ⟨LinearMap.ext fun v => (h3 v).1, LinearMap.ext fun v => by simp [sq, (h3 v).2.1],
    fun hW => LinearMap.ext fun v => by simp [pow_succ, (h3 v).2.2 hW]⟩

/-- The dots of different circles commute and have equal squares. -/
theorem IsExtension.dot_dot {c : ℕ} (h2 : (2 : F) ≠ 0) (h : V.IsExtension W 1)
    (h' : V.IsExtension W (-1)) (hs : ∀ i < c, ∃ e : V.carrier ≃ₗ[F] V.carrier,
      ∀ j x, e (V.dot (2 * j) x) = V.dot (2 * Equiv.swap i (i + 1) j) (e x)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ c) :
    Commute (V.dot (2 * i)) (V.dot (2 * j)) ∧ V.dot (2 * i) ^ 2 = V.dot (2 * j) ^ 2 ∧
      (W.dot 0 ^ 2 = 0 → V.dot (2 * j) ^ 3 = 0) := by
  refine rel_of_swap (P := fun i j => Commute (V.dot (2 * i)) (V.dot (2 * j)) ∧
    V.dot (2 * i) ^ 2 = V.dot (2 * j) ^ 2 ∧ (W.dot 0 ^ 2 = 0 → V.dot (2 * j) ^ 3 = 0))
    (h.dot_zero_two h2 h') (fun k hk i j ⟨h₁, h₂, h₃⟩ => ?_) hij hj
  obtain ⟨e, he⟩ := hs k hk
  have he' : ∀ j, V.dot (2 * Equiv.swap k (k + 1) j) = e.conjRingEquiv (V.dot (2 * j)) := fun j =>
    LinearMap.ext fun x => by simpa using (he j (e.symm x)).symm
  simp only [he', ← map_pow, h₂]
  exact ⟨h₁.map _, trivial, fun hW => by rw [h₃ hW, map_zero]⟩

/-! ### Labellings -/

/-- The products of the dots of the circles at a vector are a basis, if there are enough of them. -/
theorem exists_basis_labelProduct {n : ℕ} {v : V.carrier} (hv : v ∈ V.part (-n))
    (hc : ∀ i < n, ∀ j < n, Commute (V.dot (2 * i)) (V.dot (2 * j)))
    (hs : ∀ i < n, V.dot (2 * i) (V.dot (2 * i) v) = 0)
    (ht : labelProduct (fun i => V.dot (2 * i)) n (fun _ => true) v ≠ 0)
    (hr : Module.finrank F V.carrier = 2 ^ n) : ∃ z : Module.Basis (Fin n → Bool) F V.carrier,
    (∀ l, z l ∈ V.part (∑ i, if l i then 1 else -1)) ∧ ∀ (i : Fin n) (l : Fin n → Bool),
      V.dot (2 * i) (z l) = if l i then 0 else z (update l i true) := by
  have h1 : ∀ (n : ℕ) (g : ℕ → ℕ) (k : ℤ) (l : Fin n → Bool), v ∈ V.part (k - n) →
      labelProduct (fun i => V.dot (g i)) n l v ∈ V.part (k + ∑ i, if l i then 1 else -1) := by
    intro n
    induction n with
    | zero => exact fun g k l hx => by simpa [labelProduct] using hx
    | succ n ih =>
      intro g k l hx
      have h2 := ih (fun i => g (i + 1)) (k - 1) (fun i => l i.succ) (by
        convert hx using 2
        push_cast
        ring)
      rw [Fin.sum_univ_succ]
      simp only [labelProduct, Module.End.mul_apply]
      split_ifs
      · convert V.dot_mem (g 0) h2 using 2
        ring
      · rw [Module.End.one_apply]
        convert h2 using 2
        ring
  refine ⟨basisOfLinearIndependentOfCardEqFinrank (linearIndependent_labelProduct hc hs ht)
    (by simp [hr]), fun l => ?_, fun i l => ?_⟩
  · simpa using h1 n _ 0 l (by simpa using hv)
  · simpa using apply_labelProduct hc hs i

/-- The elements on which all dots vanish have the highest degree. -/
theorem exists_smul_eq_of_dot_eq_zero {n : ℕ} {z : Module.Basis (Fin n → Bool) F V.carrier}
    (hz : ∀ (i : Fin n) (l : Fin n → Bool),
      V.dot (2 * i) (z l) = if l i then 0 else z (update l i true)) {x : V.carrier}
    (hx : ∀ i < n, V.dot (2 * i) x = 0) : ∃ a : F, a • z (fun _ => true) = x := by
  refine ⟨z.repr x fun _ => true, z.ext_elem fun l => ?_⟩
  by_cases hl : l = fun _ => true
  · simp [hl]
  · obtain ⟨i, hi⟩ : ∃ i, l i = false := by simpa [funext_iff] using hl
    have h1 : z.coord (update l i true) ∘ₗ V.dot (2 * i) = z.coord l := z.ext fun l' => by
      by_cases hl' : l' i
      · simp [hz, hl', show l' ≠ l by rintro rfl; simp [hi] at hl']
      · have h3 : update l' i true = update l i true ↔ l' = l := by
          refine ⟨fun h => funext fun j => ?_, fun h => h ▸ rfl⟩
          rcases eq_or_ne j i with rfl | hj
          · simpa [hi] using hl'
          · simpa [hj] using congr($h j)
        simp [hz, hl', Finsupp.single_apply, h3]
    have h3 : 0 = z.repr x l := by simpa [hx i i.2] using congr($h1 x)
    simp [← h3, Ne.symm hl]

/-! ### Small circles -/

section SmallCircles

variable {H : ℕ → DottedSpace F} (h2 : (2 : F) ≠ 0)
  (h0 : ∃ z : Module.Basis Bool F (H 0).carrier, z false ∈ (H 0).part (-1) ∧
    z true ∈ (H 0).part 1 ∧ (H 0).dot 0 (z false) = z true)
  (hswap : ∀ c, ∀ i < c, ∃ e : (H c).carrier ≃ₗ[F] (H c).carrier,
    (∀ k, ∀ x ∈ (H c).part k, e x ∈ (H c).part k) ∧
    ∀ j x, e ((H c).dot (2 * j) x) = (H c).dot (2 * Equiv.swap i (i + 1) j) (e x))
  (hext : ∀ c, (H (c + 1)).IsExtension (H c) 1 ∧ (H (c + 1)).IsExtension (H c) (-1))

include h0 hext in
/-- The space of `c + 1` small circles has no degrees outside `-(c + 1)` and `c + 1`, these two
parts are lines, and the first dot is injective on the lowest one. -/
theorem part_smallCircles (c : ℕ) : (∀ k : ℤ, c + 1 < k.natAbs → ∀ x ∈ (H c).part k, x = 0) ∧
    (∀ k : ℤ, k.natAbs = c + 1 → ∀ x ∈ (H c).part k, x ≠ 0 → ∀ y ∈ (H c).part k,
      ∃ a : F, a • x = y) ∧
    ∀ x ∈ (H c).part (-(c + 1)), (H c).dot 0 x = 0 → x = 0 := by
  induction c with
  | zero =>
    obtain ⟨z, hf, ht, hz⟩ := h0
    have hd : ∀ b, z b ∈ (H 0).part (if b then 1 else -1) := by rintro (_ | _) <;> assumption
    have h1 : ∀ b, ∀ x ∈ (H 0).part (if b then 1 else -1), z.repr x b • z b = x := fun b x hx =>
      z.ext_elem fun b' => by
        rcases eq_or_ne b' b with rfl | hb
        · simp
        · rw [repr_eq_zero z hd hx (i := b') (by revert hb; cases b <;> cases b' <;> simp)]
          simp [hb]
    refine ⟨fun k hk x hx => z.ext_elem fun b => ?_, fun k hk x hx hx' y hy => ?_,
      fun x hx hx' => ?_⟩
    · rw [repr_eq_zero z hd hx (by split_ifs <;> omega), map_zero, Finsupp.zero_apply]
    · obtain ⟨b, rfl⟩ : ∃ b : Bool, k = if b then 1 else -1 :=
        (show k = 1 ∨ k = -1 by omega).elim (⟨true, ·⟩) (⟨false, ·⟩)
      have hxb : z.repr x b ≠ 0 := fun h => hx' (by rw [← h1 b x hx, h, zero_smul])
      refine ⟨z.repr y b / z.repr x b, ?_⟩
      rw [← h1 b y hy, ← h1 b x hx, smul_smul]
      simp [hxb]
    · rw [← h1 false x (by simpa using hx), map_smul, hz,
        smul_eq_zero_iff_left (z.ne_zero _)] at hx'
      rw [← h1 false x (by simpa using hx), hx', zero_smul]
  | succ c ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    obtain ⟨φ, ψ, hi, hd, h0, h1⟩ := (hext c).1.exists_maps
    have key : ∀ k : ℤ, c + 1 < (k - 1).natAbs → ∀ x ∈ (H (c + 1)).part k, ψ x = 0 → x = 0 :=
      fun k hk x hx hx' => by
        obtain ⟨w, hw, rfl⟩ := ((hd k).2 x hx).2 hx'
        rw [ih₁ _ hk w hw, map_zero]
    refine ⟨fun k hk x hx => key k (by omega) x hx (ih₁ (k + 1) (by omega) _ ((hd k).2 x hx).1),
      fun k hk x hx hx' y hy => ?_, fun x hx hx' => ?_⟩
    · rcases lt_or_ge k 0 with hk' | hk'
      · obtain ⟨a, ha⟩ := ih₂ (k + 1) (by omega) (ψ x) ((hd k).2 x hx).1
          (fun h => hx' (key k (by omega) x hx h)) (ψ y) ((hd k).2 y hy).1
        refine ⟨a, sub_eq_zero.1 (key k (by omega) _ (sub_mem (Submodule.smul_mem _ a hx) hy) ?_)⟩
        simp [ha]
      · obtain ⟨w, hw, rfl⟩ := ((hd k).2 x hx).2 (ih₁ (k + 1) (by omega) _ ((hd k).2 x hx).1)
        obtain ⟨v, hv, rfl⟩ := ((hd k).2 y hy).2 (ih₁ (k + 1) (by omega) _ ((hd k).2 y hy).1)
        obtain ⟨a, rfl⟩ := ih₂ (k - 1) (by omega) w hw (by rintro rfl; simp at hx') v hv
        exact ⟨a, by simp⟩
    · have hx'' := ((hd _).2 x hx).1
      refine key _ (by omega) x hx (ih₃ _ (by convert hx'' using 2; push_cast; ring) ?_)
      simpa [hx'] using (h0 x).symm

include h2 h0 hext in
/-- On the lowest degree, the difference of the first two dots is injective, with values in the
subspace. -/
theorem exists_apply_eq_sub (c : ℕ) {v : (H (c + 1)).carrier} (hv : v ∈ (H (c + 1)).part (-(c + 2)))
    (hv' : v ≠ 0) : ∃ φ : (H c).carrier →ₗ[F] (H (c + 1)).carrier, Injective φ ∧
      (∀ p w, (H (c + 1)).dot (p + 2) (φ w) = φ ((H c).dot p w)) ∧
      ∃ w ∈ (H c).part (-(c + 1)), w ≠ 0 ∧ φ w = (H (c + 1)).dot 0 v - (H (c + 1)).dot 2 v := by
  obtain ⟨e₁, -, e₃⟩ := part_smallCircles h0 hext c
  obtain ⟨φ, ψ, hi, hd, h3, h4⟩ := (hext c).1.exists_maps
  obtain ⟨φ', ψ', -, hd', h3', h4'⟩ := (hext c).2.exists_maps
  obtain ⟨w, hw, hw'⟩ := ((hd _).2 _ (sub_mem ((H (c + 1)).dot_mem 0 hv)
    ((H (c + 1)).dot_mem 2 hv))).2 (by simp [h3, (h4 0).2])
  refine ⟨φ, hi, fun p => (h4 p).1, w, by convert hw using 2; ring, ?_, hw'⟩
  rintro rfl
  have h5 := congr(ψ' $hw')
  simp only [map_zero, map_sub, h3', (h4' 0).2] at h5
  have h6 : (H c).dot 0 (ψ' v) = 0 := smul_right_injective _ h2 (by
    dsimp only
    linear_combination (norm := module) h5)
  obtain ⟨u, hu, rfl⟩ := ((hd' _).2 v hv).2 (e₃ _ (by
    convert ((hd' _).2 v hv).1 using 2
    ring) h6)
  exact hv' (by rw [e₁ _ (by omega) u hu, map_zero])

include h2 h0 hswap hext in
/-- The squares of the dots of two small circles are zero on the lowest degree. -/
theorem dot_dot_eq_zero {x : (H 1).carrier} (hx : x ∈ (H 1).part (-2)) :
    (H 1).dot 0 ((H 1).dot 0 x) = 0 := by
  obtain ⟨-, e₂, -⟩ := part_smallCircles h0 hext 2
  obtain ⟨_, ψ, -, hd, -⟩ := (hext 1).1.exists_maps
  obtain ⟨v, hv, rfl⟩ := (hd (-3)).1 x (by simpa using hx)
  rcases eq_or_ne v 0 with rfl | hv'
  · simp
  let T : ℕ → (H 2).carrier := fun j => ((H 2).dot (2 * j) ^ 3) v
  have hT : ∀ j, T j ∈ (H 2).part 3 := fun j => by
    simpa [T, pow_succ] using
      (H 2).dot_mem (2 * j) ((H 2).dot_mem (2 * j) ((H 2).dot_mem (2 * j) hv))
  have key : ∀ i < 2, ∃ (e : (H 2).carrier ≃ₗ[F] (H 2).carrier) (a : F), a ≠ 0 ∧
      ∀ j, e (T j) = a • T (Equiv.swap i (i + 1) j) := fun i hi => by
    obtain ⟨e, he, he'⟩ := hswap 2 i hi
    obtain ⟨a, ha⟩ := e₂ (-3) rfl v hv hv' _ (he _ v hv)
    refine ⟨e, a, ?_, fun j => by simp [T, pow_succ, he', ← ha]⟩
    rintro rfl
    rw [zero_smul, eq_comm, e.map_eq_zero_iff] at ha
    exact hv' ha
  obtain ⟨e, a, ha, he⟩ := key 0 (by simp)
  obtain ⟨e', a', -, he'⟩ := key 1 (by simp)
  have h01 : T 0 = T 1 := by
    rcases eq_or_ne (T 2) 0 with h | h
    · have h1 : T 1 = 0 := by simpa [h] using he' 1
      have h3 : T 0 = 0 := (smul_eq_zero_iff_right ha).1 (by simpa [h1] using (he 1).symm)
      rw [h1, h3]
    · obtain ⟨b, hb⟩ := e₂ 3 rfl _ (hT 2) h _ (hT 0)
      have h3 : e (T 0) = a • T 1 := by simpa using he 0
      have h4 : e (T 2) = a • T 2 := by simpa [Equiv.swap_apply_of_ne_of_ne] using he 2
      rw [← hb, map_smul, h4, smul_comm, hb] at h3
      exact smul_right_injective _ ha h3
  obtain ⟨φ, hi, h3, w, hw, hw0, hw'⟩ := exists_apply_eq_sub h2 h0 hext 1 hv hv'
  have h4 : (H 1).dot 0 ((H 1).dot 0 w) = 0 := hi (by
    have h5 := congr($(((hext 1).1.dot_zero_two h2 (hext 1).2).2.1) ((H 2).dot 0 v))
    simp only [T, pow_succ, pow_zero, one_mul, mul_zero, mul_one, Module.End.mul_apply] at h01 h5
    rw [← h3, ← h3, hw', map_sub, map_sub, ← h5, h01, sub_self, map_zero])
  obtain ⟨b, hb⟩ := (part_smallCircles h0 hext 1).2.1 _ (by simp) w hw hw0 _ hx
  rw [← hb, map_smul, map_smul, h4, smul_zero]

include h0 hext in
/-- The dimension of the space of `c + 1` small circles. -/
theorem finrank_smallCircles (c : ℕ) : Module.finrank F (H c).carrier = 2 ^ (c + 1) := by
  refine Module.finrank_eq_of_rank_eq (n := 2 ^ (c + 1)) ?_
  induction c with
  | zero =>
    obtain ⟨z, -⟩ := h0
    simp [rank_eq_card_basis z]
  | succ c ih =>
    obtain ⟨φ, ψ, ⟨hi, hs, he⟩, -⟩ := (hext c).1
    rw [← ψ.rank_range_add_rank_ker, LinearMap.range_eq_top.2 hs, rank_top, ← he,
      ← (LinearEquiv.ofInjective φ hi).rank_eq, ih, pow_succ _ (c + 1)]
    push_cast
    rw [mul_two]

include h2 hswap hext in
/-- The dots of small circles commute. -/
theorem commute_dot {c i j : ℕ} (hi : i ≤ c) (hj : j ≤ c) :
    Commute ((H c).dot (2 * i)) ((H c).dot (2 * j)) := by
  cases c with
  | zero =>
    obtain rfl : i = j := by omega
    exact Commute.refl _
  | succ c =>
    have h1 : ∀ {i j}, i < j → j ≤ c + 1 → Commute ((H (c + 1)).dot (2 * i))
        ((H (c + 1)).dot (2 * j)) := fun hij hj =>
      ((hext c).1.dot_dot h2 (hext c).2 (fun i hi => (hswap _ i hi).imp fun _ h => h.2) hij hj).1
    rcases lt_trichotomy i j with h | rfl | h
    · exact h1 h hj
    · exact Commute.refl _
    · exact (h1 h hi).symm

include h2 h0 hswap hext in
/-- On some vector of the lowest degree the squares of the dots vanish, and their product does
not. -/
theorem exists_lowest (c : ℕ) : ∃ v ∈ (H c).part (-(c + 1)),
    (∀ i ≤ c, (H c).dot (2 * i) ((H c).dot (2 * i) v) = 0) ∧
      labelProduct (fun i => (H c).dot (2 * i)) (c + 1) (fun _ => true) v ≠ 0 := by
  have e := part_smallCircles h0 hext
  induction c with
  | zero =>
    obtain ⟨z, hf, ht, hz⟩ := h0
    refine ⟨z false, by simpa using hf, fun i hi => ?_, by simp [labelProduct, hz, z.ne_zero]⟩
    obtain rfl : i = 0 := by omega
    exact (e 0).1 (1 + 2) (by simp) _ ((H 0).dot_mem 0 (by simpa [hz] using ht))
  | succ c ih =>
    obtain ⟨v', hv', hs', ht'⟩ := ih
    obtain ⟨φ, ψ, hφ, hd, h3, h4⟩ := (hext c).1.exists_maps
    obtain ⟨v, hv, rfl⟩ := (hd (-(c + 2))).1 v' (by convert hv' using 2; ring)
    have hp : ∀ j, 1 ≤ j → j ≤ c + 1 →
        (∀ x, (H (c + 1)).dot 0 ((H (c + 1)).dot 0 x) =
          (H (c + 1)).dot (2 * j) ((H (c + 1)).dot (2 * j) x)) ∧
        ((H c).dot 0 ^ 2 = 0 → ∀ x,
          (H (c + 1)).dot (2 * j) ((H (c + 1)).dot (2 * j) ((H (c + 1)).dot (2 * j) x)) = 0) :=
      fun j hj hj' => by
        have h5 := ((hext c).1.dot_dot h2 (hext c).2 (fun i hi => (hswap _ i hi).imp fun _ h => h.2)
          hj hj').2
        simp only [pow_succ, pow_zero, one_mul] at h5 ⊢
        exact ⟨fun x => congr($(h5.1) x), fun hW x => congr($(h5.2 hW) x)⟩
    have hs0 : (H (c + 1)).dot 0 ((H (c + 1)).dot 0 v) = 0 := by
      rcases c.eq_zero_or_pos with rfl | hc0
      · exact dot_dot_eq_zero h2 h0 hswap hext (by simpa using hv)
      obtain ⟨z, hz, hz'⟩ := exists_basis_labelProduct (n := c + 1) (by exact_mod_cast hv')
        (fun i hi j hj => commute_dot h2 hswap hext (by omega) (by omega))
        (fun i hi => hs' i (by omega)) ht' (finrank_smallCircles h0 hext c)
      have h5 : (H c).dot 0 ^ 2 = 0 := z.ext fun l => by
        have h6 := hz' 0
        simp only [Fin.val_zero, mul_zero] at h6
        by_cases hl : l 0 <;> simp [sq, h6, hl]
      obtain ⟨x, hx, hx'⟩ := ((hd _).2 _ ((H (c + 1)).dot_mem 2 ((H (c + 1)).dot_mem 2 hv))).2
        (by simpa [(h4 0).2] using hs' 0 (by omega))
      obtain ⟨a, rfl⟩ := exists_smul_eq_of_dot_eq_zero hz' (x := x) fun i hi => hφ (by
        rw [← (h4 _).1, hx', map_zero, ← (hp 1 le_rfl (by omega)).1,
          (hp (i + 1) (by omega) (by omega)).1]
        exact (hp (i + 1) (by omega) (by omega)).2 h5 v)
      have h7 := repr_eq_zero z hz hx (i := fun _ => true) (by simp; omega)
      rw [map_smul, Finsupp.smul_apply, z.repr_self, Finsupp.single_eq_same, smul_eq_mul,
        mul_one] at h7
      rw [(hp 1 le_rfl (by omega)).1, ← hx', h7, zero_smul, map_zero]
    have hs : ∀ i < c + 2, (H (c + 1)).dot (2 * i) ((H (c + 1)).dot (2 * i) v) = 0 := fun i hi => by
      rcases i.eq_zero_or_pos with rfl | hi0
      · exact hs0
      · rw [← (hp i hi0 (by omega)).1, hs0]
    have hc : ∀ i < c + 2, ∀ j < c + 2,
        Commute ((H (c + 1)).dot (2 * i)) ((H (c + 1)).dot (2 * j)) := fun i hi j hj =>
      commute_dot h2 hswap hext (by omega) (by omega)
    refine ⟨v, by convert hv using 2; push_cast; ring, fun i hi => hs i (by omega), fun h => ht' ?_⟩
    obtain ⟨φ, hφ, h3, w, hw, hw0, hw'⟩ := exists_apply_eq_sub h2 h0 hext c hv
      (by rintro rfl; simp at ht')
    obtain ⟨a, ha⟩ := (e c).2.1 _ (by omega) w hw hw0 _ hv'
    have h5 := apply_labelProduct (x := fun i => (H (c + 1)).dot (2 * (i + 1))) (v := v)
      (l := fun _ : Fin (c + 1) => true) (fun i hi j hj => hc _ (by omega) _ (by omega))
      (fun i hi => hs _ (by omega)) 0
    have h6 : ∀ j < c + 2, Commute ((H (c + 1)).dot (2 * j)) (labelProduct
        (fun i => (H (c + 1)).dot (2 * (i + 1))) (c + 1) fun _ => true) := fun j hj =>
      commute_labelProduct fun i hi => hc j hj _ (by omega)
    have h7 : labelProduct (fun i => (H c).dot (2 * i)) (c + 1) (fun _ => true) w = 0 := hφ (by
      rw [map_labelProduct (x := fun i => (H c).dot (2 * i))
        (y := fun i => (H (c + 1)).dot (2 * (i + 1))) fun i _ m => (h3 (2 * i) m).symm,
        hw', map_sub, map_zero]
      exact (congr_arg₂ _ (congr($((h6 0 (by omega)).symm) v).trans h)
        (congr($((h6 1 (by omega)).symm) v).trans h5)).trans (sub_zero 0))
    rw [← ha, map_smul, h7, smul_zero]

end SmallCircles

/-- **Small circles.**  If a sequence of spaces begins with one circle and every space is an
extension of the one before in two ways, and if neighbouring circles can be exchanged, then the
spaces have circles, one more every time. -/
theorem hasCircles_of_isExtension (h2 : (2 : F) ≠ 0) {H : ℕ → DottedSpace F}
    (h0 : ∃ z : Module.Basis Bool F (H 0).carrier, z false ∈ (H 0).part (-1) ∧
      z true ∈ (H 0).part 1 ∧ (H 0).dot 0 (z false) = z true)
    (hodd : ∀ c, ∀ i ≤ c, (H c).dot (2 * i + 1) = -(H c).dot (2 * i))
    (hswap : ∀ c, ∀ i < c, ∃ e : (H c).carrier ≃ₗ[F] (H c).carrier,
      (∀ k, ∀ x ∈ (H c).part k, e x ∈ (H c).part k) ∧
      ∀ j x, e ((H c).dot (2 * j) x) = (H c).dot (2 * Equiv.swap i (i + 1) j) (e x))
    (hext : ∀ c, (H (c + 1)).IsExtension (H c) 1 ∧ (H (c + 1)).IsExtension (H c) (-1)) (c : ℕ) :
    (H c).HasCircles fun p : Fin (2 * (c + 1)) => (⟨p / 2, by omega⟩ : Fin (c + 1)) := by
  obtain ⟨v, hv, hs, ht⟩ := exists_lowest h2 h0 hswap hext c
  obtain ⟨z, hz, hz'⟩ := exists_basis_labelProduct (n := c + 1) (by exact_mod_cast hv)
    (fun i hi j hj => commute_dot h2 hswap hext (by omega) (by omega))
    (fun i hi => hs i (by omega)) ht (finrank_smallCircles h0 hext c)
  refine ⟨z, hz, fun ⟨p, hp⟩ l => ?_⟩
  obtain ⟨i, rfl | rfl⟩ := p.even_or_odd'
  · simpa using hz' ⟨i, by omega⟩ l
  · simp only [hodd c i (by omega), LinearMap.neg_apply, hz' ⟨i, by omega⟩ l,
      show (2 * i + 1) / 2 = i by omega]
    split_ifs <;> simp [pow_succ]

end DottedSpace

end SeidelSmith
