/-
The cut determinant of a state is its ascending smoothing sum, up to a power of `u`.
-/
import Canon.Lemmas.Knot.CrowellMurasugi.State
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

/-!
# The cut determinant and the state sum of the Conway polynomial

For `t = u²` the determinant of the cut colouring matrix, times `u` to the writhe, satisfies the
skein relation of the Conway polynomial in `z = u - u⁻¹`, and so does the sum over the ascending
smoothings.  On a choice of over strands that climbs along the components both are known, the
first one being `u` to the climbing writhe for one component and `0` for several.  So if the
climbing writhe has one value `k` on all one-circle smoothings, the normalised determinant is
`u ^ k` times the sum (`Knot.CrowellMurasugi.writhe_mul_det_cutMatrix`).
-/

noncomputable section

open Finset Equiv

namespace Knot.CrowellMurasugi

variable {X : Type*} [DecidableEq X] {R : Type*} [CommRing R]

/-- A determinant is affine in a shift of two rows by opposite vectors. -/
theorem det_updateRow_shift {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n R) {i j : n}
    (h : i ≠ j) (a b d : n → R) :
    ((N.updateRow i (a + d)).updateRow j (b - d)).det =
      ((N.updateRow i (a + d)).updateRow j b).det + ((N.updateRow i a).updateRow j (b - d)).det -
        ((N.updateRow i a).updateRow j b).det := by
  have hd : ((N.updateRow i d).updateRow j d).det = 0 :=
    Matrix.det_zero_of_row_eq h (by simp [Matrix.updateRow_ne h])
  have hlin : ∀ a' c : n → R, ((N.updateRow i (a + a')).updateRow j c).det =
      ((N.updateRow i a).updateRow j c).det + ((N.updateRow i a').updateRow j c).det :=
    fun a' c => by
      rw [Matrix.updateRow_comm _ h, Matrix.det_updateRow_add, ← Matrix.updateRow_comm _ h,
        ← Matrix.updateRow_comm _ h]
  have hsub : ∀ a' : n → R, ((N.updateRow i a').updateRow j (b - d)).det =
      ((N.updateRow i a').updateRow j b).det - ((N.updateRow i a').updateRow j d).det :=
    fun a' => by
      rw [sub_eq_add_neg, Matrix.det_updateRow_add, ← neg_one_smul R d,
        Matrix.det_updateRow_smul]
      ring
  rw [hlin, hlin, hsub, hsub, hd]
  ring

variable [Fintype X] (u : Rˣ) (v₀ : X × Bool) {σ : Perm (X × Bool)} {S : Finset X} {o : X → Bool}

/-- The writhe on the crossings that are not smoothed. -/
def writheOff (S : Finset X) (o : X → Bool) : ℤ := ∑ x ∈ Sᶜ, crossingSign o x

/-- The cut determinant at `t = u²`, times `u` to the writhe. -/
def normalisedDet (σ : Perm (X × Bool)) (S : Finset X) (o : X → Bool) : R :=
  ↑(u ^ writheOff S o) * (cutMatrix (u ^ 2) v₀ σ S o).det

open scoped Classical in
/-- The sum over the sets `S' ⊇ S` that are ascending at the crossings of `S' \ S` and leave one
closed curve. -/
def smoothingSum (z : R) (σ : Perm (X × Bool)) (S : Finset X) (o : X → Bool) : R :=
  ∑ S' : Finset X, if S ⊆ S' ∧ ∃ T, IsTour σ S' v₀ T ∧
      ∀ x ∈ S' \ S, T (x, o x) < T (x, !o x) then
    ((∏ x ∈ S' \ S, crossingSign o x : ℤ) : R) * z ^ (S' \ S).card else 0

/-- The skein relation of the normalised determinant at a positive crossing. -/
theorem normalisedDet_skein_pos {x : X} (hx : x ∉ S) (hox : o x = false) :
    normalisedDet u v₀ σ S o - normalisedDet u v₀ σ S (Function.update o x true) =
      ((u : R) - ↑u⁻¹) * normalisedDet u v₀ σ (insert x S) o := by
  set o' : X → Bool := Function.update o x true
  set i : X × Bool := (x, false)
  set j : X × Bool := (x, true)
  have hij : i ≠ j := by simp [i, j]
  let e : X × Bool → X × Bool → R := fun v => Pi.single v 1
  let π : (X × Bool → R) → X × Bool → R := fun r => Function.update r v₀ 0
  have hπ : ∀ (a b : R) (r r' : X × Bool → R), π (a • r + b • r') = a • π r + b • π r' := by
    intro a b r r'
    ext w
    rcases eq_or_ne w v₀ with rfl | h <;> simp [π, *]
  set N := cutMatrix (u ^ 2) v₀ σ S o
  set A : X × Bool → R := e i - π (e (σ i))
  set B : X × Bool → R := e j - π (e (σ j))
  set d : X × Bool → R := π (e (σ i)) - π (e (σ j))
  have hrows : ∀ (o₁ : X → Bool) (S₁ : Finset X) (a b : X × Bool → R),
      (∀ y, y ≠ x → o₁ y = o y) → (∀ y, y ≠ x → (y ∈ S₁ ↔ y ∈ S)) →
      cutMatrix (u ^ 2) v₀ σ S₁ o₁ i = a → cutMatrix (u ^ 2) v₀ σ S₁ o₁ j = b →
      cutMatrix (u ^ 2) v₀ σ S₁ o₁ = (N.updateRow i a).updateRow j b := by
    intro o₁ S₁ a b ho hS ha hb
    funext v
    rcases eq_or_ne v j with rfl | hvj
    · rw [hb, Matrix.updateRow_self]
    rcases eq_or_ne v i with rfl | hvi
    · rw [ha, Matrix.updateRow_ne hvj, Matrix.updateRow_self]
    have hv : v.1 ≠ x := by
      obtain ⟨y, b'⟩ := v
      rintro (rfl : y = x)
      cases b' <;> simp_all [i, j]
    rw [Matrix.updateRow_ne hvj, Matrix.updateRow_ne hvi]
    simp only [N, cutMatrix_row, colourMix, crossingSign, ho _ hv, hS _ hv,
      succ_congr (σ := σ) (hS _ hv)]
  set p : R := ↑((u ^ 2) ^ (-1 : ℤ))
  set q : R := ↑((u ^ 2) ^ (1 : ℤ))
  have hp : cutMatrix (u ^ 2) v₀ σ S o =
      (N.updateRow i A).updateRow j (p • B + (1 - p) • (B - d)) :=
    hrows o S _ _ (fun _ _ => rfl) (fun _ _ => .rfl)
      (by simp [cutMatrix_row, colourMix, A, e, π, i, hox, succ_of_notMem (v := (x, false)) hx])
      (by
        show (Pi.single j 1 - π (colourMix (u ^ 2) σ S o j) : X × Bool → R) = _
        rw [show colourMix (u ^ 2) σ S o j = p • e (σ j) + (1 - p) • e (σ i) by
          simp [colourMix, crossingSign, i, j, e, p, hox, hx], hπ]
        simp only [B, d, e]
        module)
  have hm : cutMatrix (u ^ 2) v₀ σ S o' =
      (N.updateRow i (q • A + (1 - q) • (A + d))).updateRow j B :=
    hrows o' S _ _ (fun y hy => Function.update_of_ne hy _ _) (fun _ _ => .rfl)
      (by
        show (Pi.single i 1 - π (colourMix (u ^ 2) σ S o' i) : X × Bool → R) = _
        rw [show colourMix (u ^ 2) σ S o' i = q • e (σ i) + (1 - q) • e (σ j) by
          simp [colourMix, crossingSign, i, j, e, q, o', hx], hπ]
        simp only [A, d, e]
        module)
      (by simp [cutMatrix_row, colourMix, B, e, π, j, o', succ_of_notMem (v := (x, true)) hx])
  have h₀ : cutMatrix (u ^ 2) v₀ σ (insert x S) o =
      (N.updateRow i (A + d)).updateRow j (B - d) :=
    hrows o _ _ _ (fun _ _ => rfl) (fun y hy => by simp [hy])
      (by simp [cutMatrix_row, colourMix, A, d, e, π, i, j,
        succ_of_mem (v := (x, false)) (Finset.mem_insert_self x S)])
      (by simp [cutMatrix_row, colourMix, B, d, e, π, i, j,
        succ_of_mem (v := (x, true)) (Finset.mem_insert_self x S)])
  have hlinj : ∀ (M : Matrix (X × Bool) (X × Bool) R) (a b : R) (r r' : X × Bool → R),
      (M.updateRow j (a • r + b • r')).det =
        a * (M.updateRow j r).det + b * (M.updateRow j r').det :=
    fun M a b r r' => by rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.det_updateRow_smul]
  have hlini : ∀ (a b : R) (r r' c : X × Bool → R),
      ((N.updateRow i (a • r + b • r')).updateRow j c).det =
        a * ((N.updateRow i r).updateRow j c).det +
          b * ((N.updateRow i r').updateRow j c).det := by
    intro a b r r' c
    simp only [Matrix.updateRow_comm N hij]
    rw [Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  have hw : ∀ o₁ : X → Bool, (∀ y, y ≠ x → o₁ y = o y) →
      writheOff S o₁ = crossingSign o₁ x + writheOff (insert x S) o := by
    intro o₁ ho₁
    rw [writheOff, writheOff, Finset.compl_insert, ← Finset.add_sum_erase Sᶜ _ (by simpa)]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by
      simp [crossingSign, ho₁ y (Finset.mem_erase.1 hy).1]
  simp only [normalisedDet, hp, hm, h₀, hw o (fun _ _ => rfl),
    hw o' (fun y hy => Function.update_of_ne hy _ _), hlinj, hlini, det_updateRow_shift N hij,
    crossingSign, o', Function.update_self, hox, if_true, if_false, Bool.false_eq_true,
    zpow_add, zpow_one, zpow_neg, Units.val_mul]
  have hp' : p = (↑u⁻¹ : R) * ↑u⁻¹ := by
    simp only [p, ← Units.val_mul]
    congr 1
    group
  have hq' : q = (u : R) * u := by
    simp only [q, ← Units.val_mul, zpow_one, sq]
  rw [hp', hq']
  set E := (↑(u ^ writheOff (insert x S) o) : R)
  set P := ((N.updateRow i A).updateRow j B).det
  set Q := ((N.updateRow i (A + d)).updateRow j B).det
  set P' := ((N.updateRow i A).updateRow j (B - d)).det
  linear_combination (E * (↑u⁻¹ * P - ↑u⁻¹ * P' - ↑u * P + ↑u * Q)) * u.mul_inv

/-- The normalised determinant does not see the choice at a smoothed crossing. -/
theorem normalisedDet_congr {o' : X → Bool} (h : ∀ y ∉ S, o y = o' y) :
    normalisedDet u v₀ σ S o = normalisedDet u v₀ σ S o' := by
  have hmat : cutMatrix (u ^ 2) v₀ σ S o = cutMatrix (u ^ 2) v₀ σ S o' := by
    funext v
    by_cases hv : v.1 ∈ S <;> simp [cutMatrix_row, colourMix, crossingSign, hv, h]
  rw [normalisedDet, normalisedDet, hmat, writheOff, writheOff,
    Finset.sum_congr rfl fun y hy => by rw [crossingSign, h y (Finset.mem_compl.1 hy)]]
  rfl

/-- The skein relation of the normalised determinant. -/
theorem normalisedDet_skein {x : X} (hx : x ∉ S) :
    normalisedDet u v₀ σ S o - normalisedDet u v₀ σ S (Function.update o x (!o x)) =
      (crossingSign o x : R) * ((u : R) - ↑u⁻¹) * normalisedDet u v₀ σ (insert x S) o := by
  cases hox : o x
  · rw [Bool.not_false, normalisedDet_skein_pos u v₀ hx hox]
    simp [crossingSign, hox]
  · set o' := Function.update o x (!true)
    have ho : o = Function.update o' x true := by simp [o', ← hox]
    have hpos := normalisedDet_skein_pos (σ := σ) u v₀ hx (o := o') (by simp [o'])
    rw [← ho, normalisedDet_congr u v₀ (S := insert x S) (o := o') (o' := o) fun y hy => by
      simp only [o', Function.update_of_ne (fun e : y = x => hy (by simp [e]))]] at hpos
    simp only [crossingSign, hox, if_true, Int.cast_neg, Int.cast_one]
    linear_combination -hpos

/-- The skein relation of the smoothing sum. -/
theorem smoothingSum_skein (z : R) {x : X} (hx : x ∉ S) :
    smoothingSum v₀ z σ S o - smoothingSum v₀ z σ S (Function.update o x (!o x)) =
      (crossingSign o x : R) * z * smoothingSum v₀ z σ (insert x S) o := by
  classical
  set o' := Function.update o x (!o x)
  have ho' : ∀ y, y ≠ x → o' y = o y := fun y hy => Function.update_of_ne hy _ _
  rw [smoothingSum, smoothingSum, smoothingSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ => ?_
  by_cases hxS : x ∈ S'
  · have hd : S' \ S = insert x (S' \ insert x S) := by grind
    have hnx : x ∉ S' \ insert x S := by simp
    have hsub : insert x S ⊆ S' ↔ S ⊆ S' := by simp [Finset.insert_subset_iff, hxS]
    have hprod : ∏ y ∈ S' \ insert x S, crossingSign o' y =
        ∏ y ∈ S' \ insert x S, crossingSign o y :=
      Finset.prod_congr rfl fun y hy => by
        rw [crossingSign, crossingSign, ho' y fun e => hnx (e ▸ hy)]
    have hsign : crossingSign o' x = -crossingSign o x := by
      cases hox : o x <;> simp [crossingSign, o', hox]
    simp only [hd, Finset.prod_insert hnx, Finset.card_insert_of_notMem hnx, hsub, hprod, hsign,
      Finset.forall_mem_insert]
    by_cases hT : S ⊆ S' ∧ ∃ T, IsTour σ S' v₀ T ∧
        ∀ y ∈ S' \ insert x S, T (y, o y) < T (y, !o y)
    · obtain ⟨hS, T, hT, hA⟩ := hT
      have hA' : ∀ y ∈ S' \ insert x S, T (y, o' y) < T (y, !o' y) := fun y hy => by
        rw [ho' y fun e => hnx (e ▸ hy)]
        exact hA y hy
      have hne : T (x, o x) ≠ T (x, !o x) := fun e => by
        have := congrArg Prod.snd (hT.injective e)
        simp at this
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [if_pos ⟨hS, T, hT, hlt, hA⟩, if_neg, if_pos ⟨hS, T, hT, hA⟩]
        · push_cast
          ring
        · rintro ⟨-, T', hT', hx', -⟩
          rw [hT'.unique hT] at hx'
          simp only [o', Function.update_self, Bool.not_not] at hx'
          omega
      · rw [if_neg, if_pos ⟨hS, T, hT, by simpa [o'] using hlt, hA'⟩, if_pos ⟨hS, T, hT, hA⟩]
        · push_cast
          ring
        · rintro ⟨-, T', hT', hx', -⟩
          rw [hT'.unique hT] at hx'
          omega
    · rw [if_neg fun ⟨hS, T, h1, _, h2⟩ => hT ⟨hS, T, h1, h2⟩, if_neg, if_neg hT]
      · ring
      · rintro ⟨hS, T, h1, -, h2⟩
        refine hT ⟨hS, T, h1, fun y hy => ?_⟩
        rw [← ho' y fun e => hnx (e ▸ hy)]
        exact h2 y hy
  · have hne : ∀ y ∈ S' \ S, y ≠ x := fun y hy e => hxS (e ▸ (Finset.mem_sdiff.1 hy).1)
    have hprod : ∏ y ∈ S' \ S, crossingSign o' y = ∏ y ∈ S' \ S, crossingSign o y :=
      Finset.prod_congr rfl fun y hy => by rw [crossingSign, crossingSign, ho' y (hne y hy)]
    rw [if_neg (c := insert x S ⊆ S' ∧ _) fun h => hxS (h.1 (Finset.mem_insert_self _ _)),
      hprod, mul_zero, sub_eq_zero]
    refine if_congr ?_ rfl rfl
    refine and_congr_right fun _ => exists_congr fun T => and_congr_right fun _ =>
      forall₂_congr fun y hy => ?_
    rw [ho' y (hne y hy)]

/-- `T` puts the curve through `v₀` first, in its order, and the other visits after it. -/
structure IsListing (σ : Perm (X × Bool)) (S : Finset X) (v₀ : X × Bool)
    (T : X × Bool → ℕ) : Prop where
  zero : T v₀ = 0
  injective : Function.Injective T
  step : ∀ v, (succ σ S).SameCycle v₀ v → succ σ S v ≠ v₀ → T (succ σ S v) = T v + 1
  later : ∀ v w, (succ σ S).SameCycle v₀ v → ¬(succ σ S).SameCycle v₀ w → T v < T w

/-- A listing exists. -/
theorem exists_isListing (σ : Perm (X × Bool)) (S : Finset X) : ∃ T, IsListing σ S v₀ T := by
  classical
  set f := succ σ S
  set N := Function.minimalPeriod f v₀
  have hpos : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts
    (f.injective.mem_periodicPts v₀)
  have hex : ∀ v, f.SameCycle v₀ v → ∃ n, n < N ∧ f^[n] v₀ = v := fun v hv => by
    obtain ⟨n, rfl⟩ := hv.exists_nat_pow_eq
    refine ⟨n % N, Nat.mod_lt _ hpos, ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, Equiv.Perm.coe_pow]
  choose n hn hn' using hex
  let T : X × Bool → ℕ := fun v =>
    if hv : f.SameCycle v₀ v then n v hv else N + Fintype.equivFin (X × Bool) v
  have huniq : ∀ v hv m, m < N → f^[m] v₀ = v → m = n v hv := fun v hv m hm e =>
    Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 hm) (Set.mem_Iio.2 (hn v hv))
      (e.trans (hn' v hv).symm)
  refine ⟨T, ?_, fun v w e => ?_, fun v hv hne => ?_, fun v w hv hw => ?_⟩
  · simp only [T, dif_pos (Equiv.Perm.SameCycle.refl f v₀)]
    exact (huniq v₀ _ 0 hpos rfl).symm
  · simp only [T] at e
    split_ifs at e with h1 h2 h2
    · rw [← hn' v h1, ← hn' w h2, e]
    · have := hn v h1
      omega
    · have := hn w h2
      omega
    · exact (Fintype.equivFin _).injective (Fin.ext (by omega))
  · have hv' : f.SameCycle v₀ (f v) := Equiv.Perm.sameCycle_apply_right.2 hv
    show T (f v) = T v + 1
    simp only [T]
    rw [dif_pos hv', dif_pos (show f.SameCycle v₀ v from hv)]
    refine (huniq _ hv' _ ?_ ?_).symm
    · have h1 := hn v hv
      by_contra hN
      apply hne
      have h2 : n v hv + 1 = N := by omega
      show f v = v₀
      rw [← hn' v hv, ← Function.iterate_succ_apply' f, Nat.succ_eq_add_one, h2]
      exact Function.iterate_minimalPeriod
    · rw [Function.iterate_succ_apply', hn' v hv]
  · simp only [T]
    rw [dif_pos (show f.SameCycle v₀ v from hv), dif_neg (show ¬f.SameCycle v₀ w from hw)]
    have := hn v hv
    omega

variable {v₀} {T : X × Bool → ℕ}

/-- A listing of a single curve is a tour. -/
theorem IsListing.isTour (h : IsListing σ S v₀ T) (hall : ∀ v, (succ σ S).SameCycle v₀ v) :
    IsTour σ S v₀ T := by
  classical
  refine ⟨h.zero, h.injective, fun v => ?_, fun w hw => h.step w (hall w) hw⟩
  -- the times up to `T v` all occur
  have hocc : ∀ k w, T w = k → ∀ m ≤ k, ∃ w', T w' = m := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro w hw m hm
      rcases hm.eq_or_lt with rfl | hlt
      · exact ⟨w, hw⟩
      obtain ⟨w', rfl⟩ := (succ σ S).surjective w
      have hne : succ σ S w' ≠ v₀ := fun e => by
        rw [e, h.zero] at hw
        omega
      have hst := h.step w' (hall w') hne
      exact ihk (k - 1) (by omega) w' (by omega) m (by omega)
  have hsub : Finset.range (T v + 1) ⊆ Finset.univ.image T := fun m hm => by
    obtain ⟨w, hw⟩ := hocc _ v rfl m (by simpa [Nat.lt_succ_iff] using hm)
    exact Finset.mem_image.2 ⟨w, Finset.mem_univ _, hw⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  simpa using this

/-- The visits whose crossing is not smoothed are climbed along the listing. -/
def IsClimbing (S : Finset X) (o : X → Bool) (T : X × Bool → ℕ) : Prop :=
  ∀ x ∉ S, T (x, !o x) < T (x, o x)

omit [Fintype X] [DecidableEq X] in
/-- A climbed lower visit comes before the upper one. -/
theorem IsClimbing.lt (hc : IsClimbing S o T) {v : X × Bool} (hS : v.1 ∉ S)
    (hv : v.2 ≠ o v.1) : T v < T (v.1, !v.2) := by
  obtain ⟨x, b⟩ := v
  obtain rfl : b = !o x := by
    revert hv
    cases b <;> cases o x <;> simp
  simpa using hc x hS

/-- A climbed single curve has cut determinant one. -/
theorem det_cutMatrix_eq_one (t : Rˣ) (h : IsTour σ S v₀ T) (hc : IsClimbing S o T) :
    (cutMatrix t v₀ σ S o).det = 1 := by
  classical
  set N := Fintype.card (X × Bool)
  let e : X × Bool ≃ Fin N := Equiv.ofBijective (fun v => ⟨T v, h.lt_card v⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b hab => h.injective (congrArg Fin.val hab), (Fintype.card_fin _).symm⟩)
  have hzero : ∀ v w, T w ≤ T v → Function.update (colourMix t σ S o v) v₀ 0 w = (0 : R) := by
    intro v w hwv
    rcases eq_or_ne w v₀ with rfl | hw
    · simp
    rw [Function.update_of_ne hw]
    have h₁ : w ≠ succ σ S v := fun e => by
      have := h.step v (e ▸ hw)
      rw [← e] at this
      omega
    unfold colourMix
    split_ifs with hl
    · rw [succ_of_notMem hl.1] at h₁
      have h₂ : w ≠ σ (v.1, !v.2) := fun e => by
        rw [← succ_of_notMem (σ := σ) (v := (v.1, !v.2)) hl.1] at e
        have := h.step (v.1, !v.2) (e ▸ hw)
        rw [← e] at this
        have := hc.lt hl.1 hl.2
        omega
      simp [h₁, h₂]
    · simp [h₁]
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_of_isUpperTriangular ?_]
  · refine Finset.prod_eq_one fun i _ => ?_
    simp [cutMatrix_row, hzero _ _ le_rfl]
  · intro i j hji
    have hTe : ∀ k, T (e.symm k) = (k : ℕ) := fun k => congrArg Fin.val (e.apply_symm_apply k)
    have hne : e.symm j ≠ e.symm i := fun he => (ne_of_lt hji) (e.symm.injective he)
    have hle : T (e.symm j) ≤ T (e.symm i) := by
      rw [hTe, hTe]
      exact Fin.le_def.1 (le_of_lt hji)
    simp [cutMatrix_row, hzero _ _ hle, hne]

/-- A climbed state of several curves has cut determinant zero. -/
theorem det_cutMatrix_eq_zero (t : Rˣ) (h : IsListing σ S v₀ T) (hc : IsClimbing S o T)
    {b : X × Bool} (hb : ¬(succ σ S).SameCycle v₀ b) : (cutMatrix t v₀ σ S o).det = 0 := by
  classical
  set p : X × Bool → Prop := fun v => ¬(succ σ S).SameCycle v₀ v with hp
  have hp₀ : ¬p v₀ := fun hh => hh (Equiv.Perm.SameCycle.refl _ _)
  have hps : ∀ v, p v → p (succ σ S v) := fun v hv hh =>
    hv (Equiv.Perm.sameCycle_apply_right.1 hh)
  have hmix : ∀ v, p v → (∀ e, ¬p e → colourMix t σ S o v e = (0 : R)) ∧
      ∑ e, colourMix t σ S o v e = (1 : R) := by
    intro v hv
    have h₁ : p (succ σ S v) := hps v hv
    unfold colourMix
    split_ifs with hl
    · rw [succ_of_notMem hl.1] at h₁
      have hv' : p (v.1, !v.2) := fun hh => by
        have := h.later _ _ hh hv
        have := hc.lt hl.1 hl.2
        omega
      have h₂ := hps _ hv'
      rw [succ_of_notMem (v := (v.1, !v.2)) hl.1] at h₂
      refine ⟨fun e he => ?_, ?_⟩
      · simp [show e ≠ σ v from fun hh => he (hh ▸ h₁),
          show e ≠ σ (v.1, !v.2) from fun hh => he (hh ▸ h₂)]
      · simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    · exact ⟨fun e he => by simp [show e ≠ succ σ S v from fun hh => he (hh ▸ h₁)], by simp⟩
  rw [Matrix.twoBlockTriangular_det' _ p fun v (hv : p v) e (he : ¬p e) => ?_]
  swap
  · rw [cutMatrix_row, Pi.sub_apply, Pi.single_eq_of_ne (fun hh : e = v => he (hh ▸ hv))]
    rcases eq_or_ne e v₀ with rfl | he₀
    · simp
    · simp [he₀, (hmix v hv).1 e he]
  convert zero_mul _ using 2
  set M := Matrix.toSquareBlockProp (cutMatrix t v₀ σ S o) p
  have hrow : M.mulVec 1 = 0 := by
    funext ⟨v, hv⟩
    simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
    show ∑ e : {e // p e}, cutMatrix t v₀ σ S o v e = 0
    have key : ∀ e : {e // p e}, cutMatrix t v₀ σ S o v e =
        (Pi.single v 1 : X × Bool → R) e - colourMix t σ S o v e := fun ⟨e, he⟩ => by
      rw [cutMatrix_row, Pi.sub_apply, Function.update_of_ne fun hh : e = v₀ => hp₀ (hh ▸ he)]
    rw [Finset.sum_congr rfl fun e _ => key e,
      ← Finset.sum_subtype (Finset.univ.filter p) (by simp)
        (fun e => (Pi.single v 1 : X × Bool → R) e - colourMix t σ S o v e),
      Finset.sum_filter_of_ne (fun e _ hne => ?_), Finset.sum_sub_distrib, (hmix v hv).2]
    · simp
    · refine Classical.byContradiction fun he => hne (by
        simp [show e ≠ v from fun hh => he (hh ▸ hv), (hmix v hv).1 e he])
  have hadj := congrArg (M.adjugate.mulVec) hrow
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at hadj
  have h' := congrFun hadj ⟨b, hb⟩
  simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h'
  convert h' using 3

/-- On a climbed state only the state itself can contribute to the smoothing sum. -/
theorem IsListing.eq_of_ascending (h : IsListing σ S v₀ T) (hc : IsClimbing S o T) {S' : Finset X}
    {T' : X × Bool → ℕ} (hS : S ⊆ S') (hT' : IsTour σ S' v₀ T')
    (ha : ∀ x ∈ S' \ S, T' (x, o x) < T' (x, !o x)) : S' = S := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ : (S' \ S).Nonempty :=
    Finset.sdiff_nonempty.2 fun hsub => hne (Finset.Subset.antisymm hsub hS)
  obtain ⟨w, hw, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun v : X × Bool => v.1 ∈ S' \ S) T' ⟨(x, false), by simpa using hx⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hmin
  -- both curves agree up to the first new crossing
  have hag : ∀ k, ∀ v, T' v = k → k ≤ T' w → (succ σ S).SameCycle v₀ v ∧ T v = k := by
    intro k
    induction k with
    | zero =>
      intro v hv _
      rw [hT'.injective (hv.trans hT'.zero.symm)]
      exact ⟨Equiv.Perm.SameCycle.refl _ _, h.zero⟩
    | succ k ih =>
      intro v hv hk
      obtain ⟨v', rfl⟩ := (succ σ S').surjective v
      have hne : succ σ S' v' ≠ v₀ := fun e => by rw [e, hT'.zero] at hv; omega
      have hk' : T' v' = k := by have := hT'.step v' hne; omega
      obtain ⟨hcyc, hTv⟩ := ih v' hk' (by omega)
      have hout : v'.1 ∉ S' \ S := fun hc' => by have := hmin v' hc'; omega
      have heq : succ σ S' v' = succ σ S v' := succ_congr
        ⟨fun h1 => by_contra fun h2 => hout (Finset.mem_sdiff.2 ⟨h1, h2⟩), fun h1 => hS h1⟩
      rw [heq] at hne ⊢
      exact ⟨Equiv.Perm.sameCycle_apply_right.2 hcyc, by rw [h.step v' hcyc hne, hTv]⟩
  obtain ⟨hcyc, hTw⟩ := hag _ w rfl le_rfl
  obtain ⟨z, c⟩ := w
  simp only at hw hmin
  have hzS : z ∉ S := (Finset.mem_sdiff.1 hw).2
  have hfirst := hmin (z, !c) (by simpa using hw)
  obtain rfl : c = o z := by
    by_contra hcz
    have hcz' : c = !o z := by
      revert hcz
      cases c <;> cases o z <;> simp
    subst hcz'
    have := ha z hw
    rw [Bool.not_not] at hfirst
    omega
  -- the lower visit comes earlier on the listing, hence on the tour
  have hlow := hc z hzS
  have hcyc' : (succ σ S).SameCycle v₀ (z, !o z) := by_contra fun hn => by
    have := h.later _ _ hcyc hn
    omega
  obtain ⟨v, hv⟩ := hT'.exists_eq (n := T (z, !o z))
    (lt_trans (hTw ▸ hlow) (hT'.lt_card _))
  obtain ⟨-, hTv⟩ := hag _ v hv (by omega)
  have := hmin v (by rw [h.injective hTv]; exact hw)
  omega

/-- The value of both sides on a climbed state. -/
theorem normalisedDet_eq_of_climbing {k : ℤ}
    (hW : ∀ S T, IsTour σ S v₀ T → climbingWrithe S T = k) (h : IsListing σ S v₀ T)
    (hc : IsClimbing S o T) (z : R) :
    normalisedDet u v₀ σ S o = ↑(u ^ k) * smoothingSum v₀ z σ S o := by
  classical
  rw [normalisedDet, smoothingSum, Finset.sum_eq_single S
    (fun S' _ hne => if_neg fun ⟨h1, T', h2, h3⟩ => hne (h.eq_of_ascending hc h1 h2 h3))
    (fun hn => absurd (Finset.mem_univ S) hn)]
  by_cases hall : ∀ v, (succ σ S).SameCycle v₀ v
  · have hT := h.isTour hall
    have hwr : writheOff S o = k := by
      rw [← hW S T hT, writheOff, climbingWrithe]
      refine Finset.sum_congr rfl fun x hx => ?_
      have := hc x (Finset.mem_compl.1 hx)
      cases hox : o x <;> simp only [hox, Bool.not_false, Bool.not_true] at this <;>
        simp [crossingSign, lowerSign, hox, this, this.le]
    rw [det_cutMatrix_eq_one _ hT hc, hwr, if_pos ⟨subset_rfl, T, hT, by simp⟩]
    simp
  · push Not at hall
    obtain ⟨b, hb⟩ := hall
    rw [det_cutMatrix_eq_zero _ h hc hb, if_neg]
    · simp
    rintro ⟨-, T', hT', -⟩
    apply hb
    have hb' : (succ σ S)^[T' b] v₀ = b := hT'.injective (hT'.iterate (hT'.lt_card b))
    refine ⟨(T' b : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, hb']

/-- **The cut determinant is the ascending smoothing sum, up to a power of `u`.** -/
theorem writhe_mul_det_cutMatrix {k : ℤ}
    (hW : ∀ S T, IsTour σ S v₀ T → climbingWrithe S T = k) (S : Finset X) (o : X → Bool) :
    normalisedDet u v₀ σ S o = ↑(u ^ k) * smoothingSum v₀ ((u : R) - ↑u⁻¹) σ S o := by
  classical
  induction hn : Sᶜ.card using Nat.strong_induction_on generalizing S o with
  | _ n ih =>
  subst hn
  obtain ⟨T, hT⟩ := exists_isListing v₀ σ S
  induction hm : (Finset.univ.filter fun x => x ∉ S ∧ T (x, o x) < T (x, !o x)).card
    using Nat.strong_induction_on generalizing o with
  | _ m ihm =>
  subst hm
  by_cases hbad : ∃ x, x ∉ S ∧ T (x, o x) < T (x, !o x)
  · obtain ⟨x, hx, hlt⟩ := hbad
    have h1 := ihm _ (Finset.card_lt_card ⟨fun y => ?_, fun hsub => ?_⟩)
      (Function.update o x (!o x)) rfl
    · have h2 := ih (insert x S)ᶜ.card (Finset.card_lt_card (Finset.compl_ssubset_compl.2
        (Finset.ssubset_insert hx))) (insert x S) o rfl
      have h3 := normalisedDet_skein (σ := σ) u v₀ (o := o) hx
      have h4 := smoothingSum_skein (σ := σ) v₀ ((u : R) - ↑u⁻¹) (o := o) hx
      rw [h1, h2] at h3
      linear_combination h3 - (↑(u ^ k) : R) * h4
    · rcases eq_or_ne y x with rfl | hy
      · simp only [Finset.mem_filter, Function.update_self, Bool.not_not]
        rintro ⟨-, -, h⟩
        omega
      · simp [Function.update_of_ne hy]
    · have hmem := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ x, hx, hlt⟩)
      simp only [Finset.mem_filter, Function.update_self, Bool.not_not] at hmem
      omega
  · push Not at hbad
    refine normalisedDet_eq_of_climbing u hW hT (fun x hx => ?_) _
    rcases (hbad x hx).eq_or_lt with he | hlt
    · have := congrArg Prod.snd (hT.injective he)
      simp at this
    · exact hlt

end Knot.CrowellMurasugi
