/-
The relations of the long chords of a thin knot hold for values that come back.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisLong
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic

/-!
# Values that come back

A multiple of the relation of a long chord is the change of a chord from the point in one round of
the circle, up to units.  The multiple is by a unit, too: there is a test over the dual numbers of
the Gaussian integers where the change is `i - 1`, up to units, and the norm of `i - 1` is `2`.  So
the relations of the long chords hold if the chords from the point come back after one round.

## Main result

* `KnotContact.Thin.IsAxisTriple.map_long_eq_zero`
-/

open Multiplicative MulOpposite Braid NgDGA Set

noncomputable section

namespace KnotContact.Thin

open Cord

/-- If the products act as zero, a word only moves the strands of a frame. -/
private theorem moveWord_eq {n : ℕ} {S H H' : Type} [Ring S] [AddCommGroup H] [Module S H]
    [AddCommGroup H'] [Module Sᵐᵒᵖ H'] {μ : H →+ H' →+ S} {τ τ' : Multiplicative (ℤ × ℤ) →* S}
    (hμ : IsPairing μ) (h : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)))
    (h1 : ∀ x y z, μ x y • (z : H) = 0) (h2 : ∀ x y z, op (μ x y) • (z : H') = 0)
    (w : List (Fin (n - 1) × Bool)) (F : (Fin n → H) × (Fin n → H')) :
    moveWord τ' μ w F = (F.1 ∘ strandPerm w, F.2 ∘ strandPerm w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    refine (congrArg (moveLetter τ' μ a) ih).trans ?_
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · rw [(moveLetter_apply h a _ i).1, ← hμ.smul_right, neg_smul, h1, neg_zero, ite_self, add_zero]
      rfl
    · rw [(moveLetter_apply h a _ i).2, ← hμ.smul_left, neg_smul, h2, neg_zero, ite_self, add_zero]
      rfl

variable {D : Type} [CommRing D]

/-- The dual numbers act through their first component. -/
local instance : Module (DualNumber D) D :=
  Module.compHom D (TrivSqZeroExt.fstHom D D D).toRingHom

/-- The same on the right. -/
local instance : Module (DualNumber D)ᵐᵒᵖ D :=
  Module.compHom D ((TrivSqZeroExt.fstHom D D D).toRingHom.fromOpposite fun _ _ => .all _ _)

/-- The product times the infinitesimal. -/
private def dualPairing (D : Type) [CommRing D] : D →+ D →+ DualNumber D :=
  AddMonoidHom.mul.compr₂ (TrivSqZeroExt.inrHom D D).toAddMonoidHom

private theorem isPairing_dualPairing : IsPairing (dualPairing D) where
  smul_left r x y := by
    refine TrivSqZeroExt.ext (by simp [dualPairing]) (Eq.trans ?_ (by simp [dualPairing]; rfl))
    exact (mul_assoc r.fst x y).trans (mul_comm ..)
  smul_right r x y := by
    refine TrivSqZeroExt.ext (by simp [dualPairing]) (Eq.trans ?_ (by simp [dualPairing]; rfl))
    exact (mul_left_comm x r.fst y).trans (mul_comm ..)

variable {n m q : ℕ} {A₀ A₁ B₀ B₁ C₁ C₂ : Type} {N : AxisNames n m A₀ A₁ B₀ B₁ C₁ C₂}
  {C : AxisChoice n m} {β : Blocks n} {T : TripleValues A₀ A₁ B₀ B₁ C₁ C₂}
  {X : ZMod (2 * m) → Fin n → ℤˣ} {Y : ZMod (2 * m) → OffDiag (Fin n) → ℤˣ}

/-- Values over the dual numbers that change by `z - 1` times a unit in each round. -/
private theorem IsAxisTriple.exists_test (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m) (hβ : β.length ≤ L)
    (hc : ∀ i j, (strandPerm β.reduceOption).SameCycle i j) (z : Dˣ) :
    ∃ (φ : ChordAlgebra A₀ →+* DualNumber D) (v u : ℕ → Fin n → D),
      T.IsWinding N φ (dualPairing D) v u ∧ (∀ i, IsUnit (u 0 i)) ∧
      ∀ i, ∃ y : Dˣ, v (2 * m) i - v 0 i = (z - 1) * y := by
  obtain ⟨x, hx⟩ : ∃ x, ∏ i, C.round β q L i = (x, ofAdd (1, β.exponent)) :=
    ⟨_, Prod.ext rfl (h.snd_prod_round hL)⟩
  let ψ : DualNumber D →+* D := (TrivSqZeroExt.fstHom D D D).toRingHom
  let a : (DualNumber D)ˣ := ⟨1 - DualNumber.eps, 1 + DualNumber.eps, by
    rw [← sub_eq_zero]; ring_nf; simp [pow_two], by
    rw [← sub_eq_zero]; ring_nf; simp [pow_two]⟩
  let κ : ℤˣ →* Dˣ := Units.map (Int.castRingHom D).toMonoidHom
  let b : (DualNumber D)ˣ := Units.map (TrivSqZeroExt.inlHom D D).toMonoidHom
    (κ (x * (-1) ^ β.exponent) * z⁻¹ ^ n)
  let τ := (Units.coeHom (DualNumber D)).comp (powers b (-a))
  let τ' := (Units.coeHom (DualNumber D)).comp (powers b a)
  let ρ := (Units.map ψ.toMonoidHom).comp (signed τ)
  have hρ : ρ (x, ofAdd (1, β.exponent)) = z⁻¹ ^ n := by
    have h1 : Units.map ψ.toMonoidHom b = κ (x * (-1) ^ β.exponent) * z⁻¹ ^ n := Units.ext rfl
    have h2 : Units.map ψ.toMonoidHom (-a) = κ (-1) := Units.ext (by simp [a, ψ, κ])
    have h3 : ρ (x, ofAdd (1, β.exponent)) =
        κ x * Units.map ψ.toMonoidHom (b ^ (1 : ℤ) * (-a) ^ β.exponent) := Units.ext
      ((congrArg ψ (coe_signed τ _)).trans ((map_zsmul ψ _ _).trans (zsmul_eq_mul _ _)))
    rw [h3, map_mul, map_zpow, map_zpow, h1, h2, zpow_one, ← map_zpow, mul_right_comm, ← map_mul,
      ← mul_assoc, ← map_mul, mul_assoc x, Int.units_mul_self, mul_one, Int.units_mul_self, map_one,
      one_mul]
  obtain ⟨c, hc⟩ := exists_apply_eq_mul hc (d := fun i => (z * ρ (C.round β q L i))⁻¹) (by
    rw [Finset.prod_inv_distrib, Finset.prod_mul_distrib, ← map_prod, hx, hρ]
    simp)
  let F : (Fin n → D) × (Fin n → D) := (fun i => c i, fun i => (c i)⁻¹.val)
  have hτ' : τ' (ofAdd (0, -1)) = -τ (ofAdd (0, -1)) := by
    simp [τ, τ', powers]
  have h0 (x y w : D) : dualPairing D x y • w = 0 := by
    exact zero_mul _
  have h0' (x y w : D) : op (dualPairing D x y) • w = 0 := by
    exact zero_mul _
  let F' : (Fin n → D) × (Fin n → D) := (fun i => (z⁻¹ * c i).val, fun i => (z * (c i)⁻¹).val)
  have h3 (i) : ρ (C.round β q L i) * c (strandPerm β.reduceOption i) = z⁻¹ * c i := by
    rw [hc, mul_inv, mul_comm z⁻¹, mul_assoc, mul_inv_cancel_left]
  obtain ⟨φ, v, u, hφ, hw, h1, h2⟩ := h.exists_isWinding (F := F) (F' := F') hX hq hm hL hβ
    isPairing_dualPairing hτ' (by
      rw [moveWord_eq isPairing_dualPairing hτ' h0 h0']
      refine Prod.ext (funext fun i => congrArg Units.val (h3 i).symm)
        (funext fun i => (congrArg Units.val (?_ : z * (c i)⁻¹ =
          ρ (C.round β q L i)⁻¹ * (c (strandPerm β.reduceOption i))⁻¹)).trans ?_)
      · rw [map_inv, ← mul_inv, h3, mul_inv, inv_inv]
      · rfl) (fun i => by
        refine (congrArg TrivSqZeroExt.inr (c i).mul_inv).trans ?_
        simp [τ, powers, a]) fun i j => by
      show TrivSqZeroExt.inr (z⁻¹ * c i * (z * (c j)⁻¹)).val = TrivSqZeroExt.inr (c i * (c j)⁻¹).val
      rw [mul_mul_mul_comm, inv_mul_cancel, one_mul]
  refine ⟨φ, v, u, hw, fun i => ?_, fun i => ⟨z⁻¹ * c i, ?_⟩⟩
  · have h4 : (X 0 i : ℤ) • u 0 i = F'.2 i := congrFun (congrArg Prod.snd h1) i
    have h5 : IsUnit (F'.2 i) := (z * (c i)⁻¹).isUnit
    rw [← h4, zsmul_eq_mul] at h5
    exact isUnit_of_mul_isUnit_right h5
  · rw [show v 0 = F'.1 from congrArg Prod.fst h1, show v (2 * m) = F.1 from congrArg Prod.fst h2]
    simp only [F, F']
    push_cast
    rw [sub_mul, one_mul, z.mul_inv_cancel_left]

/-- Steps on which the letters act as zero preserve what does not depend on units. -/
private theorem IsStep.forall_right {R D : Type} [Ring R] [CommRing D] [Module R D] (f : R →+* D)
    (hf : ∀ (r : R) (x : D), r • x = f r * x) {g : Option (Fin (n - 1) × Bool)}
    {ρ : Equiv.Perm (Fin n)} {e : Fin n → Rˣ} {a : Fin (n - 1) × Bool → R} {w w' : Fin n → D}
    (h : IsStep g ρ e a w w')
    (ha : ∀ g', f (a g') = 0) {P : D → Prop} (hP : ∀ (e : Dˣ) x, P x → P (e * x))
    (hw : ∀ i, P (w i)) (j : Fin n) : P (w' j) := by
  obtain ⟨i, rfl⟩ := ρ.surjective j
  have h1 : w i = e i • w' (ρ i) := by
    rw [h i, add_eq_left]
    cases g with
    | none => rfl
    | some g => rw [Option.elim_some, hf, ha, zero_mul, ite_self]
  have h2 : w' (ρ i) = Units.map f.toMonoidHom (e i)⁻¹ * w i := by
    rw [h1, ← inv_smul_smul (e i) (w' (ρ i)), smul_inv_smul, Units.smul_def, hf]
    rfl
  rw [h2]
  exact hP _ _ (hw i)

private theorem IsStep.sub {R H : Type} [Ring R] [AddCommGroup H] [Module R H]
    {g : Option (Fin (n - 1) × Bool)} {ρ : Equiv.Perm (Fin n)} {e : Fin n → Rˣ}
    {a : Fin (n - 1) × Bool → R} {w w' x x' : Fin n → H} (h : IsStep g ρ e a w w')
    (h' : IsStep g ρ e a x x') : IsStep g ρ e a (w - x) (w' - x') := fun i => by
  rw [Pi.sub_apply, h i, h' i, Pi.sub_apply, smul_sub, add_sub_add_comm]
  cases g with
  | none => simp
  | some g => by_cases hi : i = outer g <;> simp [hi, smul_sub]

/-- The same at all slices: there the letters are infinitesimal, so steps multiply by units. -/
private theorem IsAxisTriple.exists_values (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m) (hβ : β.length ≤ L)
    (hc : ∀ i j, (strandPerm β.reduceOption).SameCycle i j) (z : Dˣ) :
    ∃ (φ : ChordAlgebra A₀ →+* DualNumber D) (v u : ℕ → Fin n → D),
      T.IsWinding N φ (dualPairing D) v u ∧
      (∀ a, (φ (wordElement (chordLetter a))).fst = 0) ∧ (∀ l i, IsUnit (u l i)) ∧
      ∀ l i, ∃ y : Dˣ, v (l + 2 * m) i - v l i = (z - 1) * y := by
  obtain ⟨φ, v, u, hw, hu, hv⟩ := h.exists_test hX hq hm hL hβ hc z
  let ψ : DualNumber D →+* D := (TrivSqZeroExt.fstHom D D D).toRingHom
  have h1 (l : ℕ) (p) : ψ.comp φ (wordElement (chordLetter (N.short (l, p)))) = 0 := by
    induction l generalizing p with
    | zero =>
      have h2 := hw.product 0
      rw [Nat.cast_zero] at h2
      have h3 := ((hX.product_iff (s := 0) (by cases m <;> exact dvd_zero q)
        (eq_zero_of_mem_nearIdeal fun d _ p => hw.pure _)).1 h2).2 p
      rw [Nat.cast_zero]
      exact (congrArg ψ h3).trans ((map_zsmul ψ _ _).trans (smul_zero _))
    | succ l ih =>
      rw [Nat.cast_succ]
      exact h.map_letter_eq_zero (fun p => (congrArg ψ (hw.pure _)).trans (map_zero ψ)) ih p
  have h2 (a) : ψ (φ (wordElement (chordLetter a))) = 0 := by
    have : NeZero (2 * m) := ⟨by omega⟩
    have h2 := h1 (N.short.symm a).1.val (N.short.symm a).2
    rwa [ZMod.natCast_zmod_val, Prod.mk.eta, Equiv.apply_symm_apply] at h2
  refine ⟨φ, v, u, hw, h2, fun l => ?_, fun l => ?_⟩
  · induction l with
    | zero => exact hu
    | succ l ih =>
      obtain ⟨x, ν, ζ, hs⟩ := h.exists_isRightStep_iff l
      refine IsStep.forall_right (ψ.fromOpposite fun _ _ => .all _ _) (fun r x => rfl)
        (((hs (τ := classes φ) (fun _ => rfl) fun p => hw.pure _).2).1 (hw.right l)) (fun g => ?_)
        (fun e x hx => e.isUnit.mul hx) ih
      rw [map_zsmul]
      exact (congrArg (ν • ·) ((map_mul ψ _ _).trans (by rw [h2, mul_zero]))).trans (smul_zero ν)
  · induction l with
    | zero => simpa using hv
    | succ l ih =>
      obtain ⟨ν, ζ, hs⟩ := h.exists_isLeftStep_iff l
      replace hs {v v' : Fin n → D} :=
        (hs (τ := classes φ) (fun _ => rfl) fun p => hw.pure _).2 (v := v) (v' := v')
      have h3 := hw.left (l + 2 * m)
      rw [Nat.cast_add, ZMod.natCast_self, add_zero] at h3
      rw [add_right_comm]
      refine IsStep.forall_right ψ (fun r x => rfl) ((hs.1 h3).sub (hs.1 (hw.left l))) (fun g => ?_)
        (P := fun x => ∃ y : Dˣ, x = (z - 1) * y) (fun e x hx => ?_) ih
      · rw [map_zsmul, AxisNames.leftCord, map_mul, h2, zero_mul, smul_zero]
      · obtain ⟨y, rfl⟩ := hx
        exact ⟨e * y, by rw [Units.val_mul, mul_left_comm]⟩

private theorem mul_eq_zero_of_fst {x y : DualNumber D} (hx : x.fst = 0) (hy : y.fst = 0) :
    x * y = 0 :=
  TrivSqZeroExt.ext (by simp [hx]) (by simp [hx, hy])

/-- **The relations of the long chords hold** for values along the line that come back. -/
theorem IsAxisTriple.map_long_eq_zero (h : IsAxisTriple N C β q T) (hX : T.HasSigns N q X Y)
    (hq : 0 < q) (hm : 3 * q + 1 < 2 * m) {L : ℕ} (hL : L * q = 2 * m) (hβ : β.length ≤ L)
    (hc : ∀ i j, (strandPerm β.reduceOption).SameCycle i j) {S H H' : Type} [Ring S]
    [AddCommGroup H] [Module S H] [AddCommGroup H'] [Module Sᵐᵒᵖ H'] {φ : ChordAlgebra A₀ →+* S}
    {μ : H →+ H' →+ S} {v : ℕ → Fin n → H} {u : ℕ → Fin n → H'} (hw : T.IsWinding N φ μ v u)
    (hv : ∀ l, v (l + 2 * m) = v l) (c : ZMod (2 * m) × Fin n × Fin n) :
    φ (T.pure (N.pure (.inr c))) = 0 := by
  obtain ⟨rank, hr⟩ := h.exists_long (by omega)
  choose K γ γ' hK using hr
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨φ₀, v₀, u₀, hw₀, h1, h2, h3⟩ := h.exists_values hX hq hm hL hβ hc (D := ℤ√(-1))
    ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> simp, by ext <;> simp⟩
  let ψ : DualNumber (ℤ√(-1)) →+* ℤ√(-1) := (TrivSqZeroExt.fstHom (ℤ√(-1)) _ _).toRingHom
  have h4 (k : ℕ) (s i j) (hk : rank (opposite s, i, j) = k) : IsUnit (K s i j) ∧
      ψ (φ₀ (T.pure (N.pure (.inr (opposite s, i, j))))) = 0 := by
    induction k using Nat.strong_induction_on generalizing s i j with
    | _ k ih =>
    subst hk
    have h5 := hK s i j hw₀ (fun c hc a w => by
      obtain ⟨t, i', j'⟩ := c
      have h6 := (ih _ hc (opposite t) i' j' (by rw [opposite_involutive _])).2
      rw [opposite_involutive _] at h6
      simp only [map_mul]
      exact ⟨mul_eq_zero_of_fst (by rw [TrivSqZeroExt.fst_mul, h1, zero_mul]) h6, mul_eq_zero_of_fst
        ((TrivSqZeroExt.fst_mul ..).trans (mul_eq_zero_of_left h6 _)) (h1 a)⟩)
        s.val (ZMod.natCast_zmod_val s)
    obtain ⟨y, hy⟩ := h3 s.val i
    obtain ⟨y', hy'⟩ := h2 (s.val + m) j
    rw [hy, ← hy'] at h5
    have h6 : IsUnit (K s i j) := by
      have h7 := congrArg (fun x => (TrivSqZeroExt.snd x).norm.natAbs) h5
      beta_reduce at h7
      rw [TrivSqZeroExt.snd_smul, zsmul_eq_mul, Zsqrtd.norm_mul, Zsqrtd.norm_intCast,
        show dualPairing (ℤ√(-1)) _ _ = TrivSqZeroExt.inr (_ * _) from rfl, TrivSqZeroExt.snd_inr,
        Zsqrtd.norm_mul, Zsqrtd.norm_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul (_ * _),
        Int.natAbs_mul (Zsqrtd.norm _), Zsqrtd.norm_eq_one_iff.2 y.isUnit,
        Zsqrtd.norm_eq_one_iff.2 y'.isUnit, mul_one, mul_one] at h7
      exact Int.isUnit_iff_natAbs_eq.2 (Nat.isUnit_iff.1 (Nat.prime_two.squarefree _ ⟨_, h7.symm⟩))
    refine ⟨h6, ?_⟩
    have h7 := congrArg ψ h5
    rw [map_zsmul, show ψ (dualPairing (ℤ√(-1)) _ _) = 0 from rfl, h6.smul_eq_zero,
      ← RingHom.comp_apply, map_mul, map_mul,
      ((isUnit_classElement _).map (ψ.comp φ₀)).mul_left_eq_zero,
      ((isUnit_classElement _).map (ψ.comp φ₀)).mul_right_eq_zero] at h7
    exact h7
  have h5 (k : ℕ) (s i j) (hk : rank (opposite s, i, j) = k) :
      φ (T.pure (N.pure (.inr (opposite s, i, j)))) = 0 := by
    induction k using Nat.strong_induction_on generalizing s i j with
    | _ k ih =>
    subst hk
    have h5 := hK s i j hw (fun c hc a w => by
      obtain ⟨t, i', j'⟩ := c
      have h6 := ih _ hc (opposite t) i' j' (by rw [opposite_involutive _])
      rw [opposite_involutive _] at h6
      simp only [map_mul, h6, mul_zero, zero_mul, and_self]) s.val (ZMod.natCast_zmod_val s)
    rwa [hv, sub_self, map_zero, AddMonoidHom.zero_apply, (h4 _ s i j rfl).1.smul_eq_zero, map_mul,
      map_mul, ((isUnit_classElement _).map φ).mul_left_eq_zero,
      ((isUnit_classElement _).map φ).mul_right_eq_zero] at h5
  obtain ⟨t, i, j⟩ := c
  simpa only [opposite_involutive t] using h5 _ (opposite t) i j rfl

end KnotContact.Thin

end
