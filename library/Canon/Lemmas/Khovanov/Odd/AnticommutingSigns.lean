/-
Anticommuting signs are signs of one convention up to a change on whole components of a colouring.
-/
import Canon.Lemmas.Khovanov.Odd.CheckerCycles
import Canon.Lemmas.Khovanov.Odd.PointSignExists
import Canon.Lemmas.Khovanov.Odd.SignUniqueness

/-!
# All anticommuting signs

Anticommutation fixes the product of the signs around every square but the ladybug configurations.
Divided by signs of one convention, any anticommuting signs give a function on ladybugs whose sums
over cubes vanish, hence an indicator of a union `T` of components of the graph of a checkerboard
colouring: they have that convention after the signs of the merges at the crossings of `T` on one
side of the colouring are changed.

* `KhovanovOdd.faceProduct`: the product of four signs around a square.
* `KhovanovOdd.exists_isPointSign_mul_flipSign`: the set `T`.
-/

namespace KhovanovOdd

open Diagram Function KhovanovB

variable {ι' : Type*} [DecidableEq ι']

/-- The product of the four signs around the square at `s` in the directions `a`, `b`. -/
def faceProduct (ε : (ι' → Bool) → ι' → ℤˣ) (s : ι' → Bool) (a b : ι') : ℤˣ :=
  ε s a * ε (update s a true) b * (ε s b * ε (update s b true) a)

/-- The products of products. -/
theorem faceProduct_mul (ε ε' : (ι' → Bool) → ι' → ℤˣ) (s : ι' → Bool) (a b : ι') :
    faceProduct (fun s c => ε s c * ε' s c) s a b =
      faceProduct ε s a b * faceProduct ε' s a b := by
  simp only [faceProduct]
  ac_rfl

/-- Around the six faces of a cube the products multiply to `1`. -/
theorem faceProduct_cube (ε : (ι' → Bool) → ι' → ℤˣ) (w : ι' → Bool) {a b c : ι'} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    faceProduct ε w a b * faceProduct ε (update w c true) a b *
        (faceProduct ε w a c * faceProduct ε (update w b true) a c) *
      (faceProduct ε w b c * faceProduct ε (update w a true) b c) = 1 := by
  simp only [faceProduct, update_comm hab.symm, update_comm hac.symm, update_comm hbc.symm]
  have key : ∀ u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈ u₉ v₁ v₂ v₃ : ℤˣ,
      u₁ * u₄ * (u₂ * u₅) * (u₆ * v₃ * (u₇ * v₁)) * (u₁ * u₈ * (u₃ * u₆) *
          (u₅ * v₂ * (u₉ * v₁))) * (u₂ * u₉ * (u₃ * u₇) * (u₄ * v₂ * (u₈ * v₃))) = 1 := by
    intros
    simp only [mul_comm, mul_left_comm]
    simp [Int.units_mul_self]
  exact key ..

variable {D : PD}

/-- **Anticommuting signs have one convention after a change on whole components.** -/
theorem exists_isPointSign_mul_flipSign {χ : D.Dart → Bool}
    (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
    {k : D.Crossing → ZMod 4} (hk : ∀ c, D.isOver (c, k c) = false)
    {ε : D.State → D.Crossing → ℤˣ}
    (hε : IsOddSign ℤ D.circleOf (tailMark D k) (headMark D k) ε) :
    ∃ T : Finset D.Crossing, (∀ Z, IsCheckerCycle D χ Z → IsCheckerCycle D χ (Z ∩ T)) ∧
      IsPointSign D k false fun s c =>
        ε s c * flipSign D (sideOn D χ T) s c := by
  obtain ⟨σ, hσ⟩ := exists_isPointSign D k hk false
  set η : D.State → D.Crossing → ℤˣ := fun s c => ε s c * σ s c with hη
  set base : Finset D.Crossing → D.Crossing → D.Crossing → D.State := fun A a b =>
    update (update (D.checkerFlip χ A) a false) b false
  classical
  set φ : Finset D.Crossing → D.Crossing → D.Crossing → ZMod 2 := fun A a b =>
    if a ∉ A ∧ b ∉ A ∧ a ≠ b ∧ faceProduct η (base A a b) a b = -1 then 1 else 0 with hφ
  have opp : ∀ t c, D.circleOf t (tailMark D k c) = D.circleOf t (headMark D k c) ↔
      D.dartCircle t (c, 0) = D.dartCircle t (c, 2) :=
    fun t c => D.dartCircle_opp_iff_zero t c (k c)
  -- off ladybugs the products agree
  have agree : ∀ {s : D.State} {a b : D.Crossing}, a ≠ b → s a = false → s b = false →
      faceProduct η s a b = -1 →
      D.dartCircle s (a, 0) = D.dartCircle s (a, 2) ∧
        D.dartCircle (update s b true) (a, 0) ≠ D.dartCircle (update s b true) (a, 2) ∧
        D.checkerState χ a ≠ D.checkerState χ b := by
    intro s a b hab ha hb hP
    by_contra hn
    have e : faceProduct ε s a b = faceProduct σ s a b := by
      refine IsOddSign.faceProduct_eq (isPointCube_marks D k) D.circleOf_surjective hε
        (hσ.isOddSign ℤ) hab ha hb ?_
      rcases pointSquare_cases hab ha hb with ⟨t1, t2, -⟩ | ⟨n1, -, -, -, -⟩ |
        ⟨e1, n1', -, n2', hall, -⟩
      · simp only [ne_eq, opp, ← t1, ← t2]
        tauto
      · exact Or.inl (Or.inl fun h => n1 ((opp _ _).1 h))
      · exact absurd ⟨e1, n1', LadybugFace.checkerboard_ne D.isPlanar h1 h2 hab ha hb hall n2'⟩ hn
    rw [hη, faceProduct_mul, e, Int.units_mul_self] at hP
    exact absurd hP (by decide)
  have hbase : ∀ {A : Finset D.Crossing} {a b : D.Crossing}, a ∉ A → b ∉ A →
      ((D.checkerEquiv χ (base A a b)).erase a).erase b = A := by
    intro A a b ha hb
    ext e
    rcases eq_or_ne e b with rfl | heb
    · simp [hb]
    rcases eq_or_ne e a with rfl | hea
    · simp [ha]
    by_cases he : e ∈ A <;> simp [base, PD.checkerEquiv, PD.checkerFlip, heb, hea, he]
  have hprod : ∀ {A : Finset D.Crossing} {a b : D.Crossing}, a ∉ A → b ∉ A → a ≠ b →
      φ A a b = if faceProduct η (base A a b) a b = -1 then 1 else 0 := fun ha hb hab => by
    simp [hφ, ha, hb, hab]
  have hcocycle : IsExchangeCocycle (IsCheckerCycle D χ) (D.checkerState χ) φ := by
    refine ⟨fun A a b => ?_, fun A a b h => ?_, fun A a b c hab hac hbc ha hb hc => ?_⟩
    · rcases eq_or_ne a b with rfl | hab
      · rfl
      have e : faceProduct η (base A b a) b a = faceProduct η (base A a b) a b := by
        simp only [base, faceProduct, update_comm hab]
        exact mul_comm _ _
      simp only [hφ, e, ne_comm (a := a) (b := b), and_left_comm]
    · simp only [hφ, ne_eq, ite_eq_right_iff, not_forall] at h
      obtain ⟨⟨ha, hb, hab, hP⟩, -⟩ := h
      have hsa : base A a b a = false := by simp [base, hab]
      have hsb : base A a b b = false := by simp [base]
      obtain ⟨e1, n1, hne⟩ := agree hab hsa hsb hP
      refine ⟨?_, hne⟩
      have := isExchange_of_change h1 h2 hab hsb fun h => n1 (h.1 e1)
      rwa [hbase ha hb] at this
    · set w := update (update (update (D.checkerFlip χ A) a false) b false) c false
      have pair : ∀ {x y z : D.Crossing}, x ≠ y → x ≠ z → y ≠ z → x ∉ A → y ∉ A → z ∉ A →
          update (update (update (D.checkerFlip χ A) x false) y false) z false = w →
          φ A x y + φ (insert z A) x y =
            if faceProduct η w x y * faceProduct η (update w z true) x y = -1 then 1 else 0 := by
        intro x y z hxy hxz hyz hx hy hz hw
        rw [hprod hx hy hxy, hprod (by simp [hx, hxz]) (by simp [hy, hyz]) hxy, ← hw]
        have e : ∀ (B : Finset D.Crossing) v, D.checkerFlip χ B z = v →
            (∀ e, e ≠ z → D.checkerFlip χ B e = D.checkerFlip χ A e) →
            base B x y = update (update (update (update (D.checkerFlip χ A) x false) y false)
              z false) z v := by
          intro B v hv he
          funext e
          rcases eq_or_ne e z with rfl | hez
          · simp [base, hxz.symm, hyz.symm, hv]
          rcases eq_or_ne e y with rfl | hey
          · simp [base, hez]
          rcases eq_or_ne e x with rfl | hex
          · simp [base, hez, hey]
          · simp [base, hez, hey, hex, he e hez]
        have key : ∀ u v : ℤˣ, (if u = -1 then (1 : ZMod 2) else 0) + (if v = -1 then 1 else 0) =
            if u * v = -1 then 1 else 0 := by decide
        rw [e A _ rfl fun _ _ => rfl, e (insert z A) _ rfl fun e he => by simp [PD.checkerFlip, he],
          key]
        cases hσz : D.checkerState χ z <;> simp [PD.checkerFlip, hz, hσz, mul_comm]
      have key : ∀ u v u' : ℤˣ, u * v * u' = 1 → (if u = -1 then (1 : ZMod 2) else 0) +
          (if v = -1 then 1 else 0) + (if u' = -1 then 1 else 0) = 0 := by decide
      rw [pair hab hac hbc ha hb hc rfl, add_assoc (ite _ _ _) (φ A a c),
        pair hac hab hbc.symm ha hc hb (update_comm hbc _ _ _).symm, add_assoc (_ + _) (φ A b c),
        pair hbc hab.symm hac.symm hb hc ha (by
          simp only [w, update_comm hab.symm, update_comm hac.symm])]
      exact key _ _ _ (faceProduct_cube η w hab hac hbc)
  obtain ⟨T, hT, hφT⟩ :=
    exists_cocycle_support isCheckerCycle_empty isCheckerCycle_symmDiff hcocycle
  refine ⟨T, hT, fun s a b hab ha hb => ?_⟩
  set S : D.Crossing → Bool := sideOn D χ T with hSdef
  have hflip : faceProduct (flipSign D S) s a b = faceProduct η s a b := by
    have hη1 : faceProduct η s a b = 1 ∨ faceProduct η s a b = -1 := Int.units_eq_one_or _
    set A := ((D.checkerEquiv χ s).erase a).erase b with hA
    have hs : base A a b = s := by
      funext e
      rcases eq_or_ne e b with rfl | heb
      · simp [base, hb]
      rcases eq_or_ne e a with rfl | hea
      · simp [base, heb, ha]
      have hi := congrFun ((D.checkerEquiv χ).left_inv s) e
      simp only [base, update_of_ne heb, update_of_ne hea]
      refine Eq.trans ?_ hi
      simp [PD.checkerEquiv, PD.checkerFlip, A, heb, hea]
    rcases pointSquare_cases hab ha hb with ⟨t1, t2, -⟩ | ⟨n1, e1', n2, e2', -⟩ |
      ⟨e1, n1', e2, n2', hall, -⟩
    · rw [hη1.resolve_right fun h => (agree hab ha hb h).2.1 (t1.1 (agree hab ha hb h).1)]
      simp only [faceProduct, flipSign, ne_eq, ← t1, ← t2]
      exact (by decide : ∀ x y : ℤˣ, x * y * (y * x) = 1) _ _
    · rw [hη1.resolve_right fun h => n1 (agree hab ha hb h).1]
      have hE := isExchange_of_change h1 h2 hab hb fun h => n1 (h.2 e1')
      have hS : S a = S b := by
        simp only [hSdef, sideOn, checkerState_eq_of_parallel h1 h2 hab ha hb n1 e1' n2 e2',
          (hφT _ a b hE).1]
      cases hb' : S b <;> simp [faceProduct, flipSign, hS, hb', n1, n2, e1', e2']
    · have hE := isExchange_of_change h1 h2 hab hb fun h => n1' (h.1 e1)
      have hne := LadybugFace.checkerboard_ne D.isPlanar h1 h2 hab ha hb hall n2'
      have hiff := (hφT _ a b hE).2 hne
      rw [hprod hE.1 hE.2.1 hab, hs] at hiff
      have hmem : b ∈ T ↔ a ∈ T := (hφT _ a b hE).1
      rcases hη1 with h | h <;> rw [h] <;> rw [h] at hiff
      · have : a ∉ T := by simpa using hiff
        simp [faceProduct, flipSign, hSdef, sideOn, this, hmem]
      · have haT : a ∈ T := by simpa using hiff
        cases hσa : D.checkerState χ a <;> cases hσb : D.checkerState χ b
        all_goals first
          | exact absurd (hσa.trans hσb.symm) hne
          | simp [faceProduct, flipSign, hSdef, sideOn, haT, hmem, hσa, hσb, e1, e2, n1', n2']
  refine Eq.trans ?_ (hσ s a b hab ha hb)
  refine congrArg Units.val ?_
  show faceProduct (fun s c => ε s c * flipSign D S s c) s a b = faceProduct σ s a b
  rw [faceProduct_mul, hflip, hη, faceProduct_mul, ← mul_assoc, Int.units_mul_self, one_mul]

end KhovanovOdd
