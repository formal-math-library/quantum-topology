/-
A twisted matrix whose new exponents are zero or one, these only from r to m, is a cone.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Sides

/-!
# The twisted complex of one more wound circle is a cone

Let the generators be those of type r and of type m.  Let each count of the twisted differential
have exponent zero or one at the new unit, one only from r to m, and let none go from m to r.
Then the complex is the cone of `v + u h` between the complexes of the two types, so it has two
classes when that of type r has and both edges are quasi-isomorphisms at `u = 1`.

## Main results

* `FloerTheory.TorsionNonvanishing.twistedMatrix_eq_sides`: a twisted entry split by the new exponent.
* `FloerTheory.TorsionNonvanishing.HasTwoClasses.of_split`: the step on such a matrix.
* `FloerTheory.TorsionNonvanishing.hasTwoClasses_twistedMatrix`: the step on the twisted matrix.
* `FloerTheory.TorsionNonvanishing.sideMatrix_map_atOne`: at `u = 1` the edges are counts of discs.
* `FloerTheory.TorsionNonvanishing.sideMatrix_false_eq`: between generators of one type the counts
  are those twisted at the other units.
-/

open Set Matrix HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.Weighted (weight)
open scoped Manifold

noncomputable section

namespace FloerTheory.TorsionNonvanishing

variable {n : ℕ}

/-- Constants are not a multiple of the new unit by constants. -/
theorem eq_zero_of_towerC_add_unit_mul {a b : Tower n}
    (h : towerC n a + (towerUnit (n + 1) (Fin.last n) : Tower (n + 1)) * towerC n b = 0) :
    a = 0 ∧ b = 0 := by
  rw [towerUnit_last] at h
  have h' : (PowerSeries.C a + (1 + PowerSeries.X) * PowerSeries.C b : PowerSeries (Tower n)) = 0 :=
    h
  have h₁ := congrArg (PowerSeries.coeff 1) h'
  have hb : b = 0 := by
    simpa [add_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] using h₁
  subst hb
  exact ⟨by simpa using congrArg (PowerSeries.coeff 0) h', rfl⟩

variable {G I J : Type*} [Fintype G] [Fintype I] [Fintype J]

/-- **The step on a split matrix.**  With the type r face of two classes and both edges
quasi-isomorphisms at `u = 1`, the whole matrix has two classes. -/
theorem HasTwoClasses.of_split [DecidableEq I] [DecidableEq J] (e : I ⊕ J ≃ G)
    {M : Matrix G G (Tower (n + 1))} {M₀ M₁ : Matrix G G (Tower n)} (hsq : M * M = 0)
    (hM : ∀ y x, M y x = towerC n (M₀ y x) +
      (towerUnit (n + 1) (Fin.last n) : Tower (n + 1)) * towerC n (M₁ y x))
    (hback : ∀ i j, M₀ (e (.inl i)) (e (.inr j)) = 0)
    (hpow : ∀ y x, M₁ (e y) (e x) ≠ 0 → y.isRight ∧ x.isLeft)
    (hr : HasTwoClasses (M₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)))
    (hev : IsExact (cone ((M₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).map (atOne n))
      ((M₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).map (atOne n))
      ((M₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)).map (atOne n))))
    (heh : IsExact (cone ((M₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)).map (atOne n))
      ((M₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)).map (atOne n))
      ((M₁.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)).map (atOne n)))) :
    HasTwoClasses M := by
  set a := M₀.submatrix (e ∘ Sum.inl) (e ∘ Sum.inl)
  set b := M₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inr)
  set v := M₀.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  set h := M₁.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl)
  set u : Tower (n + 1) := (towerUnit (n + 1) (Fin.last n) : Tower (n + 1))
  have hcone : M.submatrix e e =
      cone (a.map (towerC n)) (b.map (towerC n)) (v.map (towerC n) + u • h.map (towerC n)) := by
    have h₁ : ∀ y x, ¬(y.isRight ∧ x.isLeft) → M₁ (e y) (e x) = 0 := fun y x hyx =>
      by_contra fun h' => hyx (hpow y x h')
    ext (i | i) (j | j) <;>
      simp [cone, hM, a, b, v, h, u, h₁, hback]
  have hN : cone (a.map (towerC n)) (b.map (towerC n)) (v.map (towerC n) + u • h.map (towerC n)) *
      cone (a.map (towerC n)) (b.map (towerC n)) (v.map (towerC n) + u • h.map (towerC n)) = 0 := by
    rw [← hcone, submatrix_mul_equiv, hsq, submatrix_zero]
    rfl
  rw [cone, fromBlocks_multiply, ← fromBlocks_zero, fromBlocks_inj] at hN
  have hinj : Function.Injective (towerC n) := PowerSeries.C_injective
  have ha : a * a = 0 := Matrix.map_injective hinj (by
    simpa [Matrix.map_mul] using hN.1)
  have hb : b * b = 0 := Matrix.map_injective hinj (by
    simpa [Matrix.map_mul] using hN.2.2.2)
  have key : ∀ i j, (b * v + v * a) i j = 0 ∧ (b * h + h * a) i j = 0 := fun i j => by
    refine eq_zero_of_towerC_add_unit_mul ?_
    have := congrFun (congrFun hN.2.2.1 i) j
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      ← Matrix.map_mul] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Matrix.zero_apply] at this
    simp only [Matrix.add_apply, map_add]
    rw [← this]
    ring
  have hv : b * v = v * a := Matrix.ext fun i j => CharTwo.add_eq_zero.1 (key i j).1
  have hh : b * h = h * a := Matrix.ext fun i j => CharTwo.add_eq_zero.1 (key i j).2
  have := hr.cone_tower ha hb hv hh hev heh
  rw [← hcone] at this
  simpa [submatrix_submatrix] using this.submatrix e.symm

section Twisted

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d m : ℕ} {α β : Fin d → Circle → S} {L R : Fin (m + 1) → S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {G : Set (Gen α β)} (h : TwistedInputs α β (Fin.append L R) J G)

include h

/-- The points of the other pairs see the exponents of all points. -/
theorem exponent_castSucc {x y : Gen α β} (φ : Cls α β x y) (i : Fin m) :
    exponent α β (Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc)) φ (Fin.castAdd m i) =
        exponent α β (Fin.append L R) φ (Fin.castAdd (m + 1) i.castSucc) ∧
      exponent α β (Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc)) φ (Fin.natAdd m i) =
        exponent α β (Fin.append L R) φ (Fin.natAdd (m + 1) i.castSucc) := by
  have hoff : ∀ j, Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc) j ∈
      offCurves (range ∘ α) (range ∘ β) := fun j => by
    induction j using Fin.addCases with
    | left i =>
      simpa only [Fin.append_left, Function.comp_apply] using h.off (Fin.castAdd (m + 1) i.castSucc)
    | right i =>
      simpa only [Fin.append_right, Function.comp_apply] using
        h.off (Fin.natAdd (m + 1) i.castSucc)
  constructor
  · obtain ⟨n, hn, -⟩ := existsUnique_mult φ (h.off (Fin.castAdd (m + 1) i.castSucc))
    rw [exponent_apply h.off hn, exponent_apply hoff (n := n)
      (by simpa only [Fin.append_left, Fin.append_right, Function.comp_apply] using hn)]
  · obtain ⟨n, hn, -⟩ := existsUnique_mult φ (h.off (Fin.natAdd (m + 1) i.castSucc))
    rw [exponent_apply h.off hn, exponent_apply hoff (n := n)
      (by simpa only [Fin.append_left, Fin.append_right, Function.comp_apply] using hn)]

/-- A disc with difference `b` at the last pair has the weight of the others times `u ^ b`. -/
theorem weight_eq_pow_mul {x y : Gen α β} (φ : Cls α β x y) (b : Bool)
    (hb : exponent α β (Fin.append L R) φ (Fin.natAdd (m + 1) (Fin.last m)) =
      exponent α β (Fin.append L R) φ (Fin.castAdd (m + 1) (Fin.last m)) + b.toNat) :
    weight (turnUnits (m + 1)) (exponent α β (Fin.append L R) φ) =
      (towerUnit (m + 1) (Fin.last m) : Tower (m + 1)) ^ b.toNat * towerC m (weight (turnUnits m)
        (exponent α β (Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc)) φ)) := by
  have hlast : (exponent α β (Fin.append L R) φ (Fin.natAdd (m + 1) (Fin.last m)) : ℤ) -
      exponent α β (Fin.append L R) φ (Fin.castAdd (m + 1) (Fin.last m)) = (b.toNat : ℤ) := by
    rw [hb]
    push_cast
    ring
  rw [weight_turnUnits, weight_turnUnits, Fin.prod_univ_castSucc, Units.val_mul, hlast,
    zpow_natCast, Units.val_pow_eq_pow_val, mul_comm, Units.coe_prod, Units.coe_prod, map_prod]
  refine congrArg ((towerUnit (m + 1) (Fin.last m) : Tower (m + 1)) ^ b.toNat * ·)
    (Finset.prod_congr rfl fun i _ => ?_)
  obtain ⟨e₁, e₂⟩ := exponent_castSucc h φ i
  rw [e₁, e₂, show towerUnit (m + 1) i.castSucc =
    Units.map (towerC m : Tower m →* Tower (m + 1)) (towerUnit m i) from
      Units.ext (towerUnit_castSucc m i), ← map_zpow]
  rfl

/-- **An entry split by the difference at the last pair**, when that is zero or one. -/
theorem twistedMatrix_eq_sides (hexp : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∃ b : Bool,
      exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
        exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) + b.toNat)
    (y x : G) :
    twistedMatrix α β (Fin.append L R) J (turnUnits (m + 1)) G y x =
      towerC m (sideMatrix α β L R J G false y x) +
        (towerUnit (m + 1) (Fin.last m) : Tower (m + 1)) *
          towerC m (sideMatrix α β L R J G true y x) := by
  classical
  have := h.finite x.1 x.2 y.1 y.2
  have := Fintype.ofFinite (Disc α β J x.1 y.1)
  simp only [twistedMatrix, Weighted.discSum, Weighted.discWeight, sideMatrix, Matrix.of_apply,
    finsum_eq_sum_of_fintype, map_sum, Finset.mul_sum, Bool.toNat_false, Bool.toNat_true]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ fun t : Disc α β J x.1 y.1 =>
    exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
      exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m))]
  refine congrArg₂ (· + ·) ((Finset.sum_subtype _ (fun t => ?_) _).trans
    (Finset.sum_congr rfl fun t _ => ?_)) ((Finset.sum_subtype _ (fun t => ?_) _).trans
      (Finset.sum_congr rfl fun t _ => ?_))
  · exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ t))
  · rw [weight_eq_pow_mul h t.1.1.1 false t.2, Bool.toNat_false, pow_zero, one_mul]
  · refine Finset.mem_filter.trans ((and_iff_right (Finset.mem_univ t)).trans ⟨fun hne => ?_,
      fun e => by rw [e]; exact Nat.succ_ne_self _⟩)
    obtain ⟨b, hb⟩ := hexp x y t
    cases b
    exacts [absurd hb hne, hb]
  · rw [weight_eq_pow_mul h t.1.1.1 true t.2, Bool.toNat_true, pow_one]

/-- At `u = 1` an entry of a side is the number of its discs. -/
theorem sideMatrix_map_atOne (b : Bool) (y x : G) :
    (sideMatrix α β L R J G b).map (atOne m) y x =
      (Nat.card {t : Disc α β J x.1 y.1 //
        exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
          exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) + b.toNat} :
            ZMod 2) := by
  classical
  have := h.finite x.1 x.2 y.1 y.2
  have := Fintype.ofFinite (Disc α β J x.1 y.1)
  simp [sideMatrix, finsum_eq_sum_of_fintype, map_weight, atOne_turnUnits,
    Nat.card_eq_fintype_card]

omit h in
/-- Where all discs have difference zero the counts are those twisted at the other units. -/
theorem sideMatrix_false_eq {y x : G} (h₀ : ∀ t : Disc α β J x.1 y.1,
      exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
        exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m))) :
    sideMatrix α β L R J G false y x =
      twistedMatrix α β (Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc)) J (turnUnits m) G
        y x :=
  finsum_eq_of_bijective Subtype.val ⟨Subtype.val_injective, fun t => ⟨⟨t, by simpa using h₀ t⟩,
    rfl⟩⟩ fun _ => rfl

/-- **The step on the twisted matrix.**  Let the differences at the last pair be zero or one, one
only from type r to type m, and let no disc go from m to r.  If the counts twisted at the other
units have two classes on type r and both edges are quasi-isomorphisms at `u = 1`, the twisted
matrix has two classes. -/
theorem hasTwoClasses_twistedMatrix (hα : CurveFamily.IsCurveFamily α)
    (hβ : CurveFamily.IsCurveFamily β) (hαβ : CurveFamily.Crosses α β) [Fintype G] (r : G → Prop)
    [DecidablePred r] [DecidableEq {x : G // r x}] [DecidableEq {x : G // ¬r x}]
    (hexp : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∀ nL nR : ℤ,
      IsClassMultiplicity (range ∘ α) (range ∘ β) (L (Fin.last m)) t.1.1 nL →
        IsClassMultiplicity (range ∘ α) (range ∘ β) (R (Fin.last m)) t.1.1 nR →
          (r y → r x ∧ nR = nL) ∧ (¬r x → nR = nL) ∧ (nR = nL ∨ nR = nL + 1))
    (hr : HasTwoClasses ((twistedMatrix α β (Fin.append (L ∘ Fin.castSucc) (R ∘ Fin.castSucc)) J
      (turnUnits m) G).submatrix (Subtype.val : {x : G // r x} → G) Subtype.val))
    (hev : IsExact (cone
      (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // r x} → G)
        Subtype.val).map (atOne m))
      (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // ¬r x} → G)
        Subtype.val).map (atOne m))
      (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // ¬r x} → G)
        (Subtype.val : {x : G // r x} → G)).map (atOne m))))
    (heh : IsExact (cone
      (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // r x} → G)
        Subtype.val).map (atOne m))
      (((sideMatrix α β L R J G false).submatrix (Subtype.val : {x : G // ¬r x} → G)
        Subtype.val).map (atOne m))
      (((sideMatrix α β L R J G true).submatrix (Subtype.val : {x : G // ¬r x} → G)
        (Subtype.val : {x : G // r x} → G)).map (atOne m)))) :
    HasTwoClasses (twistedMatrix α β (Fin.append L R) J (turnUnits (m + 1)) G) := by
  -- the same in the exponents
  have hk : ∀ x y : G, ∀ t : Disc α β J x.1 y.1, ∀ kL kR : ℕ,
      exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) = kL →
        exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) = kR →
          (r y → r x ∧ kR = kL) ∧ (¬r x → kR = kL) ∧ (kR = kL ∨ kR = kL + 1) := by
    intro x y t kL kR eL eR
    obtain ⟨nL, hL, -⟩ := existsUnique_mult t.1.1 (h.off (Fin.castAdd (m + 1) (Fin.last m)))
    obtain ⟨nR, hR, -⟩ := existsUnique_mult t.1.1 (h.off (Fin.natAdd (m + 1) (Fin.last m)))
    rw [exponent_apply h.off hL] at eL
    rw [exponent_apply h.off hR] at eR
    have pL := h.nonneg _ _ _ ⟨_, t.2.2⟩ _ _ hL
    have pR := h.nonneg _ _ _ ⟨_, t.2.2⟩ _ _ hR
    obtain ⟨h₁, h₂, h₃⟩ := hexp x y t nL nR (by simpa only [Fin.append_left] using hL)
      (by simpa only [Fin.append_right] using hR)
    exact ⟨fun hy => ⟨(h₁ hy).1, by have := (h₁ hy).2; omega⟩,
      fun hx => by have := h₂ hx; omega, by omega⟩
  refine HasTwoClasses.of_split (Equiv.sumCompl r) (h.twistedMatrix_mul_self hα hβ hαβ _)
    (M₁ := sideMatrix α β L R J G true)
    (twistedMatrix_eq_sides h fun x y t => ?_) (fun i j => ?_) (fun y x hne => ?_) ?_ hev heh
  · rcases (hk x y t _ _ rfl rfl).2.2 with e | e
    · exact ⟨false, by simpa using e⟩
    · exact ⟨true, by simpa using e⟩
  · exact finsum_eq_zero_of_forall_eq_zero fun t =>
      absurd ((hk j.1 i.1 t.1 _ _ rfl rfl).1 i.2).1 j.2
  · obtain ⟨t⟩ : Nonempty {t : Disc α β J (Equiv.sumCompl r x).1 (Equiv.sumCompl r y).1 //
        exponent α β (Fin.append L R) t.1.1 (Fin.natAdd (m + 1) (Fin.last m)) =
          exponent α β (Fin.append L R) t.1.1 (Fin.castAdd (m + 1) (Fin.last m)) +
            Bool.toNat true} := not_isEmpty_iff.1 fun he => hne (@finsum_of_isEmpty _ _ _ he _)
    have e : _ = _ + 1 := t.2
    obtain ⟨h₁, h₂, -⟩ := hk _ _ t.1 _ _ rfl rfl
    rcases y with y | y <;> rcases x with x | x
    · have := (h₁ y.2).2
      omega
    · exact absurd (h₁ y.2).1 x.2
    · exact ⟨rfl, rfl⟩
    · have := h₂ x.2
      omega
  · refine (congrArg HasTwoClasses ?_).mpr hr
    exact Matrix.ext fun y x => sideMatrix_false_eq fun t => ((hk x.1 y.1 t _ _ rfl rfl).1 y.2).2

end Twisted

end FloerTheory.TorsionNonvanishing
