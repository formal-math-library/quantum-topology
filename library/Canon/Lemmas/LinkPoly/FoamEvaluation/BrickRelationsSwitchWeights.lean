/-
The weights of the steps at a switch window.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchKernel
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebLegs
import Canon.Lemmas.LinkPoly.FoamEvaluation.ColourSpecialise
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsSquare

/-!
# The weights of a switch

The square of the weight of a step is known from the legs of the brick: each pair of pigments of
which one moves contributes a power of the difference of its variables.  At a window these squares
fix the weight of a step of two units between `γ - q` and `γ + c` up to sign, as the product of the
weights of the two single steps over `x_c - x_q`.  So the kernel of the switch is trivial for any
weights with these squares, over the rational functions of any domain of coefficients.

* `GlFoam.Brick.stepEuler`, `GlFoam.Brick.stepSquare`: the square weight of a step.
* `GlFoam.Brick.stepPower`: the product of the moved variables to a power.
* `GlFoam.Brick.isSpecialUnit_stepSquare`, `GlFoam.Brick.specialValue_stepPower`: their values.
* `GlFoam.Brick.IsSwitchWindow.stepSquare_pair`: the squares at a window.
* `GlFoam.Brick.IsSwitchWindow.eq_zero_of_single_weights`,
  `GlFoam.Brick.IsSwitchWindow.eq_zero_of_weights`: the kernel for weights with these squares.
-/

namespace GlFoam

namespace Brick

open MvPolynomial (X C)

variable {N : ℕ}

/-- The Euler characteristic of the surface of two pigments in a step at a brick: one less half
the legs with exactly one of them if exactly one moves. -/
noncomputable def stepEuler (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (i j : Fin N) : ℤ :=
  if (a i p = b i p ↔ a j p = b j p) then 0 else 1 - (legCount (b i - b j) p / 2 : ℕ)

/-- The product over the pairs `i < j` of `xᵢ - xⱼ` to minus these Euler characteristics. -/
noncomputable def stepSquare (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∏ x ∈ pigmentPairs N,
    algebraMap (MvPolynomial (Fin N) ℤ) _ (X x.1 - X x.2) ^ (-stepEuler p b a x.1 x.2)

/-- The product of the variables of the moved pigments, each to the power `t`. -/
noncomputable def stepPower (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (t : ℕ) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  ∏ x ∈ Finset.univ.filter (fun x => a x p ≠ b x p),
    algebraMap (MvPolynomial (Fin N) ℤ) _ (X x) ^ t

/-- The square weight of a step has a value other than zero. -/
theorem isSpecialUnit_stepSquare {L : Type*} [Field L] {g : MvPolynomial (Fin N) ℤ →+* L}
    (hg : Function.Injective fun i : Fin N => g (X i)) (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) :
    IsSpecialUnit g (stepSquare p b a) :=
  IsSpecialUnit.prod _ fun _ hp => (isSpecialUnit_sub hg (Finset.mem_filter.1 hp).2.ne).zpow _

/-- A power of the moved variables is a polynomial. -/
theorem stepPower_eq_algebraMap (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (t : ℕ) :
    stepPower p b a t = algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)
      (∏ x ∈ Finset.univ.filter (fun x => a x p ≠ b x p), X x ^ t) := by
  simp only [stepPower, map_prod, map_pow]

/-- The value of a power of the moved variables. -/
theorem specialValue_stepPower {L : Type*} [Field L] (g : MvPolynomial (Fin N) ℤ →+* L)
    (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (t : ℕ) :
    specialValue g (stepPower p b a t) =
      ∏ x ∈ Finset.univ.filter (fun x => a x p ≠ b x p), g (X x) ^ t := by
  rw [stepPower_eq_algebraMap, specialValue_algebraMap]
  simp only [map_prod, map_pow]

/-- The legs see only the neighbours of the brick. -/
theorem legCount_congr {g g' : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} (e : ∀ q, q ≠ p → g q = g' q) :
    legCount g p = legCount g' p := by
  have hne : ∀ k, hexNeighbour p k ≠ p := fun k => by
    fin_cases k <;> simp [hexNeighbour, Prod.ext_iff]
  simp only [legCount_eq]
  exact Finset.sum_congr rfl fun k _ => by rw [e _ (hne _), e _ (hne _)]

namespace IsSwitchWindow

variable {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ} {k L : Type*} [CommRing k] [IsDomain k] [Field L]

/-- A right mover and a left mover differ along all four legs of the window. -/
theorem legCount_movers (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c q : Fin N} (hc : c ∈ rightMovers p γ)
    (hq : q ∈ leftMovers p γ) :
    legCount (γ c - γ q) p = 4 ∧ legCount (γ q - γ c) p = 4 := by
  obtain ⟨⟨hu, hv⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) c
  obtain ⟨⟨hu', hv'⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) q
  obtain ⟨e₁, e₂⟩ := hw.flat hγ c
  obtain ⟨e₃, e₄⟩ := hw.flat hγ q
  obtain ⟨hcl, hcr⟩ := (Finset.mem_filter.1 hc).2
  obtain ⟨hql, hqr⟩ := (Finset.mem_filter.1 hq).2
  obtain ⟨i, j⟩ := p
  simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at *
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, Finsupp.sub_apply]
  constructor <;> split_ifs <;> omega

/-- **The squares at a window**: a step from `γ - q` to `γ + c` has the square of the two single
steps over that of `x_c - x_q`. -/
theorem stepSquare_pair (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c q : Fin N} (hc : c ∈ rightMovers p γ)
    (hq : q ∈ leftMovers p γ) :
    stepSquare p (Brick.raise γ p (Pi.single q (-1))) (Brick.raise γ p (Pi.single c 1)) *
        (algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
          (X c - X q)) ^ 2 =
      stepSquare p γ (Brick.raise γ p (Pi.single c 1)) *
        stepSquare p (Brick.raise γ p (Pi.single q (-1))) γ := by
  classical
  have hne : c ≠ q := fun e => Finset.disjoint_left.1 (disjoint_movers p γ) hc (e ▸ hq)
  have h4 := hw.legCount_movers hγ hc hq
  set f := algebraMap (MvPolynomial (Fin N) ℤ) (FractionRing (MvPolynomial (Fin N) ℤ))
  obtain ⟨e, he, he', hpow⟩ : ∃ e : Fin N × Fin N, e ∈ pigmentPairs N ∧
      (e = (c, q) ∨ e = (q, c)) ∧ f (X e.1 - X e.2) ^ 2 = f (X c - X q) ^ 2 := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(c, q), by simp [pigmentPairs, h], Or.inl rfl, rfl⟩
    · refine ⟨(q, c), by simp [pigmentPairs, h], Or.inr rfl, ?_⟩
      simp only [map_sub]
      ring
  have h2 : f (X c - X q) ^ 2 =
      ∏ x ∈ pigmentPairs N, f (X x.1 - X x.2) ^ (if x = e then (2 : ℤ) else 0) := by
    rw [Finset.prod_eq_single e (fun x _ hx => by simp [hx]) fun h => absurd he h, if_pos rfl,
      zpow_ofNat, hpow]
  rw [h2]
  simp only [stepSquare, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x hx => ?_
  have hlt := (Finset.mem_filter.1 hx).2
  rw [← zpow_add₀ (algebraMap_X_sub_X_ne_zero hlt.ne),
    ← zpow_add₀ (algebraMap_X_sub_X_ne_zero hlt.ne)]
  congr 1
  obtain ⟨i, j⟩ := x
  have hleg : legCount (Brick.raise γ p (Pi.single q (-1)) i -
      Brick.raise γ p (Pi.single q (-1)) j) p = legCount (γ i - γ j) p :=
    legCount_congr fun r hr => by simp [raise_apply_of_ne _ _ _ hr]
  have hB : ∀ y, (Brick.raise γ p (Pi.single c 1) y p =
      Brick.raise γ p (Pi.single q (-1)) y p ↔ y ≠ c ∧ y ≠ q) ∧
      (Brick.raise γ p (Pi.single c 1) y p = γ y p ↔ y ≠ c) ∧
      (γ y p = Brick.raise γ p (Pi.single q (-1)) y p ↔ y ≠ q) := fun y => by
    simp only [raise_apply_self, Pi.single_apply]
    split_ifs with h₁ h₂ <;> simp_all
  simp only [stepEuler, hleg, (hB i).1, (hB i).2.1, (hB i).2.2, (hB j).1, (hB j).2.1, (hB j).2.2]
  have he'' := (Finset.mem_filter.1 he).2
  rcases he' with rfl | rfl <;> simp only [Prod.mk.injEq] <;>
    by_cases hic : i = c <;> by_cases hiq : i = q <;> by_cases hjc : j = c <;>
    by_cases hjq : j = q <;> subst_vars <;> simp_all <;> omega

/-- The kernel of the switch for weights of the single step with the squares of steps. -/
theorem eq_zero_of_single_weights (hw : IsSwitchWindow N H p)
    (φ : MvPolynomial (Fin N) k →+* L) (hφ : Function.Injective φ) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)))
    (ζ : HeightFamily H N → L)
    (ζp : HeightFamily (H + Finsupp.single p 1) N → L)
    (hζp : ∀ a, ζp a ≠ 0)
    (M : HeightFamily (H + Finsupp.single p (-1)) N → HeightFamily (H + Finsupp.single p 1) N →
      L)
    (WC : HeightFamily H N → HeightFamily (H + Finsupp.single p 1) N →
      L)
    (V : ∀ γ : HeightFamily H N, leftMovers p γ.1 → L)
    (hV : ∀ γ q, V γ q ≠ 0)
    (hC₀ : ∀ γ a, ¬ IsStep p γ.1 a.1 → WC γ a = 0)
    (hC : ∀ γ a, IsStep p γ.1 a.1 → WC γ a ^ 2 * ζ γ =
      specialValue (coefficientHom φ) (stepSquare p γ.1 a.1) * ζp a)
    (hM₀ : ∀ b a, ¬ IsStep p b.1 a.1 → M b a = 0)
    (hM₁ : ∀ b a, IsStep p b.1 a.1 → (∃ x, a.1 x (below p) ≠ a.1 x (above p)) → M b a ≠ 0)
    (hM₂ : ∀ (γ : HeightFamily H N) (q : leftMovers p γ.1) (hl : H (lowerRight p) < H p)
      (c : rightMovers p γ.1), ∃ s : k, s ≠ 0 ∧
        M ⟨_, hw.lower_leftMover γ.2 hl q.2⟩ (hw.raised γ c) =
          V γ q * WC γ (hw.raised γ c) *
              φ (C s) /
            (φ (X c.1) -
              φ (X q.1)))
    (w : HeightFamily (H + Finsupp.single p 1) N → L)
    (h₁ : ∀ b, ∑ a, M b a * w a = 0)
    (h₂ : ∀ (t : Fin n) γ,
      ∑ a, WC γ a * specialValue (coefficientHom φ) (stepPower p γ.1 a.1 t) * w a = 0) : w = 0 := by
  classical
  refine hw.eq_zero_of_rows φ hφ hn M
    (fun t γ a => WC γ a * specialValue (coefficientHom φ) (stepPower p γ.1 a.1 t))
    (fun γ c => WC γ (hw.raised γ c)) V
    (fun γ c hv => ?_) hV hM₀ hM₁ hM₂ (fun t γ a ha => ?_) (fun t γ c => ?_) w h₁ h₂
  · have hs : IsStep p γ.1 (hw.raised γ c).1 := fun x =>
      ⟨fun r hr => raise_apply_of_ne _ _ x hr, by
      simp only [IsSwitchWindow.raised, raise_apply_self, Pi.single_apply]; split_ifs <;> omega⟩
    exact mul_ne_zero (isSpecialUnit_stepSquare (injective_coefficientHom_X hφ) _ _ _).2 (hζp _)
      (by simpa [hv] using (hC γ _ hs).symm)
  · rw [hC₀ γ a fun hs => ha ?_, zero_mul]
    obtain ⟨c, d, hcd, hc, -⟩ := hw.exists_raised a.2
    have hout : ∀ x r, r ≠ p → a.1 x r = γ.1 x r := fun x r hr => (hs x).1 r hr
    have hflat : ∀ x, a.1 x (below p) = γ.1 x p ∧ a.1 x (above p) = γ.1 x p := fun x => by
      rw [hout x _ (by simp [below, Prod.ext_iff]), hout x _ (by simp [above, Prod.ext_iff])]
      exact hw.flat γ.2 x
    have hcm : c ∈ rightMovers p γ.1 := by
      have hl' := hout c (lowerLeft p) (by simp [lowerLeft, Prod.ext_iff])
      have hr' := hout c (lowerRight p) (by simp [lowerRight, Prod.ext_iff])
      have hc₀ := (hflat c).1
      simp only [rightMovers, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    refine ⟨⟨c, hcm⟩, Subtype.ext (funext fun x => Finsupp.ext fun r => ?_)⟩
    rcases eq_or_ne r p with rfl | hr
    · simp only [IsSwitchWindow.raised, raise_apply_self, Pi.single_apply]
      rw [(hcd x).1, (hflat x).1]
    · exact (raise_apply_of_ne _ _ x hr).trans (hout x r hr).symm
  · have hS : Finset.univ.filter (fun x => (hw.raised γ c).1 x p ≠ γ.1 x p) = {c.1} := by
      ext x
      simp [IsSwitchWindow.raised, Pi.single_apply]
    simp only [specialValue_stepPower, hS, Finset.prod_singleton, coefficientHom_X]

/-- **The kernel of the switch for weights with the squares of steps.** -/
theorem eq_zero_of_weights (hw : IsSwitchWindow N H p)
    (φ : MvPolynomial (Fin N) k →+* L) (hφ : Function.Injective φ) {n : ℕ}
    (hn : (n : ℤ) = (H (lowerLeft p) - H p) - (H p - H (lowerRight p)))
    (ζm : HeightFamily (H + Finsupp.single p (-1)) N → L)
    (ζ : HeightFamily H N → L)
    (ζp : HeightFamily (H + Finsupp.single p 1) N → L)
    (hζm : ∀ b, ζm b ≠ 0) (hζ : ∀ γ, ζ γ ≠ 0) (hζp : ∀ a, ζp a ≠ 0)
    (WB : HeightFamily (H + Finsupp.single p (-1)) N → HeightFamily (H + Finsupp.single p 1) N →
      L)
    (WC : HeightFamily H N → HeightFamily (H + Finsupp.single p 1) N →
      L)
    (WD : HeightFamily (H + Finsupp.single p (-1)) N → HeightFamily H N →
      L)
    (hB₀ : ∀ b a, ¬ IsStep p b.1 a.1 → WB b a = 0)
    (hC₀ : ∀ γ a, ¬ IsStep p γ.1 a.1 → WC γ a = 0)
    (hB : ∀ b a, IsStep p b.1 a.1 → WB b a ^ 2 * ζm b =
      specialValue (coefficientHom φ) (stepSquare p b.1 a.1) * ζp a)
    (hC : ∀ γ a, IsStep p γ.1 a.1 → WC γ a ^ 2 * ζ γ =
      specialValue (coefficientHom φ) (stepSquare p γ.1 a.1) * ζp a)
    (hD : ∀ b γ, IsStep p b.1 γ.1 → WD b γ ^ 2 * ζm b =
      specialValue (coefficientHom φ) (stepSquare p b.1 γ.1) * ζ γ)
    (w : HeightFamily (H + Finsupp.single p 1) N → L)
    (h₁ : ∀ b, ∑ a, WB b a * w a = 0)
    (h₂ : ∀ (t : Fin n) γ,
      ∑ a, WC γ a * specialValue (coefficientHom φ) (stepPower p γ.1 a.1 t) * w a = 0) : w = 0 := by
  classical
  have hne : ∀ {v z sq z' : L}, z' ≠ 0 → sq ≠ 0 →
      v ^ 2 * z = sq * z' → v ≠ 0 := by
    intro v z sq z' hz hsq e hv
    subst hv
    simp at e
    tauto
  have hX := injective_coefficientHom_X hφ
  have hsq0 := fun b a => (isSpecialUnit_stepSquare hX p b a).2
  have hsingle : ∀ (γ : Fin N → ℤ × ℤ →₀ ℤ) c,
      IsStep p γ (Brick.raise γ p (Pi.single c 1)) ∧
        IsStep p (Brick.raise γ p (Pi.single c (-1))) γ := fun γ c =>
    ⟨fun x => ⟨fun r hr => raise_apply_of_ne _ _ x hr, by
      simp only [raise_apply_self, Pi.single_apply]; split_ifs <;> omega⟩,
    fun x => ⟨fun r hr => (raise_apply_of_ne _ _ x hr).symm, by
      simp only [raise_apply_self, Pi.single_apply]; split_ifs <;> omega⟩⟩
  set U : ∀ γ : HeightFamily H N, rightMovers p γ.1 →
      L := fun γ c => WC γ (hw.raised γ c)
  set V : ∀ γ : HeightFamily H N, leftMovers p γ.1 →
      L := fun γ q =>
    WD ⟨_, hw.lower_leftMover γ.2 (hw.lt_of_leftMover γ.2 q.2) q.2⟩ γ
  refine hw.eq_zero_of_single_weights φ hφ hn ζ ζp hζp WB WC V
    (fun γ q => hne (hζ γ) (hsq0 _ _) (hD _ γ (hsingle γ.1 q.1).2))
    hC₀ hC hB₀ (fun b a hs _ => hne (hζp a) (hsq0 _ _) (hB b a hs))
    (fun γ q hl c => ?_) w h₁ h₂
  set b : HeightFamily (H + Finsupp.single p (-1)) N :=
    ⟨_, hw.lower_leftMover γ.2 hl q.2⟩
  have hstep : IsStep p b.1 (hw.raised γ c).1 := fun x => ⟨fun r hr => by
    simp only [b, IsSwitchWindow.raised, raise_apply_of_ne _ _ x hr], by
    have hne : c.1 ≠ q.1 := fun e =>
      Finset.disjoint_left.1 (disjoint_movers p γ.1) c.2 (e ▸ q.2)
    simp only [b, IsSwitchWindow.raised, raise_apply_self, Pi.single_apply]
    split_ifs <;> omega⟩
  have eB := hB b _ hstep
  have eC : U γ c ^ 2 * ζ γ = _ := hC γ _ (hsingle γ.1 c.1).1
  have eD : V γ q ^ 2 * ζm b = _ := hD b γ (hsingle γ.1 q.1).2
  have epair : specialValue (coefficientHom φ) (stepSquare p b.1 (hw.raised γ c).1) *
      (φ (X c.1) - φ (X q.1)) ^ 2 =
      specialValue (coefficientHom φ) (stepSquare p γ.1 (hw.raised γ c).1) *
        specialValue (coefficientHom φ) (stepSquare p b.1 γ.1) := by
    have e := congrArg (specialValue (coefficientHom φ)) (hw.stepSquare_pair γ.2 c.2 q.2)
    have hp := algebraMap_mem_specialisable (coefficientHom φ) (X c.1 - X q.1)
    rw [specialValue_mul (isSpecialUnit_stepSquare hX _ _ _).1 (pow_mem hp 2),
      specialValue_mul (isSpecialUnit_stepSquare hX _ _ _).1 (isSpecialUnit_stepSquare hX _ _ _).1,
      specialValue_pow hp, specialValue_algebraMap] at e
    simp only [map_sub, coefficientHom_X] at e
    exact e
  set d := φ (X c.1) - φ (X q.1)
  have hd : d ≠ 0 := sub_ne_zero.2 fun e =>
    Finset.disjoint_left.1 (disjoint_movers p γ.1) c.2 (MvPolynomial.X_injective (hφ e) ▸ q.2)
  have hsq : (WB b (hw.raised γ c) * d) ^ 2 = (V γ q * U γ c) ^ 2 := by
    refine mul_right_cancel₀ (hζm b) ?_
    linear_combination d ^ 2 * eB + ζp (hw.raised γ c) * epair -
      specialValue (coefficientHom φ) (stepSquare p b.1 γ.1) * eC - U γ c ^ 2 * eD
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exact ⟨1, one_ne_zero, by rw [MvPolynomial.C_1, map_one, mul_one, eq_div_iff hd]; exact h⟩
  · refine ⟨-1, by simp, ?_⟩
    rw [MvPolynomial.C_neg, MvPolynomial.C_1, map_neg, map_one, eq_div_iff hd, h]
    ring

end IsSwitchWindow

end Brick

end GlFoam
