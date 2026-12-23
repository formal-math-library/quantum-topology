/-
Rational Khovanov homology on two diagonals and the degrees of Lee's generators.
-/
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Homology.FilteredRank
import Canon.Lemmas.Khovanov.ReducedDiagonal
import Canon.Lemmas.Lee.GradingBounds
import Canon.Lemmas.Lee.HomologicalGrading
import Canon.Lemmas.Lee.IncidenceDegree
import Canon.Lemmas.Lee.Oriented

/-!
# Lee's differential on two diagonals

Let the rational Khovanov homology of a planar diagram live on the diagonals
`degree - 2 * height = α - 1` and `α + 1`.  Lee's differential is Khovanov's plus a term that
raises the degree by four, so it respects the degree modulo four, and on two diagonals its
spectral sequence has a single differential, from the lower diagonal in height `k` to the upper one
in height `k + 1`.  Multiplication by `x` at a point exchanges the two classes of degrees modulo
four, so each carries half of Lee's generators of each height.  Hence, with `A k` and `B k` the
dimensions on the lower and upper diagonal and `N k` the number of alternating enhanced states of
height `k`,

`2 * (A k - B (k + 1)) = N k - N (k + 1)`.

## Main results

* `KhovanovB.isPerturbation_leeDifferential`: Lee's differential as a filtered perturbation;
* `KhovanovB.finrank_leeHeightHomology`: the Lee homology of one height has dimension `N k`;
* `KhovanovB.two_mul_finrank_sub_eq_card_sub`: the identity above.
-/

namespace KhovanovB

open Diagram FilteredRank EulerPoincare Module

variable {D : PD}

/-- **Lee's differential is a perturbation of Khovanov's.** -/
theorem isPerturbation_leeDifferential (hD : D.IsPlanar) :
    IsPerturbation (K := ℚ) (fun x : EnhancedState D => x.height) (fun x => x.qDegree)
      (differential ℚ D) (leeDifferential D) where
  map_piece k n f hf := differential_mem_bracketPiece ℚ hD hf
  map_upper k n f hf := by
    intro y hy
    rw [leeDifferential_apply] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨h1, t, ht⟩ := hf x (left_ne_zero_of_mul hx)
    have hne : leeIncidence D x y ≠ 0 := fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
    obtain ⟨h2, h3⟩ := degree_of_leeIncidence_ne_zero hD hne
    refine ⟨by dsimp only at h1 ⊢; omega, ?_⟩
    rcases h3 with h3 | h3
    · exact ⟨t, by dsimp only at ht ⊢; omega⟩
    · exact ⟨t + 1, by dsimp only at ht ⊢; push_cast; omega⟩
  lead_map k n f hf := by
    funext y
    rw [lead_apply, leeDifferential_apply, differential_apply]
    by_cases hy : y.qDegree = n
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [lead_apply]
      by_cases hx : x.qDegree = n
      · rw [if_pos hx, leeIncidence_eq_incidence hD x y (by omega)]
      · rw [if_neg hx, zero_mul]
        by_contra hne
        obtain ⟨-, t, ht⟩ := hf x (left_ne_zero_of_mul hne)
        dsimp only at ht
        have hinc : leeIncidence D x y ≠ 0 := fun h0 => hne (by rw [h0, Int.cast_zero, mul_zero])
        rcases (degree_of_leeIncidence_ne_zero hD hinc).2 with h3 | h3 <;> omega
    · rw [if_neg hy]
      refine (Finset.sum_eq_zero fun x _ => ?_).symm
      rw [lead_apply]
      by_cases hx : x.qDegree = n
      · have h0 : incidence D x y = 0 := by
          by_contra hinc
          have := (incidence_ne_zero hD hinc).2
          omega
        rw [h0, Int.cast_zero, mul_zero]
      · rw [if_neg hx, zero_mul]
  sq f := LinearMap.congr_fun (differential_comp_differential ℚ hD) f
  sq' := leeDifferential_leeDifferential_of_isPlanar hD

/-- A chain of height `k` at a state of another height has zero canonical coordinate. -/
theorem leeCoord_eq_zero_of_height {k : ℤ} {f : EnhancedState D → ℚ}
    (hf : ∀ y, f y ≠ 0 → y.height = k) {x : EnhancedState D} (hx : x.height ≠ k) :
    leeCoord x f = 0 := by
  rw [leeCoord_apply]
  refine Finset.sum_eq_zero fun ε _ => ?_
  by_contra hne
  exact hx (hf ⟨x.state, ε⟩ (left_ne_zero_of_mul hne))

/-- **Lee homology of one height.**  For a planar diagram the homology of Lee's differential in
height `k` has the dimension of the number of alternating enhanced states of height `k`. -/
theorem finrank_leeHeightHomology (hD : D.IsPlanar) (k : ℤ) :
    finrank ℚ (cycles (leeDifferential D) (supported ℚ fun x : EnhancedState D => x.height = k) ⧸
        boundaries (leeDifferential D) (supported ℚ fun x : EnhancedState D => x.height = k)
          (supported ℚ fun x : EnhancedState D => x.height = k - 1)) =
      Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = k} := by
  classical
  let φ : cycles (leeDifferential D) (supported ℚ fun x : EnhancedState D => x.height = k) →ₗ[ℚ]
      ({x : {x : EnhancedState D // x.IsAlternating} // x.1.height = k} → ℚ) :=
    (LinearMap.pi fun x => leeCoord x.1.1) ∘ₗ Submodule.subtype _
  have hsurj : Function.Surjective φ := by
    intro g
    refine ⟨∑ x, g x • ⟨leeCanonicalCycle x.1.1, leeDifferential_leeCanonicalCycle hD x.1.2,
      fun y hy => (leeCanonicalCycle_height _ y hy).trans x.2⟩, ?_⟩
    funext z
    simp only [φ, LinearMap.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      LinearMap.pi_apply, Submodule.subtype_apply, leeCoord_leeCanonicalCycle, smul_eq_mul]
    rw [Finset.sum_eq_single z]
    · rw [if_pos rfl, mul_one]
    · intro w _ hw
      rw [if_neg fun h => hw (Subtype.ext (Subtype.ext h)).symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hcoord : ∀ z : LinearMap.ker (leeDifferential D),
      (Submodule.Quotient.mk z : LeeHomology D) = 0 ↔
        ∀ x : {x : EnhancedState D // x.IsAlternating}, leeCoord x.1 (z : EnhancedState D → ℚ) = 0 :=
    fun z => by
    rw [← (leeCoordEquiv hD).map_eq_zero_iff, funext_iff]
    exact forall_congr' fun x => by rw [leeCoordEquiv_mk, Pi.zero_apply]
  have hker : LinearMap.ker φ = boundaries (leeDifferential D)
      (supported ℚ fun x : EnhancedState D => x.height = k)
      (supported ℚ fun x : EnhancedState D => x.height = k - 1) := by
    ext ⟨f, hdf, hf⟩
    have key : φ ⟨f, hdf, hf⟩ = 0 ↔ ∀ x : {x : EnhancedState D // x.IsAlternating},
        leeCoord x.1 f = 0 := by
      constructor
      · intro h x
        by_cases hx : x.1.height = k
        · exact congrFun h ⟨x, hx⟩
        · exact leeCoord_eq_zero_of_height hf hx
      · exact fun h => funext fun x => h x.1
    rw [LinearMap.mem_ker, key, ← hcoord ⟨f, hdf⟩, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨heightPart D (k - 1) w, fun y hy => ?_, ?_⟩
      · by_contra hne
        exact hy ((heightPart_apply _ _ _).trans (if_neg hne))
      · rw [leeDifferential_heightPart, sub_add_cancel, hw]
        exact heightPart_eq_self hf
    · rintro ⟨w, -, hw⟩
      exact ⟨w, hw⟩
  rw [← hker, φ.quotKerEquivOfSurjective hsurj |>.finrank_eq, Module.finrank_fintype_fun_eq_card,
    Nat.card_eq_fintype_card]

/-- Two submodules that meet only in zero and together fill a third add their ranks. -/
theorem finrank_eq_add_of_sup_inf {V : Type*} [AddCommGroup V] [Module ℚ V] {A B C : Submodule ℚ V}
    [FiniteDimensional ℚ A] [FiniteDimensional ℚ B] (hsup : A ⊔ B = C) (hinf : A ⊓ B = ⊥) :
    finrank ℚ C = finrank ℚ A + finrank ℚ B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [hsup, hinf, finrank_bot, add_zero] at h
  exact h

/-- **The class of degrees modulo four.**  For a planar diagram with a marked arc whose states all
have degrees of the parity of `n`, the Lee homology of height `k` in the degrees congruent to `n`
modulo four is half of the Lee homology of height `k`. -/
theorem two_mul_finrank_classHomology (hD : D.IsPlanar) (p : D.Edge) {n : ℤ}
    (hpar : ∀ x : EnhancedState D, (x.qDegree - n) % 2 = 0) (k : ℤ) :
    2 * (finrank ℚ (cycles (leeDifferential D)
          (supported ℚ fun x : EnhancedState D => x.height = k ∧ (x.qDegree - n) % 4 = 0) ⧸
        boundaries (leeDifferential D)
          (supported ℚ fun x : EnhancedState D => x.height = k ∧ (x.qDegree - n) % 4 = 0)
          (supported ℚ fun x : EnhancedState D =>
            x.height = k - 1 ∧ (x.qDegree - n) % 4 = 0)) : ℤ) =
      Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = k} := by
  classical
  let V : ℤ → Submodule ℚ (EnhancedState D → ℚ) := fun k => supported ℚ fun x => x.height = k
  let A : ℤ → ℤ → Submodule ℚ (EnhancedState D → ℚ) := fun r k =>
    supported ℚ fun x => x.height = k ∧ (x.qDegree - r) % 4 = 0
  have hsplit : ∀ k, A n k ⊔ A (n + 2) k = V k := by
    intro k
    apply le_antisymm
    · exact sup_le (fun f hf x hx => (hf x hx).1) (fun f hf x hx => (hf x hx).1)
    · intro f hf
      rw [Submodule.mem_sup]
      refine ⟨fun x => if (x.qDegree - n) % 4 = 0 then f x else 0, fun x hx => ?_,
        fun x => if (x.qDegree - n) % 4 = 0 then 0 else f x, fun x hx => ?_, ?_⟩
      · dsimp only at hx
        by_cases h : (x.qDegree - n) % 4 = 0
        · rw [if_pos h] at hx
          exact ⟨hf x hx, h⟩
        · exact absurd (if_neg h) hx
      · dsimp only at hx
        by_cases h : (x.qDegree - n) % 4 = 0
        · exact absurd (if_pos h) hx
        · rw [if_neg h] at hx
          have := hpar x
          exact ⟨hf x hx, by omega⟩
      · funext x
        show (if (x.qDegree - n) % 4 = 0 then f x else 0) +
          (if (x.qDegree - n) % 4 = 0 then 0 else f x) = f x
        split <;> simp only [add_zero, zero_add]
  have hdisj : ∀ k k', A n k ⊓ A (n + 2) k' = ⊥ := fun k k' => by
    rw [Submodule.eq_bot_iff]
    rintro f ⟨h1, h2⟩
    funext x
    by_contra hx
    have := (h1 x hx).2
    have := (h2 x hx).2
    omega
  have hclass : ∀ r k, ∀ f ∈ A r k, leeDifferential D f ∈ A r (k + 1) := by
    intro r k f hf y hy
    rw [leeDifferential_apply] at hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    obtain ⟨h1, h2⟩ := hf x (left_ne_zero_of_mul hx)
    obtain ⟨h3, h4⟩ := degree_of_leeIncidence_ne_zero hD (x := x) (y := y)
      fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
    exact ⟨by omega, by rcases h4 with h4 | h4 <;> omega⟩
  have hmap : ∀ k, (A n k).map (leeDifferential D) ⊔ (A (n + 2) k).map (leeDifferential D) =
      (V k).map (leeDifferential D) := fun k => by
    rw [← Submodule.map_sup, hsplit]
  have hmapdisj : ∀ k, (A n k).map (leeDifferential D) ⊓ (A (n + 2) k).map (leeDifferential D) =
      ⊥ := fun k => by
    rw [eq_bot_iff, ← hdisj (k + 1) (k + 1)]
    exact inf_le_inf (Submodule.map_le_iff_le_comap.2 (hclass n k))
      (Submodule.map_le_iff_le_comap.2 (hclass (n + 2) k))
  -- multiplication by `x` at the marked point exchanges the two classes
  have hinj : Function.Injective (leeFlip (D := D) p) := fun f g hfg => by
    funext y
    have := congrFun hfg (y.flip p)
    rwa [leeFlip_apply, leeFlip_apply, EnhancedState.flip_flip] at this
  have hflip : ∀ k, (A n k).map (leeFlip p) = A (n + 2) k := by
    have hmem : ∀ r s k, (r - s) % 4 = 2 → ∀ f ∈ A r k, leeFlip p f ∈ A s k := by
      intro r s k hrs f hf y hy
      rw [leeFlip_apply] at hy
      obtain ⟨h1, h2⟩ := hf _ hy
      refine ⟨h1, ?_⟩
      rcases qDegree_flip p y with h | h <;> omega
    intro k
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 (hmem n (n + 2) k (by omega))) fun f hf => ?_
    refine ⟨leeFlip p f, hmem (n + 2) n k (by omega) f hf, ?_⟩
    funext y
    rw [leeFlip_apply, leeFlip_apply, EnhancedState.flip_flip]
  have hcomm : ∀ k, ((A n k).map (leeDifferential D)).map (leeFlip p) =
      (A (n + 2) k).map (leeDifferential D) := fun k => by
    rw [← hflip k, ← Submodule.map_comp, ← Submodule.map_comp,
      leeFlip_comp_leeDifferential hD p]
  have e1 : ∀ k, finrank ℚ (A (n + 2) k) = finrank ℚ (A n k) := fun k => by
    rw [← hflip k]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have e2 : ∀ k, finrank ℚ ((A (n + 2) k).map (leeDifferential D)) =
      finrank ℚ ((A n k).map (leeDifferential D)) := fun k => by
    rw [← hcomm k]
    exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq.symm
  have f1 := finrank_eq_add_of_sup_inf (hsplit k) (hdisj k k)
  have f2 := finrank_eq_add_of_sup_inf (hmap k) (hmapdisj k)
  have f3 := finrank_eq_add_of_sup_inf (hmap (k - 1)) (hmapdisj (k - 1))
  have hdd := leeDifferential_leeDifferential_of_isPlanar hD
  have hV : ∀ x ∈ V (k - 1), leeDifferential D x ∈ V k := fun x hx => by
    intro y hy
    rw [leeDifferential_apply] at hy
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have h1 : z.height = k - 1 := hx z (left_ne_zero_of_mul hz)
    have := (degree_of_leeIncidence_ne_zero hD (x := z) (y := y)
      fun h0 => hz (by rw [h0, Int.cast_zero, mul_zero])).1
    omega
  have hA : ∀ x ∈ A n (k - 1), leeDifferential D x ∈ A n k := fun x hx => by
    simpa using hclass n (k - 1) x hx
  rw [← finrank_leeHeightHomology hD k, finrank_subquotient _ (A n k) _ (fun x _ => hdd x) hA,
    finrank_subquotient _ (V k) (V (k - 1)) (fun x _ => hdd x) hV]
  have := e1 k
  have := e2 k
  have := e2 (k - 1)
  omega

/-- **The identity of Lee on two diagonals.**  If the rational Khovanov bracket of a planar diagram
with an arc has homology only on the diagonals `degree - 2 * height = α - 1` and `α + 1`, the
dimension on the lower one in height `k` less that on the upper one in height `k + 1` is half the
difference of the numbers of alternating enhanced states of these heights. -/
theorem two_mul_finrank_sub_eq_card_sub (hD : D.IsPlanar) (p : D.Edge) {α : ℤ}
    (h : ∀ i j : ℤ, j - 2 * i ≠ α - 1 → j - 2 * i ≠ α + 1 →
      Subsingleton (bracketHomology ℚ D i j)) (k : ℤ) :
    2 * ((finrank ℚ (bracketHomology ℚ D k (2 * k + α - 1)) : ℤ) -
        finrank ℚ (bracketHomology ℚ D (k + 1) (2 * (k + 1) + α + 1))) =
      (Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = k} : ℤ) -
        Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = k + 1} := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  let q : EnhancedState D → ℤ := fun x => x.qDegree
  obtain ⟨M, hM₀, hM⟩ : ∃ M : ℤ, 0 ≤ M ∧ ∀ x, q x ≤ M ∧ -M ≤ q x := by
    refine ⟨∑ x, |q x|, Finset.sum_nonneg fun x _ => abs_nonneg _, fun x => ?_⟩
    have := Finset.single_le_sum (fun y _ => abs_nonneg (q y)) (Finset.mem_univ x)
    have := abs_le.1 this
    omega
  have hex : ∀ i j : ℤ, j - 2 * i ≠ α - 1 → j - 2 * i ≠ α + 1 →
      Exact (fun x : EnhancedState D => x.height) q (differential ℚ D) i j :=
    fun i j h1 h2 => (subsingleton_bracketHomology_iff ℚ i j).1 (h i j h1 h2)
  have hzero : ∀ i j : ℤ, j - 2 * i ≠ α - 1 → j - 2 * i ≠ α + 1 →
      finrank ℚ (bracketHomology ℚ D i j) = 0 := fun i j h1 h2 => by
    have := h i j h1 h2
    exact finrank_zero_of_subsingleton
  -- the identity in a class of degrees, for all heights
  have hstep : ∀ (n i : ℤ), (∀ x : EnhancedState D, (q x - n) % 2 = 0) →
      (n = 2 * i + α - 1 ∨ (n - α) % 2 = 0) →
      (Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = i} : ℤ) -
        Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = i + 1} =
      2 * (if n = 2 * i + α - 1 then (finrank ℚ (bracketHomology ℚ D i (2 * i + α - 1)) : ℤ) -
          finrank ℚ (bracketHomology ℚ D (i + 1) (2 * (i + 1) + α + 1)) else 0) := by
    intro n i hpar hn
    obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, M + |n| + 4 ≤ (T₀ : ℤ) := ⟨(M + |n| + 4).toNat, Int.self_le_toNat _⟩
    let n₀ : ℤ := n - 4 * T₀
    have hup : ∀ i', upper (fun x : EnhancedState D => x.height) q ℚ i' n₀ =
        supported ℚ fun x : EnhancedState D => x.height = i' ∧ (x.qDegree - n) % 4 = 0 := by
      intro i'
      ext f
      refine forall₂_congr fun x _ => ?_
      refine and_congr Iff.rfl ⟨?_, fun h4 => ⟨((q x - n₀) / 4).toNat, ?_⟩⟩
      · rintro ⟨t, ht⟩
        simp only [q, n₀] at ht
        omega
      · have := (hM x).2
        have := abs_le.1 (le_refl |n|)
        simp only [q, n₀] at *
        omega
    have hT : M < n₀ + 4 * ((2 * T₀ : ℕ) : ℤ) := by
      have := abs_le.1 (le_refl |n|)
      simp only [n₀]
      push_cast
      omega
    have key := finrank_sub_eq_sum (isPerturbation_leeDifferential hD) (fun x => (hM x).1) hT
      (i := i) (fun t => ?_) (fun t => ?_)
    · rw [hup, hup, hup] at key
      have c0 := two_mul_finrank_classHomology hD p hpar i
      have c1 := two_mul_finrank_classHomology hD p hpar (i + 1)
      rw [add_sub_cancel_right] at c1
      have hsum : ∀ t : ℕ,
          ((finrank ℚ (cycles (differential ℚ D) (bracketPiece ℚ D i (n₀ + 4 * t)) ⧸
              boundaries (differential ℚ D) (bracketPiece ℚ D i (n₀ + 4 * t))
                (bracketPiece ℚ D (i - 1) (n₀ + 4 * t))) : ℤ) -
            finrank ℚ (cycles (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t)) ⧸
              boundaries (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t))
                (bracketPiece ℚ D i (n₀ + 4 * t)))) =
            (finrank ℚ (bracketHomology ℚ D i (n₀ + 4 * t)) : ℤ) -
              finrank ℚ (bracketHomology ℚ D (i + 1) (n₀ + 4 * t)) := fun t => by
        have e : finrank ℚ (bracketHomology ℚ D (i + 1) (n₀ + 4 * t)) =
            finrank ℚ (cycles (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t)) ⧸
              boundaries (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t))
                (bracketPiece ℚ D i (n₀ + 4 * t))) := by
          have cong : ∀ i' : ℤ, i' = i → finrank ℚ (cycles (differential ℚ D)
              (bracketPiece ℚ D (i + 1) (n₀ + 4 * t)) ⧸
              boundaries (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t))
                (bracketPiece ℚ D i' (n₀ + 4 * t))) =
              finrank ℚ (cycles (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t)) ⧸
              boundaries (differential ℚ D) (bracketPiece ℚ D (i + 1) (n₀ + 4 * t))
                (bracketPiece ℚ D i (n₀ + 4 * t))) := by
            rintro _ rfl
            rfl
          exact cong (i + 1 - 1) (add_sub_cancel_right i 1)
        rw [e]
        rfl
      rw [← c0, ← c1, ← mul_sub, key]
      refine congrArg (2 * ·) ?_
      refine (Finset.sum_congr rfl fun t _ => hsum t).trans ?_
      by_cases hn' : n = 2 * i + α - 1
      · rw [if_pos hn', Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.sum_eq_single T₀]
          · rw [show n₀ + 4 * (T₀ : ℤ) = 2 * i + α - 1 by simp only [n₀]; omega]
          · intro t _ ht
            rw [hzero i _ (by simp only [n₀]; omega) (by simp only [n₀]; omega), Nat.cast_zero]
          · intro ht
            rw [Finset.mem_range] at ht
            have := abs_nonneg n
            omega
        · rw [Finset.sum_eq_single (T₀ + 1)]
          · rw [show n₀ + 4 * ((T₀ + 1 : ℕ) : ℤ) = 2 * (i + 1) + α + 1 by
              simp only [n₀]; push_cast; omega]
          · intro t _ ht
            rw [hzero (i + 1) _ (by simp only [n₀]; omega) (by simp only [n₀]; omega), Nat.cast_zero]
          · intro ht
            rw [Finset.mem_range] at ht
            have := abs_nonneg n
            omega
      · rw [if_neg hn']
        have hn2 := hn.resolve_left hn'
        refine Finset.sum_eq_zero fun t _ => ?_
        rw [hzero i _ (by simp only [n₀]; omega) (by simp only [n₀]; omega),
          hzero (i + 1) _ (by simp only [n₀]; omega) (by simp only [n₀]; omega), sub_self]
    · rcases hn with hn | hn
      · by_cases ht : t = T₀
        · exact Or.inr fun s => hex _ _ (by simp only [n₀]; omega) (by simp only [n₀]; omega)
        · exact Or.inl (hex _ _ (by simp only [n₀]; omega) (by simp only [n₀]; omega))
      · exact Or.inl (hex _ _ (by simp only [n₀]; omega) (by simp only [n₀]; omega))
    · rcases hn with hn | hn
      · by_cases ht : t = T₀ + 1
        · exact Or.inr fun s => hex _ _ (by simp only [n₀]; omega) (by simp only [n₀]; omega)
        · exact Or.inl (hex _ _ (by simp only [n₀]; omega) (by simp only [n₀]; omega))
      · exact Or.inl (hex _ _ (by simp only [n₀]; omega) (by simp only [n₀]; omega))
  have hparity : ∀ x y : EnhancedState D, (q x - q y) % 2 = 0 := fun x y => by
    have hx := CubeDegree.qDegree_add_emod_two hD o (EnhancedState.equivSigma D x)
    have hy := CubeDegree.qDegree_add_emod_two hD o (EnhancedState.equivSigma D y)
    rw [← qDegree_eq_cube] at hx hy
    simp only [q]
    omega
  obtain ⟨x₀, -⟩ := exists_isAlternating_orientedState hD o
  by_cases hp : (q x₀.1 - (α - 1)) % 2 = 0
  · rw [hstep (2 * k + α - 1) k (fun x => by have := hparity x x₀.1; omega) (Or.inl rfl), if_pos rfl]
  · exfalso
    let N : ℤ → ℕ := fun i =>
      Nat.card {x : {x : EnhancedState D // x.IsAlternating} // x.1.height = i}
    have hconst : ∀ i : ℤ, N i = N (i + 1) := fun i => by
      have := hstep (q x₀.1) i (fun x => hparity x x₀.1) (Or.inr (by omega))
      rw [if_neg (by omega)] at this
      simp only [N]
      omega
    have hpos : 0 < N x₀.1.height := Nat.card_pos_iff.2 ⟨⟨⟨x₀, rfl⟩⟩, inferInstance⟩
    have hall : ∀ m : ℕ, N (x₀.1.height + m) = N x₀.1.height := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero, add_zero]
      | succ m ih => rw [Nat.cast_succ, ← add_assoc, ← hconst, ih]
    have hlast : N (x₀.1.height + ((D.numCrossings + 1 : ℕ) : ℤ)) = 0 :=
      Nat.card_eq_zero.2 (Or.inl ⟨fun x => by
        have := x.2
        have := x.1.1.height_le
        have := x₀.1.height_nonneg
        push_cast at *
        omega⟩)
    rw [hall] at hlast
    omega

end KhovanovB
