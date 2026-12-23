/-
The top of the minus complex against the bottom of the plus tower.
-/
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.Involutive.InfinityMap
import Canon.Lemmas.HeegaardFloer.TowerDuality
import Mathlib.Algebra.Field.ZMod

/-!
# The top of `HF⁻` is two below the bottom of the tower of `HF⁺`

For finitely many generators with counts over the field with two elements that lower the degree
`M x + 2 i` of `[x, i]` by one, a class of the minus complex in degree `k` that no power of `U`
kills is the same as a folded class supported in the generators of the parity of `k` and of degree
at least `k + 2`.  When `HF^∞` is one tower these end two below the bottom of the plus tower, so
the greatest such degree, raised by two, is that bottom.

## Main results

* `FloerTheory.CorrectionTerm.exists_minus_class_iff`: minus classes from the folded complex.
* `FloerTheory.CorrectionTerm.isCorrectionTerm_minus_iff`: **`d⁻ = d - 2`** for counts with levels.
-/

open scoped Manifold ContDiff Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.PolynomialHomology FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower
open HeegaardFloer.Involutive.LocalMap

noncomputable section

namespace FloerTheory.CorrectionTerm

section Shift

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- `U` on a generator. -/
private theorem lowerLevel_single (x : G) (i : L) (r : R) (h : (i : ℤ) - 1 ∈ L) :
    lowerLevel R G L (Finsupp.single (x, i) r) = Finsupp.single (x, ⟨(i : ℤ) - 1, h⟩) r := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_pos h, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (x : G) (i : L) (r : R) (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => finite_of_finite hf L x y i))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

end Shift

section Inclusion

variable {G : Type*}

/-- The inclusion of the negative levels on a generator. -/
private theorem levelShift_single (x : G) (i : Flavour.minus.levels) (r : ZMod 2) :
    levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        (Finsupp.single (x, i) r) =
      Finsupp.single (x, (⟨(i : ℤ), trivial⟩ : Flavour.infinity.levels)) r := by
  simp only [levelShift, Finsupp.linearCombination_single]
  rw [dif_pos (show (i : ℤ) + 0 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
    smul_eq_mul, mul_one]
  exact congrArg (fun k : Flavour.infinity.levels => Finsupp.single (x, k) r)
    (Subtype.ext (add_zero _))

/-- The inclusion of the negative levels keeps the coordinates there. -/
private theorem levelShift_apply_minus (v : G × Flavour.minus.levels →₀ ZMod 2) (x : G)
    (i : Flavour.minus.levels) :
    levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v
        (x, (⟨(i : ℤ), trivial⟩ : Flavour.infinity.levels)) = v (x, i) := by
  rw [levelShift_apply]
  split_ifs with h
  · exact congrArg (fun k : Flavour.minus.levels => v (x, k)) (Subtype.ext (sub_zero _))
  · have hi : (i : ℤ) - 0 ∈ Flavour.minus.levels := by
      rw [sub_zero]
      exact i.2
    exact (h hi).elim

/-- The inclusion of the negative levels is injective. -/
private theorem levelShift_injective : Function.Injective
    (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) :=
  fun a b h => Finsupp.ext fun ⟨x, i⟩ =>
    (levelShift_apply_minus a x i).symm.trans
      ((DFunLike.congr_fun h _).trans (levelShift_apply_minus b x i))

/-- The inclusion of the negative levels is a chain map. -/
private theorem levelShift_differential [Finite G] {c : G → G → ℤ → ZMod 2}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (v : G × Flavour.minus.levels →₀ ZMod 2) :
    levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        (levelDifferential c Flavour.minus.levels v) =
      levelDifferential c Flavour.infinity.levels
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply, levelShift_single]
    by_cases h : (k : ℤ) - 0 ∈ Flavour.minus.levels
    · rw [dif_pos h, levelDifferential_single_apply hf, levelDifferential_single_apply hf]
      exact congrArg (fun n : ℤ => r * c x y ((i : ℤ) - n)) (sub_zero (k : ℤ))
    · rw [dif_neg h, levelDifferential_single_apply hf]
      have hi : (i : ℤ) < 0 := i.2
      have hk : ¬ ((k : ℤ) - 0 < 0) := h
      have h0 : c x y ((i : ℤ) - k) = 0 := hneg _ _ _ (by omega)
      exact ((congrArg (fun s => r * s) h0).trans (mul_zero r)).symm

/-- The inclusion of the negative levels commutes with `U`. -/
private theorem levelShift_lowerLevel (v : G × Flavour.minus.levels →₀ ZMod 2) :
    levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        (lowerLevel (ZMod 2) G Flavour.minus.levels v) =
      lowerLevel (ZMod 2) G Flavour.infinity.levels
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hi : (i : ℤ) - 1 ∈ Flavour.minus.levels := by
      have h : (i : ℤ) < 0 := i.2
      show (i : ℤ) - 1 < 0
      omega
    rw [lowerLevel_single x i r hi, levelShift_single, levelShift_single]
    exact (lowerLevel_single x (⟨(i : ℤ), trivial⟩ : Flavour.infinity.levels) r trivial).symm

/-- The inclusion of the negative levels commutes with the powers of `U`. -/
private theorem levelShift_pow (n : ℕ) (v : G × Flavour.minus.levels →₀ ZMod 2) :
    levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        ((lowerLevel (ZMod 2) G Flavour.minus.levels ^ n) v) =
      (lowerLevel (ZMod 2) G Flavour.infinity.levels ^ n)
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) := by
  induction n with
  | zero => simp only [pow_zero, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, levelShift_lowerLevel,
      ih]

/-- A power of `U` brings a generator to the negative levels. -/
private theorem exists_pow_single (x : G) (r : ZMod 2) (n : ℕ) :
    ∀ i : Flavour.infinity.levels, (i : ℤ) < n →
      ∃ u, levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels u =
        (lowerLevel (ZMod 2) G Flavour.infinity.levels ^ n) (Finsupp.single (x, i) r) := by
  induction n with
  | zero =>
    intro i hi
    have hi' : (i : ℤ) < 0 := by omega
    refine ⟨Finsupp.single (x, (⟨(i : ℤ), hi'⟩ : Flavour.minus.levels)) r, ?_⟩
    rw [pow_zero, Module.End.one_apply]
    exact levelShift_single x _ r
  | succ n ih =>
    intro i hi
    have hi' : (i : ℤ) - 1 < n := by
      push_cast at hi
      omega
    obtain ⟨u, hu⟩ := ih ⟨(i : ℤ) - 1, trivial⟩ hi'
    refine ⟨u, ?_⟩
    rw [hu, pow_succ, Module.End.mul_apply, lowerLevel_single x i r trivial]

/-- A power of `U` brings every chain to the negative levels. -/
private theorem exists_pow_mem_range_levelShift (w : G × Flavour.infinity.levels →₀ ZMod 2) :
    ∃ (m : ℕ) (u : G × Flavour.minus.levels →₀ ZMod 2),
      levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels u =
        (lowerLevel (ZMod 2) G Flavour.infinity.levels ^ m) w := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨0, 0, by simp only [map_zero]⟩
  | add a b ha hb =>
    obtain ⟨m, u, hu⟩ := ha
    obtain ⟨n, u', hu'⟩ := hb
    refine ⟨m + n, (lowerLevel (ZMod 2) G Flavour.minus.levels ^ n) u +
      (lowerLevel (ZMod 2) G Flavour.minus.levels ^ m) u', ?_⟩
    rw [map_add, map_add, levelShift_pow, levelShift_pow, hu, hu', ← Module.End.mul_apply,
      ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm n m]
  | single p r =>
    obtain ⟨x, i⟩ := p
    exact ⟨(i : ℤ).toNat + 1, exists_pow_single x r _ i (by omega)⟩

end Inclusion

variable {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2} {M : G → ℤ}

omit [Finite G] in
/-- Folding forgets every power of the variable. -/
theorem fold_pow_lowerLevel (n : ℕ) (v : G × Flavour.infinity.levels →₀ ZMod 2) :
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.fst : G × Flavour.infinity.levels → G)
        ((lowerLevel (ZMod 2) G Flavour.infinity.levels ^ n) v) =
      Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.fst : G × Flavour.infinity.levels → G) v := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', Module.End.mul_apply, fold_lowerLevel, ih]

/-- **The minus classes from the folded complex**: in degree `k` some class survives every power
of `U` exactly if a folded class is supported in the generators of the parity of `k` and of degree
at least `k + 2`. -/
theorem exists_minus_class_iff (H : IsGradedBy c M) (k : ℤ) :
    (∃ g : polynomialHomology (lowerLevel (ZMod 2) G Flavour.minus.levels)
          (levelDifferential c Flavour.minus.levels),
        g ∈ homologyPiece (lowerLevel (ZMod 2) G Flavour.minus.levels)
            (levelDifferential c Flavour.minus.levels) (levelDegree M) k ∧
          ∀ n : ℕ, (X ^ n : (ZMod 2)[X]) • g ≠ 0) ↔
      ∃ w ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | 2 ∣ k - M x ∧ k + 2 ≤ M x},
        foldedDifferential c w = 0 ∧ w ∉ LinearMap.range (foldedDifferential c) := by
  classical
  let j := levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
  let fold := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (Prod.fst : G × Flavour.infinity.levels → G)
  have hj : ∀ v, j (levelDifferential c _ v) = levelDifferential c _ (j v) :=
    levelShift_differential H.finite H.eq_zero_of_neg
  have hjU : ∀ (n : ℕ) v, j ((lowerLevel (ZMod 2) G Flavour.minus.levels ^ n) v) =
      (lowerLevel (ZMod 2) G Flavour.infinity.levels ^ n) (j v) :=
    levelShift_pow
  constructor
  · rintro ⟨g, hg, hne⟩
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.minus) hg
    have hjs : ∀ p ∈ (j v).support, levelDegree M p = k ∧ (p.2 : ℤ) < 0 := by
      rintro ⟨x, i⟩ hp
      rw [Finsupp.mem_support_iff, levelShift_apply] at hp
      split_ifs at hp with hi
      · have := hs (Finsupp.mem_support_iff.2 hp)
        have hi' : (i : ℤ) - 0 < 0 := hi
        simp only [Set.mem_ofPred_eq, levelDegree] at this ⊢
        omega
      · exact absurd rfl hp
    have hdeg : j v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {p | levelDegree M p = k} :=
      fun p hp => (hjs p hp).1
    refine ⟨fold (j v), fun x hx => ?_, ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
      obtain ⟨e, hi⟩ := hjs p hp
      simp only [levelDegree] at e
      exact ⟨⟨p.2, by omega⟩, by omega⟩
    · rw [← mapDomain_fst_levelDifferential H, ← hj, hv, map_zero, map_zero]
    · rintro ⟨z, hz⟩
      set z' := z.filter fun x => (2 : ℤ) ∣ k + 1 - M x with hz'
      have hz's : z' ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | 2 ∣ k + 1 - M x} :=
        (Finsupp.mem_supported' _ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
      have hd := differential_mem H (lift_mem (M := M) hz's)
      rw [add_sub_cancel_right] at hd
      have hb : levelDifferential c _ (liftDegree M (k + 1) z') = j v := by
        refine eq_of_fold_eq hd hdeg ?_
        rw [mapDomain_fst_levelDifferential H, fold_lift, hz', folded_filter H, hz,
          add_sub_cancel_right]
        exact (Finsupp.filter_eq_self_iff _ _).2 fun x hx =>
          fold_mem hdeg (Finsupp.mem_support_iff.2 hx)
      obtain ⟨m, u, hu⟩ := exists_pow_mem_range_levelShift (liftDegree M (k + 1) z')
      refine hne m ((pow_smul_cycleClass (H.commute Flavour.minus) v hv m).trans
        ((cycleClass_eq_zero (H.commute Flavour.minus)).2 ⟨u, levelShift_injective ?_⟩))
      change j _ = j _
      rw [hj, hjU, ← hb, ← Module.End.mul_apply (lowerLevel (ZMod 2) G _ ^ m),
        ((H.commute Flavour.infinity).pow_left m).eq, Module.End.mul_apply]
      exact congrArg _ hu
  · rintro ⟨w, hw, hwd, hwn⟩
    have hpar : w ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | 2 ∣ k - M x} :=
      fun x hx => (hw hx).1
    set v := levelShift (ZMod 2) G 0 Flavour.infinity.levels Flavour.minus.levels
      (liftDegree M k w) with hv_def
    have hjv : j v = liftDegree M k w := by
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      rw [levelShift_apply]
      split_ifs with hi
      · rw [hv_def, levelShift_apply, dif_pos (show ((i : ℤ) - 0) - 0 ∈ Flavour.infinity.levels
          from trivial)]
        simp only [sub_zero]
      · refine (Finsupp.notMem_support_iff.1 fun hp => hi ?_).symm
        have e : levelDegree M (x, i) = k := lift_mem hpar hp
        obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hp)
        obtain rfl : y = x := congrArg Prod.fst hxy
        have := (hw hy).2
        simp only [levelDegree] at e
        show (i : ℤ) - 0 < 0
        omega
    have hvd : levelDifferential c Flavour.minus.levels v = 0 := levelShift_injective <| by
      change j _ = j 0
      rw [hj, hjv, differential_lift H hpar hwd, map_zero]
    have hvs : v ∈ Finsupp.supported (ZMod 2) (ZMod 2) {p | levelDegree M p = k} := by
      rintro ⟨x, i⟩ hp
      have h : (liftDegree M k w) (x, ⟨(i : ℤ) - 0, trivial⟩) ≠ 0 := by
        rw [Finset.mem_coe, Finsupp.mem_support_iff, hv_def, levelShift_apply,
          dif_pos (show (i : ℤ) - 0 ∈ Flavour.infinity.levels from trivial)] at hp
        exact hp
      simpa [levelDegree] using lift_mem hpar (Finsupp.mem_support_iff.2 h)
    refine ⟨cycleClass (H.commute Flavour.minus) v hvd,
      cycleClass_mem_piece (H.commute Flavour.minus) hvs, fun n h0 => hwn ?_⟩
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute Flavour.minus)).1
      ((pow_smul_cycleClass (H.commute Flavour.minus) v hvd n).symm.trans h0)
    refine ⟨fold (j u), ?_⟩
    rw [← mapDomain_fst_levelDifferential H, ← hj, hu, hjU, fold_pow_lowerLevel, hjv, fold_lift]

/-- **`d⁻ = d - 2`**: when `HF^∞` is one tower, the greatest degree of a class of the minus
complex that no power of `U` kills, raised by two, is the bottom of the tower of the plus
complex. -/
theorem isCorrectionTerm_minus_iff (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹]) (a d : ℚ) :
    HeegaardFloer.IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) (a + 2) d ↔
      IsLevelTowerBottom c M a d := by
  have key : ∀ {q : ℚ}, IsLevelTowerBottom c M a q →
      HeegaardFloer.IsCorrectionTerm (lowerLevel (ZMod 2) G Flavour.minus.levels)
        (levelDifferential c Flavour.minus.levels) (levelDegree M) (a + 2) q := by
    intro q hq
    rw [isLevelTowerBottom_iff H] at hq
    obtain ⟨⟨b, hb, rfl⟩, hmin⟩ := hq
    obtain ⟨⟨z, hz, hzd, hzn⟩, htop⟩ := isLeast_supported_class H (folded_folded H hsq)
      (exists_folded_generator H e) ⟨hb, fun k hk => by
        have : (b : ℚ) + a ≤ k + a := hmin ⟨k, hk, rfl⟩
        exact_mod_cast (by linarith : (b : ℚ) ≤ k)⟩
    constructor
    · obtain ⟨g, hg, hgn⟩ := (exists_minus_class_iff H (b - 2)).2 ⟨z, fun x hx => by
        have : (2 : ℤ) ∣ -b - -M x ∧ -M x ≤ -b := hz hx
        constructor <;> omega, hzd, hzn⟩
      exact ⟨b - 2, g, hg, hgn, by push_cast; ring⟩
    · rintro q ⟨k, g, hg, hgn, rfl⟩
      obtain ⟨w, hw, hwd, hwn⟩ := (exists_minus_class_iff H k).1 ⟨g, hg, hgn⟩
      have hle : -b ≤ -(k + 2) := htop ⟨w, fun x hx => by
        have : (2 : ℤ) ∣ k - M x ∧ k + 2 ≤ M x := hw hx
        constructor <;> omega, hwd, hwn⟩
      have : (k : ℚ) + 2 ≤ b := by exact_mod_cast (by omega : k + 2 ≤ b)
      linarith
  obtain ⟨q, hq, -⟩ := existsUnique_isTowerBottom H a (exists_forall_C_smul_ne_zero e)
  exact ⟨fun hd => hd.unique (key hq) ▸ hq, key⟩

end FloerTheory.CorrectionTerm

end
