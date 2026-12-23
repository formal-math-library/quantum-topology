/-
Maps of minus complexes that are isomorphisms on the infinity flavour.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.Involutive.LocalMap

/-!
# Bijectivity on the infinity flavour

A complex inside a larger one, every element of which some power of `U` moves into it, has the
same homology up to torsion.  So a map of minus complexes that extends to a map of the infinity
complexes bijective on homology is bijective on homology up to torsion, which is the condition on
a local map.

## Main results

* `HeegaardFloer.Involutive.LocalMap.injective_of_extension`,
  `HeegaardFloer.Involutive.LocalMap.surjective_of_extension`: the abstract statements.
* `HeegaardFloer.Involutive.LocalMap.minus_injective`,
  `HeegaardFloer.Involutive.LocalMap.minus_surjective`: the minus and infinity flavours.
-/

open scoped Polynomial
open Polynomial HeegaardFloer.PolynomialHomology

namespace HeegaardFloer.Involutive.LocalMap

section Abstract

variable {M M' N N' : Type*} [AddCommGroup M] [Module (ZMod 2) M] [AddCommGroup M']
  [Module (ZMod 2) M'] [AddCommGroup N] [Module (ZMod 2) N] [AddCommGroup N'] [Module (ZMod 2) N']
  {U δ : Module.End (ZMod 2) M} {U' δ' : Module.End (ZMod 2) M'}
  {V d : Module.End (ZMod 2) N} {V' d' : Module.End (ZMod 2) N'}
  {f : M →ₗ[ZMod 2] M'} {F : N →ₗ[ZMod 2] N'} {j : M →ₗ[ZMod 2] N} {j' : M' →ₗ[ZMod 2] N'}

/-- An embedding commuting with `U` commutes with its powers. -/
theorem embedding_pow (hjU : ∀ v, j (U v) = V (j v)) (n : ℕ) (v : M) :
    j ((U ^ n) v) = (V ^ n) (j v) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, hjU, ih]

/-- A map with an extension injective on homology is injective on homology up to torsion. -/
theorem injective_of_extension (hV : Commute V d) (hj : Function.Injective j)
    (hjU : ∀ v, j (U v) = V (j v)) (hjδ : ∀ v, j (δ v) = d (j v))
    (hj'U : ∀ v, j' (U' v) = V' (j' v)) (hj'δ : ∀ v, j' (δ' v) = d' (j' v))
    (hev : ∀ v, ∃ m : ℕ, (V ^ m) v ∈ LinearMap.range j)
    (hFV : ∀ v, F (V v) = V' (F v)) (hFj : ∀ v, F (j v) = j' (f v))
    (hF : ∀ x, d x = 0 → F x ∈ LinearMap.range d' → x ∈ LinearMap.range d)
    (x : M) (hx : δ x = 0) (n : ℕ) (hn : (U' ^ n) (f x) ∈ LinearMap.range δ') :
    ∃ m : ℕ, (U ^ m) x ∈ LinearMap.range δ := by
  have h := map_mem_range hj'δ hn
  rw [embedding_pow hj'U, ← hFj, ← embedding_pow hFV] at h
  obtain ⟨e, he⟩ := hF _ (by
    rw [← Module.End.mul_apply, ← (hV.pow_left n).eq, Module.End.mul_apply, ← hjδ, hx, map_zero,
      map_zero]) h
  obtain ⟨m, e', he'⟩ := hev e
  refine ⟨m + n, e', hj ?_⟩
  rw [hjδ, he', embedding_pow hjU, pow_add, Module.End.mul_apply, ← he,
    ← Module.End.mul_apply, ← (hV.pow_left m).eq, Module.End.mul_apply]

/-- A map with an extension surjective on homology is surjective on homology up to torsion. -/
theorem surjective_of_extension (hV' : Commute V' d') (hV : Commute V d)
    (hj : Function.Injective j) (hj' : Function.Injective j')
    (hjU : ∀ v, j (U v) = V (j v)) (hjδ : ∀ v, j (δ v) = d (j v))
    (hj'U : ∀ v, j' (U' v) = V' (j' v)) (hj'δ : ∀ v, j' (δ' v) = d' (j' v))
    (hev : ∀ v, ∃ m : ℕ, (V ^ m) v ∈ LinearMap.range j)
    (hev' : ∀ v, ∃ m : ℕ, (V' ^ m) v ∈ LinearMap.range j')
    (hFV : ∀ v, F (V v) = V' (F v)) (hFj : ∀ v, F (j v) = j' (f v))
    (hF : ∀ x', d' x' = 0 → ∃ x, d x = 0 ∧ x' - F x ∈ LinearMap.range d')
    (x' : M') (hx' : δ' x' = 0) :
    ∃ (m : ℕ) (x : M), δ x = 0 ∧ (U' ^ m) x' - f x ∈ LinearMap.range δ' := by
  obtain ⟨x, hx, e, he⟩ := hF (j' x') (by rw [← hj'δ, hx', map_zero])
  obtain ⟨a, x₀, hx₀⟩ := hev x
  obtain ⟨b, e₀, he₀⟩ := hev' e
  refine ⟨b + a, (U ^ b) x₀, hj ?_, (U' ^ a) e₀, hj' ?_⟩
  · rw [hjδ, embedding_pow hjU, hx₀, ← Module.End.mul_apply (V ^ b), ← pow_add,
      ← Module.End.mul_apply d, ← (hV.pow_left _).eq, Module.End.mul_apply, hx, map_zero, map_zero]
  · rw [map_sub, ← hFj, embedding_pow hjU, hx₀, hj'δ, embedding_pow hj'U, he₀,
      embedding_pow hj'U, embedding_pow hFV, embedding_pow hFV, ← Module.End.mul_apply (V' ^ a),
      ← pow_add, ← Module.End.mul_apply d', ← (hV'.pow_left _).eq, Module.End.mul_apply, he,
      map_sub, ← Module.End.mul_apply (V' ^ b), ← pow_add, add_comm a b]

end Abstract

section Levels

open FloerAnalysis.FlavourLevels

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

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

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

variable {G G' : Type*}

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

/-- `U` commutes with the differential of the infinity complex. -/
private theorem commute_lowerLevel [Finite G] {c : G → G → ℤ → ZMod 2}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) :
    Commute (lowerLevel (ZMod 2) G Flavour.infinity.levels)
      (levelDifferential c Flavour.infinity.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel (ZMod 2) G Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) =
    levelDifferential c Flavour.infinity.levels
      (lowerLevel (ZMod 2) G Flavour.infinity.levels v)
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [lowerLevel_single x i r (show (i : ℤ) - 1 ∈ Flavour.infinity.levels from trivial),
      levelDifferential_single_apply hf, lowerLevel_eq, levelShift_apply,
      dif_pos (show (k : ℤ) - -1 ∈ Flavour.infinity.levels from trivial),
      levelDifferential_single_apply hf]
    exact congrArg (fun n => r * c x y n)
      (show (i : ℤ) - ((k : ℤ) - -1) = (i : ℤ) - 1 - k by omega)

/-- The inclusion of the negative levels is injective. -/
theorem levelShift_injective :
    Function.Injective
      (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) := by
  intro a b h
  ext ⟨x, i⟩
  have := DFunLike.congr_fun h (x, (⟨i, trivial⟩ : Flavour.infinity.levels))
  rw [levelShift_apply, levelShift_apply, dif_pos (by simp), dif_pos (by simp)] at this
  simpa using this

/-- The inclusion of the negative levels commutes with `U`. -/
theorem levelShift_lowerLevel (v : G × Flavour.minus.levels →₀ ZMod 2) :
    levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels
        (lowerLevel (ZMod 2) G Flavour.minus.levels v) =
      lowerLevel (ZMod 2) G Flavour.infinity.levels
        (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hi : (i : ℤ) < 0 := i.2
    have hi' : (i : ℤ) - 1 < 0 := by omega
    rw [lowerLevel_single x i r hi', levelShift_single, levelShift_single,
      lowerLevel_single (L := Flavour.infinity.levels) x ⟨(i : ℤ), trivial⟩ r trivial] <;> rfl

/-- A power of `U` moves every chain into the negative levels. -/
theorem exists_pow_mem_range_levelShift (v : G × Flavour.infinity.levels →₀ ZMod 2) :
    ∃ m : ℕ, (lowerLevel (ZMod 2) G Flavour.infinity.levels ^ m) v ∈
      LinearMap.range (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) := by
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb =>
    obtain ⟨m, a', ha⟩ := ha
    obtain ⟨n, b', hb⟩ := hb
    refine ⟨m + n, (lowerLevel (ZMod 2) G Flavour.minus.levels ^ n) a' +
      (lowerLevel (ZMod 2) G Flavour.minus.levels ^ m) b', ?_⟩
    rw [map_add, map_add, embedding_pow levelShift_lowerLevel, ha,
      embedding_pow levelShift_lowerLevel, hb, ← Module.End.mul_apply, ← pow_add,
      ← Module.End.mul_apply, ← pow_add, add_comm n m]
  | single p r =>
    have key : ∀ (n : ℕ) (q : G × Flavour.infinity.levels), (q.2 : ℤ) < n →
        (lowerLevel (ZMod 2) G Flavour.infinity.levels ^ n) (Finsupp.single q r) ∈
          LinearMap.range
            (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels) := by
      intro n
      induction n with
      | zero =>
        rintro ⟨x, i⟩ hi
        refine ⟨Finsupp.single (x, ⟨(i : ℤ), show (i : ℤ) < 0 by simpa using hi⟩) r, ?_⟩
        simp only [levelShift, Finsupp.linearCombination_single, pow_zero, Module.End.one_apply]
        rw [dif_pos (show (i : ℤ) + 0 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
          smul_eq_mul, mul_one]
        congr 2
        exact Subtype.ext (add_zero _)
      | succ n ih =>
        rintro ⟨x, i⟩ hi
        rw [pow_succ, Module.End.mul_apply]
        simp only [lowerLevel, Finsupp.linearCombination_single]
        rw [dif_pos (show (i : ℤ) - 1 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
          smul_eq_mul, mul_one]
        exact ih _ (by simp only at hi ⊢; omega)
    exact ⟨(p.2 : ℤ).toNat + 1, key _ p (by omega)⟩

/-- The inclusion of the negative levels is a chain map. -/
theorem levelShift_differential [Finite G] {c : G → G → ℤ → ZMod 2}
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
    have hi : (i : ℤ) < 0 := i.2
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_single, levelDifferential_single_apply hf, levelShift_apply]
    by_cases h : (k : ℤ) - 0 ∈ Flavour.minus.levels
    · rw [dif_pos h, levelDifferential_single_apply hf]
      exact congrArg (fun n => r * c x y ((i : ℤ) - n)) (sub_zero (k : ℤ))
    · rw [dif_neg h]
      have hk : ¬ ((k : ℤ) - 0 < 0) := h
      have hc : c x y ((i : ℤ) - k) = 0 := hneg x y _ (by omega)
      have hr : r * c x y ((i : ℤ) - k) = 0 := by rw [hc, mul_zero]
      exact hr.symm

variable [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2} {c' : G' → G' → ℤ → ZMod 2}
  {f : (G × Flavour.minus.levels →₀ ZMod 2) →ₗ[ZMod 2] (G' × Flavour.minus.levels →₀ ZMod 2)}
  {F : (G × Flavour.infinity.levels →₀ ZMod 2) →ₗ[ZMod 2]
    (G' × Flavour.infinity.levels →₀ ZMod 2)}

/-- A map of minus complexes with an extension injective on `HF^∞` is injective up to torsion. -/
theorem minus_injective (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hf' : ∀ x y, {n | c' x y n ≠ 0}.Finite)
    (hneg' : ∀ x y n, n < 0 → c' x y n = 0)
    (hFU : ∀ v, F (lowerLevel (ZMod 2) G Flavour.infinity.levels v) =
      lowerLevel (ZMod 2) G' Flavour.infinity.levels (F v))
    (hFj : ∀ v, F (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) =
      levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels (f v))
    (hF : ∀ x, levelDifferential c Flavour.infinity.levels x = 0 →
      F x ∈ LinearMap.range (levelDifferential c' Flavour.infinity.levels) →
      x ∈ LinearMap.range (levelDifferential c Flavour.infinity.levels))
    (x : G × Flavour.minus.levels →₀ ZMod 2) (hx : levelDifferential c Flavour.minus.levels x = 0)
    (n : ℕ) (hn : (lowerLevel (ZMod 2) G' Flavour.minus.levels ^ n) (f x) ∈
      LinearMap.range (levelDifferential c' Flavour.minus.levels)) :
    ∃ m : ℕ, (lowerLevel (ZMod 2) G Flavour.minus.levels ^ m) x ∈
      LinearMap.range (levelDifferential c Flavour.minus.levels) :=
  injective_of_extension
    (commute_lowerLevel hf)
    levelShift_injective levelShift_lowerLevel (levelShift_differential hf hneg)
    levelShift_lowerLevel (levelShift_differential hf' hneg') exists_pow_mem_range_levelShift
    hFU hFj hF x hx n hn

/-- A map of minus complexes with an extension surjective on `HF^∞` is surjective up to
torsion. -/
theorem minus_surjective (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (hf' : ∀ x y, {n | c' x y n ≠ 0}.Finite)
    (hneg' : ∀ x y n, n < 0 → c' x y n = 0)
    (hFU : ∀ v, F (lowerLevel (ZMod 2) G Flavour.infinity.levels v) =
      lowerLevel (ZMod 2) G' Flavour.infinity.levels (F v))
    (hFj : ∀ v, F (levelShift (ZMod 2) G 0 Flavour.minus.levels Flavour.infinity.levels v) =
      levelShift (ZMod 2) G' 0 Flavour.minus.levels Flavour.infinity.levels (f v))
    (hF : ∀ x', levelDifferential c' Flavour.infinity.levels x' = 0 → ∃ x,
      levelDifferential c Flavour.infinity.levels x = 0 ∧
        x' - F x ∈ LinearMap.range (levelDifferential c' Flavour.infinity.levels))
    (x' : G' × Flavour.minus.levels →₀ ZMod 2)
    (hx' : levelDifferential c' Flavour.minus.levels x' = 0) :
    ∃ (m : ℕ) (x : G × Flavour.minus.levels →₀ ZMod 2),
      levelDifferential c Flavour.minus.levels x = 0 ∧
        (lowerLevel (ZMod 2) G' Flavour.minus.levels ^ m) x' - f x ∈
          LinearMap.range (levelDifferential c' Flavour.minus.levels) :=
  surjective_of_extension
    (commute_lowerLevel hf')
    (commute_lowerLevel hf)
    levelShift_injective levelShift_injective
    levelShift_lowerLevel (levelShift_differential hf hneg)
    levelShift_lowerLevel (levelShift_differential hf' hneg')
    exists_pow_mem_range_levelShift exists_pow_mem_range_levelShift hFU hFj hF x' hx'

end Levels

end HeegaardFloer.Involutive.LocalMap
