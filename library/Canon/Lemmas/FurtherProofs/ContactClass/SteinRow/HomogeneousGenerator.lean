/-
Homogeneous hat classes over a generator of an infinite cyclic plus group.
-/
import Canon.HeegaardFloer.PlusGenerator
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.PlusReduction

/-!
# The homogeneous generator of an infinite cyclic plus group

Let the homology of the plus complex over the integers be infinite cyclic, with a relative grading
that is well defined modulo two.  As `U` is locally nilpotent it is zero on the homology, so a
generator is the image of a hat cycle.  The part of this cycle in one degree has the value zero or
one, so a cycle of least support is homogeneous.  The difference of two homogeneous cycles of one
value is the boundary of a chain `w`, and the cycle `U w` has odd degree, so it is a boundary and
`w` can be taken at the level zero.

## Main definitions

* `FurtherProofs.ContactClass.IsRelativeDegree c r`: the relation `r` is a relative grading.
* `FurtherProofs.ContactClass.IsFreeGenerator δ g`: the cycle `g` generates the homology freely.

## Main results

* `FurtherProofs.ContactClass.IsRelativeDegree.exists_model`: a homogeneous generator exists.
* `FurtherProofs.ContactClass.IsRelativeDegree.eq_or_eq_neg_of_model`: it is unique up to sign.
-/

open scoped Polynomial
open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels
open HeegaardFloer.AnalyticDiagram

noncomputable section

namespace FurtherProofs.ContactClass

section Levels

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R G : Type*} [CommRing R] {L L' L'' : Set ℤ} {c : G → G → ℤ → R}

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
        · rw [Finsupp.single_apply, if_neg]
          intro h'
          have h2 := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          dsimp only at h2
          omega
        · rfl
      rw [hL]
      split_ifs with hi
      · rw [Finsupp.smul_apply, Finsupp.single_apply, if_neg, smul_zero]
        intro h'
        have h2 := congrArg (fun p : G × L' => (p.2 : ℤ)) h'
        exact he h2
      · simp

open Classical in
/-- A coordinate of a chain that is shifted twice. -/
private theorem levelShift_comp_apply (e e' : ℤ) (v : G × L →₀ R) (x : G) (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        (if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0) else 0 := by
  rw [levelShift_apply]
  by_cases h1 : (k : ℤ) - e' ∈ L'
  · rw [dif_pos h1, if_pos h1]
    exact levelShift_apply e v x ⟨(k : ℤ) - e', h1⟩
  · rw [dif_neg h1, if_neg h1]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  classical
  have hu : (⋃ y : G, (fun k : ℤ => (y, k)) ''
      {k : ℤ | k ∈ L ∧ c x y ((i : ℤ) - k) ≠ 0}).Finite :=
    Set.finite_iUnion fun y => (hfin x y i i.2).image _
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine (hu.preimage (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_).subset fun p hp => ?_
    · intro p _ q _ h
      have h1 := Prod.ext_iff.1 h
      exact Prod.ext h1.1 (Subtype.ext h1.2)
    · have hne : c x p.1 ((i : ℤ) - p.2) ≠ 0 := fun h0 => Function.mem_support.1 hp
        (show Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) = 0 by rw [h0, Finsupp.single_zero])
      exact Set.mem_preimage.2 (Set.mem_iUnion.2 ⟨p.1, (p.2 : ℤ), ⟨p.2.2, hne⟩, rfl⟩)
  have hd : levelDifferential c L (Finsupp.single (x, i) r) =
      r • ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) := by
    simp only [levelDifferential, Finsupp.linearCombination_single]
  have h1 : (∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) :=
    AddMonoidHom.map_finsum (Finsupp.applyAddHom (y, k) : (G × L →₀ R) →+ R) hs
  have h0 : ∀ p : G × L, p ≠ (y, k) →
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) = 0 :=
    fun p hp => by rw [Finsupp.single_apply, if_neg hp]
  rw [hd, Finsupp.smul_apply, smul_eq_mul, h1]
  exact congrArg (r * ·) ((finsum_eq_single _ _ h0).trans Finsupp.single_eq_same)

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (h : ∀ i ∈ L, ∀ k ∈ L', k ≤ i + e → (k - e ∈ L ↔ i + e ∈ L')) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelShift_apply]
    by_cases hi : (i : ℤ) + e ∈ L'
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) =
          Finsupp.single (x, ⟨(i : ℤ) + e, hi⟩) r := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, levelDifferential_single_apply hfin']
      split_ifs with hk
      · rw [levelDifferential_single_apply hfin]
        exact congrArg (fun n => r * c x y n)
          (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by ring)
      · have h1 : ¬(k : ℤ) ≤ (i : ℤ) + e := fun hle => hk ((h i i.2 k k.2 hle).2 hi)
        have h0 : c x y ((i : ℤ) + e - k) = 0 := hneg _ _ _ (by omega)
        exact (mul_eq_zero_of_right r h0).symm
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      rw [hs, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs with hk
      · rw [levelDifferential_single_apply hfin]
        have h1 : ¬(k : ℤ) ≤ (i : ℤ) + e := fun hle => hi ((h i i.2 k k.2 hle).1 hk)
        have h0 : c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := hneg _ _ _ (by omega)
        exact mul_eq_zero_of_right r h0
      · rfl

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- On hat and on `+` the variable commutes with the differential, with no bound on the
multiplicities. -/
private theorem commute_hat_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  constructor
  · refine (commute_iff_eq _ _).2 (LinearMap.ext fun v => ?_)
    rw [Module.End.mul_apply, Module.End.mul_apply, lowerLevel_eq]
    refine levelShift_levelDifferential
      (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.1 x y i)
      (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.1 x y i) hneg (-1)
      (fun i hi k hk => ?_) v
    simp only [mH] at hi hk ⊢
    omega
  · refine (commute_iff_eq _ _).2 (LinearMap.ext fun v => ?_)
    rw [Module.End.mul_apply, Module.End.mul_apply, lowerLevel_eq]
    refine levelShift_levelDifferential
      (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i)
      (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i) hneg (-1)
      (fun i hi k hk => ?_) v
    simp only [mP] at hi hk ⊢
    omega

end Levels

/-- Every cycle is homologous to one multiple of the cycle `g`. -/
structure IsFreeGenerator {M : Type*} [AddCommGroup M] (δ : Module.End ℤ M) (g : M) : Prop where
  /-- It is a cycle. -/
  cycle : δ g = 0
  /-- Each cycle is homologous to a multiple. -/
  exists_eq : ∀ v, δ v = 0 → ∃ n : ℤ, ∃ b, δ b = v - n • g
  /-- The multiples are not homologous. -/
  eq_zero : ∀ {n : ℤ} {b}, δ b = n • g → n = 0

/-- An infinite cyclic homology has a generator. -/
theorem exists_isFreeGenerator {M : Type*} [AddCommGroup M] {U δ : Module.End ℤ M}
    (h : Commute U δ) (e : polynomialHomology U δ ≃+ ℤ) : ∃ g, IsFreeGenerator δ g := by
  obtain ⟨g, hg, hg1⟩ := exists_cycleClass_eq h (e.symm 1)
  have hn : ∀ (n : ℤ) (hn : δ (n • g) = 0), e (cycleClass h (n • g) hn) = n := fun n hn => by
    rw [← C_smul_cycleClass h n hg, hg1]
    rw [eq_intCast (Polynomial.C : ℤ →+* ℤ[X]), Int.cast_smul_eq_zsmul, map_zsmul,
      AddEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  refine ⟨g, hg, fun v hv => ⟨e (cycleClass h v hv), ?_⟩, fun {n b} hb => ?_⟩
  · refine FloerAnalysis.PolynomialHomology.sub_mem_range h (hv := hv)
      (hw := by rw [map_zsmul, hg, smul_zero]) (e.injective ?_)
    rw [hn]
  · have h0 : δ (n • g) = 0 := by rw [map_zsmul, hg, smul_zero]
    rw [← hn n h0, (cycleClass_eq_zero h).2 ⟨b, hb⟩, map_zero]

/-- An endomorphism that is locally nilpotent is zero on an infinite cyclic homology. -/
theorem IsFreeGenerator.apply_mem_range {M : Type*} [AddCommGroup M] {U δ : Module.End ℤ M} {g : M}
    (hg : IsFreeGenerator δ g) (h : Commute U δ) (hU : ∀ v, ∃ n : ℕ, (U ^ n) v = 0) {v : M}
    (hv : δ v = 0) : ∃ b, δ b = U v := by
  have hUδ : ∀ w, δ (U w) = U (δ w) := fun w => (LinearMap.congr_fun h w).symm
  obtain ⟨m, b, hb⟩ := hg.exists_eq (U g) (by rw [hUδ, hg.cycle, map_zero])
  -- the action of the endomorphism is the number `m`
  have hpow : ∀ n : ℕ, ∃ b, δ b = (U ^ n) g - m ^ n • g := fun n => by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨b', hb'⟩ := ih
      refine ⟨U b' + m ^ n • b, ?_⟩
      rw [map_add, hUδ, hb', map_zsmul, hb, pow_succ' U, Module.End.mul_apply, map_sub, map_zsmul,
        smul_sub, smul_smul, ← pow_succ]
      abel
  obtain ⟨n, hn⟩ := hU g
  obtain ⟨b', hb'⟩ := hpow n
  have hm : m = 0 := by
    refine eq_zero_of_pow_eq_zero (n := n) (hg.eq_zero (b := -b') ?_)
    rw [map_neg, hb', hn, zero_sub, neg_neg]
  obtain ⟨k, b'', hb''⟩ := hg.exists_eq v hv
  refine ⟨U b'' + k • b, ?_⟩
  rw [map_add, hUδ, hb'', map_zsmul, hb, hm, zero_smul, sub_zero, map_sub, map_zsmul,
    sub_add_cancel]

variable {G : Type*}

/-- The relation `r x y k`, that `k` is a difference of the degrees of `x` and `y`, is a relative
grading for the coefficients `c`: differences add, a generator differs from itself by even numbers
alone, and an arrow of multiplicity `n` has the difference `1 - 2 n`. -/
structure IsRelativeDegree (c : G → G → ℤ → ℤ) (r : G → G → ℤ → Prop) : Prop where
  /-- A generator has its own degree. -/
  refl : ∀ x, r x x 0
  /-- Differences change their sign. -/
  symm : ∀ {x y k}, r x y k → r y x (-k)
  /-- Differences add. -/
  trans : ∀ {x y z k l}, r x y k → r y z l → r x z (k + l)
  /-- The degree of a generator is well defined modulo two. -/
  even : ∀ {x k}, r x x k → Even k
  /-- The differential lowers the degree by one. -/
  of_ne_zero : ∀ {x y n}, c x y n ≠ 0 → r x y (1 - 2 * n)

variable {c : G → G → ℤ → ℤ} {r : G → G → ℤ → Prop}

/-- The degree of the pair `p` is that of `x` at the level zero less `k`. -/
def InDegree (r : G → G → ℤ → Prop) (x : G) (k : ℤ) {L : Set ℤ} (p : G × L) : Prop :=
  r x p.1 (k + 2 * (p.2 : ℤ))

/-- Degrees of different parity are different. -/
theorem IsRelativeDegree.not_inDegree (h : IsRelativeDegree c r) {x : G} {k l : ℤ} {L : Set ℤ}
    {p : G × L} (hk : InDegree r x k p) (hkl : Odd (l - k)) : ¬InDegree r x l p := fun hl => by
  have h1 := h.even (h.trans (h.symm hk) hl)
  rw [show -(k + 2 * (p.2 : ℤ)) + (l + 2 * (p.2 : ℤ)) = l - k by ring] at h1
  exact Int.not_odd_iff_even.2 h1 hkl

variable [Finite G]

open Classical in
/-- The differential of the part of a degree. -/
theorem IsRelativeDegree.levelDifferential_filter (h : IsRelativeDegree c r)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (x : G) (k : ℤ) (v : G × Flavour.plus.levels →₀ ℤ) :
    levelDifferential c Flavour.plus.levels (v.filter (InDegree r x k)) =
      (levelDifferential c Flavour.plus.levels v).filter (InDegree r x (k + 1)) := by
  have hfP := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.filter_zero, map_zero, Finsupp.filter_zero]
  | add v w hv hw => rw [Finsupp.filter_add, map_add, map_add, Finsupp.filter_add, hv, hw]
  | single b s =>
    obtain ⟨y, i⟩ := b
    ext ⟨z, j⟩
    have hiff : c y z (i - j) ≠ 0 → (InDegree r x k (y, i) ↔ InDegree r x (k + 1) (z, j)) :=
      fun hc => by
        have h1 := h.of_ne_zero hc
        refine ⟨fun h2 => ?_, fun h2 => ?_⟩
        · have h3 := h.trans h2 h1
          rwa [show k + 2 * (i : ℤ) + (1 - 2 * ((i : ℤ) - j)) = k + 1 + 2 * j by ring] at h3
        · have h3 := h.trans h2 (h.symm h1)
          rwa [show k + 1 + 2 * (j : ℤ) + -(1 - 2 * ((i : ℤ) - j)) = k + 2 * i by ring] at h3
    rw [Finsupp.filter_apply]
    by_cases h1 : InDegree r x k (y, i)
    · rw [Finsupp.filter_single_of_pos _ h1, levelDifferential_single_apply hfP]
      split_ifs with h2
      · rfl
      · rw [not_not.1 (mt (fun hc => (hiff hc).1 h1) h2), mul_zero]
    · rw [Finsupp.filter_single_of_neg _ h1, map_zero, Finsupp.coe_zero, Pi.zero_apply,
        levelDifferential_single_apply hfP]
      split_ifs with h2
      · rw [not_not.1 (mt (fun hc => (hiff hc).2 h2) h1), mul_zero]
      · rfl

/-- The inclusion of the level zero. -/
abbrev hatPlus (G : Type*) :
    (G × Flavour.hat.levels →₀ ℤ) →ₗ[ℤ] (G × Flavour.plus.levels →₀ ℤ) :=
  levelShift ℤ G 0 Flavour.hat.levels Flavour.plus.levels

omit [Finite G] in
open Classical in
/-- A coordinate of a chain of the level zero. -/
theorem hatPlus_apply (v : G × Flavour.hat.levels →₀ ℤ) (x : G) (k : Flavour.plus.levels) :
    hatPlus G v (x, k) = if h : (k : ℤ) ∈ Flavour.hat.levels then v (x, ⟨k, h⟩) else 0 := by
  rw [hatPlus, levelShift_apply]
  simp only [sub_zero]

omit [Finite G] in
/-- It is the inclusion in the definition of the homogeneous generators. -/
theorem inclusion_eq (v : G × Flavour.hat.levels →₀ ℤ) :
    IsHomogeneousGenerator.inclusion v = hatPlus G v := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Finsupp.mapDomain_zero
  | add v w hv hw => rw [map_add, ← hv, ← hw]; exact Finsupp.mapDomain_add
  | single p s =>
    obtain ⟨x, k, hk⟩ := p
    obtain rfl : k = 0 := hk
    simp [IsHomogeneousGenerator.inclusion, levelShift, Finsupp.mapDomain_single]
    exact fun h => absurd (le_refl (0 : ℤ)) h

/-- The inclusion of the level zero is a chain map. -/
theorem hatPlus_levelDifferential (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (v : G × Flavour.hat.levels →₀ ℤ) :
    hatPlus G (levelDifferential c Flavour.hat.levels v) =
      levelDifferential c Flavour.plus.levels (hatPlus G v) := by
  refine levelShift_levelDifferential
    (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.1 x y i)
    (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i) hneg 0
    (fun i hi k hk => ?_) v
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  simp only [mH, mP] at hi hk ⊢
  omega

omit [Finite G] in
/-- The chains of the level zero are those that `U` kills. -/
theorem exists_hatPlus_eq {w : G × Flavour.plus.levels →₀ ℤ}
    (hw : lowerLevel ℤ G Flavour.plus.levels w = 0) : ∃ v, hatPlus G v = w := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  refine ⟨levelShift ℤ G 0 Flavour.plus.levels Flavour.hat.levels w, Finsupp.ext fun ⟨x, k⟩ => ?_⟩
  classical
  rw [hatPlus, levelShift_comp_apply]
  have hk : (0 : ℤ) ≤ k := k.2
  by_cases h0 : (k : ℤ) = 0
  · rw [if_pos (by rw [mH]; omega), dif_pos (by rw [mP]; omega)]
    congr 2
    exact Subtype.ext (by simp)
  · rw [if_neg (by rw [mH]; omega)]
    have h1 := DFunLike.congr_fun hw (x, ⟨(k : ℤ) - 1, (mP _).2 (by omega)⟩)
    rw [lowerLevel_eq, levelShift_apply, dif_pos (by rw [mP]; simp only; omega)] at h1
    rw [Finsupp.coe_zero, Pi.zero_apply] at h1
    rw [← h1]
    congr 2
    exact Subtype.ext (by simp)

omit [Finite G] in
/-- `U` kills them. -/
theorem lowerLevel_hatPlus (v : G × Flavour.hat.levels →₀ ℤ) :
    lowerLevel ℤ G Flavour.plus.levels (hatPlus G v) = 0 := by
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  refine Finsupp.ext fun ⟨x, k⟩ => ?_
  classical
  rw [lowerLevel_eq, hatPlus, levelShift_comp_apply]
  have hk : (0 : ℤ) ≤ k := k.2
  split_ifs with h h'
  · rw [mH] at h'
    omega
  · rfl
  · rfl

omit [Finite G] in
/-- `U` is onto. -/
theorem exists_lowerLevel_eq (w : G × Flavour.plus.levels →₀ ℤ) :
    ∃ v, lowerLevel ℤ G Flavour.plus.levels v = w := by
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  refine ⟨levelShift ℤ G 1 Flavour.plus.levels Flavour.plus.levels w, Finsupp.ext fun ⟨x, k⟩ => ?_⟩
  classical
  have hk : (0 : ℤ) ≤ k := k.2
  rw [lowerLevel_eq, levelShift_comp_apply, if_pos (by rw [mP]; omega),
    dif_pos (by rw [mP]; omega)]
  congr 2
  exact Subtype.ext (by simp)

omit [Finite G] in
/-- The inclusion is injective. -/
theorem hatPlus_injective : Function.Injective (hatPlus G) := by
  intro v w h
  refine Finsupp.ext fun ⟨x, k, hk⟩ => ?_
  obtain rfl : k = 0 := hk
  have hP : (0 : ℤ) ∈ Flavour.plus.levels := le_refl (0 : ℤ)
  have hH : (0 : ℤ) ∈ Flavour.hat.levels := rfl
  have h1 := DFunLike.congr_fun h (x, ⟨0, hP⟩)
  classical
  rwa [hatPlus_apply, hatPlus_apply, dif_pos hH, dif_pos hH] at h1

omit [Finite G] in
open Classical in
/-- The inclusion keeps the part of a degree. -/
theorem hatPlus_filter (x : G) (k : ℤ) (t : G × Flavour.hat.levels →₀ ℤ) :
    hatPlus G (t.filter (InDegree r x k)) = (hatPlus G t).filter (InDegree r x k) := by
  refine Finsupp.ext fun ⟨y, i⟩ => ?_
  rw [Finsupp.filter_apply, hatPlus_apply, hatPlus_apply]
  by_cases h : (i : ℤ) ∈ Flavour.hat.levels
  · simp only [dif_pos h, Finsupp.filter_apply]
    rfl
  · simp only [dif_neg h, ite_self]

/-- Boundaries of the plus complex over cycles of the hat complex. -/
theorem levelDifferential_eq_zero_iff (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (t : G × Flavour.hat.levels →₀ ℤ) : levelDifferential c Flavour.plus.levels (hatPlus G t) = 0 ↔
      levelDifferential c Flavour.hat.levels t = 0 := by
  rw [← hatPlus_levelDifferential hneg, map_eq_zero_iff _ hatPlus_injective]

/-- **The homogeneous generators as cycles.** -/
theorem model_iff (hneg : ∀ x y n, n < 0 → c x y n = 0) {r' : G → G → Prop}
    {g : G × Flavour.plus.levels →₀ ℤ}
    (hg : IsFreeGenerator (levelDifferential c Flavour.plus.levels) g)
    {h : levelHomology c Flavour.hat.levels} : IsHomogeneousGenerator.model c r' h ↔
      ∃ (t : G × Flavour.hat.levels →₀ ℤ) (ht : levelDifferential c Flavour.hat.levels t = 0),
        cycleClass (commute_hat_plus (R := ℤ) hneg).1 t ht = h ∧
          (∀ p ∈ t.support, ∀ p' ∈ t.support, r' p.1 p'.1) ∧
          ∃ (u : ℤˣ) (b : _), levelDifferential c Flavour.plus.levels b =
            hatPlus G t - (u : ℤ) • g := by
  have hcomm := commute_hat_plus (R := ℤ) hneg
  constructor
  · rintro ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, hr, hgen⟩
    obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
    simp only [LinearEquiv.symm_apply_apply] at hvw hr
    have hv0 := (mem_stableCycles hcomm.1).1 hv
    rw [inclusion_eq] at hvw
    subst hvw
    refine ⟨v, hv0, rfl, hr, ?_⟩
    have hw0 := (levelDifferential_eq_zero_iff hneg v).2 hv0
    obtain ⟨k, hk⟩ := hgen (cycleClass hcomm.2 g hg.cycle)
    replace hk : Polynomial.C k • cycleClass hcomm.2 (hatPlus G v) hw0 =
      cycleClass hcomm.2 g hg.cycle := hk
    rw [C_smul_cycleClass] at hk
    obtain ⟨b, hb⟩ := FloerAnalysis.PolynomialHomology.sub_mem_range hcomm.2 hk
    obtain ⟨n, b', hb'⟩ := hg.exists_eq _ hw0
    have h1 : k * n = 1 := by
      have := hg.eq_zero (n := k * n - 1) (b := b - k • b') (by
        rw [map_sub, hb, map_zsmul, hb', smul_sub, smul_smul, sub_smul, one_smul]
        abel)
      omega
    obtain ⟨u, rfl⟩ := IsUnit.of_mul_eq_one _ ((mul_comm n k).trans h1)
    exact ⟨u, b', hb'⟩
  · rintro ⟨t, ht, rfl, hr, u, b, hb⟩
    have hw0 := (levelDifferential_eq_zero_iff hneg t).2 ht
    refine ⟨⟨_, (mem_stableCycles hcomm.1).2 ht⟩, ⟨_, (mem_stableCycles hcomm.2).2 hw0⟩, rfl, ?_,
      by simpa only [LinearEquiv.symm_apply_apply] using hr, fun w => ?_⟩
    · simp only [LinearEquiv.symm_apply_apply, inclusion_eq]
    · obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hcomm.2 w
      obtain ⟨n, b', hb'⟩ := hg.exists_eq w hw
      refine ⟨n * (↑u⁻¹ : ℤ), (C_smul_cycleClass hcomm.2 _ hw0).trans
        (cycleClass_eq hcomm.2 ⟨(n * (↑u⁻¹ : ℤ)) • b - b', ?_⟩)⟩
      rw [map_sub, map_zsmul, hb, hb', smul_sub, smul_smul, mul_assoc, Units.inv_mul, mul_one]
      abel

open Classical in
/-- The part of a cycle in a degree is a cycle. -/
theorem IsRelativeDegree.levelDifferential_filter_eq_zero (h : IsRelativeDegree c r)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) {v : G × Flavour.plus.levels →₀ ℤ}
    (hv : levelDifferential c Flavour.plus.levels v = 0) (x : G) (k : ℤ) :
    levelDifferential c Flavour.plus.levels (v.filter (InDegree r x k)) = 0 := by
  rw [h.levelDifferential_filter hneg, hv, Finsupp.filter_zero]

open Classical in
/-- The parts of a boundary are boundaries. -/
theorem IsRelativeDegree.exists_filter_eq (h : IsRelativeDegree c r)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) {v b : G × Flavour.plus.levels →₀ ℤ}
    (hb : levelDifferential c Flavour.plus.levels b = v) (x : G) (k : ℤ) :
    levelDifferential c Flavour.plus.levels (b.filter (InDegree r x (k - 1))) =
      v.filter (InDegree r x k) := by
  rw [h.levelDifferential_filter hneg, hb, sub_add_cancel]

/-- **A homogeneous generator exists** when the plus homology is infinite cyclic. -/
theorem IsRelativeDegree.exists_model (h : IsRelativeDegree c r)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (e : levelHomology c Flavour.plus.levels ≃+ ℤ) :
    ∃ a, IsHomogeneousGenerator.model c (fun x y => r x y 0) a := by
  classical
  have hcomm := commute_hat_plus (R := ℤ) hneg
  obtain ⟨g, hg⟩ := exists_isFreeGenerator hcomm.2 e
  -- the generator is the image of a hat cycle
  have hP : ∃ t : G × Flavour.hat.levels →₀ ℤ,
      levelDifferential c Flavour.plus.levels (hatPlus G t) = 0 ∧
        ∃ b, levelDifferential c Flavour.plus.levels b = hatPlus G t - g := by
    obtain ⟨b, hb⟩ := hg.apply_mem_range hcomm.2
      (exists_pow_lowerLevel_eq_zero bddBelow_levels.2) hg.cycle
    obtain ⟨b, rfl⟩ := exists_lowerLevel_eq b
    obtain ⟨t, ht⟩ := exists_hatPlus_eq (w := g - levelDifferential c Flavour.plus.levels b) (by
      rw [map_sub, ← hb, sub_eq_zero]
      exact (LinearMap.congr_fun hcomm.2 b).symm)
    refine ⟨t, ?_, -b, by rw [map_neg, ht]; abel⟩
    rw [ht, map_sub, hg.cycle, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply, sub_zero]
  obtain ⟨t, ⟨ht, b, hb⟩, hmin⟩ := WellFounded.has_min
    (measure fun t : G × Flavour.hat.levels →₀ ℤ => t.support.card).wf
    {t | levelDifferential c Flavour.plus.levels (hatPlus G t) = 0 ∧
        ∃ b, levelDifferential c Flavour.plus.levels b = hatPlus G t - g} hP
  refine ⟨_, (model_iff hneg hg).2 ⟨t, (levelDifferential_eq_zero_iff hneg t).1 ht, rfl,
    fun p hp p' hp' => ?_, 1, b, by rwa [Units.val_one, one_smul]⟩⟩
  by_contra hpp
  -- the part of the degree of the first generator
  set s := t.filter (InDegree r p.1 0) with hs
  have hs0 : levelDifferential c Flavour.plus.levels (hatPlus G s) = 0 := by
    rw [hatPlus_filter]
    exact h.levelDifferential_filter_eq_zero hneg ht _ _
  obtain ⟨n, b', hb'⟩ := hg.exists_eq _ hs0
  have hn : (1 - n) * n = 0 := by
    have h1 := h.exists_filter_eq hneg (b := b' - n • b) (v := hatPlus G s - n • hatPlus G t)
      (by rw [map_sub, hb', map_zsmul, hb, smul_sub]; abel) p.1 0
    have h2 : (hatPlus G s - n • hatPlus G t).filter (InDegree r p.1 0) =
        (1 - n) • hatPlus G s := by
      have h3 : s.filter (InDegree r p.1 0) = s := (Finsupp.filter_eq_self_iff _ _).2 fun q hq => by
        by_contra h4
        exact hq (Finsupp.filter_apply_neg _ _ h4)
      rw [Finsupp.filter_sub, Finsupp.filter_smul, ← hatPlus_filter, ← hatPlus_filter, ← hs, h3,
        sub_smul, one_smul]
    rw [h2] at h1
    refine hg.eq_zero (b := (b' - n • b).filter (InDegree r p.1 (0 - 1)) - (1 - n) • b') ?_
    rw [map_sub, h1, map_zsmul, hb', smul_sub, smul_smul]
    abel
  have hlt : ∀ (u : G × Flavour.hat.levels →₀ ℤ) (q : _), q ∈ t.support → u q = 0 →
      (∀ q, t q = 0 → u q = 0) → u.support.card < t.support.card := fun u q hq hu hut =>
    Finset.card_lt_card ⟨fun q hq => by
      rw [Finsupp.mem_support_iff] at hq ⊢
      exact fun h0 => hq (hut q h0), fun hsub => Finsupp.mem_support_iff.1 (hsub hq) hu⟩
  rcases mul_eq_zero.1 hn with h1 | h1
  · -- the part has the value one and misses the second generator
    obtain rfl : n = 1 := by omega
    refine hmin s ⟨hs0, b', by rw [hb', one_smul]⟩ (hlt s p' hp' ?_ fun q hq => ?_)
    · rw [hs, Finsupp.filter_apply, if_neg]
      have h2 : (p'.2 : ℤ) = 0 := p'.2.2
      rw [InDegree, h2]
      exact hpp
    · rw [hs, Finsupp.filter_apply, hq, ite_self]
  · -- the rest has the value one and misses the first generator
    subst h1
    refine hmin (t - s) ⟨by rw [map_sub, map_sub, ht, hs0, sub_zero], b - b', ?_⟩
      (hlt (t - s) p hp ?_ fun q hq => ?_)
    · rw [map_sub, map_sub, hb, hb', zero_smul]
      abel
    · have h2 : (p.2 : ℤ) = 0 := p.2.2
      rw [Finsupp.sub_apply, hs, Finsupp.filter_apply, if_pos, sub_self]
      rw [InDegree, h2]
      exact h.refl _
    · rw [Finsupp.sub_apply, hs, Finsupp.filter_apply, hq, ite_self, sub_zero]

omit [Finite G] in
open Classical in
/-- `U` raises the index of the part by two. -/
theorem lowerLevel_filter (x : G) (k : ℤ) (v : G × Flavour.plus.levels →₀ ℤ) :
    lowerLevel ℤ G Flavour.plus.levels (v.filter (InDegree r x k)) =
      (lowerLevel ℤ G Flavour.plus.levels v).filter (InDegree r x (k + 2)) := by
  refine Finsupp.ext fun ⟨y, i⟩ => ?_
  rw [Finsupp.filter_apply, lowerLevel_eq, levelShift_apply, levelShift_apply]
  by_cases h : (i : ℤ) - -1 ∈ Flavour.plus.levels
  · have h2 : InDegree r x k (y, (⟨i - -1, h⟩ : Flavour.plus.levels)) ↔
        InDegree r x (k + 2) (y, i) := by
      simp only [InDegree]
      rw [show k + 2 * ((i : ℤ) - -1) = k + 2 + 2 * i by ring]
    simp only [dif_pos h, Finsupp.filter_apply, h2]
  · simp only [dif_neg h, ite_self]

/-- **The homogeneous generator is unique up to sign** when the plus homology is infinite
cyclic. -/
theorem IsRelativeDegree.eq_or_eq_neg_of_model (h : IsRelativeDegree c r)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (e : levelHomology c Flavour.plus.levels ≃+ ℤ) {a a' : levelHomology c Flavour.hat.levels}
    (ha : IsHomogeneousGenerator.model c (fun x y => r x y 0) a)
    (ha' : IsHomogeneousGenerator.model c (fun x y => r x y 0) a') : a = a' ∨ a = -a' := by
  classical
  have hcomm := commute_hat_plus (R := ℤ) hneg
  obtain ⟨g, hg⟩ := exists_isFreeGenerator hcomm.2 e
  obtain ⟨t, ht, rfl, hr, u, b, hb⟩ := (model_iff hneg hg).1 ha
  obtain ⟨t', ht', rfl, hr', u', b', hb'⟩ := (model_iff hneg hg).1 ha'
  have hne : ∀ (t : G × Flavour.hat.levels →₀ ℤ) (u : ℤˣ) b,
      levelDifferential c Flavour.plus.levels b = hatPlus G t - (u : ℤ) • g → t.support.Nonempty :=
    fun t u b hb => by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
      rintro rfl
      exact u.ne_zero (hg.eq_zero (b := -b) (by rw [map_neg, hb, map_zero, zero_sub, neg_neg]))
  obtain ⟨p, hp⟩ := hne t u b hb
  obtain ⟨p', hp'⟩ := hne t' u' b' hb'
  have hlev : ∀ q : G × Flavour.hat.levels, (q.2 : ℤ) = 0 := fun q => q.2.2
  have hself : t.filter (InDegree r p.1 0) = t := (Finsupp.filter_eq_self_iff _ _).2 fun q hq => by
    rw [InDegree, hlev]
    exact hr p hp q (Finsupp.mem_support_iff.2 hq)
  -- the sign between them
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ε = u * u' := ⟨_, rfl⟩
  have hw : levelDifferential c Flavour.plus.levels (b - (ε : ℤ) • b') =
      hatPlus G (t - (ε : ℤ) • t') := by
    rw [map_sub, map_zsmul, hb, hb', map_sub, map_zsmul, smul_sub, smul_smul, ← Units.val_mul, hε,
      mul_assoc, Int.units_mul_self, mul_one]
    abel
  have hfil : (t - (ε : ℤ) • t').filter (InDegree r p.1 0) =
      t - (ε : ℤ) • t'.filter (InDegree r p.1 0) := by
    rw [Finsupp.filter_sub, Finsupp.filter_smul, hself]
  -- the generators of the second cycle have the same degree
  have hself' : t'.filter (InDegree r p.1 0) = t' := by
    by_cases hpp : r p.1 p'.1 0
    · refine (Finsupp.filter_eq_self_iff _ _).2 fun q hq => ?_
      rw [InDegree, hlev]
      exact h.trans hpp (hr' p' hp' q (Finsupp.mem_support_iff.2 hq))
    · exfalso
      have h0 : t'.filter (InDegree r p.1 0) = 0 := by
        refine (Finsupp.filter_eq_zero_iff _ _).2 fun q hq => ?_
        by_contra h1
        rw [InDegree, hlev] at hq
        exact hpp (h.trans hq (h.symm (hr' p' hp' q (Finsupp.mem_support_iff.2 h1))))
      have h1 := h.exists_filter_eq hneg hw p.1 0
      rw [← hatPlus_filter, hfil, h0, smul_zero, sub_zero] at h1
      refine u.ne_zero (hg.eq_zero (b := (b - (ε : ℤ) • b').filter (InDegree r p.1 (0 - 1)) - b) ?_)
      rw [map_sub, h1, hb, sub_sub_cancel]
  obtain ⟨w, hw'⟩ : ∃ w : G × Flavour.plus.levels →₀ ℤ, w = (b - (ε : ℤ) • b').filter
    (InDegree r p.1 (0 - 1)) := ⟨_, rfl⟩
  have hwt : levelDifferential c Flavour.plus.levels w = hatPlus G (t - (ε : ℤ) • t') := by
    rw [hw', h.exists_filter_eq hneg hw, ← hatPlus_filter, hfil, hself']
  -- the cycle `U w` has odd degree, so it is a boundary
  have hUδ : ∀ v, levelDifferential c Flavour.plus.levels (lowerLevel ℤ G Flavour.plus.levels v) =
      lowerLevel ℤ G Flavour.plus.levels (levelDifferential c Flavour.plus.levels v) :=
    fun v => (LinearMap.congr_fun hcomm.2 v).symm
  have hUw : ∃ v, levelDifferential c Flavour.plus.levels v =
      lowerLevel ℤ G Flavour.plus.levels w := by
    have hUw0 : levelDifferential c Flavour.plus.levels
        (lowerLevel ℤ G Flavour.plus.levels w) = 0 := by
      rw [hUδ, hwt, lowerLevel_hatPlus]
    obtain ⟨n, b₁, hb₁⟩ := hg.exists_eq _ hUw0
    have h1 := h.exists_filter_eq hneg (b := b₁ - (n * u) • b)
      (v := lowerLevel ℤ G Flavour.plus.levels w - (n * u) • hatPlus G t)
      (by
        rw [map_sub, hb₁, map_zsmul, hb, smul_sub, smul_smul, mul_assoc, ← Units.val_mul,
          Int.units_mul_self, Units.val_one, mul_one]
        abel) p.1 1
    have h2 : (lowerLevel ℤ G Flavour.plus.levels w).filter (InDegree r p.1 1) =
        lowerLevel ℤ G Flavour.plus.levels w := by
      rw [show (1 : ℤ) = 0 - 1 + 2 by norm_num, ← lowerLevel_filter]
      congr 1
      refine (Finsupp.filter_eq_self_iff _ _).2 fun q hq => ?_
      by_contra h3
      exact hq (by rw [hw', Finsupp.filter_apply_neg _ _ h3])
    have h3 : (hatPlus G t).filter (InDegree r p.1 1) = 0 := by
      rw [← hatPlus_filter, map_eq_zero_iff _ hatPlus_injective]
      refine (Finsupp.filter_eq_zero_iff _ _).2 fun q hq => ?_
      by_contra h4
      have h5 : InDegree r p.1 0 q := by
        rw [InDegree, hlev]
        exact hr p hp q (Finsupp.mem_support_iff.2 h4)
      exact h.not_inDegree h5 (by norm_num) hq
    exact ⟨_, h1.trans (by rw [Finsupp.filter_sub, Finsupp.filter_smul, h2, h3, smul_zero,
      sub_zero])⟩
  obtain ⟨v, hv⟩ := hUw
  obtain ⟨v, rfl⟩ := exists_lowerLevel_eq v
  obtain ⟨s, hs⟩ := exists_hatPlus_eq (w := w - levelDifferential c Flavour.plus.levels v) (by
    rw [map_sub, ← hUδ, hv, sub_self])
  have hst : levelDifferential c Flavour.hat.levels s = t - (ε : ℤ) • t' := by
    refine hatPlus_injective ?_
    rw [hatPlus_levelDifferential hneg, hs, map_sub, hwt, ← LinearMap.comp_apply, hsq,
      LinearMap.zero_apply, sub_zero]
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact Or.inl (cycleClass_eq hcomm.1 ⟨s, by rw [hst, Units.val_one, one_smul]⟩)
  · refine Or.inr (eq_neg_iff_add_eq_zero.2 ?_)
    exact (cycleClass_eq_zero hcomm.1 (v := t + t') (hv := by rw [map_add, ht, ht', add_zero])).2
      ⟨s, by rw [hst]; simp⟩

end FurtherProofs.ContactClass
