/-
The graded map from the infinity complex to the plus complex and the bottom of the tower.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.HomogeneousClasses
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The tower of a graded complex with levels

Let finitely many generators carry counts `c x y n` that vanish for negative `n` and lower the
degree `M x + 2 i` of `[x, i]` by one.  Then the homologies of the flavours `∞` and `+` are the
direct sums of their pieces, `U` lowers the degree by two, `HF⁺` is zero in low degrees and `π` is
bijective in high degrees.  When moreover some class of `HF^∞` is killed by no scalar, as it is
when `HF^∞` is a copy of the Laurent polynomials, the tower has exactly one bottom.

## Main results

* `FloerAnalysis.GradedTower.isInternal_piece`, `FloerAnalysis.GradedTower.X_smul_mem_piece`.
* `FloerAnalysis.GradedTower.exists_bijective_high`: `π` is bijective in high degrees.
* `FloerAnalysis.GradedTower.existsUnique_isTowerBottom`.
* `FloerAnalysis.GradedTower.exists_forall_C_smul_ne_zero`.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

noncomputable section

namespace FloerAnalysis

namespace GradedTower

open FlavourLevels PolynomialHomology

section Levels

variable (R : Type*) [CommRing R] (G : Type*)

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {R G} {L L' : Set ℤ} {c : G → G → ℤ → R}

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
        by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h]
          refine Finsupp.single_eq_of_ne fun h' => he ?_
          have h₂ : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rw [dif_neg h]
      refine Eq.trans ?_ hL.symm
      by_cases h : (i : ℤ) + e ∈ L'
      · rw [dif_pos h, Finsupp.smul_apply, Finsupp.single_eq_of_ne, smul_zero]
        intro h'
        have h₂ : (k : ℤ) = i + e := congrArg (fun p : G × L' => (p.2 : ℤ)) h'
        exact he h₂.symm
      · rw [dif_neg h, smul_zero, Finsupp.zero_apply]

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
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hlev : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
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
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply hfin]
        exact congrArg (fun n => r * c x y n)
          (show (i : ℤ) - ((k : ℤ) - e) = (i : ℤ) + e - k by omega)
      · rw [dif_neg hk]
        rcases hlev i i.2 k k.2 with h | h
        · exact absurd (h.2 hi) hk
        · have h0 : r * c x y ((i : ℤ) + e - k) = 0 := by
            rw [hneg x y ((i : ℤ) + e - k) (by omega), mul_zero]
          exact h0.symm
    · have hs : levelShift R G e L L' (Finsupp.single (x, i) r) = 0 := by
        simp only [levelShift, Finsupp.linearCombination_single]
        rw [dif_neg hi, smul_zero]
      rw [hs, map_zero, Finsupp.zero_apply]
      by_cases hk : (k : ℤ) - e ∈ L
      · rw [dif_pos hk, levelDifferential_single_apply hfin]
        rcases hlev i i.2 k k.2 with h | h
        · exact absurd (h.1 hk) hi
        · have h0 : r * c x y ((i : ℤ) - ((k : ℤ) - e)) = 0 := by
            rw [hneg x y ((i : ℤ) - ((k : ℤ) - e)) (by omega), mul_zero]
          exact h0
      · rw [dif_neg hk]

/-- The levels of a flavour have no gaps. -/
private theorem mem_levels_of_le (f : Flavour) {a b d : ℤ} (ha : a ∈ f.levels)
    (hd : d ∈ f.levels) (hab : a ≤ b) (hbd : b ≤ d) : b ∈ f.levels := by
  obtain ⟨S, hS⟩ := f
  change a ∈ S at ha
  change d ∈ S at hd
  change b ∈ S
  try simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
  repeat' (first | subst hS | (rcases hS with hS | hS))
  all_goals first
    | exact trivial
    | exact show (0 : ℤ) ≤ b from (show (0 : ℤ) ≤ a from ha).trans hab
    | exact show b < 0 from hbd.trans_lt (show d < 0 from hd)
    | exact show b ≤ 0 from hbd.trans (show d ≤ 0 from hd)
    | exact show b = 0 from le_antisymm (hbd.trans_eq (show d = 0 from hd))
        ((show a = 0 from ha).symm.trans_le hab)

/-- On the levels of a flavour `U` commutes with the differential. -/
private theorem commute_lowerLevel [Finite G] (f : Flavour)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  refine (commute_iff_eq _ _).2 (LinearMap.ext fun v => ?_)
  change lowerLevel R G f.levels (levelDifferential c f.levels v) =
    levelDifferential c f.levels (lowerLevel R G f.levels v)
  rw [lowerLevel_eq]
  refine levelShift_levelDifferential hfin hfin hneg (-1) (fun i hi k hk => ?_) v
  rcases lt_or_ge (i + -1) k with h | h
  · exact Or.inr h
  · exact Or.inl (iff_of_true (mem_levels_of_le f hk hi (by omega) (by omega))
      (mem_levels_of_le f hk hi (by omega) (by omega)))

end Levels

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

/-- The counts lower the degree `M x + 2 i` of `[x, i]` by one and vanish at negative levels. -/
structure IsGradedBy (c : G → G → ℤ → R) (M : G → ℤ) : Prop where
  /-- No count at a negative multiplicity. -/
  eq_zero_of_neg : ∀ x y n, n < 0 → c x y n = 0
  /-- A count from `[x, i]` to `[y, i - n]` lowers the degree by one. -/
  degree_eq : ∀ x y n, c x y n ≠ 0 → M x - M y + 2 * n = 1

variable (H : IsGradedBy c M)

include H

omit [Finite G] in
/-- Between two generators at most one multiplicity counts. -/
theorem IsGradedBy.finite (x y : G) : {n | c x y n ≠ 0}.Finite :=
  Set.Subsingleton.finite fun n hn m hm => by
    have := H.degree_eq x y n hn
    have := H.degree_eq x y m hm
    omega

/-- `U` commutes with the differential of every flavour. -/
theorem IsGradedBy.commute (f : Flavour) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) :=
  commute_lowerLevel f (fun x y i _ => finite_of_finite H.finite _ x y i) H.eq_zero_of_neg

/-- The differential has degree `-1`. -/
theorem IsGradedBy.lowersByOne (L : Set ℤ) :
    LowersByOne (levelDifferential c L) (levelDegree M) := by
  rintro ⟨x, i⟩ ⟨y, j⟩ hne
  rw [levelDifferential_single_apply (fun x y i _ => finite_of_finite H.finite _ x y i),
    one_mul] at hne
  have := H.degree_eq x y _ hne
  simp only [levelDegree]
  omega

/-- **The homology of a flavour is the direct sum of its homogeneous pieces.** -/
theorem isInternal_piece (f : Flavour) :
    DirectSum.IsInternal
      (homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels) (levelDegree M)) :=
  isInternal_homologyPiece (H.commute f) (H.lowersByOne _)

/-- **`U` lowers the degree by two.** -/
theorem X_smul_mem_piece (f : Flavour) {k : ℤ}
    {g : polynomialHomology (lowerLevel R G f.levels) (levelDifferential c f.levels)}
    (hg : g ∈ homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels)
      (levelDegree M) k) :
    (X : R[X]) • g ∈ homologyPiece (lowerLevel R G f.levels) (levelDifferential c f.levels)
      (levelDegree M) (k - 2) := by
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute f) hg
  rw [X_smul_cycleClass (H.commute f) v hv]
  refine cycleClass_mem_piece (H.commute f) ((Finsupp.mem_supported' R _).2 fun ⟨y, j⟩ hp => ?_)
  rw [lowerLevel_eq, levelShift_apply]
  split_ifs with hj
  · refine (Finsupp.mem_supported' R _).1 hs _ fun (e : levelDegree M _ = k) => hp ?_
    simp only [levelDegree, Set.mem_ofPred_eq] at e ⊢
    omega
  · rfl

/-- **`HF⁺` vanishes in low degrees.** -/
theorem exists_piece_eq_bot : ∃ k₀, ∀ k < k₀, levelPlusPiece c M k = ⊥ := by
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddBelow
  refine ⟨m, fun k hk => AddSubgroup.eq_bot_iff_forall _ |>.2 fun g hg =>
    eq_zero_of_mem_piece (H.commute Flavour.plus) (fun ⟨x, i, hi⟩ e => ?_) hg⟩
  have := hm ⟨x, rfl⟩
  have : (0 : ℤ) ≤ i := hi
  simp only [levelDegree] at e
  omega

omit H [Finite G] in
/-- The quotient map is the shift by zero. -/
theorem plusProjection_eq : plusProjection R G =
    levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels := by
  classical
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [plusProjection, levelShift, Finsupp.linearCombination_single, add_zero]

/-- The quotient map is a chain map. -/
theorem projection_differential (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (levelDifferential c _ v) =
      levelDifferential c _ (plusProjection R G v) := by
  rw [plusProjection_eq]
  refine levelShift_levelDifferential (fun x y i _ => finite_of_finite H.finite _ x y i)
    (fun x y i _ => finite_of_finite H.finite _ x y i) H.eq_zero_of_neg 0 (fun i _ k hk => ?_) v
  have h0 : (0 : ℤ) ≤ k := hk
  change ((k : ℤ) - 0 ∈ Set.univ ↔ (0 : ℤ) ≤ i + 0) ∨ i + 0 < k
  simp only [Set.mem_univ, true_iff]
  omega

omit H [Finite G] in
/-- A coordinate of the quotient map. -/
theorem projection_apply (v : G × Flavour.infinity.levels →₀ R) (x : G)
    (i : Flavour.plus.levels) :
    plusProjection R G v (x, i) = v (x, ⟨(i : ℤ), trivial⟩) := by
  rw [plusProjection_eq, levelShift_apply,
    dif_pos (show (i : ℤ) - 0 ∈ Flavour.infinity.levels from trivial)]
  simp only [sub_zero]

open Classical in
/-- The quotient map keeps the parts of a degree. -/
theorem projection_filter (v : G × Flavour.infinity.levels →₀ R) (k : ℤ) :
    plusProjection R G (v.filter fun p => levelDegree M p = k) =
      (plusProjection R G v).filter fun p => levelDegree M p = k := by
  refine Finsupp.ext fun ⟨x, i⟩ => ?_
  rw [projection_apply, Finsupp.filter_apply, Finsupp.filter_apply, projection_apply]
  rfl

/-- The class in `HF⁺` of the image of a cycle of the infinity complex is its value under `π`,
and `π` has no other. -/
theorem mapsToPlus_iff (v : G × Flavour.infinity.levels →₀ R)
    (hv : levelDifferential c _ v = 0) (g : (levelHomology c Flavour.plus.levels)) :
    LevelMapsToPlus c (cycleClass (H.commute Flavour.infinity) v hv) g ↔
      g = cycleClass (H.commute Flavour.plus) (plusProjection R G v)
        (by rw [← projection_differential H, hv, map_zero]) := by
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, hh, e, rfl⟩
    obtain ⟨v', rfl⟩ := (Module.AEval'.of _).surjective a
    obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective b
    simp only [LinearEquiv.symm_apply_apply] at e
    have hv' := (mem_stableCycles (H.commute Flavour.infinity)).1 ha
    obtain ⟨u, hu⟩ := sub_mem_range (H.commute Flavour.infinity) (hv := hv') (hw := hv) hh
    refine cycleClass_eq (H.commute Flavour.plus)
      (hv := (mem_stableCycles (H.commute Flavour.plus)).1 hb) ⟨plusProjection R G u, ?_⟩
    rw [← projection_differential H, hu, map_sub, e]
  · rintro rfl
    exact ⟨⟨_, (mem_stableCycles (H.commute Flavour.infinity)).2 hv⟩,
      ⟨_, (mem_stableCycles (H.commute Flavour.plus)).2
        (by rw [← projection_differential H, hv, map_zero])⟩, rfl, by simp, rfl⟩

/-- `π` has one value at every class. -/
theorem existsUnique_mapsToPlus (h : (levelHomology c Flavour.infinity.levels)) : ∃! g, LevelMapsToPlus c h g := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) h
  exact ⟨_, (mapsToPlus_iff H v hv _).2 rfl, fun g hg => (mapsToPlus_iff H v hv g).1 hg⟩

/-- `π` commutes with the scalars. -/
theorem mapsToPlus_C_smul (r : R) {h : (levelHomology c Flavour.infinity.levels)} {g : (levelHomology c Flavour.plus.levels)}
    (hg : LevelMapsToPlus c h g) : LevelMapsToPlus c (C r • h) (C r • g) := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) h
  obtain rfl := (mapsToPlus_iff H v hv g).1 hg
  refine (C_smul_cycleClass (H.commute Flavour.infinity) r v hv).symm ▸ (mapsToPlus_iff H _ _ _).2 ?_
  refine (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans ?_
  exact cycleClass_eq _ (by rw [map_smul, sub_self]; exact zero_mem _)

omit H [Finite G] in
/-- `π` is additive. -/
theorem mapsToPlus_add {h h' : (levelHomology c Flavour.infinity.levels)} {g g' : (levelHomology c Flavour.plus.levels)}
    (hg : LevelMapsToPlus c h g) (hg' : LevelMapsToPlus c h' g') : LevelMapsToPlus c (h + h') (g + g') := by
  obtain ⟨v, w, rfl, e, rfl⟩ := hg
  obtain ⟨v', w', rfl, e', rfl⟩ := hg'
  exact ⟨v + v', w + w', rfl, by simp [e, e'], rfl⟩

/-- The image of `π` is the set of its values. -/
theorem mem_infinityImage_iff (g : (levelHomology c Flavour.plus.levels)) :
    g ∈ levelInfinityImage c ↔ ∃ h, LevelMapsToPlus c h g := by
  refine ⟨fun hg => ?_, fun hg => Submodule.subset_span hg⟩
  induction hg using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, 0, 0, rfl, by simp, rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨h, hh⟩ := hx
    obtain ⟨h', hh'⟩ := hy
    exact ⟨h + h', mapsToPlus_add hh hh'⟩
  | smul P x _ hx =>
    obtain ⟨h, hh⟩ := hx
    induction P using Polynomial.induction_on generalizing x h with
    | C r => exact ⟨_, mapsToPlus_C_smul H r hh⟩
    | add p q hp hq =>
      obtain ⟨h₁, hh₁⟩ := hp x ‹_› h hh
      obtain ⟨h₂, hh₂⟩ := hq x ‹_› h hh
      exact ⟨h₁ + h₂, add_smul p q x ▸ mapsToPlus_add hh₁ hh₂⟩
    | monomial n r ih =>
      obtain ⟨h₁, hh₁⟩ := ih x ‹_› h hh
      obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) h₁
      obtain e := (mapsToPlus_iff H v hv _).1 hh₁
      refine ⟨(X : R[X]) • cycleClass (H.commute Flavour.infinity) v hv, ?_⟩
      rw [pow_succ, ← mul_assoc, mul_comm _ X, mul_smul, e]
      refine (X_smul_cycleClass (H.commute Flavour.infinity) v hv).symm ▸
        (mapsToPlus_iff H _ _ _).2 ?_
      refine (X_smul_cycleClass (H.commute Flavour.plus) _ _).trans (cycleClass_eq _ ?_)
      suffices plusProjection R G (lowerLevel R G _ v) =
          lowerLevel R G _ (plusProjection R G v) by rw [this, sub_self]; exact zero_mem _
      refine Finsupp.ext fun ⟨y, i⟩ => ?_
      have hi : (0 : ℤ) ≤ i := i.2
      rw [projection_apply, lowerLevel_eq, lowerLevel_eq, levelShift_apply, levelShift_apply,
        dif_pos (show (i : ℤ) - -1 ∈ Flavour.infinity.levels from trivial),
        dif_pos (show (i : ℤ) - -1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ _ by omega),
        projection_apply]

open Classical in
/-- A homogeneous class in the image of `π` comes from a homogeneous class of the same degree. -/
theorem exists_mem_infinityPiece {k : ℤ} {g : (levelHomology c Flavour.plus.levels)} (hg : g ∈ levelPlusPiece c M k)
    (hi : g ∈ levelInfinityImage c) : ∃ h ∈ levelInfinityPiece c M k, LevelMapsToPlus c h g := by
  obtain ⟨h₀, hh⟩ := (mem_infinityImage_iff H g).1 hi
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) h₀
  have e₀ := (mapsToPlus_iff H v hv g).1 hh
  obtain ⟨w, hw, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) hg
  obtain ⟨u, hu⟩ := sub_mem_range (H.commute Flavour.plus) e₀
  have hvk := (H.lowersByOne Flavour.infinity.levels).filter_cycle hv k
  refine ⟨_, cycleClass_mem_piece (H.commute Flavour.infinity) (filter_mem_supported v k),
    (mapsToPlus_iff H _ hvk _).2 (cycleClass_eq _
      ⟨u.filter fun p => levelDegree M p = k + 1, ?_⟩)⟩
  rw [(H.lowersByOne Flavour.plus.levels).map_filter, hu, add_sub_cancel_right,
    Finsupp.filter_sub, projection_filter H]
  congr 1
  refine Finsupp.filter_eq_self_iff _ _ |>.2 fun p hp => ?_
  by_contra hne
  exact hp ((Finsupp.mem_supported' R _).1 hs p hne)

/-- **`π` is bijective in high degrees.** -/
theorem exists_bijective_high :
    ∃ k₁, ∀ k ≥ k₁, (∀ g ∈ levelPlusPiece c M k, ∃ h ∈ levelInfinityPiece c M k, LevelMapsToPlus c h g) ∧
      ∀ h ∈ levelInfinityPiece c M k, LevelMapsToPlus c h 0 → h = 0 := by
  classical
  obtain ⟨m, hm⟩ := (Set.finite_range M).bddAbove
  refine ⟨m + 1, fun k hk => ?_⟩
  have inj : ∀ {j : ℤ}, m ≤ j → ∀ {v : G × Flavour.infinity.levels →₀ R},
      v ∈ Finsupp.supported R R {p | levelDegree M p = j} → plusProjection R G v = 0 → v = 0 := by
    intro j hj v hs h0
    refine Finsupp.ext fun ⟨x, i⟩ => ?_
    by_cases hi : 0 ≤ (i : ℤ)
    · have := DFunLike.congr_fun h0 (x, ⟨(i : ℤ), hi⟩)
      rwa [projection_apply] at this
    · refine (Finsupp.mem_supported' R _).1 hs _ fun (e : levelDegree M _ = j) => hi ?_
      have := hm ⟨x, rfl⟩
      simp only [levelDegree] at e
      omega
  let lift := levelShift R G 0 Flavour.plus.levels Flavour.infinity.levels
  have hlift : ∀ w, plusProjection R G (lift w) = w := fun w => Finsupp.ext fun ⟨x, i⟩ => by
    simp only [lift, projection_apply, levelShift_apply, sub_zero]
    rw [dif_pos i.2]
  have hsupp : ∀ {j : ℤ} {w : G × Flavour.plus.levels →₀ R},
      w ∈ Finsupp.supported R R {p | levelDegree M p = j} →
      lift w ∈ Finsupp.supported R R {p | levelDegree M p = j} := by
    intro j w hs
    refine (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_
    simp only [lift, levelShift_apply, sub_zero]
    split_ifs with h
    · refine (Finsupp.mem_supported' R _).1 hs _ fun (e : levelDegree M _ = j) => hp ?_
      simpa [levelDegree] using e
    · rfl
  have hdiff : ∀ {j : ℤ} {v : G × Flavour.infinity.levels →₀ R},
      v ∈ Finsupp.supported R R {p | levelDegree M p = j} →
      levelDifferential c _ v ∈ Finsupp.supported R R {p | levelDegree M p = j - 1} := by
    intro j v hs
    have e : v.filter (fun p => levelDegree M p = j) = v :=
      Finsupp.filter_eq_self_iff _ _ |>.2 fun p hp => by
        by_contra hne
        exact hp ((Finsupp.mem_supported' R _).1 hs p hne)
    rw [← e, (H.lowersByOne _).map_filter]
    exact filter_mem_supported _ _
  refine ⟨fun g hg => ?_, fun h hh h0 => ?_⟩
  · obtain ⟨w, hw, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) hg
    have hv : levelDifferential c _ (lift w) = 0 :=
      inj (show m ≤ k - 1 by omega) (hdiff (hsupp hs))
        (by rw [projection_differential H, hlift, hw])
    exact ⟨_, cycleClass_mem_piece (H.commute Flavour.infinity) (hsupp hs),
      (mapsToPlus_iff H _ hv _).2 (cycleClass_eq _ (by rw [hlift, sub_self]; exact zero_mem _))⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute Flavour.plus)).1
      ((mapsToPlus_iff H v hv 0).1 h0).symm
    let u' := u.filter fun p => levelDegree M p = k + 1
    refine (cycleClass_eq_zero (H.commute Flavour.infinity)).2 ⟨lift u', sub_eq_zero.1 ?_⟩
    refine inj (show m ≤ k by omega) ?_ ?_
    · refine sub_mem ?_ hs
      have := hdiff (hsupp (filter_mem_supported u (k + 1)))
      rwa [add_sub_cancel_right] at this
    · rw [map_sub, projection_differential H, hlift, (H.lowersByOne _).map_filter, hu,
        add_sub_cancel_right, sub_eq_zero]
      refine Finsupp.filter_eq_self_iff _ _ |>.2 fun ⟨x, i⟩ hp => ?_
      rw [projection_apply] at hp
      by_contra hne
      exact hp ((Finsupp.mem_supported' R _).1 hs _ fun e => hne (by simpa [levelDegree] using e))

/-- A homogeneous class that no scalar kills has one of every degree with the same parity above
it. -/
theorem exists_mem_infinityPiece_add {k : ℤ} {h : (levelHomology c Flavour.infinity.levels)}
    (hh : h ∈ levelInfinityPiece c M k) (hne : ∀ r : R, r ≠ 0 → C r • h ≠ 0) (j : ℕ) :
    ∃ h' ∈ levelInfinityPiece c M (k + 2 * j), ∀ r : R, r ≠ 0 → C r • h' ≠ 0 := by
  induction j with
  | zero => exact ⟨h, by simpa using hh, hne⟩
  | succ j ih =>
    obtain ⟨g, hg, hgne⟩ := ih
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hg
    let T := levelShift R G 1 Flavour.infinity.levels Flavour.infinity.levels
    have hfI := fun x y i (_ : i ∈ Flavour.infinity.levels) =>
      finite_of_finite (c := c) H.finite Flavour.infinity.levels x y i
    have hT : levelDifferential c _ (T v) = 0 := by
      rw [← levelShift_levelDifferential hfI hfI H.eq_zero_of_neg 1
        (fun i _ k _ => Or.inl ⟨fun _ => trivial, fun _ => trivial⟩) v, hv, map_zero]
    have hsupp : T v ∈ Finsupp.supported R R
        {p | levelDegree M p = k + 2 * ((j + 1 : ℕ) : ℤ)} := by
      refine (Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_
      rw [levelShift_apply, dif_pos (show (i : ℤ) - 1 ∈ Flavour.infinity.levels from trivial)]
      refine (Finsupp.mem_supported' R _).1 hs _ fun (e : levelDegree M _ = _) => hp ?_
      simp only [levelDegree, Set.mem_ofPred_eq] at e ⊢
      push_cast
      omega
    refine ⟨_, cycleClass_mem_piece (H.commute Flavour.infinity) (hv := hT) hsupp,
      fun r hr h0 => hgne r hr ?_⟩
    have hUT : lowerLevel R G Flavour.infinity.levels (T v) = v := by
      refine Finsupp.ext fun ⟨x, i⟩ => ?_
      rw [lowerLevel_eq, levelShift_apply,
        dif_pos (show (i : ℤ) - -1 ∈ Flavour.infinity.levels from trivial), levelShift_apply,
        dif_pos (show (i : ℤ) - -1 - 1 ∈ Flavour.infinity.levels from trivial)]
      simp
    have hX : (X : R[X]) • cycleClass (H.commute Flavour.infinity) (T v) hT =
        cycleClass (H.commute Flavour.infinity) v hv := by
      rw [X_smul_cycleClass (H.commute Flavour.infinity)]
      exact cycleClass_eq _ (by rw [hUT, sub_self]; exact zero_mem _)
    refine (congrArg (fun z => C r • z) hX.symm).trans ?_
    refine ((smul_smul _ _ _).trans ((congrArg (fun q : R[X] => q • _) (mul_comm _ _)).trans
      (smul_smul _ _ _).symm)).trans ?_
    exact ((congrArg (fun z => (X : R[X]) • z) h0).trans (smul_zero _))

/-- **The bottom of the tower exists and is unique**, once some class of `HF^∞` is killed by no
scalar. -/
theorem existsUnique_isTowerBottom [_root_.IsDomain R] (a : ℚ)
    (hne : ∃ h : (levelHomology c Flavour.infinity.levels), ∀ r : R, r ≠ 0 → C r • h ≠ 0) :
    ∃! d, IsLevelTowerBottom c M a d := by
  obtain ⟨h₀, h₀ne⟩ := hne
  obtain ⟨k, h, hh, hhne⟩ := exists_mem_piece_forall_C_smul_ne_zero (H.commute Flavour.infinity)
    (H.lowersByOne _) h₀ne
  obtain ⟨k₁, hk₁⟩ := exists_bijective_high H
  obtain ⟨k₀, hk₀⟩ := exists_piece_eq_bot H
  obtain ⟨h', hh', hne'⟩ := exists_mem_infinityPiece_add H hh hhne (k₁ - k).toNat
  set k' := k + 2 * (((k₁ - k).toNat : ℕ) : ℤ)
  have hk' : k₁ ≤ k' := by omega
  obtain ⟨g, hg⟩ := (existsUnique_mapsToPlus H h').exists
  have hgne : ∀ r : R, r ≠ 0 → C r • g ≠ 0 := fun r hr h0 => hne' r hr <| by
    refine (hk₁ k' hk').2 _ (C_smul_mem_piece (H.commute Flavour.infinity) r hh') ?_
    have := mapsToPlus_C_smul H r hg
    rwa [h0] at this
  have hgp : g ∈ levelPlusPiece c M k' := by
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh'
    rw [(mapsToPlus_iff H v hv g).1 hg]
    refine cycleClass_mem_piece (H.commute Flavour.plus)
      ((Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_)
    rw [projection_apply]
    exact (Finsupp.mem_supported' R _).1 hs _ fun e => hp (by simpa [levelDegree] using e)
  let P : ℤ → Prop := fun k => ∃ g : (levelHomology c Flavour.plus.levels), g ∈ levelPlusPiece c M k ∧
    g ∈ levelInfinityImage c ∧ ∀ r : R, r ≠ 0 → C r • g ≠ 0
  have hP : ∃ k, P k := ⟨k', g, hgp, Submodule.subset_span ⟨h', hg⟩, hgne⟩
  have hlow : ∀ k, P k → k₀ ≤ k := fun k ⟨g, hg, _, hg'⟩ => by
    by_contra hlt
    rw [hk₀ k (not_le.1 hlt), AddSubgroup.mem_bot] at hg
    exact hg' 1 one_ne_zero (by rw [hg, smul_zero])
  obtain ⟨b, ⟨gb, hb₁, hb₂, hb₃⟩, hbmin⟩ := Int.exists_least_of_bdd ⟨k₀, hlow⟩ hP
  have hleast : IsLevelTowerBottom c M a (b + a) :=
    ⟨⟨b, gb, hb₁, hb₂, hb₃, rfl⟩, by
      rintro q ⟨j, g, hg₁, hg₂, hg₃, rfl⟩
      have : (b : ℚ) ≤ j := by exact_mod_cast hbmin j ⟨g, hg₁, hg₂, hg₃⟩
      linarith⟩
  exact ⟨_, hleast, fun d hd => IsLeast.unique hd hleast⟩

omit H [Finite G] in
/-- A copy of the Laurent polynomials has a class that no scalar kills. -/
theorem exists_forall_C_smul_ne_zero [Nontrivial R]
    (e : (levelHomology c Flavour.infinity.levels) ≃ₗ[R[X]] R[T;T⁻¹]) :
    ∃ h : (levelHomology c Flavour.infinity.levels), ∀ r : R, r ≠ 0 → C r • h ≠ 0 := by
  refine ⟨e.symm 1, fun r hr h0 => hr ?_⟩
  have h1 := congrArg e h0
  rw [map_smul, e.apply_symm_apply, map_zero, Algebra.smul_def, mul_one] at h1
  exact C_eq_zero.1 (Polynomial.toLaurent_injective (h1.trans (map_zero _).symm))

end GradedTower

end FloerAnalysis

end
