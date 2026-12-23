/-
Comparisons of graded complexes with levels that have a degree, up to each multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Truncated
import Canon.Lemmas.HeegaardFloer.GradedTower
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology

/-!
# Equivalences up to a multiplicity that have a degree

Let generators carry degrees `M x`, the pair `[x, i]` having degree `M x + 2 i`.  Coefficients
`f x y n`, which carry `[x, i]` to `[y, i - n]`, have degree `k` when `M' y - 2 n = M x + k`
wherever they are non-zero.  Degrees add in composites and a bijection of generators that shifts
the degrees by `k` has degree `k`.  When equivalences up to every multiplicity have degrees, one
degree occurs for all multiplicities, as only finitely many differences `M' y - M x` exist; the
part of this degree of a lift to all multiplicities is then a chain map, so the homologies of `+`
are isomorphic as relatively graded modules.  This gives the grading in the invariance theorem of
Ozsváth and Szabó, where all comparison maps preserve the relative grading.

## Main definitions

* `FloerAnalysis.FlavourLevels.HasLevelShift M M' k f`: the coefficients have degree `k`.
* `FloerAnalysis.FlavourLevels.AreGradedEquivalentUpTo N c M c' M'`: equivalences up to `N` with
  degrees, in both directions.

## Main results

* `FloerAnalysis.FlavourLevels.AreGradedEquivalentUpTo.trans`: transitivity.
* `FloerAnalysis.FlavourLevels.AreGradedEquivalentUpTo.of_eq`: bijections of generators.
* `FloerAnalysis.FlavourLevels.hasRelativelyGradedEquiv_plus`: the graded modules of `+`.
-/

open HeegaardFloer Set
open scoped Polynomial

noncomputable section

namespace FloerAnalysis.FlavourLevels

variable {G G' G'' : Type*} {R : Type*} [CommRing R]

/-- The coefficients `f` have degree `k`: a non-zero one from `[x, i]` to `[y, i - n]` raises the
degree `M x + 2 i` by `k`. -/
def HasLevelShift (M : G → ℤ) (M' : G' → ℤ) (k : ℤ) (f : G → G' → ℤ → R) : Prop :=
  ∀ x y n, f x y n ≠ 0 → M' y - 2 * n = M x + k

/-- Degrees add in composites. -/
theorem HasLevelShift.convolve {M : G → ℤ} {M' : G' → ℤ} {M'' : G'' → ℤ} {k l : ℤ}
    {f : G → G' → ℤ → R} {g : G' → G'' → ℤ → R} (hf : HasLevelShift M M' k f)
    (hg : HasLevelShift M' M'' l g) :
    HasLevelShift M M'' (k + l) (FlavourLevels.convolve f g) := by
  intro x z n hne
  rw [FlavourLevels.convolve] at hne
  obtain ⟨y, hy⟩ : ∃ y, ∑ j ∈ Finset.Icc 0 n, f x y j * g y z (n - j) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (finsum_eq_zero_of_forall_eq_zero hall)
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have := hf x y j (left_ne_zero_of_mul hj)
  have := hg y z (n - j) (right_ne_zero_of_mul hj)
  omega

/-- Equivalences up to `N` with degrees, in both directions. -/
def AreGradedEquivalentUpTo (N : ℕ) (c : G → G → ℤ → R) (M : G → ℤ) (c' : G' → G' → ℤ → R)
    (M' : G' → ℤ) : Prop :=
  (∃ (k : ℤ) (f : G → G' → ℤ → R), IsEquivUpTo N c c' f ∧ HasLevelShift M M' k f) ∧
    ∃ (k : ℤ) (g : G' → G → ℤ → R), IsEquivUpTo N c' c g ∧ HasLevelShift M' M k g

variable {N : ℕ} {c : G → G → ℤ → R} {c' : G' → G' → ℤ → R} {c'' : G'' → G'' → ℤ → R}
  {M : G → ℤ} {M' : G' → ℤ} {M'' : G'' → ℤ}

/-- The relation is symmetric. -/
theorem AreGradedEquivalentUpTo.symm (h : AreGradedEquivalentUpTo N c M c' M') :
    AreGradedEquivalentUpTo N c' M' c M :=
  And.symm h

/-- The relation is transitive. -/
theorem AreGradedEquivalentUpTo.trans [Finite G] [Finite G'] [Finite G'']
    (h : AreGradedEquivalentUpTo N c M c' M') (h' : AreGradedEquivalentUpTo N c' M' c'' M'')
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hc'' : ∀ x y n, n < 0 → c'' x y n = 0) : AreGradedEquivalentUpTo N c M c'' M'' := by
  obtain ⟨⟨k, f, hf, hk⟩, l, g, hg, hl⟩ := h
  obtain ⟨⟨k', f', hf', hk'⟩, l', g', hg', hl'⟩ := h'
  exact ⟨⟨_, _, hf.comp hf' hc hc' hc'', hk.convolve hk'⟩,
    _, _, hg'.comp hg hc'' hc' hc, hl'.convolve hl⟩

/-- A bijection of generators that shifts the degrees has a degree. -/
theorem hasLevelShift_mapCoeff (e : G → G') {k : ℤ} (he : ∀ x, M' (e x) = M x + k) :
    HasLevelShift M M' k (mapCoeff R e) := by
  intro x y n hne
  rw [mapCoeff] at hne
  split_ifs at hne with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [he]
    omega
  · exact absurd rfl hne

/-- **Counts that agree up to `N`** under a bijection of generators that shifts the degrees. -/
theorem AreGradedEquivalentUpTo.of_eq [Finite G] [Finite G'] (e : G ≃ G')
    (h : ∀ x y (n : ℤ), 0 ≤ n → n ≤ N → c' (e x) (e y) n = c x y n) {k : ℤ}
    (he : ∀ x, M' (e x) = M x + k) : AreGradedEquivalentUpTo N c M c' M' :=
  ⟨⟨k, _, isEquivUpTo_mapCoeff e h, hasLevelShift_mapCoeff e he⟩, -k, _,
    isEquivUpTo_mapCoeff e.symm fun x y n h0 hn => by
      rw [← h (e.symm x) (e.symm y) n h0 hn, e.apply_symm_apply, e.apply_symm_apply],
    hasLevelShift_mapCoeff e.symm fun x => by
      have := he (e.symm x)
      rw [e.apply_symm_apply] at this
      omega⟩

/-- Equivalences restrict to smaller multiplicities. -/
theorem IsEquivUpTo.mono {N' : ℕ} {f : G → G' → ℤ → R} (h : IsEquivUpTo N c c' f) (hN : N' ≤ N) :
    IsEquivUpTo N' c c' f :=
  ⟨h.eq_zero_of_neg, fun x y n hn => h.comm x y n (hn.trans (by exact_mod_cast hN)),
    h.isHatBijective⟩

/-- An equivalence of a degree that has no coefficient of multiplicity zero may be replaced by
zero, which has every degree. -/
theorem IsEquivUpTo.exists_shift_mem [Finite G] [Finite G'] {f : G → G' → ℤ → R}
    (h : IsEquivUpTo N c c' f) {k : ℤ} (hk : HasLevelShift M M' k f) :
    ∃ e ∈ insert 0 (range fun p : G × G' => M' p.2 - M p.1),
      ∃ g, IsEquivUpTo N c c' g ∧ HasLevelShift M M' e g := by
  by_cases h0 : ∃ x y, f x y 0 ≠ 0
  · obtain ⟨x, y, hxy⟩ := h0
    exact ⟨k, Or.inr ⟨(x, y), by have := hk x y 0 hxy; simp only; omega⟩, f, h, hk⟩
  · push Not at h0
    refine ⟨0, Or.inl rfl, fun _ _ _ => 0, ⟨fun _ _ _ _ => rfl, fun x y n _ => by
      simp [FlavourLevels.convolve], ?_⟩, fun _ _ _ hne => absurd rfl hne⟩
    have hz : levelMap (fun (_ : G) (_ : G') (_ : ℤ) => (0 : R)) Flavour.hat.levels =
        levelMap f Flavour.hat.levels :=
      levelMap_hat_congr fun x y => (h0 x y).symm
    simp only [IsHatBijective, hz]
    exact h.isHatBijective

/-- **One degree for every multiplicity.** -/
theorem exists_shift_forall [Finite G] [Finite G']
    (h : ∀ N, ∃ (k : ℤ) (f : G → G' → ℤ → R), IsEquivUpTo N c c' f ∧ HasLevelShift M M' k f) :
    ∃ k : ℤ, ∀ N, ∃ f : G → G' → ℤ → R, IsEquivUpTo N c c' f ∧ HasLevelShift M M' k f := by
  classical
  let S : Set ℤ := insert 0 (range fun p : G × G' => M' p.2 - M p.1)
  have hS : S.Finite := (Set.finite_range _).insert 0
  have hmem : ∀ N, ∃ e ∈ S, ∃ g, IsEquivUpTo N c c' g ∧ HasLevelShift M M' e g := fun N => by
    obtain ⟨k, f, hf, hk⟩ := h N
    exact hf.exists_shift_mem hk
  choose e heS g hg hge using hmem
  have := hS.to_subtype
  obtain ⟨⟨k, _⟩, hk⟩ :=
    Finite.exists_infinite_fiber fun N : ℕ => (⟨e N, heS N⟩ : S)
  refine ⟨k, fun N => ?_⟩
  obtain ⟨N', hN', hle⟩ := (Set.infinite_coe_iff.1 hk).exists_gt N
  obtain rfl : e N' = k := congrArg Subtype.val hN'
  exact ⟨g N', (hg N').mono hle.le, hge N'⟩

/-- The part of degree `k` of coefficients. -/
def shiftPart (M : G → ℤ) (M' : G' → ℤ) (k : ℤ) (f : G → G' → ℤ → R) (x : G) (y : G')
    (n : ℤ) : R :=
  if M' y - 2 * n = M x + k then f x y n else 0

/-- The part of one degree before homogeneous coefficients. -/
theorem convolve_shiftPart_left {g : G → G' → ℤ → R} {d : G' → G'' → ℤ → R} {l : ℤ}
    (hd : HasLevelShift M' M'' l d) (k : ℤ) :
    FlavourLevels.convolve (shiftPart M M' k g) d =
      shiftPart M M'' (k + l) (FlavourLevels.convolve g d) := by
  funext x z n
  rw [shiftPart]
  split_ifs with h
  · refine finsum_congr fun y => Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : d y z (n - j) = 0
    · rw [hz, mul_zero, mul_zero]
    · rw [shiftPart, if_pos (by have := hd y z (n - j) hz; omega)]
  · refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun j _ => ?_
    by_cases hz : d y z (n - j) = 0
    · rw [hz, mul_zero]
    · rw [shiftPart, if_neg (by have := hd y z (n - j) hz; omega), zero_mul]

/-- The part of one degree after homogeneous coefficients. -/
theorem convolve_shiftPart_right {d : G → G' → ℤ → R} {g : G' → G'' → ℤ → R} {l : ℤ}
    (hd : HasLevelShift M M' l d) (k : ℤ) :
    FlavourLevels.convolve d (shiftPart M' M'' k g) =
      shiftPart M M'' (l + k) (FlavourLevels.convolve d g) := by
  funext x z n
  rw [shiftPart]
  split_ifs with h
  · refine finsum_congr fun y => Finset.sum_congr rfl fun j _ => ?_
    by_cases hz : d x y j = 0
    · rw [hz, zero_mul, zero_mul]
    · rw [shiftPart, if_pos (by have := hd x y j hz; omega)]
  · refine finsum_eq_zero_of_forall_eq_zero fun y => Finset.sum_eq_zero fun j _ => ?_
    by_cases hz : d x y j = 0
    · rw [hz, zero_mul]
    · rw [shiftPart, if_neg (by have := hd x y j hz; omega), mul_zero]

/-- Graded counts have degree `-1`. -/
theorem _root_.FloerAnalysis.GradedTower.IsGradedBy.hasLevelShift {c : G → G → ℤ → R}
    (H : GradedTower.IsGradedBy c M) : HasLevelShift M M (-1) c := fun x y n hne => by
  have := H.degree_eq x y n hne
  omega

/-- **A lift of one degree**: equivalences of degree `k` up to every multiplicity give a chain map
of degree `k` of all multiplicities that is bijective on hat homology. -/
theorem exists_map_of_forall_shift [IsNoetherianRing R] [Finite G] [Finite G']
    (H : GradedTower.IsGradedBy c M) (H' : GradedTower.IsGradedBy c' M') {k : ℤ}
    (h : ∀ N, ∃ f : G → G' → ℤ → R, IsEquivUpTo N c c' f ∧ HasLevelShift M M' k f) :
    ∃ f, (∀ x y n, n < 0 → f x y n = 0) ∧ FlavourLevels.convolve f c' = FlavourLevels.convolve c f ∧
      IsHatBijective c c' f ∧ HasLevelShift M M' k f := by
  obtain ⟨n₀, hn₀⟩ := exists_forall_exists_convolve_eq c c'
  obtain ⟨f, hf, hk⟩ := h n₀
  obtain ⟨g, hg, hg0, hconv⟩ := hn₀ f hf.comm
  refine ⟨shiftPart M M' k g, fun x y n hn => by rw [shiftPart, hg x y n hn, ite_self], ?_, ?_,
    fun x y n hne => by by_contra hd; exact hne (if_neg hd)⟩
  · rw [convolve_shiftPart_left H'.hasLevelShift, convolve_shiftPart_right H.hasLevelShift,
      hconv, add_comm]
  · have e : ∀ x y, shiftPart M M' k g x y 0 = f x y 0 := fun x y => by
      rw [shiftPart, hg0]
      split_ifs with hd
      · rfl
      · by_contra hne
        exact hd (hk x y 0 (Ne.symm hne))
    simp only [IsHatBijective, levelMap_hat_congr e]
    exact hf.isHatBijective

/-- **Isomorphic relatively graded `HF⁺`** from equivalences with degrees up to every
multiplicity. -/
theorem hasRelativelyGradedEquiv_plus [Finite G] [Finite G'] {c : G → G → ℤ → ZMod 2}
    {c' : G' → G' → ℤ → ZMod 2} (H : GradedTower.IsGradedBy c M)
    (H' : GradedTower.IsGradedBy c' M')
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (h : ∀ N, AreGradedEquivalentUpTo N c M c' M') :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (homologyPiece (lowerLevel (ZMod 2) G Flavour.plus.levels)
        (levelMap c Flavour.plus.levels) (levelDegree M))
      (homologyPiece (lowerLevel (ZMod 2) G' Flavour.plus.levels)
        (levelMap c' Flavour.plus.levels) (levelDegree M')) := by
  obtain ⟨k, hk⟩ := exists_shift_forall fun N => (h N).1
  obtain ⟨f, hneg, hconv, hbij, hdeg⟩ := exists_map_of_forall_shift H H' hk
  have hc := H.eq_zero_of_neg
  have hc' := H'.eq_zero_of_neg
  obtain ⟨-, hcP⟩ := isSummable_hat_plus hc
  obtain ⟨-, hfP⟩ := isSummable_hat_plus hneg
  have hchain : ∀ v, levelMap c' Flavour.plus.levels (levelMap f Flavour.plus.levels v) =
      levelMap f Flavour.plus.levels (levelMap c Flavour.plus.levels v) := fun v => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, (levelMap_comp_hat_plus hneg hc').2,
      (levelMap_comp_hat_plus hc hneg).2, hconv]
  obtain ⟨hi, hs⟩ := quasiIso_of_hat (show BddBelow Flavour.plus.levels from bddBelow_Ici)
    hc hc' hneg hsq hsq' hchain
    (levelMap_hat_comp_eq hneg hc' hc hneg hchain) hbij.1 hbij.2
  refine KnotFloer.SurgeryFormula.hasRelativelyGradedEquiv_of_quasiIso (c := k)
    (H.commute Flavour.plus) (H'.commute Flavour.plus) ?_ ?_ (levelMap f Flavour.plus.levels)
    (fun v => (hchain v).symm)
    (fun v => (lowerLevel_levelMap _ hfP hneg v).symm) ?_ hi hs
  · intro p q hq
    have := GradedTower.IsGradedBy.lowersByOne H _ p q (Finsupp.mem_support_iff.1 hq)
    omega
  · intro p q hq
    have := GradedTower.IsGradedBy.lowersByOne H' _ p q (Finsupp.mem_support_iff.1 hq)
    omega
  · intro p q hq
    obtain ⟨x, i⟩ := p
    obtain ⟨y, j⟩ := q
    rw [Finsupp.mem_support_iff, levelMap_single_apply hfP, one_mul] at hq
    have := hdeg x y _ hq
    simp only [levelDegree]
    omega

end FloerAnalysis.FlavourLevels
