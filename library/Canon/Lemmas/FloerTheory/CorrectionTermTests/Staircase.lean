/-
Lemmas only: bottoms of towers with counted arrows, and their change of sign under transposition.
-/
import Canon.HeegaardFloer.CorrectionTerm
import Canon.Lemmas.HeegaardFloer.TowerDuality
import Mathlib.Algebra.Field.ZMod

/-!
# The staircase and its transpose

Reversing the orientation of a manifold transposes the counts and negates the degrees.  On three
generators the staircase `x → y ← z`, its second arrow of multiplicity one at the basepoint, has
the bottom `-1`; its transpose has the bottom `1`.  With the first arrow counted twice over the
integers the transpose has a non-zero class of finite order in the image of `π` in degree `-1`,
below its bottom.

## Main results

* `FloerTheory.CorrectionTermTests.isTowerBottomModTwo_transpose`: transposition gives `-d`.
* `FloerTheory.CorrectionTermTests.isTowerBottomModTwo_staircase`: the bottom `-1`.
* `FloerTheory.CorrectionTermTests.isTowerBottomModTwo_staircase_transpose`: the bottom `1`.
* `FloerTheory.CorrectionTermTests.isLevelTowerBottom_doubled_staircase`: `1` over the integers.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerTheory.CorrectionTermTests

/-- **Transposed counts and negated degrees negate the bottom** over the field with two
elements, where the infinity complex has one tower. -/
theorem isTowerBottomModTwo_transpose {G : Type*} [Finite G] {c : G → G → ℤ → ZMod 2}
    {M : G → ℤ} {a d : ℚ} (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]] (ZMod 2)[T;T⁻¹])
    (hd : IsTowerBottomModTwo c M a d) :
    IsTowerBottomModTwo (fun x y => c y x) (fun x => -M x) (-a) (-d) :=
  isLevelTowerBottom_transpose (K := ZMod 2) H hsq e hd

variable {R : Type*} [CommRing R]

/-- The staircase: `[0, i] ↦ m [1, i]` and `[2, i] ↦ [1, i - 1]`. -/
def staircase (m : R) : Fin 3 → Fin 3 → ℤ → R := fun u w n =>
  if u = 0 ∧ w = 1 ∧ n = 0 then m else if u = 2 ∧ w = 1 ∧ n = 1 then 1 else 0

/-- The staircase lowers by one the degrees `1, 0, -1` of its generators. -/
theorem isGradedBy_staircase (m : R) : IsGradedBy (staircase m) ![1, 0, -1] where
  eq_zero_of_neg u w n hn := by
    simp only [staircase]
    split_ifs with h h' <;> first | rfl | omega
  degree_eq u w n hne := by
    simp only [staircase] at hne
    split_ifs at hne with h h'
    · obtain ⟨rfl, rfl, rfl⟩ := h
      simp
    · obtain ⟨rfl, rfl, rfl⟩ := h'
      simp
    · exact absurd rfl hne

/-- The transposed staircase lowers by one the negated degrees. -/
theorem isGradedBy_staircase_transpose (m : R) :
    IsGradedBy (fun x y => staircase m y x) ![-1, 0, 1] := by
  have h := (isGradedBy_staircase m).transpose
  have e : (fun x => -(![1, 0, -1] : Fin 3 → ℤ) x) = ![-1, 0, 1] :=
    funext fun x => by fin_cases x <;> simp
  rwa [e] at h

/-- A sum with one term. -/
theorem finsum_ite_single (m : R) (a : ℤ) : (∑ᶠ n : ℤ, if n = a then m else 0) = m := by
  rw [finsum_eq_single _ a fun n hn => if_neg hn, if_pos rfl]

/-- The folded differential of the staircase. -/
theorem foldedDifferential_staircase (m : R) (w : Fin 3 →₀ R) :
    foldedDifferential (staircase m) w = Finsupp.single 1 (m * w 0 + w 2) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' =>
    rw [map_add, hv, hv', ← Finsupp.single_add]
    simp only [Finsupp.add_apply]
    ring_nf
  | single x r =>
    ext y
    rw [foldedDifferential_single_apply]
    fin_cases x <;> fin_cases y <;> simp [staircase, finsum_ite_single, mul_comm]

/-- The folded differential of the transposed staircase. -/
theorem foldedDifferential_staircase_transpose (m : R) (w : Fin 3 →₀ R) :
    foldedDifferential (fun x y => staircase m y x) w =
      Finsupp.single 0 (m * w 1) + Finsupp.single 2 (w 1) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' =>
    rw [map_add, hv, hv', Finsupp.add_apply, mul_add, Finsupp.single_add, Finsupp.single_add]
    abel
  | single x r =>
    ext y
    rw [foldedDifferential_single_apply]
    fin_cases x <;> fin_cases y <;> simp [staircase, finsum_ite_single, mul_comm]

/-- **Value `-1`**: the staircase over a field. -/
theorem isLevelTowerBottom_staircase {K : Type*} [Field K] {m : K} (hm : m ≠ 0) (d : ℚ) :
    IsLevelTowerBottom (staircase m) ![1, 0, -1] 0 d ↔ d = -1 := by
  have h : IsLevelTowerBottom (staircase m) ![1, 0, -1] 0 (-1) := by
    refine (isLevelTowerBottom_iff (isGradedBy_staircase m) 0 (-1)).2 ⟨⟨-1, ⟨Finsupp.single 0 1 +
      Finsupp.single 2 (-m), ?_, fun hmem => ?_⟩, by norm_num⟩, ?_⟩
    · rw [foldedDifferential_staircase]
      simp
    · obtain ⟨v, hv, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 hmem
      have h2 := DFunLike.congr_fun e 2
      rw [foldedDifferential_staircase, Finsupp.add_apply,
        (Finsupp.mem_supported' _ _).1 hv 2 (fun h => h (by simp))] at h2
      exact hm (by simpa using h2)
    · rintro q ⟨k, ⟨w, hw, hn⟩, rfl⟩
      by_contra hlt
      have hk : k < -1 := by
        by_contra hk
        exact hlt (by have : ((-1 : ℤ) : ℚ) ≤ k := by exact_mod_cast not_lt.1 hk
                      push_cast at this
                      linarith)
      refine hn (Submodule.mem_sup_left ((Finsupp.mem_supported' _ _).2 fun x hx => ?_))
      exact absurd (show x ∉ {x : Fin 3 | (2 : ℤ) ∣ k - ![1, 0, -1] x ∧ ![1, 0, -1] x ≤ k} from
        fun hx' => by
          have := hx'.2
          fin_cases x <;> simp at this <;> omega) hx
  exact ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩

/-- **Value `1`**: the transposed staircase over a field, the negative. -/
theorem isLevelTowerBottom_staircase_transpose {K : Type*} [Field K] {m : K} (hm : m ≠ 0)
    (d : ℚ) :
    IsLevelTowerBottom (fun x y => staircase m y x) ![-1, 0, 1] 0 d ↔ d = 1 := by
  have h : IsLevelTowerBottom (fun x y => staircase m y x) ![-1, 0, 1] 0 1 := by
    refine (isLevelTowerBottom_iff (isGradedBy_staircase_transpose m) 0 1).2
      ⟨⟨1, ⟨Finsupp.single 2 1, ?_, fun hmem => ?_⟩, by norm_num⟩, ?_⟩
    · rw [foldedDifferential_staircase_transpose]
      simp
    · obtain ⟨v, hv, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 hmem
      have h0 := DFunLike.congr_fun e 0
      have h2 := DFunLike.congr_fun e 2
      rw [foldedDifferential_staircase_transpose, Finsupp.add_apply,
        (Finsupp.mem_supported' _ _).1 hv 0 (fun h => h (by simp))] at h0
      rw [foldedDifferential_staircase_transpose, Finsupp.add_apply,
        (Finsupp.mem_supported' _ _).1 hv 2 (fun h => h (by simp))] at h2
      simp at h0 h2
      exact hm (by simp_all)
    · rintro q ⟨k, ⟨w, hw, hn⟩, rfl⟩
      by_contra hlt
      have hk : k < 1 := by
        by_contra hk
        exact hlt (by have : ((1 : ℤ) : ℚ) ≤ k := by exact_mod_cast not_lt.1 hk
                      push_cast at this
                      linarith)
      have hw1 : w 1 = 0 := by
        have := DFunLike.congr_fun hw 2
        simpa [foldedDifferential_staircase_transpose] using this
      refine hn (Submodule.mem_sup.2 ⟨w - (Finsupp.single 0 (w 0) + Finsupp.single 2 (w 0 / m)),
        (Finsupp.mem_supported' _ _).2 fun x hx => ?_, _,
        ⟨Finsupp.single 1 (w 0 / m), rfl⟩, ?_⟩)
      · have := (not_not.1 hx).2
        fin_cases x
        · simp
        · simpa using hw1
        · simp at this
          omega
      · rw [foldedDifferential_staircase_transpose]
        simp [mul_div_cancel₀ _ hm]
  exact ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩

/-- The staircase over the field with two elements has the bottom `-1`. -/
theorem isTowerBottomModTwo_staircase (d : ℚ) :
    IsTowerBottomModTwo (staircase (1 : ZMod 2)) ![1, 0, -1] 0 d ↔ d = -1 :=
  isLevelTowerBottom_staircase (K := ZMod 2) one_ne_zero d

/-- Transposed, it has the bottom `1`. -/
theorem isTowerBottomModTwo_staircase_transpose (d : ℚ) :
    IsTowerBottomModTwo (fun x y => staircase (1 : ZMod 2) y x) ![-1, 0, 1] 0 d ↔ d = 1 :=
  isLevelTowerBottom_staircase_transpose (K := ZMod 2) one_ne_zero d

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite {G : Type*} {c : G → G → ℤ → R}
    (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply {G : Type*} {L : Set ℤ}
    {c : G → G → ℤ → R} [Finite G]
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

open Classical in
/-- A coordinate of the differential of the transposed staircase. -/
theorem levelDifferential_staircase_transpose (m : R) (L : Set ℤ) (v : Fin 3 × L →₀ R)
    (w : Fin 3) (k : L) :
    levelDifferential (fun x y => staircase m y x) L v (w, k) =
      if w = 0 then m * v (1, k)
      else if h : w = 2 ∧ (k : ℤ) + 1 ∈ L then v (1, ⟨(k : ℤ) + 1, h.2⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, Finsupp.add_apply, ha, hb]
    split_ifs <;> simp [mul_add]
  | single p r =>
    obtain ⟨u, i⟩ := p
    rw [levelDifferential_single_apply fun a b i _ =>
      finite_of_finite (isGradedBy_staircase_transpose m).finite L a b i]
    fin_cases w <;> fin_cases u <;>
      simp [staircase, Finsupp.single_apply, Subtype.ext_iff, mul_comm]
    · simp only [sub_eq_zero]
    · by_cases hk : (k : ℤ) + 1 ∈ L
      · rw [if_pos hk]
        exact if_congr sub_eq_iff_eq_add' rfl rfl
      · rw [if_neg hk, if_neg]
        exact fun e => hk (by rw [← sub_eq_iff_eq_add'.1 e]; exact i.2)

/-- **Over the integers**: with the arrow to the lowest generator counted twice the class in
degree `-1` is not zero and in the image of `π`, but twice it is zero; the bottom is `1`. -/
theorem isLevelTowerBottom_doubled_staircase (d : ℚ) :
    IsLevelTowerBottom (fun x y => staircase (2 : ℤ) y x) ![-1, 0, 1] 0 d ↔ d = 1 := by
  classical
  have H := isGradedBy_staircase_transpose (2 : ℤ)
  let i₀ : Flavour.plus.levels := ⟨0, le_refl (0 : ℤ)⟩
  let j₀ : Flavour.infinity.levels := ⟨0, trivial⟩
  have hcyc : ∀ (L : Set ℤ) (i : L),
      levelDifferential (fun x y => staircase (2 : ℤ) y x) L (Finsupp.single (2, i) 1) = 0 :=
    fun L i => Finsupp.ext fun ⟨w, k⟩ => by
      rw [levelDifferential_staircase_transpose]
      split_ifs <;> simp
  have hproj : plusProjection ℤ (Fin 3) (Finsupp.single (2, j₀) 1) = Finsupp.single (2, i₀) 1 :=
    Finsupp.ext fun ⟨w, k⟩ => by
      rw [projection_apply, Finsupp.single_apply, Finsupp.single_apply]
      exact if_congr (by simp [j₀, i₀, Prod.ext_iff, Subtype.ext_iff]) rfl rfl
  have h : IsLevelTowerBottom (fun x y => staircase (2 : ℤ) y x) ![-1, 0, 1] 0 1 := by
    refine ⟨⟨1, cycleClass (H.commute Flavour.plus) _ (hcyc _ i₀),
      cycleClass_mem_piece (H.commute Flavour.plus) (Finsupp.single_mem_supported ℤ 1
        (show levelDegree _ _ = (1 : ℤ) by simp [levelDegree, i₀])), ?_, fun r hr h0 => hr ?_,
      by norm_num⟩, ?_⟩
    · refine (mem_infinityImage_iff H _).2 ⟨cycleClass (H.commute Flavour.infinity) _ (hcyc _ j₀),
        (mapsToPlus_iff H _ _ _).2 ?_⟩
      exact cycleClass_eq _ ⟨0, by simp [hproj]⟩
    · obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute Flavour.plus)).1
        ((C_smul_cycleClass (H.commute Flavour.plus) r _ (hcyc _ i₀)).symm.trans h0)
      let i₁ : Flavour.plus.levels := ⟨1, show (0 : ℤ) ≤ 1 by norm_num⟩
      have h1 := DFunLike.congr_fun hu (0, i₁)
      have h2 := DFunLike.congr_fun hu (2, i₀)
      rw [levelDifferential_staircase_transpose] at h1 h2
      have hu1 : u (1, i₁) = 0 := by simpa [i₀, i₁] using h1
      rw [if_neg (by decide), dif_pos ⟨rfl, show (0 : ℤ) ≤ 0 + 1 by norm_num⟩] at h2
      simp [i₀, i₁] at h2 hu1
      rw [hu1] at h2
      exact h2.symm
    · rintro q ⟨k, g, hg, -, hne, rfl⟩
      by_contra hlt
      have hk : k ≤ 0 := by
        by_contra hk
        exact hlt (by
          have : ((1 : ℤ) : ℚ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          push_cast at this
          linarith)
      obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.plus) hg
      have hzero : ∀ (w : Fin 3) (i : Flavour.plus.levels),
          ![-1, 0, 1] w + 2 * (i : ℤ) ≠ k → v (w, i) = 0 := fun w i e =>
        (Finsupp.mem_supported' ℤ v).1 hs _ fun e' => e (by simpa [levelDegree] using e')
      have h1 : ∀ i : Flavour.plus.levels, v (1, i) = 0 := fun i => by
        simpa [levelDifferential_staircase_transpose] using DFunLike.congr_fun hv (0, i)
      refine hne 2 two_ne_zero ((C_smul_cycleClass (H.commute Flavour.plus) 2 v hv).trans
        ((cycleClass_eq_zero (H.commute Flavour.plus)).2
          ⟨Finsupp.single (1, i₀) (v (0, i₀)), Finsupp.ext fun ⟨w, i⟩ => ?_⟩))
      rw [levelDifferential_staircase_transpose, Finsupp.smul_apply, smul_eq_mul]
      have hi : (0 : ℤ) ≤ i := i.2
      obtain rfl | rfl | rfl : w = 0 ∨ w = 1 ∨ w = 2 := by fin_cases w <;> simp
      · by_cases e : i = i₀
        · subst e
          simp
        · have : (i : ℤ) ≠ 0 := fun e' => e (Subtype.ext e')
          rw [hzero 0 i (by simp; omega)]
          simp [Ne.symm e]
      · simp [h1]
      · rw [hzero 2 i (by simp; omega)]
        simp [Finsupp.single_apply, i₀, Subtype.ext_iff]
        intros
        omega
  exact ⟨fun hd => hd.unique h, fun hd => hd ▸ h⟩

end FloerTheory.CorrectionTermTests

end
