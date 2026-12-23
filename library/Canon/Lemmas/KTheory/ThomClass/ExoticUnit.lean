/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.ThomClass.KOrientedBundle.Product
import Canon.Lemmas.KTheory.ThomClass.PointClasses
import Canon.Lemmas.FurtherProofs.PushForward.RepAction
import Canon.Lemmas.FurtherProofs.PushForward.ThomGenerator
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A free generator that is not a Thom class

Let `χ` be the standard character of the group of the fifth roots of unity.  The element
`χ + χ⁻¹ - 1` of the representation ring has the inverse `χ² + χ⁻² - 1`, so it freely generates the
equivariant classes over a point.  Its value at `z ≠ 1` has not absolute value one, so it is not the
Thom class of spinors of the zero representation.

## Main results

* `KTheory.isFreeGenerator_of_characterAt_mul_eq_one`: free generators over a point.
* `KTheory.SpinorModule.norm_characterAt_thomClass`: the characters of Thom classes over a point.
* `KTheory.exists_isFreeGenerator_not_isThomClass`: the class that is no Thom class.
-/

noncomputable section

namespace KTheory

open CompactOperatorBundle

/-- For a fifth root of unity `z ≠ 1` the number `z + z⁻¹ - 1` has not absolute value one. -/
theorem norm_add_pow_four_sub_one_ne {z : ℂ} (h : z ^ 5 = 1) (hz : z ≠ 1) :
    ‖z + z ^ 4 - 1‖ ≠ 1 := fun hn => by
  have hc : (starRingEnd ℂ) z = z ^ 4 := by
    have h1 : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h (by norm_num)
    have h2 : z * (starRingEnd ℂ) z = 1 := by rw [Complex.mul_conj', h1]; simp
    linear_combination z ^ 4 * h2 - (starRingEnd ℂ) z * h
  have hs : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    refine (mul_eq_zero.1 (?_ : (z - 1) * _ = 0)).resolve_left (sub_ne_zero.2 hz)
    linear_combination h
  have hw : (z + z ^ 4 - 1) * (z + z ^ 4 - 1) = 1 := by
    have h1 : (starRingEnd ℂ) (z + z ^ 4 - 1) = z + z ^ 4 - 1 := by
      rw [map_sub, map_add, map_pow, hc, map_one]
      linear_combination (z ^ 11 + z ^ 6 + z) * h
    have h2 := Complex.mul_conj' (z + z ^ 4 - 1)
    rwa [h1, hn, Complex.ofReal_one, one_pow] at h2
  have ht : 3 * (z + z ^ 4) = 1 := by
    linear_combination -hw + (z ^ 3 + 2) * h + hs
  have h9 : (9 : ℂ) * ((z + z ^ 4) ^ 2 + (z + z ^ 4) - 1) = 0 := by
    linear_combination 9 * (z ^ 3 + 2) * h + 9 * hs
  have : (5 : ℂ) = 0 := by
    linear_combination (3 * (z + z ^ 4) + 4) * ht - h9
  norm_num at this

/-- For a fifth root of unity `z` the number `z + z⁻¹ - 1` has the inverse `z² + z⁻² - 1`. -/
theorem add_pow_four_sub_one_mul {R : Type*} [CommRing R] {z : R} (h : z ^ 5 = 1) :
    (z + z ^ 4 - 1) * (z ^ 2 + (z ^ 2) ^ 4 - 1) = 1 := by
  linear_combination (z ^ 7 + z ^ 4 - z ^ 3 + z ^ 2 + z) * h

/-- Over the zero representation the characters of a Thom class have absolute value one. -/
theorem SpinorModule.norm_characterAt_thomClass {G V : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    [Subsingleton V] {q : V → ℝ} (S : SpinorModule G V q) {g : G}
    {s : (trivialProjectiveRep G ℂ).Frames V} (hs : g • s = s) :
    ‖characterAt hs S.thomClass‖ = 1 := by
  have hm : 2 ^ S.m = 1 := by
    have h := S.finrank_eq
    rw [Module.finrank_zero_of_subsingleton] at h
    rw [show S.m = 0 by omega, pow_zero]
  let i₀ : Fin (2 ^ S.m) := ⟨0, Nat.two_pow_pos _⟩
  have hi : ∀ i, i = i₀ := fun i => Fin.ext (Nat.lt_one_iff.1 (i.2.trans_eq hm))
  have hr : ‖S.rep g i₀ i₀‖ = 1 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 (S.rep_mem_unitary g)) i₀) i₀
    rw [Matrix.mul_apply, Fintype.sum_eq_single i₀ fun i h => absurd (hi i) h, Matrix.star_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj'] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
  rw [S.characterAt_thomClass (Subsingleton.elim _ _) hs,
    Fintype.sum_eq_single i₀ fun i h => absurd (hi i) h]
  split_ifs
  · exact hr
  · rw [norm_neg, hr]

/-- **Free generators over a point**: the classes whose characters have inverses that are characters
of a class. -/
theorem isFreeGenerator_of_characterAt_mul_eq_one {K V : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace V] [Subsingleton V] [MulAction K V]
    [ContinuousSMul K V] {p : (trivialProjectiveRep K ℂ).Frames V} (hp : ∀ g : K, g • p = p)
    {u v : (trivialTwisting K V ℂ).twistedK}
    (h : ∀ g, characterAt (hp g) u.1 * characterAt (hp g) v.1 = 1) : IsFreeGenerator u.1 := by
  have hq : ∀ g : K, g • (trivialTwisting K V ℂ).proj p = (trivialTwisting K V ℂ).proj p :=
    fun g => Subsingleton.elim _ _
  let B := (trivialTwisting K V ℂ).restrictPoint p hq
  have hB : ∀ r z, B (repAct r z) = repAct r (B z) := fun r z => map_repAct _ _ r z
  have h' : ∀ g, equivariantK0.character g (B u.1) * equivariantK0.character g (B v.1) = 1 :=
    fun g => by rw [← characterAt_eq_character (hp g) hq, ← characterAt_eq_character (hp g) hq, h]
  refine ⟨u.2, fun z hz => ⟨repAct (B z) (B v.1), ?_, fun r hr => ?_⟩⟩
  · refine congrArg Subtype.val (((trivialTwisting K V ℂ).bijective_restrictPoint p hq).1
      (a₁ := ⟨_, repAct_mem_twistedK u.2 _⟩) (a₂ := ⟨z, hz⟩)
        (equivariantK0.eq_of_character_eq fun g => ?_))
    change equivariantK0.character g (B (repAct _ u.1)) = equivariantK0.character g (B z)
    rw [hB, character_repAct, character_repAct]
    linear_combination equivariantK0.character g (B z) * h' g
  · refine equivariantK0.eq_of_character_eq fun g => ?_
    rw [← hr, hB, character_repAct, character_repAct]
    linear_combination -equivariantK0.character g r * h' g

/-- **A free generator that is not a Thom class**: for the zero bundle over a point, if the group
has a character of order five. -/
theorem EquivariantVectorBundle.exists_isFreeGenerator_not_isThomClass {G X : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace X] [T2Space X]
    [Unique X] [MulAction G X] [ContinuousSMul G X] (E : EquivariantVectorBundle G X)
    [∀ x, Subsingleton (E.Fibre x)] {χ : G →* ℂ} (hχ : Continuous χ) (h5 : ∀ g, χ g ^ 5 = 1) {z : G}
    (hz : χ z ≠ 1) : ∃ u : E.totalK, (∀ x, IsFreeGenerator
      ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1) ∧
        ¬ E.IsThomClass u := by
  have hE : Subsingleton E.Total := ⟨fun v w => by
    obtain ⟨x, v⟩ := v
    obtain ⟨y, w⟩ := w
    obtain rfl : x = y := Subsingleton.elim x y
    rw [Subsingleton.elim v w]⟩
  let τ := trivialTwisting G E.Total ℂ
  have key : ∀ n : ℕ, ∃ x : τ.twistedK, ∀ (g : G) p (hp : g • p = p),
      characterAt hp x.1 = χ g ^ n := fun n => by
    obtain ⟨x, hx, h⟩ := exists_characterAt_eq τ.isSection_one ((powMonoidHom n).comp χ)
      (hχ.pow n)
    exact ⟨⟨x, hx⟩, fun g p hp => (h g p hp).trans (by simp)⟩
  choose c hc using key
  let w : ℕ → τ.twistedK := fun n => c n + c (4 * n) - c 0
  have hw : ∀ n (g : G) p (hp : g • p = p),
      characterAt hp (w n).1 = χ g ^ n + (χ g ^ n) ^ 4 - 1 := fun n g p hp => by
    simp only [w, AddSubgroup.coe_sub, AddSubgroup.coe_add, map_sub, map_add, hc]
    ring
  have hs : ∀ x (g : MulAction.stabilizer G x) (s : (trivialProjectiveRep (MulAction.stabilizer G x)
      ℂ).Frames (E.Fibre x)), g • s = s := fun x g s =>
    (smul_trivialTwisting g s).trans (Prod.ext (Subsingleton.elim _ _) rfl)
  have hr : ∀ n x (g : MulAction.stabilizer G x) s, characterAt (hs x g s)
      ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) (w n)).1 =
        χ g ^ n + (χ g ^ n) ^ 4 - 1 := fun n x g s =>
    (characterAt_k0Map (E.isBundleMap_fibreMap x) (E.isProperMap_fibreMap x) (w n).1 (hs x g s)
      ((smul_trivialTwisting _ _).trans (Prod.ext (Subsingleton.elim _ _) rfl))).trans (hw n _ _ _)
  refine ⟨w 1, fun x => ?_, fun h => ?_⟩
  · refine isFreeGenerator_of_characterAt_mul_eq_one (p := unitFrame _ 0) (fun g => hs x g _)
      (v := (E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) (w 2)) fun g => ?_
    rw [hr, hr, pow_one]
    exact add_pow_four_sub_one_mul (h5 g)
  · obtain ⟨q, S, hS⟩ := h default
    have hz' : z • (default : X) = default := Subsingleton.elim _ _
    have h1 := hr 1 default ⟨z, hz'⟩ (unitFrame _ 0)
    have h2 := S.norm_characterAt_thomClass (hs default ⟨z, hz'⟩ (unitFrame _ 0))
    rw [hS] at h1
    refine norm_add_pow_four_sub_one_ne (h5 z) hz ?_
    rw [pow_one] at h1
    exact (congrArg _ h1.symm).trans h2

/-- **Free generators need not be Thom classes**: an example for the group of the fifth roots of
unity. -/
theorem exists_isFreeGenerator_not_isThomClass :
    ∃ (E : EquivariantVectorBundle (rootsOfUnity 5 ℂ) PUnit.{1}) (u : E.totalK),
      (∀ x, IsFreeGenerator
        ((E.isBundleMap_fibreMap x).twistedMap (E.isProperMap_fibreMap x) u).1) ∧
      ¬ E.IsThomClass u := by
  let E : EquivariantVectorBundle (rootsOfUnity 5 ℂ) PUnit.{1} :=
    .product PUnit.{1} (V := PUnit.{1}) inferInstance fun g => ⟨0, fun _ => rfl⟩
  have : ∀ x, Subsingleton (E.Fibre x) := fun _ => inferInstanceAs (Subsingleton PUnit.{1})
  have h := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  exact ⟨E, E.exists_isFreeGenerator_not_isThomClass
    (χ := (Units.coeHom ℂ).comp (rootsOfUnity 5 ℂ).subtype)
    (Units.continuous_val.comp continuous_subtype_val)
    (fun g => by rw [← map_pow, show g ^ 5 = 1 from Subtype.ext g.2, map_one])
    (z := h.toRootsOfUnity) (h.ne_one (by norm_num))⟩

end KTheory
