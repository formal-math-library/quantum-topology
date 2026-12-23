/-
The folded homology is an invariant of `HF^∞`.
-/
import Canon.Lemmas.FloerTheory.InfinityIntegral.FoldedRank
import Canon.Lemmas.FloerTheory.LargeSurgery.FoldedRank

/-!
# The folded homology from `HF^∞`

Folding sets `U` to one.  A chain that folds to zero is a multiple of `U - 1`, and `U - 1` kills
no finite chain, so the folded homology is `HF^∞` modulo `U - 1`.  So modules `HF^∞` of two graded
complexes that are isomorphic over the polynomials in `U`, in no particular degree, have
isomorphic folded homologies, over any coefficient ring.

## Main definitions

* `FloerTheory.foldedHomology`: cycles modulo boundaries of the folded complex.

## Main results

* `FloerTheory.nonempty_foldedHomology_equiv`: the invariance.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.GradedTower FloerAnalysis.PolynomialHomology FloerAnalysis.FlavourLevels

set_option maxSynthPendingDepth 3

noncomputable section

namespace FloerTheory

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

/-- The cycles of the folded complex modulo its boundaries. -/
abbrev foldedHomology (c : G → G → ℤ → R) : Type _ :=
  ↥(LinearMap.ker (foldedDifferential c)) ⧸
    (LinearMap.range (foldedDifferential c)).submoduleOf (LinearMap.ker (foldedDifferential c))

omit [Finite G] in
/-- A coordinate of `U` is the coordinate one level higher. -/
private theorem lowerLevel_apply_of_mem (L : Set ℤ) (v : G × L →₀ R) (y : G) (k : L)
    (h : (k : ℤ) + 1 ∈ L) : lowerLevel R G L v (y, k) = v (y, ⟨(k : ℤ) + 1, h⟩) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases hi : (i : ℤ) - 1 ∈ L
    · rw [dif_pos hi, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply,
        Finsupp.single_apply]
      refine if_congr ?_ rfl rfl
      simp only [Prod.mk.injEq, Subtype.ext_iff]
      exact and_congr_right fun _ => by constructor <;> intro e <;> omega
    · rw [dif_neg hi, smul_zero, Finsupp.zero_apply, Finsupp.single_apply, if_neg]
      intro e
      have e' : (i : ℤ) = (k : ℤ) + 1 := congrArg (fun q : G × L => (q.2 : ℤ)) e
      have e2 : (i : ℤ) - 1 = k := by omega
      exact hi (by rw [e2]; exact k.2)

omit [Finite G] in
/-- A chain that is its own image under `U` is zero. -/
theorem eq_zero_of_lowerLevel_eq {v : G × Flavour.infinity.levels →₀ R}
    (h : lowerLevel R G Flavour.infinity.levels v = v) : v = 0 := by
  by_contra hv
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image v.support (fun q => (q.2 : ℤ))
    (Finsupp.support_nonempty_iff.2 hv)
  have h' : v (p.1, ⟨(p.2 : ℤ) + 1, trivial⟩) = v p :=
    (lowerLevel_apply_of_mem Flavour.infinity.levels v p.1 p.2 trivial).symm.trans
      (DFunLike.congr_fun h p)
  have : (p.2 : ℤ) + 1 ≤ (p.2 : ℤ) := hmax (p.1, ⟨(p.2 : ℤ) + 1, trivial⟩)
    (Finsupp.mem_support_iff.2 (by rw [h']; exact Finsupp.mem_support_iff.1 hp))
  omega

omit [Finite G] in
/-- A chain differs from the lift of its fold by a multiple of `U - 1`. -/
theorem exists_sub_liftDegree_fold (k : ℤ) (z : G × Flavour.infinity.levels →₀ R) :
    ∃ y, z - liftDegree M k (Finsupp.lmapDomain R R Prod.fst z) =
      lowerLevel R G Flavour.infinity.levels y - y := by
  let W : Submodule R (G × Flavour.infinity.levels →₀ R) :=
    LinearMap.range (lowerLevel R G Flavour.infinity.levels - 1)
  suffices h : z - liftDegree M k (Finsupp.lmapDomain R R Prod.fst z) ∈ W by
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy.symm⟩
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, add_sub_add_comm]
    exact add_mem ha hb
  | single p r =>
    obtain ⟨x, i, hi⟩ := p
    simp only [liftDegree, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    have hlevel : ∀ j : ℤ, lowerLevel R G Flavour.infinity.levels
        (Finsupp.single (x, ⟨j, trivial⟩) r) = Finsupp.single (x, ⟨j - 1, trivial⟩) r := by
      intro j
      simp only [lowerLevel, Finsupp.linearCombination_single]
      rw [dif_pos (show j - 1 ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
        smul_eq_mul, mul_one]
    have key : ∀ (n : ℕ) (j : ℤ),
        Finsupp.single (x, (⟨j, trivial⟩ : Flavour.infinity.levels)) r -
          Finsupp.single (x, ⟨j + n, trivial⟩) r ∈ W := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        intro j
        have := add_mem (ih j) (LinearMap.mem_range_self
          (lowerLevel R G Flavour.infinity.levels - 1)
          (Finsupp.single (x, (⟨j + n + 1, trivial⟩ : Flavour.infinity.levels)) r))
        simp only [LinearMap.sub_apply, Module.End.one_apply, hlevel, add_sub_cancel_right] at this
        simpa [add_assoc] using this
    rcases le_total i ((k - M x) / 2) with hle | hle
    · obtain ⟨n, hn⟩ := Int.le.dest hle
      have := key n i
      rwa [show (⟨i + n, trivial⟩ : Flavour.infinity.levels) = ⟨(k - M x) / 2, trivial⟩ from
        Subtype.ext hn] at this
    · obtain ⟨n, hn⟩ := Int.le.dest hle
      have := neg_mem (key n ((k - M x) / 2))
      rwa [neg_sub, show (⟨(k - M x) / 2 + n, trivial⟩ : Flavour.infinity.levels) = ⟨i, hi⟩ from
        Subtype.ext hn] at this

variable (H : IsGradedBy c M)
include H

/-- The fold of a cycle is a cycle. -/
theorem fold_mem_ker {z : G × Flavour.infinity.levels →₀ R}
    (hz : levelDifferential c Flavour.infinity.levels z = 0) :
    Finsupp.lmapDomain R R Prod.fst z ∈ LinearMap.ker (foldedDifferential c) := by
  rw [LinearMap.mem_ker, ← mapDomain_fst_levelDifferential H, hz, map_zero]

/-- The lift of a folded cycle is a cycle. -/
theorem levelDifferential_liftDegree {w : G →₀ R}
    (hw : w ∈ LinearMap.ker (foldedDifferential c)) (k : ℤ) :
    levelDifferential c Flavour.infinity.levels (liftDegree M k w) = 0 := by
  rw [LargeSurgery.differential_liftDegree H, LinearMap.mem_ker.1 hw, map_zero]

/-- The fold of a class of `HF^∞`. -/
def foldClass (a : polynomialHomology (lowerLevel R G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels)) : foldedHomology c :=
  Submodule.Quotient.mk ⟨_, fold_mem_ker H
    (exists_cycleClass_eq (H.commute Flavour.infinity) a).choose_spec.choose⟩

/-- The fold of the class of a cycle is that of the cycle. -/
theorem foldClass_cycleClass {z : G × Flavour.infinity.levels →₀ R}
    (hz : levelDifferential c Flavour.infinity.levels z = 0) :
    foldClass H (cycleClass (H.commute Flavour.infinity) z hz) =
      Submodule.Quotient.mk ⟨_, fold_mem_ker H hz⟩ := by
  refine (Submodule.Quotient.eq _).2 ?_
  obtain ⟨u, hu⟩ := sub_mem_range (H.commute Flavour.infinity)
    (exists_cycleClass_eq (H.commute Flavour.infinity)
      (cycleClass (H.commute Flavour.infinity) z hz)).choose_spec.choose_spec
  refine ⟨Finsupp.lmapDomain R R Prod.fst u, ?_⟩
  rw [← mapDomain_fst_levelDifferential H, hu, map_sub]
  rfl

/-- Folding adds. -/
theorem foldClass_add (a b : polynomialHomology (lowerLevel R G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels)) :
    foldClass H (a + b) = foldClass H a + foldClass H b := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) a
  obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) b
  rw [← cycleClass_add, foldClass_cycleClass, foldClass_cycleClass, foldClass_cycleClass]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ v w))

/-- Folding commutes with scalars. -/
theorem foldClass_C_smul (r : R) (a : polynomialHomology (lowerLevel R G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels)) :
    foldClass H ((C r : R[X]) • a) = r • foldClass H a := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) a
  rw [C_smul_cycleClass, foldClass_cycleClass, foldClass_cycleClass]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul _ r v))

/-- Folding does not see `U`. -/
theorem foldClass_X_smul (a : polynomialHomology (lowerLevel R G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels)) :
    foldClass H ((X : R[X]) • a) = foldClass H a := by
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute Flavour.infinity) a
  rw [X_smul_cycleClass, foldClass_cycleClass, foldClass_cycleClass]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (fold_lowerLevel v))

/-- A class differs from the lift of its fold by a multiple of `U - 1`. -/
theorem exists_cycleClass_liftDegree_eq {z : G × Flavour.infinity.levels →₀ R}
    (hz : levelDifferential c Flavour.infinity.levels z = 0) :
    ∃ b, cycleClass (H.commute Flavour.infinity)
        (liftDegree M 1 (Finsupp.lmapDomain R R Prod.fst z))
        (levelDifferential_liftDegree H (fold_mem_ker H hz) 1) +
      ((X : R[X]) • b - b) = cycleClass (H.commute Flavour.infinity) z hz := by
  have hC := H.commute (R := R) Flavour.infinity
  obtain ⟨y, hy⟩ := exists_sub_liftDegree_fold (M := M) 1 z
  have hy0 : levelDifferential c Flavour.infinity.levels y = 0 := by
    refine eq_zero_of_lowerLevel_eq (sub_eq_zero.1 ?_)
    rw [← Module.End.mul_apply, hC.eq, Module.End.mul_apply, ← map_sub, ← hy, map_sub, hz,
      levelDifferential_liftDegree H (fold_mem_ker H hz), sub_zero]
  refine ⟨cycleClass hC y hy0, ?_⟩
  have hU : levelDifferential c Flavour.infinity.levels
      (lowerLevel R G Flavour.infinity.levels y) = 0 := by
    rw [← Module.End.mul_apply, ← hC.eq, Module.End.mul_apply, hy0, map_zero]
  have hsum : cycleClass hC (lowerLevel R G Flavour.infinity.levels y - y)
      (by rw [map_sub, hU, hy0, sub_zero]) + cycleClass hC y hy0 =
      cycleClass hC (lowerLevel R G Flavour.infinity.levels y) hU := by
    rw [← cycleClass_add]
    exact cycleClass_eq hC ⟨0, by simp⟩
  rw [X_smul_cycleClass, ← hsum, add_sub_cancel_right, ← cycleClass_add]
  exact cycleClass_eq hC ⟨0, by rw [← hy]; simp⟩

omit H

variable {G' : Type*} [Finite G'] {c' : G' → G' → ℤ → R} {M' : G' → ℤ}

/-- The map of folded homologies that an isomorphism of `HF^∞` gives: lift, apply it and fold. -/
def foldedMap (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (e : polynomialHomology (lowerLevel R G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels) ≃ₗ[R[X]]
      polynomialHomology (lowerLevel R G' Flavour.infinity.levels)
        (levelDifferential c' Flavour.infinity.levels)) : foldedHomology c →ₗ[R] foldedHomology c' :=
  Submodule.liftQ _
    { toFun := fun w => foldClass H' (e (cycleClass (H.commute Flavour.infinity)
        (liftDegree M 1 w.1) (levelDifferential_liftDegree H w.2 1)))
      map_add' := fun v w => by
        rw [← foldClass_add, ← map_add, ← cycleClass_add]
        congr 2
        exact cycleClass_eq _ ⟨0, by simp⟩
      map_smul' := fun r w => by
        rw [RingHom.id_apply, ← foldClass_C_smul, ← map_smul, C_smul_cycleClass]
        congr 2
        exact cycleClass_eq _ ⟨0, by simp⟩ }
    (by
      rintro ⟨w, hw⟩ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [(cycleClass_eq_zero _).2 ⟨liftDegree M (1 + 1) u, by
        rw [LargeSurgery.differential_liftDegree H, add_sub_cancel_right]⟩, map_zero]
      simpa using (foldClass_C_smul H' 0 0))

/-- The maps of an isomorphism and of its inverse are inverse. -/
theorem foldedMap_foldedMap (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (e : polynomialHomology (lowerLevel R G Flavour.infinity.levels)
        (levelDifferential c Flavour.infinity.levels) ≃ₗ[R[X]]
      polynomialHomology (lowerLevel R G' Flavour.infinity.levels)
        (levelDifferential c' Flavour.infinity.levels)) (w : foldedHomology c) :
    foldedMap H' H e.symm (foldedMap H H' e w) = w := by
  obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨z, hz, he⟩ := exists_cycleClass_eq (H'.commute Flavour.infinity)
    (e (cycleClass (H.commute Flavour.infinity) (liftDegree M 1 w)
      (levelDifferential_liftDegree H hw 1)))
  obtain ⟨b, hb⟩ := exists_cycleClass_liftDegree_eq H' hz
  change foldedMap H' H e.symm (foldClass H' _) = _
  rw [← he, foldClass_cycleClass]
  change foldClass H (e.symm _) = _
  rw [← add_sub_cancel_right (cycleClass _ (liftDegree M' 1 _) _) ((X : R[X]) • b - b), hb, he]
  simp only [map_sub, map_smul, LinearEquiv.symm_apply_apply]
  have hsub : ∀ x y, foldClass H (x - y) = foldClass H x - foldClass H y := fun x y =>
    eq_sub_of_add_eq (by rw [← foldClass_add, sub_add_cancel])
  rw [hsub, hsub, foldClass_X_smul, sub_self, sub_zero, foldClass_cycleClass]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (fold_lift 1 w))

/-- **The folded homology is an invariant of `HF^∞` as a module over the polynomials in `U`.** -/
theorem nonempty_foldedHomology_equiv (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (e : levelHomology c Flavour.infinity.levels ≃ₗ[R[X]]
      levelHomology c' Flavour.infinity.levels) :
    Nonempty (foldedHomology c ≃ₗ[R] foldedHomology c') :=
  ⟨LinearEquiv.ofLinearMap (foldedMap H H' e) (foldedMap H' H e.symm)
    (LinearMap.ext fun w => foldedMap_foldedMap H' H e.symm w)
    (LinearMap.ext fun w => foldedMap_foldedMap H H' e w)⟩

end FloerTheory
