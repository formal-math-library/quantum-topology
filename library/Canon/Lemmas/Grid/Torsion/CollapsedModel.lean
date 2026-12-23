/-
The graded grid complex with all variables equal, as a module over polynomials in one variable.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.RectSum
import Canon.Lemmas.Grid.Torsion.CollapseBasic
import Canon.Lemmas.Grid.Torsion.Induced
import Mathlib.Algebra.Polynomial.Basic

/-!
# All variables equal

With all columns marked, the collapsed complex is the free module over `F₂[v]` on the grid
states.  This file gives this model, its counts of rectangles by their multiplicities at the
`X`s as sums over pairs of columns, and the passage to the collapsed homology.

## Main definitions

* `Grid.States`: the free module on the grid states over `F₂[v]`.
* `Grid.statesMap`: the map that sets all variables to `v`.
* `Grid.Diagram.totalOp`: the counts of rectangles.

## Main results

* `Grid.Diagram.statesMap_countOp`: the counts correspond.
* `Grid.Diagram.totalOp_zero_comp_self`, `Grid.Diagram.totalOp_homotopy`: the differential and
  the homotopy of one `X`.
* `Grid.Diagram.exists_injective_collapsedHomology`: a chain map of the models that detects
  boundaries gives an injection of collapsed homology.
-/

open MonomialGenerators

namespace Grid

/-- The free module over `F₂[v]` on the grid states of size `n`. -/
abbrev States (n : ℕ) : Type :=
  Equiv.Perm (Fin n) →₀ (Polynomial (ZMod 2))

variable {n : ℕ}

/-- The map of the free modules that sets every variable to `v`. -/
noncomputable def statesMap (n : ℕ) : Gens n →ₗ[ZMod 2] States n :=
  Finsupp.linearCombination (ZMod 2) fun g => Finsupp.single g.1 (Polynomial.X ^ ∑ i, g.2 i)

theorem statesMap_single (g : Equiv.Perm (Fin n) × (Fin n → ℕ)) (c : ZMod 2) :
    statesMap n (Finsupp.single g c) = c • Finsupp.single g.1 (Polynomial.X ^ ∑ i, g.2 i) :=
  Finsupp.linearCombination_single _ _ _

theorem statesMap_mulVar (j : Fin n) (z : Gens n) :
    statesMap n (mulVar (ZMod 2) _ j z) = (Polynomial.X : Polynomial (ZMod 2)) • statesMap n z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single g c =>
    rw [mulVar_single, statesMap_single, statesMap_single,
      smul_comm (Polynomial.X : Polynomial (ZMod 2)) c, Finsupp.smul_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, ← pow_succ']
    simp [Finset.sum_add_distrib]

theorem statesMap_surjective [NeZero n] : Function.Surjective (statesMap n) := by
  intro z
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨a + b, map_add _ _ _⟩
  | single x p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a, ha⟩ := hp
      obtain ⟨b, hb⟩ := hq
      exact ⟨a + b, by rw [map_add, ha, hb, Finsupp.single_add]⟩
    | monomial e c =>
      refine ⟨Finsupp.single (x, Pi.single 0 e) c, ?_⟩
      rw [statesMap_single, Finsupp.smul_single, Finset.sum_pi_single', if_pos (Finset.mem_univ _),
        Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]

namespace Diagram

variable (G : Diagram n)

/-- The multiplicities at the squares `(i, σ i)` of the rectangle from `x` with sides on the
columns `a` and `b`. -/
def rectVec (σ : Equiv.Perm (Fin n)) (x : Equiv.Perm (Fin n)) (a b : Fin n) : Fin n → ℤ :=
  fun i => if InArc a b i ∧ InArc (x a) (x b) (σ i) then 1 else 0

/-- The number of `O`s in the rectangle from `x` with sides on the columns `a` and `b`. -/
def rectNumO (x : Equiv.Perm (Fin n)) (a b : Fin n) : ℕ :=
  (Finset.univ.filter fun i => InArc a b i ∧ InArc (x a) (x b) (G.O i)).card

/-- The count of the empty rectangles with multiplicities `v` at the `X`s, all variables being
`v`. -/
noncomputable def totalOp (v : Fin n → ℤ) : States n →ₗ[(Polynomial (ZMod 2))] States n :=
  Finsupp.linearCombination (Polynomial (ZMod 2)) fun x => ∑ a, ∑ b,
    if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        rectVec G.X x a b = v then
      Finsupp.single (x * Equiv.swap a b) (Polynomial.X ^ G.rectNumO x a b) else 0

theorem totalOp_single (v : Fin n → ℤ) (x : Equiv.Perm (Fin n)) (p : (Polynomial (ZMod 2))) :
    G.totalOp v (Finsupp.single x p) = p • ∑ a, ∑ b,
      if a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        rectVec G.X x a b = v then
        Finsupp.single (x * Equiv.swap a b) (Polynomial.X ^ G.rectNumO x a b) else 0 :=
  Finsupp.linearCombination_single _ _ _

/-- **The counts of rectangles correspond.** -/
theorem statesMap_countOp (v : Fin n → ℤ) (z : Gens n) :
    statesMap n (G.countOp (ZMod 2) ∅ v z) = G.totalOp v (statesMap n z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g c =>
    rw [countOp_single, map_smul, statesMap_single, LinearMap.map_smul_of_tower, totalOp_single,
      Finset.smul_sum]
    congr 1
    rw [map_sum]
    simp only [apply_ite (statesMap n), map_zero]
    rw [← Finset.sum_filter, Finset.filter_filter]
    rw [EmptyRectB.sum_filter_src g.1 (fun r => G.ChainCond ∅ v r.rect.chain) _
      (fun a b => rectVec G.X g.1 a b = v)
      (fun a b => (Polynomial.X : Polynomial (ZMod 2)) ^ (∑ i, g.2 i) •
        Finsupp.single (g.1 * Equiv.swap a b) (Polynomial.X ^ G.rectNumO g.1 a b))]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [smul_ite, smul_zero]
    · intro a b hab h
      simp only [ChainCond, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true,
        EmptyRectB.chain_ofCols]
      rfl
    · intro a b hab h
      rw [statesMap_single, one_smul, Finsupp.smul_single, smul_eq_mul, ← pow_add]
      congr 2
      simp only [Pi.add_apply, chainExponent, EmptyRectB.chain_ofCols, Finset.sum_add_distrib,
        rectNumO, Finset.card_filter, apply_ite Int.toNat, Int.toNat_one, Int.toNat_zero]

/-- The differential squares to zero. -/
theorem totalOp_zero_comp_self [NeZero n] (z : States n) : G.totalOp 0 (G.totalOp 0 z) = 0 := by
  obtain ⟨z, rfl⟩ := statesMap_surjective z
  rw [← G.statesMap_countOp, ← G.statesMap_countOp, ← LinearMap.comp_apply (G.countOp (ZMod 2) ∅ 0),
    countOp_zero_comp_self, LinearMap.zero_apply, map_zero]

/-- The count with the `X` of one column commutes with the differential. -/
theorem totalOp_homotopy [NeZero n] (c : Fin n) (z : States n) :
    G.totalOp 0 (G.totalOp (Pi.single c 1) z) + G.totalOp (Pi.single c 1) (G.totalOp 0 z) = 0 := by
  obtain ⟨z, rfl⟩ := statesMap_surjective z
  have h := congrArg (statesMap n) (LinearMap.congr_fun (G.countOp_homotopy (k := ZMod 2) ∅ c) z)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add] at h
  rw [← G.statesMap_countOp, ← G.statesMap_countOp, ← G.statesMap_countOp, ← G.statesMap_countOp, h]
  simp [blockedMulVar, statesMap_mulVar, ZModModule.add_self]

/-- The relations of all columns are the kernel of the map that sets all variables to `v`. -/
theorem ker_statesMap (l : ℕ) :
    LinearMap.ker (statesMap (l + 1)) = collapseRel (id : Fin (l + 1) → Fin (l + 1)) := by
  refine le_antisymm (fun z hz => ?_) (iSup_le fun t => ?_)
  · obtain ⟨P, hP, hP1, -⟩ := exists_collapseMerge (id : Fin (l + 1) → Fin (l + 1))
    rw [← hP, LinearMap.mem_ker]
    have hgen : ∀ (N : ℕ) (g : Equiv.Perm (Fin (l + 1)) × (Fin (l + 1) → ℕ)), ∑ i, g.2 i = N →
        P (Finsupp.single g 1) = P (Finsupp.single (g.1, Pi.single 0 N) 1) := by
      intro N
      induction N with
      | zero =>
        intro g hg
        have : g.2 = 0 := funext fun i => Finset.sum_eq_zero_iff.1 hg i (Finset.mem_univ i)
        rw [Pi.single_zero, ← this]
      | succ N ih =>
        intro g hg
        obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hg]; omega)
        obtain ⟨a, ha⟩ : ∃ a, g = (g.1, a + Pi.single t 1) :=
          ⟨g.2 - Pi.single t 1, Prod.ext rfl (funext fun i => by
            simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
            split_ifs with h
            · subst h; omega
            · omega)⟩
        have haN : ∑ i, a i = N := by
          rw [ha] at hg
          simpa [Finset.sum_add_distrib] using hg
        have h0 : (Pi.single 0 (N + 1) : Fin (l + 1) → ℕ) = Pi.single 0 N + Pi.single 0 1 :=
          Pi.single_add _ _ _
        rw [ha, h0, ← mulVar_single t (g.1, a) (1 : ZMod 2),
          ← mulVar_single 0 (g.1, Pi.single 0 N) (1 : ZMod 2)]
        erw [hP1 t, hP1 0, ih (g.1, a) haN]
    let M := Finsupp.lmapDomain (ZMod 2) (ZMod 2)
      fun g : Equiv.Perm (Fin (l + 1)) × (Fin (l + 1) → ℕ) => (g.1, ∑ i, g.2 i)
    have hPM : P = Finsupp.linearCombination (ZMod 2)
        (fun p : Equiv.Perm (Fin (l + 1)) × ℕ => P (Finsupp.single (p.1, Pi.single 0 p.2) 1)) ∘ₗ M
        := by
      ext g : 2
      simpa [M] using hgen _ g rfl
    have hcoeff : ∀ (w : Gens (l + 1)) (x : Equiv.Perm (Fin (l + 1))) (e : ℕ),
        M w (x, e) = (statesMap (l + 1) w x).coeff e := by
      intro w x e
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp [map_add, ha, hb]
      | single g c =>
        classical
        simp only [M, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, statesMap_single,
          Finsupp.smul_single, Finsupp.single_apply, Prod.mk.injEq]
        by_cases hx : g.1 = x <;> simp [hx, Polynomial.coeff_X_pow, eq_comm]
    have hM : M z = 0 := Finsupp.ext fun ⟨x, e⟩ => by
      rw [hcoeff, LinearMap.mem_ker.1 hz]
      simp
    rw [hPM, LinearMap.comp_apply, hM, map_zero]
  · rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.add_apply, map_add, statesMap_mulVar, statesMap_mulVar,
      ZModModule.add_self]

/-- **Injections of collapsed homology from the models.**  A chain map of the models that only
carries boundaries to boundaries gives an injective map of the collapsed homologies that commutes
with the variable. -/
theorem exists_injective_collapsedHomology {l l' : ℕ} (G : Diagram (l + 1))
    (G' : Diagram (l' + 1)) (f : States (l + 1) →ₗ[Polynomial (ZMod 2)] States (l' + 1))
    (hf : ∀ z, f (G.totalOp 0 z) = G'.totalOp 0 (f z))
    (hinj : ∀ z, G.totalOp 0 z = 0 → f z ∈ LinearMap.range (G'.totalOp 0) →
      z ∈ LinearMap.range (G.totalOp 0)) :
    ∃ F : G.collapsedHomology id →ₗ[ZMod 2] G'.collapsedHomology id, Function.Injective F ∧
      ∀ ξ, F (G.collapsedVar id ξ) = G'.collapsedVar id (F ξ) := by
  obtain ⟨s, hs⟩ := (statesMap (l' + 1)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 statesMap_surjective)
  replace hs : ∀ w, statesMap (l' + 1) (s w) = w := LinearMap.congr_fun hs
  let φ : Gens (l + 1) →ₗ[ZMod 2] Gens (l' + 1) :=
    s ∘ₗ f.restrictScalars (ZMod 2) ∘ₗ statesMap (l + 1)
  have hφ : ∀ z, statesMap (l' + 1) (φ z) = f (statesMap (l + 1) z) := fun z => hs _
  have hrel : ∀ {k : ℕ} {z w : Gens (k + 1)}, z - w ∈ collapseRel id ↔
      statesMap (k + 1) z = statesMap (k + 1) w := fun {k z w} => by
    rw [← ker_statesMap, LinearMap.mem_ker, map_sub, sub_eq_zero]
  obtain ⟨F, hF, -⟩ := G.existsUnique_isInduced id G' id φ
    (fun z hz => by
      rw [Submodule.mem_comap, ← ker_statesMap, LinearMap.mem_ker, hφ,
        LinearMap.mem_ker.1 ((ker_statesMap l).ge hz), map_zero])
    (fun z => hrel.2 (by rw [hφ, G.statesMap_countOp, G'.statesMap_countOp, hφ, hf]))
  refine ⟨F, (injective_iff_map_eq_zero F).2 fun ξ hξ => ?_, fun ξ => ?_⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨hz', he⟩ := hF z hy
    rw [he, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hξ
    obtain ⟨u, hu⟩ := hξ
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    replace hu : G'.countOp (ZMod 2) ∅ 0 u - φ z ∈ collapseRel id :=
      (Submodule.Quotient.eq _).1 hu
    rw [hrel, G'.statesMap_countOp, hφ] at hu
    have hcyc : G.totalOp 0 (statesMap (l + 1) z) = 0 := by
      have h := (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.mem_ker.1 hy)
      rw [← ker_statesMap, LinearMap.mem_ker, G.statesMap_countOp] at h
      exact h
    obtain ⟨a, ha⟩ := hinj _ hcyc ⟨_, hu⟩
    obtain ⟨a, rfl⟩ := statesMap_surjective a
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    refine ⟨Submodule.Quotient.mk a, (Submodule.Quotient.eq _).2 (hrel.2 ?_)⟩
    rw [G.statesMap_countOp, ha]
  · obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨hv, hve⟩ := G.isInduced_collapsedVar id z hy
    obtain ⟨hz', he⟩ := hF z hy
    obtain ⟨hv', hve'⟩ := G'.isInduced_collapsedVar id _ hz'
    obtain ⟨hzv, hev⟩ := hF _ hv
    rw [hve, hev, he, hve']
    refine congrArg Submodule.Quotient.mk (Subtype.ext ((Submodule.Quotient.eq _).2 (hrel.2 ?_)))
    simp only [hφ, statesMap_mulVar, map_smul]

end Diagram

end Grid
