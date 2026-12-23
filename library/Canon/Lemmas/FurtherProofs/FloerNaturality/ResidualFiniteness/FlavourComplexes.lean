/-
Automorphisms of Floer complexes are residually finite.
-/
import Canon.Lemmas.FloerTheory.ContinuationU.Commutes
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FurtherProofs.FloerNaturality.ResidualFiniteness.FiniteComplexes

/-!
# Residual finiteness of automorphisms of Floer complexes

The automorphisms of a complex of any flavour over a finite ring, with finitely many generators, are
a residually finite group in the homotopy category.

## Main results

* `FurtherProofs.FloerNaturality.residuallyFinite_aut_levels`: complexes of a flavour.
* `FurtherProofs.FloerNaturality.residuallyFinite_aut_vertexComplex`: the complex at a vertex.
-/

open CategoryTheory FloerAnalysis FurtherTheory.FloerNaturality HeegaardFloer Finsupp Set

universe u v

namespace FurtherProofs.FloerNaturality

variable {R : Type u} [CommRing R] {G : Type v}

/-- A submodule that contains the generators of all levels is the whole module. -/
theorem eq_top_of_single_mem {L : Set ℤ} {N : Submodule R (G × L →₀ R)}
    (h : ∀ x i, single (x, i) 1 ∈ N) : N = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  induction v using Finsupp.induction_linear with
  | zero => exact N.zero_mem
  | add u v hu hv => exact N.add_mem hu hv
  | single p r =>
    rw [← mul_one r, ← smul_eq_mul, ← smul_single]
    exact N.smul_mem r (h p.1 p.2)

/-- A coordinate of a chain that is lowered by `U`. -/
private theorem lowerLevel_apply_pred {L : Set ℤ} (v : G × L →₀ R) (x : G) (i j : L)
    (hj : (j : ℤ) = (i : ℤ) - 1) : lowerLevel R G L v (x, j) = v (x, i) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]
  | single p r =>
    obtain ⟨u, k⟩ := p
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases hk : (k : ℤ) = i
    · have hk' : (k : ℤ) - 1 ∈ L := by rw [hk, ← hj]; exact j.2
      have e₁ : (⟨(k : ℤ) - 1, hk'⟩ : L) = j := Subtype.ext (show (k : ℤ) - 1 = j by omega)
      have e₂ : k = i := Subtype.ext hk
      rw [dif_pos hk', e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have h0 : Finsupp.single (u, k) r (x, i) = 0 := Finsupp.single_eq_of_ne fun h' =>
        hk (congrArg (fun p : G × L => (p.2 : ℤ)) h').symm
      rw [h0]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        intro h'
        have : (j : ℤ) = (k : ℤ) - 1 := congrArg (fun p : G × L => (p.2 : ℤ)) h'
        exact hk (by omega)
      · simp

variable [Finite R] [Finite G]

/-- The powers of `U` have finite kernels on levels that are bounded below. -/
theorem finite_ker_pow_lowerLevel {L : Set ℤ} (h0 : ∀ i ∈ L, 0 ≤ i)
    (hL : ∀ i ∈ L, 0 < i → i - 1 ∈ L) (n : ℕ) : Finite (LinearMap.ker (lowerLevel R G L ^ n)) := by
  have key : ∀ (n : ℕ) (v : G × L →₀ R), (lowerLevel R G L ^ n) v = 0 →
      ∀ p : G × L, (n : ℤ) ≤ p.2 → v p = 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv p _
      rw [show v = 0 from hv, Finsupp.zero_apply]
    | succ n ih =>
      rintro v hv ⟨x, i⟩ hi
      have hi' : (i : ℤ) - 1 ∈ L := hL i i.2 (by push_cast at hi; omega)
      have h := ih (lowerLevel R G L v) (by rwa [← Module.End.mul_apply, ← pow_succ])
        (x, ⟨i - 1, hi'⟩) (by push_cast at hi ⊢; omega)
      exact (lowerLevel_apply_pred v x i ⟨i - 1, hi'⟩ rfl).symm.trans h
  let S : Set (G × L) := {p | (p.2 : ℤ) < n}
  have hS : S.Finite := by
    refine ((finite_univ.prod (finite_Ico (0 : ℤ) n)).preimage
      (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_).subset fun p hp => ⟨trivial, h0 _ p.2.2, hp⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  have := hS.to_subtype
  have : Finite (S →₀ R) := .of_injective _ DFunLike.coe_injective
  have : Finite (supported R R S) := .of_equiv _ (supportedEquivFinsupp S).symm.toEquiv
  refine .of_injective (Submodule.inclusion (show LinearMap.ker (lowerLevel R G L ^ n) ≤
    supported R R S from fun v hv => ?_)) (Submodule.inclusion_injective _)
  exact fun p hp => not_le.1 fun h => mem_support_iff.1 hp (key n v hv p h)

/-- **Automorphisms of a complex of a flavour** over a finite ring are residually finite, for
finitely many generators and a differential that commutes with `U`. -/
theorem residuallyFinite_aut_levels (f : Flavour) {δ : Module.End R (G × f.levels →₀ R)}
    (hδ : Commute δ (lowerLevel R G f.levels)) :
    Group.ResiduallyFinite (Aut ({
      carrier := G × f.levels →₀ R
      variableMap := lowerLevel R G f.levels
      differential := δ } : VariableComplex.{u, max v u} R)) := by
  obtain ⟨L, hL⟩ := f
  have hbdd : BddBelow L → (∀ i ∈ L, 0 ≤ i) → (∀ i ∈ L, 0 < i → i - 1 ∈ L) → _ := fun h1 h2 h3 =>
    residuallyFinite_aut_of_nilpotent (C := ⟨G × L →₀ R, lowerLevel R G L, δ⟩) hδ
      (FlavourLevels.exists_pow_lowerLevel_eq_zero h1) (finite_ker_pow_lowerLevel h2 h3)
  have hU : ∀ x (i j : L), (j : ℤ) = i - 1 →
      lowerLevel R G L (single (x, i) 1) = single (x, j) 1 := fun x i j h => by
    rw [lowerLevel, linearCombination_single, one_smul, dif_pos (h ▸ j.2)]
    exact congrArg (fun j => single (x, j) 1) (Subtype.ext h.symm)
  rcases hL with rfl | rfl | rfl | rfl
  · exact hbdd bddBelow_singleton (by simp) (by simp)
  · exact hbdd bddBelow_Ici (fun i hi => hi) fun i hi h => by simp; omega
  · refine residuallyFinite_aut_of_spread (V := lowerLevel R G (Iio 0)) hδ (fun θ h => h)
      (finite_range fun x => single (x, ⟨-1, by simp⟩) 1) fun N hs hN => eq_top_of_single_mem ?_
    suffices key : ∀ n : ℕ, ∀ x (i : Iio (0 : ℤ)), (i : ℤ) = -1 - n → single (x, i) 1 ∈ N from
      fun x i => key (-1 - i.1).toNat x i (by have : i.1 < 0 := i.2; omega)
    intro n
    induction n with
    | zero =>
      exact fun x i hi => hs ⟨x, congrArg (fun j => single (x, j) 1) (Subtype.ext (by simp [hi]))⟩
    | succ n ih =>
      intro x i hi
      rw [← hU x ⟨-1 - n, by simp; omega⟩ i (by push_cast at hi ⊢; omega)]
      exact hN _ (ih x _ rfl)
  · let e : G → ℤ → (G × (univ : Set ℤ) →₀ R) := fun x i => single (x, ⟨i, mem_univ i⟩) 1
    let W := Finsupp.linearCombination R fun p : G × (univ : Set ℤ) => e p.1 ((p.2 : ℤ) + 1)
    have hW : ∀ x i, W (e x i) = e x (i + 1) := fun x i => by
      refine (linearCombination_single ..).trans ?_
      exact one_smul R _
    have hU' : ∀ x i, lowerLevel R G univ (e x i) = e x (i - 1) := fun x i => hU x _ _ rfl
    have hUW : lowerLevel R G univ * W = 1 ∧ W * lowerLevel R G univ = 1 := by
      constructor <;> refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
      · show lowerLevel R G univ (W (e p.1 p.2)) = e p.1 p.2
        rw [hW, hU', add_sub_cancel_right]
      · show W (lowerLevel R G univ (e p.1 p.2)) = e p.1 p.2
        rw [hU', hW, sub_add_cancel]
    refine residuallyFinite_aut_of_spread (V := lowerLevel R G univ + W) hδ
      (fun θ h => Commute.add_right h
        (Commute.units_inv_right (u := ⟨lowerLevel R G univ, W, hUW.1, hUW.2⟩) h))
      ((finite_range fun x => e x 0).union (finite_range fun x => e x 1))
      fun N hs hN => eq_top_of_single_mem ?_
    have hN' : ∀ x i, e x i ∈ N → e x (i - 1) + e x (i + 1) ∈ N := fun x i h => by
      rw [← hW, ← hU']
      exact hN _ h
    suffices key : ∀ x i, e x i ∈ N ∧ e x (i + 1) ∈ N from fun x i => (key x i).1
    intro x i
    induction i using Int.induction_on with
    | zero => exact ⟨hs (Or.inl ⟨x, rfl⟩), hs (Or.inr ⟨x, rfl⟩)⟩
    | succ n ih =>
      have h := hN' x _ ih.2
      rw [add_sub_cancel_right] at h
      exact ⟨ih.2, (N.add_mem_iff_right ih.1).1 h⟩
    | pred n ih =>
      rw [sub_add_cancel]
      exact ⟨(N.add_mem_iff_left ih.2).1 (hN' x _ ih.1), ih.1⟩

/-- In particular for a differential that is given by coefficients. -/
theorem residuallyFinite_aut_of_coefficients (f : Flavour) {c : G → G → ℤ → R}
    (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Group.ResiduallyFinite (Aut ({
      carrier := G × f.levels →₀ R
      variableMap := lowerLevel R G f.levels
      differential := levelDifferential c f.levels } : VariableComplex.{u, max v u} R)) :=
  residuallyFinite_aut_levels f (FloerTheory.ContinuationU.levelMap_comp_lowerLevel f hc)

/-- **Automorphisms of a Floer complex are residually finite.** -/
theorem residuallyFinite_aut_vertexComplex {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}
    (n : FloerVertex X f s) : Group.ResiduallyFinite (Aut (vertexComplex n)) := by
  have := AnalyticBridge.finite_generator n.diagram
  exact residuallyFinite_aut_of_coefficients f
    (c := fun x y : n.diagram.spinGenerators s => levelCount SymmetricProductSpace.mk
      (range ∘ n.diagram.lower) (range ∘ n.diagram.upper) n.diagram.basepoint n.path x.1.1 y.1.1)
    fun x y k hk => if_pos hk

end FurtherProofs.FloerNaturality
