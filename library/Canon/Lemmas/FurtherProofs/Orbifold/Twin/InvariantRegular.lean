/-
Regular perturbations by twin traces which automorphisms keep.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.ZeroSets
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Kept
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Strata

/-!
# Regular perturbations which automorphisms keep

An automorphism of a bundle multiplies twin traces by signs.  Let the flat connections on a bundle
over a closed three-orbifold be irreducible over the region where the second loops lie.  Then some
small perturbation by cylinder functions which do not change under finitely many such signs makes
the critical connections non-degenerate.  So finitely many automorphisms keep such a perturbation.

## Main results

* `FurtherProofs.Orbifold.TwinBundle.exists_isRegular_of_isSign`: signs.
* `FurtherProofs.Orbifold.TwinBundle.exists_isRegular_of_isTurn`: automorphisms.
-/

open scoped Manifold Quaternion RealInnerProductSpace symmDiff
open Set TopologicalSpace
open InstantonFloer.Closed (OrientedFrame IsConnection)

noncomputable section

namespace FurtherProofs.Orbifold.TwinBundle

open OrbifoldSpace RegularPart

/-- Multiplication by one of finitely many signs permutes their products. -/
private theorem mul_prod_eq {M κ : Type*} [CommMonoid M] [DecidableEq κ] {ψ : κ → M} {k : κ}
    (h : ψ k * ψ k = 1) (s : Finset κ) : ψ k * ∏ j ∈ s, ψ j = ∏ j ∈ s ∆ {k}, ψ j := by
  by_cases hk : k ∈ s
  · have h1 : s ∆ {k} = s.erase k := by
      ext j
      by_cases hj : j = k <;> simp [Finset.mem_symmDiff, hj, hk]
    rw [h1, ← Finset.mul_prod_erase s ψ hk, ← mul_assoc, h, one_mul]
  · have h1 : s ∆ {k} = insert k s := by
      ext j
      by_cases hj : j = k <;> simp [Finset.mem_symmDiff, hj, hk]
    rw [h1, Finset.prod_insert hk]

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [ConnectedSpace X]
  [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {R : Set X}

/-- **Small perturbations by twin traces which do not tell signs apart** make the critical
connections non-degenerate.  The weights are small, by any measure `N` of the data. -/
theorem exists_isRegular_of_isSign (Y : TwinBundle T e R) (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    (hirr : ∀ a, (0 : SliceTerm Y.bundle).IsCritical a → Y.bundle.IsIrreducibleOver R a)
    {κ : Type*} [Finite κ] {ψ : κ → (ℝ → U) → ℝ}
    (hψ : ∀ k, IsSign {y : U | y.1.1 ∈ R} (ψ k)) {ε : ℝ} (hε : 0 < ε)
    (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      (∀ t ∈ π, ∀ k χ A, IsConnection A → t.2.eval e (χ * ψ k) A = t.2.eval e χ A) ∧
        ∀ S, Y.IsTerm π S → S.IsRegular ∧
          ∀ a, S.IsCritical a → Y.bundle.IsIrreducibleOver R a := by
  classical
  cases nonempty_fintype κ
  have : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional (𝓡 3)
  let V := Y.trivialization
  let σ (s : Finset κ) : (ℝ → U) → ℝ := ∏ k ∈ s, ψ k
  have hσ (s : Finset κ) : IsSign {y : U | y.1.1 ∈ R} (Y.sign * σ s) :=
    Y.isSign.mul (Finset.prod_induction _ _ (fun _ _ => .mul) isSign_one fun k _ => hψ k)
  choose Q hQ using fun D : TwinData {y : U | y.1.1 ∈ R} => Y.exists_isTerm [(1, D)]
  -- sums over the signs
  choose D' hD' using fun D : TwinData {y : U | y.1.1 ∈ R} => D.exists_eval_eq_sum e σ
  choose E hE using fun (s : Finset κ) (D : TwinData {y : U | y.1.1 ∈ R}) =>
    D.exists_eval_eq_sum e fun _ : Unit => σ s
  have hfun (D : TwinData {y : U | y.1.1 ∈ R}) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (ha : Y.bundle.IsConnection a) : (Q D).function a = D.eval e Y.sign (V.connection a) := by
    simp [(hQ D).function_eq ha, eval, V]
  have hfunE (s : Finset κ) (D : TwinData {y : U | y.1.1 ∈ R})
      {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : Y.bundle.IsConnection a) :
      (Q (E s D)).function a = D.eval e (Y.sign * σ s) (V.connection a) := by
    rw [hfun _ ha, hE _ _ _ _ (V.isConnection_connection ha), Fintype.sum_unique]
  have hfunD (D : TwinData {y : U | y.1.1 ∈ R}) {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      (ha : Y.bundle.IsConnection a) :
      (Q (D' D)).function a = ∑ s, D.eval e (Y.sign * σ s) (V.connection a) := by
    rw [hfun _ ha, hD' _ _ _ (V.isConnection_connection ha)]
  -- differences for two signs
  let Z (s : Finset κ) (D : TwinData {y : U | y.1.1 ∈ R}) : SliceTerm Y.bundle :=
    Q (E s D) + (-1 : ℝ) • Q (E ∅ D)
  have hfunZ (s : Finset κ) (D : TwinData {y : U | y.1.1 ∈ R})
      {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : Y.bundle.IsConnection a) :
      (Z s D).function a = D.eval e (Y.sign * σ s) (V.connection a) -
        D.eval e (Y.sign * σ ∅) (V.connection a) := by
    rw [SliceTerm.add_function, SliceTerm.smul_function, hfunE s D ha, hfunE ∅ D ha, neg_one_mul,
      sub_eq_add_neg]
  obtain ⟨ρ, hρ, hρi⟩ := V.exists_forall_isIrreducibleOver hU hR hR' hR0 hirr
  obtain ⟨π, hπ, hP⟩ := SliceTerm.exists_isRegular_of_zeros (S := 0) (R := fun D => Q (D' D))
    (𝒵 := fun s => range (Z s)) hρ (fun P hP a ha u hu h => by
      have hi := hρi P (fun a ha x => (congrArg norm (sub_zero (P.toFun a x))).symm.trans_le
        ((hP a ha).1 x)) a ha
      have hb := isConnection_snd u
      have hd (s : Finset κ) (D : TwinData {y : U | y.1.1 ∈ R}) :=
        ((Q (E s D)).hasDerivAt_function_pair ha.1 u).congr_of_eventuallyEq
          (.of_forall fun r => (hfunE s D ((ha.1.line hb).isConnection r)).symm)
      refine hi.eq_zero_of_hessian hR0 ha hu fun h1 => by_contra fun h2 => ?_
      obtain ⟨D, hD⟩ := V.exists_sum_deriv_eval_ne_zero hU hR hR' hR0 hσ ∅ ha.1 hi hb h1 h2
        fun s hs D => by
          rw [(hd s D).deriv, (hd ∅ D).deriv, ← sub_eq_zero]
          refine (((hd s D).sub (hd ∅ D)).unique (((Z s D).hasDerivAt_function_pair ha.1
            u).congr_of_eventuallyEq (.of_forall fun r =>
              (hfunZ s D ((ha.1.line hb).isConnection r)).symm))).trans
                (h _ (.inr ⟨s, ⟨D, rfl⟩, forall_mem_range.2 fun D => ?_⟩))
          rw [hfunZ s D ha.1, hs D, sub_self]
      refine hD ?_
      simp only [(hd _ D).deriv]
      exact ((HasDerivAt.fun_sum fun s _ => hd s D).unique
        (((Q (D' D)).hasDerivAt_function_pair ha.1 u).congr_of_eventuallyEq (.of_forall fun r =>
          (hfunD D ((ha.1.line hb).isConnection r)).symm))).trans (h _ (.inl ⟨D, rfl⟩)))
    (fun s => forall_mem_range.2 fun D => by
      obtain ⟨t, ht⟩ := D.exists_sq_sub_le e (hR.preimage (by fun_prop)) (hσ s) (hσ ∅)
      refine ⟨t, fun a ha h => ?_, fun a ha => ?_⟩
      · rw [hfunD t ha]
        exact Finset.sum_eq_zero fun _ _ => (ht _ (V.isConnection_connection ha)).2.2
          (fun D => sub_eq_zero.1 ((hfunZ s D ha).symm.trans (h _ ⟨D, rfl⟩))) _
      · obtain ⟨h1, h2, -⟩ := ht _ (V.isConnection_connection ha)
        rw [hfunD t ha, hfunZ s D ha]
        exact h2.trans (Finset.single_le_sum (f := fun s => t.eval e (Y.sign * σ s) _)
          (fun _ _ => h1 _) (Finset.mem_univ s)))
    (lt_min hε hρ) fun D => N (D' D)
  refine ⟨π.map fun t => (t.1, D' t.2), ?_, ?_, fun S hS => ?_⟩
  · simpa [Function.comp_def] using hπ.trans (min_le_left _ _)
  · simp only [List.mem_map]
    rintro _ ⟨t, -, rfl⟩ k χ A hA
    have hψk : ψ k * ψ k = 1 := funext fun y => by
      rcases (hψ k).eq_one_or y with h | h <;> simp [h]
    rw [hD' _ _ _ hA, hD' _ _ _ hA]
    refine Fintype.sum_equiv (symmDiff_left_involutive {k}).toPerm _ _ fun s => ?_
    rw [mul_assoc]
    exact congrArg (fun ψ => t.2.eval e (χ * ψ) A) (mul_prod_eq hψk s)
  · obtain ⟨h1, h2⟩ := hP S fun a ha => by
      rw [hS.function_eq ha]
      simp [eval, SliceTerm.zero_function, hfun _ ha, V, Function.comp_def]
    exact ⟨h2, hρi S fun a ha x => (congrArg norm (sub_zero (S.toFun a x))).symm.trans_le
      (((h1 a ha).1 x).trans (min_le_right _ _))⟩

/-- **Small perturbations by twin traces which finitely many automorphisms keep** make the critical
connections non-degenerate.  The weights are small, by any measure `N` of the data. -/
theorem exists_isRegular_of_isTurn (Y : TwinBundle T e R) (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    (hirr : ∀ a, (0 : SliceTerm Y.bundle).IsCritical a → Y.bundle.IsIrreducibleOver R a)
    {κ : Type*} [Finite κ] {Φ : κ → X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : κ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : ∀ k, Y.bundle.IsTurn Y.bundle (Φ k) (b k))
    {ε : ℝ} (hε : 0 < ε) (N : TwinData {y : U | y.1.1 ∈ R} → ℝ) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), (π.map fun t => |t.1| * N t.2).sum ≤ ε ∧
      ∀ S, Y.IsTerm π S → S.IsRegular ∧ (∀ k, (h k).Keeps S.toFun) ∧
        ∀ a, S.IsCritical a → Y.bundle.IsIrreducibleOver R a := by
  choose ψ hψ _ hψe using fun k => (h k).exists_isSign_eval_carry Y.trivialization R
  obtain ⟨π, hπ, hπe, hS⟩ := Y.exists_isRegular_of_isSign hU hR hR' hR0 hirr hψ hε N
  exact ⟨π, hπ, fun S hπS => ⟨(hS S hπS).1, fun k => hπS.keeps_of_eval_eq (h k) fun t ht a ha =>
    (hψe k Y.isSign t.2 ha).trans (hπe t ht k _ _ (Y.trivialization.isConnection_connection ha)),
      (hS S hπS).2⟩⟩

end FurtherProofs.Orbifold.TwinBundle
