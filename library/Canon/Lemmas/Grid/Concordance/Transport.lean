/-
Cluster families under quasi-isomorphisms of the levels of the total filtration.
-/
import Canon.Lemmas.Grid.Concordance.FamilyMap
import Canon.Lemmas.Grid.Concordance.TopClass
import Canon.Lemmas.Grid.Concordance.WeightFamily
import Mathlib.Algebra.CharP.Two

/-!
# Cluster families under quasi-isomorphisms of the levels

A chain map of grid complexes that carries the marked variables to the marked variables, keeps
the Maslov grading and the total levels and is bijective on the homology of every grading of every
level carries the cluster, minus and weight families of a level both ways.  Forwards one
composes; backwards one lifts equations by induction on the power of `u` and on the set of
components.  The
coefficient at the top state is kept as it detects, on cycles of grading zero, whether they
bound.

## Main definitions

* `Grid.Diagram.IsLevelQuasiIso`: the maps in question.

## Main results

* `Grid.Diagram.IsLevelQuasiIso.hasClusterFamily_iff`,
  `Grid.Diagram.IsLevelQuasiIso.hasMinusFamily_iff`,
  `Grid.Diagram.IsLevelQuasiIso.hasWeightFamily_iff`: both diagrams have the same families.
-/

namespace Grid

namespace Diagram

variable {n n' l : ℕ} {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n} {m' : Fin l → Fin n'}

/-- A chain map over the field with two elements that carries the variables of the columns `m t`
to those of the columns `m' t`, keeps the Maslov grading and the total levels, and is bijective
on the homology of every grading of every level. -/
structure IsLevelQuasiIso (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n)
    (m' : Fin l → Fin n')
    (f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
      (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2))) : Prop where
  map_X_smul : ∀ t v, f ((MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v) =
    (MvPolynomial.X (m' t) : MvPolynomial (Fin n') (ZMod 2)) • f v
  map_differential : ∀ v, f (G.differential (ZMod 2) (fun _ => 1) v) =
    G'.differential (ZMod 2) (fun _ => 1) (f v)
  map_maslovPiece : ∀ e, ∀ v ∈ G.maslovPiece (ZMod 2) e, f v ∈ G'.maslovPiece (ZMod 2) e
  map_totalLevel : ∀ K, ∀ v ∈ G.totalLevel K, f v ∈ G'.totalLevel K
  exists_boundary : ∀ K e, ∀ a ∈ G.totalLevel K, a ∈ G.maslovPiece (ZMod 2) e →
    G.differential (ZMod 2) (fun _ => 1) a = 0 →
    (∃ b ∈ G'.totalLevel K, b ∈ G'.maslovPiece (ZMod 2) (e + 1) ∧
      G'.differential (ZMod 2) (fun _ => 1) b = f a) →
    ∃ a' ∈ G.totalLevel K, a' ∈ G.maslovPiece (ZMod 2) (e + 1) ∧
      G.differential (ZMod 2) (fun _ => 1) a' = a
  exists_preimage : ∀ K e, ∀ b ∈ G'.totalLevel K, b ∈ G'.maslovPiece (ZMod 2) e →
    G'.differential (ZMod 2) (fun _ => 1) b = 0 →
    ∃ a ∈ G.totalLevel K, a ∈ G.maslovPiece (ZMod 2) e ∧
      G.differential (ZMod 2) (fun _ => 1) a = 0 ∧
      ∃ b' ∈ G'.totalLevel K, b' ∈ G'.maslovPiece (ZMod 2) (e + 1) ∧
        G'.differential (ZMod 2) (fun _ => 1) b' = f a - b

/-- The total levels increase. -/
private theorem level_mono (G : Diagram n) {K K' : ℤ} (h : K ≤ K')
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hc : c ∈ G.totalLevel K) :
    c ∈ G.totalLevel K' :=
  G.mem_totalLevel_iff.2 fun x a ha => (G.mem_totalLevel_iff.1 hc x a ha).trans h

/-- A variable lowers the total level by one. -/
theorem X_smul_mem_totalLevel (G : Diagram n) (i : Fin n) {K : ℤ}
    {c : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)} (hc : c ∈ G.totalLevel K) :
    (MvPolynomial.X i : MvPolynomial (Fin n) (ZMod 2)) • c ∈ G.totalLevel (K - 1) := by
  refine G.mem_totalLevel_iff.2 fun x a ha => ?_
  rw [Finsupp.smul_apply, smul_eq_mul, MvPolynomial.support_X_mul] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
  have h := G.mem_totalLevel_iff.1 hc x b hb
  simp only [addLeftEmbedding_apply, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib,
    Finsupp.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  linarith

/-- The functional at the top state kills a combination of multiples of variables. -/
private theorem topCoeff_sum_X_smul (G : Diagram n) (μ : Fin l → Fin n) (T : Finset (Fin l))
    (g : Fin l → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) :
    G.topCoeff (∑ t ∈ T, (MvPolynomial.X (μ t) : MvPolynomial (Fin n) (ZMod 2)) • g t) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun t _ => G.topCoeff_X_smul _ _

variable {f : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) →+
  (Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2))}

namespace IsLevelQuasiIso

variable (hf : IsLevelQuasiIso G G' m m' f) (hn : 2 ≤ n) (hn' : 2 ≤ n')

include hf hn hn' in
/-- The coefficient at the top state of a cycle of grading zero is kept. -/
private theorem topCoeff_cycle {z : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hz : z ∈ G.maslovPiece (ZMod 2) 0) (hdz : G.differential (ZMod 2) (fun _ => 1) z = 0) :
    G'.topCoeff (f z) = G.topCoeff z := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn'
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 (G.topCoeff z) with h | h
  · obtain ⟨b, -, hb⟩ := G.exists_differential_eq le_rfl hz hdz h
    rw [h, ← hb, hf.map_differential, topCoeff_differential]
  · refine ((h01 _).resolve_left fun h0 => ?_).trans h.symm
    have hdfz : G'.differential (ZMod 2) (fun _ => 1) (f z) = 0 := by
      rw [← hf.map_differential, hdz, map_zero]
    obtain ⟨b, hb, hdb⟩ := G'.exists_differential_eq le_rfl (hf.map_maslovPiece 0 z hz) hdfz h0
    obtain ⟨a, -, -, ha⟩ := hf.exists_boundary
      (max (∑ x, |G.totalAlexander x|) (∑ x, |G'.totalAlexander x|)) 0 z
      (G.level_mono (le_max_left _ _) (G.mem_totalLevel_sum_abs z)) hz hdz
      ⟨b, G'.level_mono (le_max_right _ _) (G'.mem_totalLevel_sum_abs b), hb, hdb⟩
    rw [← ha, topCoeff_differential] at h
    exact zero_ne_one h

include hf hn hn' in
/-- The coefficients at the top state of the members of a family are kept. -/
theorem topCoeff_map {c : ℤ}
    {v : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hd : ∀ T, G.differential (ZMod 2) (fun _ => 1) (v T) =
      ∑ t ∈ T, (MvPolynomial.X (m t) : MvPolynomial (Fin n) (ZMod 2)) • v (T.erase t))
    (hdeg : ∀ T, v T ∈ G.maslovPiece (ZMod 2) (c - T.card)) (T : Finset (Fin l)) :
    G'.topCoeff (f (v T)) = G.topCoeff (v T) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hn'
  by_cases hT : (T.card : ℤ) = c
  · obtain ⟨z, hz, hdz, y, hy⟩ := G.exists_cycle_of_family hd hdeg hT
    have hfs : f (∑ t ∈ T, (MvPolynomial.X (m t) : MvPolynomial (Fin (p + 2)) (ZMod 2)) • y t) =
        ∑ t ∈ T, (MvPolynomial.X (m' t) : MvPolynomial (Fin (q + 2)) (ZMod 2)) • f (y t) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun t _ => hf.map_X_smul t _
    rw [hy, map_add, map_add, map_add, hfs, topCoeff_sum_X_smul,
      topCoeff_sum_X_smul, add_zero, add_zero]
    exact hf.topCoeff_cycle hn hn' hz hdz
  · rw [G.topCoeff_eq_zero_of_ne (sub_ne_zero.2 (Ne.symm hT)) (hdeg T),
      G'.topCoeff_eq_zero_of_ne (sub_ne_zero.2 (Ne.symm hT))
        (hf.map_maslovPiece _ _ (hdeg T))]

include hf in
/-- An equation for a family lifts, up to defects, over a lift of the equation for its
correction. -/
private theorem exists_lift {c L : ℤ}
    {v u : Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}
    {wu wu₂ z zu : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    {hu hu₂ : Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}
    (hd : ∀ T, G'.familyDiff m' v u T = f (z T)) (hzz : G.familyDiff m z zu = 0)
    (hwu : G.familyDiff m wu wu₂ = zu)
    (hz : ∀ T, z T ∈ G.totalLevel (L - T.card) ∧
      z T ∈ G.maslovPiece (ZMod 2) (c - T.card - 1))
    (hvl : ∀ T, v T ∈ G'.totalLevel (L - T.card) ∧ v T ∈ G'.maslovPiece (ZMod 2) (c - T.card))
    (hwl : ∀ T, wu T ∈ G.totalLevel (L - 1 - T.card) ∧
      wu T ∈ G.maslovPiece (ZMod 2) (c - 2 - T.card))
    (hul : ∀ T, hu T ∈ G'.totalLevel (L - 1 - T.card) ∧
      hu T ∈ G'.maslovPiece (ZMod 2) (c - 1 - T.card))
    (hfu : ∀ T, f (wu T) = u T + G'.familyDiff m' hu hu₂ T) :
    ∃ (w : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
      (h : Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)),
      ∀ T : Finset (Fin l),
        (w T ∈ G.totalLevel (L - T.card) ∧ w T ∈ G.maslovPiece (ZMod 2) (c - T.card) ∧
          G.familyDiff m w wu T = z T) ∧
        h T ∈ G'.totalLevel (L - T.card) ∧ h T ∈ G'.maslovPiece (ZMod 2) (c - T.card + 1) ∧
        f (w T) = v T + G'.familyDiff m' h hu T := by
  suffices hk : ∀ k, ∃ (w : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
      (h : Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)),
      ∀ T : Finset (Fin l), T.card < k →
        (w T ∈ G.totalLevel (L - T.card) ∧ w T ∈ G.maslovPiece (ZMod 2) (c - T.card) ∧
          G.familyDiff m w wu T = z T) ∧
        h T ∈ G'.totalLevel (L - T.card) ∧ h T ∈ G'.maslovPiece (ZMod 2) (c - T.card + 1) ∧
        f (w T) = v T + G'.familyDiff m' h hu T by
    obtain ⟨w, h, hw⟩ := hk (l + 1)
    exact ⟨w, h, fun T => hw T (Nat.lt_succ_of_le (T.card_le_univ.trans_eq (Fintype.card_fin l)))⟩
  intro k
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => 0, fun T hT => absurd hT (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨w, h, ih⟩ := ih
    have hstep : ∀ T : Finset (Fin l), T.card = k → ∃ a b,
        (a ∈ G.totalLevel (L - T.card) ∧ a ∈ G.maslovPiece (ZMod 2) (c - T.card) ∧
          G.differential (ZMod 2) (fun _ => 1) a + familySum m w wu T = z T) ∧
        b ∈ G'.totalLevel (L - T.card) ∧ b ∈ G'.maslovPiece (ZMod 2) (c - T.card + 1) ∧
        f a = v T + (G'.differential (ZMod 2) (fun _ => 1) b + familySum m' h hu T) := by
      intro T hk
      have hsub : ∀ t ∈ T, (T.erase t).card < k ∧ ((T.erase t).card : ℤ) = T.card - 1 :=
        fun t ht => by
          have := Finset.card_erase_add_one ht
          omega
      have hr : ∀ t ∈ T, _ := fun t ht => ih (T.erase t) (hsub t ht).1
      set o := familySum m w wu T + z T with ho
      set s := familySum m' h hu T with hs
      have ho1 : o ∈ G.totalLevel (L - T.card) :=
        add_mem (Submodule.sum_mem _ fun t ht => by
          have := (hsub t ht).2
          exact add_mem (G.level_mono (by omega) (G.X_smul_mem_totalLevel _ (hr t ht).1.1))
            (G.level_mono (by omega) (hwl _).1)) (hz T).1
      have ho2 : o ∈ G.maslovPiece (ZMod 2) (c - T.card - 1) :=
        add_mem (Submodule.sum_mem _ fun t ht => by
          have := (hsub t ht).2
          refine add_mem ?_ ?_
          · convert G.X_smul_mem_maslovPiece (ZMod 2) (m t) (hr t ht).1.2.1 using 2
            omega
          · convert (hwl (T.erase t)).2 using 2
            omega) (hz T).2
      have hs1 : s ∈ G'.totalLevel (L - T.card) := Submodule.sum_mem _ fun t ht => by
        have := (hsub t ht).2
        exact add_mem (G'.level_mono (by omega) (G'.X_smul_mem_totalLevel _ (hr t ht).2.1))
          (G'.level_mono (by omega) (hul _).1)
      have hs2 : s ∈ G'.maslovPiece (ZMod 2) (c - T.card) := Submodule.sum_mem _ fun t ht => by
        have := (hsub t ht).2
        refine add_mem ?_ ?_
        · convert G'.X_smul_mem_maslovPiece (ZMod 2) (m' t) (hr t ht).2.2.1 using 2
          omega
        · convert (hul (T.erase t)).2 using 2
          omega
      have hdo : G.differential (ZMod 2) (fun _ => 1) o = 0 := by
        have h1 := congrFun (G.familyDiff_familyDiff m w wu wu₂) T
        have h2 := congrFun hzz T
        simp only [familyDiff, Pi.zero_apply] at h1 h2
        rw [show familySum m (G.familyDiff m w wu) (G.familyDiff m wu wu₂) T =
            familySum m z zu T from Finset.sum_congr rfl fun t ht => by
          rw [(hr t ht).1.2.2, hwu], map_add, G.differential_differential_two, zero_add] at h1
        rw [ho, map_add]
        linear_combination (norm := abel) h1 + h2 - chain_add_self (familySum m z zu T)
      have hfo : f o = G'.differential (ZMod 2) (fun _ => 1) (v T + s) := by
        have h1 := congrFun (G'.familyDiff_familyDiff m' h hu hu₂) T
        simp only [familyDiff, Pi.zero_apply] at h1
        have h2 := hd T
        rw [familyDiff] at h2
        rw [map_add, G'.differential_differential_two, zero_add] at h1
        rw [ho, map_add, map_familySum f hf.map_X_smul, ← h2, map_add, hs,
          show familySum m' (fun S => f (w S)) (fun S => f (wu S)) T =
            familySum m' (fun S => v S + G'.familyDiff m' h hu S)
              (fun S => u S + G'.familyDiff m' hu hu₂ S) T from
            Finset.sum_congr rfl fun t ht => by simp only [(hr t ht).2.2.2, hfu],
          familySum_add]
        linear_combination (norm := abel) h1 -
          chain_add_self (G'.differential (ZMod 2) (fun _ => 1) (familySum m' h hu T)) +
          chain_add_self (familySum m' v u T)
      obtain ⟨w₀, hw1, hw2, hdw⟩ := hf.exists_boundary _ _ o ho1 ho2 hdo
        ⟨v T + s, add_mem (hvl T).1 hs1,
          by rw [sub_add_cancel]; exact add_mem (hvl T).2 hs2, hfo.symm⟩
      rw [sub_add_cancel] at hw2
      have hcyc : G'.differential (ZMod 2) (fun _ => 1) (f w₀ - (v T + s)) = 0 := by
        rw [map_sub, ← hf.map_differential, hdw, hfo, sub_self]
      obtain ⟨a, ha1, ha2, hda, b, hb1, hb2, hdb⟩ := hf.exists_preimage (L - T.card) (c - T.card)
        (f w₀ - (v T + s)) (sub_mem (hf.map_totalLevel _ _ hw1) (add_mem (hvl T).1 hs1))
        (sub_mem (hf.map_maslovPiece _ _ hw2) (add_mem (hvl T).2 hs2)) hcyc
      refine ⟨w₀ - a, -b, ⟨sub_mem hw1 ha1, sub_mem hw2 ha2, ?_⟩, neg_mem hb1, neg_mem hb2, ?_⟩
      · rw [map_sub, hdw, hda, sub_zero, ho]
        linear_combination (norm := abel) chain_add_self (familySum m w wu T)
      · rw [map_sub, map_neg, hdb]
        abel
    choose! a b ha hb using hstep
    refine ⟨fun T => if T.card = k then a T else w T, fun T => if T.card = k then b T else h T,
      fun T hT => ?_⟩
    have hsum : ∀ {j : ℕ} (μ : Fin l → Fin j)
        (g g' g₂ : Finset (Fin l) → Equiv.Perm (Fin j) →₀ MvPolynomial (Fin j) (ZMod 2)),
        familySum μ (fun S => if S.card = k then g' S else g S) g₂ T = familySum μ g g₂ T :=
      fun μ g g' g₂ => Finset.sum_congr rfl fun t ht => by
        dsimp only; rw [if_neg]
        have := Finset.card_erase_add_one ht
        omega
    simp only [familyDiff, hsum]
    split_ifs with hk
    · exact ⟨ha T hk, hb T hk⟩
    · exact ih T (by omega)

include hf in
/-- An equation for a sequence of families lifts, up to defects, with offsets that increase. -/
private theorem exists_seqLift {c : ℤ} {j : ℕ → ℤ} (hj : ∀ k, j k + 1 ≤ j (k + 1))
    {z : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    {v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}
    (hzz : G.seqDiff m z = 0) (hd : ∀ k T, G'.seqDiff m' v k T = f (z k T))
    (hz : ∀ (k : ℕ) T, z k T ∈ G.totalLevel (j k - T.card) ∧
      z k T ∈ G.maslovPiece (ZMod 2) (c + 2 * k - T.card - 1))
    (hv : ∀ (k : ℕ) T, v k T ∈ G'.totalLevel (j k - T.card) ∧
      v k T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k - T.card)) :
    ∃ (w : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
      (h : ℕ → Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)),
      G.seqDiff m w = z ∧ ∀ (k : ℕ) T,
        (w k T ∈ G.totalLevel (j k - T.card) ∧
          w k T ∈ G.maslovPiece (ZMod 2) (c + 2 * k - T.card)) ∧
        h k T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k + 1 - T.card) ∧
        f (w k T) = v k T + G'.seqDiff m' h k T := by
  let Lift : ℕ → (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ×
      (Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)) → Prop :=
    fun k p => ∃ p₂ : (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ×
      (Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)),
      G.familyDiff m p.1 p₂.1 = prevFamily z k ∧
      (∀ T, p.1 T ∈ G.totalLevel (j k - 1 - T.card) ∧
        p.1 T ∈ G.maslovPiece (ZMod 2) (c + 2 * k - 2 - T.card)) ∧
      (∀ T, p.2 T ∈ G'.totalLevel (j k - 1 - T.card) ∧
        p.2 T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k - 1 - T.card)) ∧
      ∀ T, f (p.1 T) = prevFamily v k T + G'.familyDiff m' p.2 p₂.2 T
  have hstep : ∀ k p, Lift k p → ∃ q, Lift (k + 1) q ∧ G.familyDiff m q.1 p.1 = z k ∧
      ∀ T, (q.1 T ∈ G.totalLevel (j k - T.card) ∧
          q.1 T ∈ G.maslovPiece (ZMod 2) (c + 2 * k - T.card)) ∧
        q.2 T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k + 1 - T.card) ∧
        f (q.1 T) = v k T + G'.familyDiff m' q.2 p.2 T := by
    rintro k p ⟨p₂, h1, h2, h3, h4⟩
    obtain ⟨w, h, hw⟩ := hf.exists_lift (hd k) (congrFun hzz k) h1 (hz k) (hv k) h2 h3 h4
    have h5 : ∀ T, h T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k + 1 - T.card) := fun T => by
      convert (hw T).2.2.1 using 2
      ring
    refine ⟨(w, h), ⟨p, funext fun T => (hw T).1.2.2, fun T => ?_, fun T => ?_,
      fun T => (hw T).2.2.2⟩, funext fun T => (hw T).1.2.2,
      fun T => ⟨⟨(hw T).1.1, (hw T).1.2.1⟩, h5 T, (hw T).2.2.2⟩⟩
    · have := hj k
      exact ⟨G.level_mono (by omega) (hw T).1.1,
        by convert (hw T).1.2.1 using 2; push_cast; ring⟩
    · have := hj k
      exact ⟨G'.level_mono (by omega) (hw T).2.1, by convert h5 T using 2; push_cast; ring⟩
  have h0 : Lift 0 (0, 0) := ⟨(0, 0), G.familyDiff_zero m,
    fun T => ⟨zero_mem _, zero_mem _⟩, fun T => ⟨zero_mem _, zero_mem _⟩,
    fun T => by simp [prevFamily]⟩
  choose! next hnext using hstep
  let seq : ℕ → (Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)) ×
      (Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)) :=
    fun k => Nat.rec (0, 0) next k
  have hseq : ∀ k, Lift k (seq k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact (hnext k _ ih).1
  have hw := fun k => (hnext k _ (hseq k)).2
  refine ⟨fun k => (seq (k + 1)).1, fun k => (seq (k + 1)).2, funext fun k => ?_, fun k T => ?_⟩
  · cases k with
    | zero => exact (hw 0).1
    | succ k => exact (hw (k + 1)).1
  · refine ⟨((hw k).2 T).1, ((hw k).2 T).2.1, ?_⟩
    cases k with
    | zero => exact ((hw 0).2 T).2.2
    | succ k => exact ((hw (k + 1)).2 T).2.2

include hf hn hn' in
/-- A quasi-isomorphism of the levels is a map of families that keeps the level. -/
theorem isFamilyMap (cl : Fin l → ℕ) :
    IsFamilyMap G G' m m' cl cl 0 (fun v T => f (v T)) where
  map_add _ _ := funext fun _ => map_add f _ _
  commutes v u T := (map_familyDiff f hf.map_X_smul hf.map_differential v u T).symm
  level v L hl T := by
    rw [add_zero]
    exact hf.map_totalLevel _ _ (hl T)
  degree v e hd T := hf.map_maslovPiece _ _ (hd T)
  topCoeff_eq v L hv T := by
    rw [hf.topCoeff_map hn hn' hv.differential hv.degree T]
    exact hv.topCoeff_eq T

include hf hn hn' in
/-- The lift of a cluster family is one. -/
private theorem isClusterFamily_of_lift {cl : Fin l → ℕ} {L : ℤ}
    {v h : Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}
    {w : Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2)}
    (hv : G'.IsClusterFamily m' cl L v)
    (hw : ∀ T, (w T ∈ G.totalLevel (L - T.card) ∧
          w T ∈ G.maslovPiece (ZMod 2) ((numClusters cl : ℤ) - T.card) ∧
          G.familyDiff m w 0 T = 0) ∧
        f (w T) = v T + G'.familyDiff m' h 0 T) :
    G.IsClusterFamily m cl L w where
  differential := familyBoundary_zero_iff.1 (familyBoundary_iff.2 (funext fun T => (hw T).1.2.2))
  level T := (hw T).1.1
  degree T := (hw T).1.2.1
  topCoeff_eq T := by
    have h1 := hf.topCoeff_map hn hn'
      (familyBoundary_zero_iff.1 (familyBoundary_iff.2 (funext fun T => (hw T).1.2.2)))
      (fun T => (hw T).1.2.1) T
    rw [(hw T).2] at h1
    simp only [familyDiff, familySum, Pi.zero_apply, add_zero] at h1
    rw [map_add, map_add, topCoeff_differential, topCoeff_sum_X_smul, add_zero, add_zero] at h1
    rw [← h1]
    exact hv.topCoeff_eq T

include hf hn hn' in
/-- **A quasi-isomorphism of the levels keeps the cluster families.** -/
theorem hasClusterFamily_iff (cl : Fin l → ℕ) (L : ℤ) :
    G.HasClusterFamily m cl L ↔ G'.HasClusterFamily m' cl L := by
  refine ⟨fun h => by simpa using (hf.isFamilyMap hn hn' cl).hasClusterFamily h, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨w, h, hw⟩ := hf.exists_lift (c := (numClusters cl : ℤ)) (L := L) (z := 0) (zu := 0)
    (wu := 0) (wu₂ := 0) (hu := 0) (hu₂ := 0)
    (fun T => (congrFun (familyBoundary_iff.1 hv.familyBoundary) T).trans (map_zero f).symm)
    (G.familyDiff_zero m) (G.familyDiff_zero m) (fun T => ⟨zero_mem _, zero_mem _⟩)
    (fun T => ⟨hv.level T, hv.degree T⟩) (fun T => ⟨zero_mem _, zero_mem _⟩)
    (fun T => ⟨zero_mem _, zero_mem _⟩) (fun T => by simp)
  exact ⟨w, hf.isClusterFamily_of_lift hn hn' hv fun T => ⟨(hw T).1, (hw T).2.2.2⟩⟩

include hf hn hn' in
/-- A minus family lifts, up to the defect of a sequence. -/
private theorem exists_isMinusFamily_lift {cl : Fin l → ℕ} {L : ℤ}
    {v : ℕ → Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)}
    (hv : G'.IsMinusFamily m' cl L v) :
    ∃ (w : ℕ → Finset (Fin l) → Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) (ZMod 2))
      (h : ℕ → Finset (Fin l) → Equiv.Perm (Fin n') →₀ MvPolynomial (Fin n') (ZMod 2)),
      G.IsMinusFamily m cl L w ∧ ∀ (k : ℕ) T,
        h k T ∈ G'.maslovPiece (ZMod 2) ((numClusters cl : ℤ) + 2 * k + 1 - T.card) ∧
        f (w k T) = v k T + G'.seqDiff m' h k T := by
  obtain ⟨w, h, hwd, hw⟩ := hf.exists_seqLift (z := 0) (c := (numClusters cl : ℤ))
    (j := fun k => L + k) (fun k => by push_cast; omega)
    (funext fun k => by cases k <;> exact G.familyDiff_zero m)
    (fun k T => (congrFun (congrFun hv.seqDiff_eq_zero k) T).trans (map_zero f).symm)
    (fun k T => ⟨zero_mem _, zero_mem _⟩) (fun k T => ⟨hv.level k T, hv.degree k T⟩)
  refine ⟨w, h, ⟨hf.isClusterFamily_of_lift hn hn' hv.zero (h := h 0) fun T => ?_, fun k => ?_,
    fun k T => (hw k T).1.1, fun k T => (hw k T).1.2⟩, fun k T => (hw k T).2⟩
  · refine ⟨⟨by simpa using (hw 0 T).1.1, by simpa using (hw 0 T).1.2,
      congrFun (congrFun hwd 0) T⟩, (hw 0 T).2.2⟩
  · exact familyBoundary_iff.2 (congrFun hwd (k + 1))

include hf hn hn' in
/-- **A quasi-isomorphism of the levels keeps the minus families.** -/
theorem hasMinusFamily_iff (cl : Fin l → ℕ) (L : ℤ) :
    G.HasMinusFamily m cl L ↔ G'.HasMinusFamily m' cl L := by
  refine ⟨fun h => by simpa using (hf.isFamilyMap hn hn' cl).hasMinusFamily h, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨w, -, hw, -⟩ := hf.exists_isMinusFamily_lift hn hn' hv
  exact ⟨w, hw⟩

include hf hn hn' in
/-- **A quasi-isomorphism of the levels keeps the weight families** of increasing offsets: the
members lift, and so does the sequence whose defect is their difference from a lifted minus
family, as a cycle that bounds downstairs bounds upstairs. -/
theorem hasWeightFamily_iff {p : ℕ} {j : ℕ → ℤ} (hj : ∀ k, j k + 1 ≤ j (k + 1))
    (cl : Fin l → ℕ) (L : ℤ) :
    G.HasWeightFamily m cl p j L ↔ G'.HasWeightFamily m' cl p j L := by
  refine ⟨fun h => by simpa using (hf.isFamilyMap hn hn' cl).hasWeightFamily h, ?_⟩
  rintro ⟨L₀, v, g, hv, hg, hl⟩
  set c : ℤ := (numClusters cl : ℤ) - 2 * p with hc
  -- the weight family lifts
  set V := shiftSeq p v + G'.seqDiff m' g
  have hgd : ∀ (k : ℕ) T, g k T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k + 1 - T.card) :=
    fun k T => by convert hg k T using 2; rw [hc]; ring
  have hVd : ∀ (k : ℕ) T, V k T ∈ G'.maslovPiece (ZMod 2) (c + 2 * k - T.card) := fun k T => by
    refine add_mem ?_ (seqDiff_mem_maslovPiece hgd k T)
    convert hv.shiftSeq_mem_maslovPiece p k T using 2
    rw [hc]
    ring
  have hVz : G'.seqDiff m' V = 0 := by
    rw [seqDiff_add, seqDiff_seqDiff, seqDiff_shiftSeq, hv.seqDiff_eq_zero, add_zero]
    funext k
    simp [shiftSeq]
  obtain ⟨w, h₁, hwd, hw⟩ := hf.exists_seqLift (z := 0) (v := V) (c := c)
    (j := fun k => L + j k) (fun k => by have := hj k; omega)
    (funext fun k => by cases k <;> exact G.familyDiff_zero m)
    (fun k T => (congrFun (congrFun hVz k) T).trans (map_zero f).symm)
    (fun k T => ⟨zero_mem _, zero_mem _⟩) (fun k T => ⟨hl k T, hVd k T⟩)
  -- so does the minus family
  obtain ⟨w₀, h₀, hw₀, hwh⟩ := hf.exists_isMinusFamily_lift hn hn' hv
  -- and their difference is the defect of a sequence
  set z := w + shiftSeq p w₀
  set u := g + h₁ + shiftSeq p h₀
  have hfw : ∀ k T, f (shiftSeq p w₀ k T) = shiftSeq p v k T + shiftSeq p (G'.seqDiff m' h₀) k T :=
    fun k T => by
      by_cases hk : p ≤ k
      · simp only [shiftSeq, if_pos hk, (hwh _ T).2]
      · simp only [shiftSeq, if_neg hk, Pi.zero_apply, map_zero, add_zero]
  have hzz : G.seqDiff m z = 0 := by
    rw [seqDiff_add, hwd, seqDiff_shiftSeq, hw₀.seqDiff_eq_zero, zero_add]
    funext k
    simp [shiftSeq]
  have hzu : ∀ k T, G'.seqDiff m' u k T = f (z k T) := fun k T => by
    rw [seqDiff_add, seqDiff_add, seqDiff_shiftSeq]
    simp only [z, V, Pi.add_apply, map_add, (hw k T).2.2, hfw]
    linear_combination (norm := abel) -chain_add_self (shiftSeq p v k T)
  set B : ℤ := ∑ x, |G.totalAlexander x| + ∑ x, |G'.totalAlexander x| + l with hB
  have hle : ∀ (T : Finset (Fin l)) (k : ℕ),
      ∑ x, |G.totalAlexander x| ≤ B + k - T.card ∧ ∑ x, |G'.totalAlexander x| ≤ B + k - T.card :=
    fun T k => by
      have h1 : (T.card : ℤ) ≤ l := by
        exact_mod_cast T.card_le_univ.trans_eq (Fintype.card_fin l)
      have h2 : (0 : ℤ) ≤ ∑ x, |G.totalAlexander x| := Finset.sum_nonneg fun x _ => abs_nonneg _
      have h3 : (0 : ℤ) ≤ ∑ x, |G'.totalAlexander x| := Finset.sum_nonneg fun x _ => abs_nonneg _
      omega
  obtain ⟨g', u', hg', hg''⟩ := hf.exists_seqLift (z := z) (v := u) (c := c + 1)
    (j := fun k => B + k) (fun k => by push_cast; omega) hzz hzu
    (fun k T => ⟨G.level_mono (hle T k).1 (G.mem_totalLevel_sum_abs _), by
      refine add_mem ?_ ?_
      · convert (hw k T).1.2 using 2
        ring
      · convert hw₀.shiftSeq_mem_maslovPiece p k T using 2
        rw [hc]
        ring⟩)
    (fun k T => ⟨G'.level_mono (hle T k).2 (G'.mem_totalLevel_sum_abs _), by
      refine add_mem (add_mem ?_ ?_) ?_
      · convert hgd k T using 2
        ring
      · convert (hw k T).2.1 using 2
        ring
      · by_cases hk : p ≤ k
        · rw [shiftSeq, if_pos hk]
          convert (hwh (k - p) T).1 using 2
          rw [hc, Nat.cast_sub hk]
          ring
        · rw [shiftSeq, if_neg hk]
          exact zero_mem _⟩)
  refine ⟨L₀, w₀, g', hw₀, fun k T => ?_, fun k T => ?_⟩
  · convert (hg'' k T).1.2 using 2
    rw [hc]
    ring
  · rw [hg']
    convert (hw k T).1.1 using 1
    simp only [z, Pi.add_apply]
    linear_combination (norm := abel) chain_add_self (shiftSeq p w₀ k T)

end IsLevelQuasiIso

end Diagram

end Grid
