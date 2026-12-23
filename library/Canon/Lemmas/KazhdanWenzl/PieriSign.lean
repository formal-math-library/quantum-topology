import Canon.Lemmas.KazhdanWenzl.PieriChain
import Canon.Lemmas.KazhdanWenzl.PieriModule
import Canon.Lemmas.KazhdanWenzl.TowerHecke

/-!
# Sign vectors live on the chain

Let `P` be a Pieri system for an object `X`, `lc` a chain of labels and `T` a tower on the
endomorphism algebras of the tensor powers of `X` whose idempotents are the idempotent of the
chain placed on the last two factors. A morphism `w : P.T m μ ⟶ lpow X m` is a sign vector if
it is fixed by all the idempotents `T.ePos m i` of the level `m`; in the Hecke algebra these
are the vectors on which every generator acts by `-1`.

* `KazhdanWenzl.PieriSystem.eq_chain_of_sign`: a nonzero sign vector exists only at the labels
  of the chain: `μ = lc.c m`, and the chain has not stopped before the level `m`.
* `KazhdanWenzl.PieriSystem.eq_chain_of_trivial`: the same for the vectors killed by all the
  idempotents and a chain of the complementary tower.
* `KazhdanWenzl.PieriSystem.eq_chain_of_forall_T_eq_neg`,
  `KazhdanWenzl.PieriSystem.eq_chain_of_forall_T_eq`: the two statements in terms of the Hecke
  homomorphism of the tower, for the vectors on which every generator acts by `-1`,
  respectively by `q`.

The proof is an induction over the levels. By the branching rule a sign vector of level
`m + 1` is made of sign vectors of level `m`, which live on the label `lc.c m`, where the
multiplicity is one; so `w` is fixed by `z m ▷ X`, for the idempotent `z m` of the chain. The
corner relation of the chain, `(z m ▷ X) e (z m ▷ X) = s (z m ▷ X) + (1 - s) z (m + 1)`, then
gives `w = s w + (1 - s) w z (m + 1)`, and `s ≠ 1`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {I : ℕ → Type}
  [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop}

namespace PieriSystem

variable (P : PieriSystem k X I edge) {M : ℕ∞} (lc : LabelChain edge M)

/-- Up to the level `M`, the idempotent of a chain of labels fixes the morphisms from the
object of the label of the chain to the tensor power. -/
theorem comp_ladder_z {m : ℕ} (hm : (m : ℕ∞) ≤ M) {i : I m} (hi : i = lc.c m)
    (v : P.T m i ⟶ lpow X m) : v ≫ (P.ladder lc).z m = v := by
  subst hi
  obtain ⟨d, rfl⟩ := (P.exists_eq_smul_incl lc m hm).1 v
  rw [(P.ladder lc).z_of_le hm, Linear.smul_comp, ← Category.assoc,
    (P.ladder lc).incl_proj m hm, Category.id_comp]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The idempotent of level `m` of a chain of labels kills the morphisms from the objects of
the labels that are not the label of the chain, and all morphisms if the chain has stopped
before the level `m`. -/
theorem comp_ladder_z_eq_zero {m : ℕ} {i : I m} (h : ¬ ((m : ℕ∞) ≤ M ∧ i = lc.c m))
    (v : P.T m i ⟶ lpow X m) : v ≫ (P.ladder lc).z m = 0 := by
  by_cases hm : (m : ℕ∞) ≤ M
  · rw [(P.ladder lc).z_of_le hm, ← Category.assoc,
      (P.orth m).eq_zero (fun hi => h ⟨hm, hi⟩) (v ≫ (P.ladder lc).proj m), Limits.zero_comp]
  · rw [(P.ladder lc).z_of_not_le hm, Limits.comp_zero]

/-- **Sign vectors live on the chain.** Let `T` be a tower on the endomorphism algebras of the
tensor powers of `X`, with the inclusions `x ↦ x ▷ X` and with the idempotent of a chain of
labels, placed on the last two factors, as its idempotents; suppose that the partial traces
of the idempotent and of the identity differ. If a nonzero morphism `w` from the object of a
label `μ` of level `m ≥ 1` to the `m`-th tensor power is fixed by all the idempotents of the
level `m`, then `μ` is the label of the chain, and the chain has not stopped before the level
`m`. -/
theorem eq_chain_of_sign (hM : 1 ≤ M) (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.e m = lastTwo (P.chainIdem lc) (lpow X m)) (hηd : T.η ≠ T.d) {m : ℕ}
    (hm : 1 ≤ m) (μ : I m) (w : P.T m μ ⟶ lpow X m) (hw : w ≠ 0)
    (hsign : ∀ i, i + 1 < m → w ≫ T.ePos m i = w) : (m : ℕ∞) ≤ M ∧ μ = lc.c m := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨by exact_mod_cast hM, ?_⟩
    obtain ⟨i, hi⟩ : ∃ i, edge 0 i μ := by
      by_contra hcon
      have : IsEmpty {i : I 0 // edge 0 i μ} := ⟨fun i => hcon ⟨i.1, i.2⟩⟩
      apply hw
      rw [← (P.branching 0 μ).apply_symm_apply w, Subsingleton.elim ((P.branching 0 μ).symm w) 0,
        map_zero]
    rw [(P.root_unique i).trans (P.root_unique (lc.c 0)).symm] at hi
    exact (lc.succ_zero μ).mp hi
  | succ m hm ih =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    -- the components of `w` at the labels joined to `μ`
    obtain ⟨f, rfl⟩ : ∃ f, P.branching (j + 1) μ f = w :=
      ⟨_, (P.branching (j + 1) μ).apply_symm_apply w⟩
    -- they are sign vectors of the level below
    have hA : ∀ (l : {i : I (j + 1) // edge (j + 1) i μ}) (i : ℕ), i + 1 < j + 1 →
        f l ≫ T.ePos (j + 1) i = f l := by
      intro l i hi
      have h1 := hsign i (by omega)
      rw [T.ePos_succ_of_ne (by omega), hι] at h1
      have h2 := (P.branching_comp (j + 1) μ f (T.ePos (j + 1) i)).trans h1
      exact congrFun ((P.branching (j + 1) μ).injective h2) l
    have hB : ∀ l : {i : I (j + 1) // edge (j + 1) i μ}, f l ≠ 0 →
        ((j + 1 : ℕ) : ℕ∞) ≤ M ∧ l.1 = lc.c (j + 1) := fun l hl =>
      ih l.1 (f l) hl (hA l)
    obtain ⟨l₀, hl₀⟩ : ∃ l, f l ≠ 0 := by
      by_contra hcon
      apply hw
      rw [show f = 0 from funext fun l => not_not.mp fun h => hcon ⟨l, h⟩, map_zero]
    have hjM : ((j + 1 : ℕ) : ℕ∞) ≤ M := (hB l₀ hl₀).1
    -- so `w` is fixed by the idempotent of the chain of the level below
    have hC : ∀ l : {i : I (j + 1) // edge (j + 1) i μ},
        f l ≫ (P.ladder lc).z (j + 1) = f l := by
      intro l
      by_cases hl : f l = 0
      · rw [hl, Limits.zero_comp]
      · exact P.comp_ladder_z lc hjM (hB l hl).2 (f l)
    have hD : P.branching (j + 1) μ f ≫ (P.ladder lc).z (j + 1) ▷ X = P.branching (j + 1) μ f :=
      (P.branching_comp (j + 1) μ f ((P.ladder lc).z (j + 1))).symm.trans
        (congrArg _ (funext hC))
    -- and by the idempotent on the last two factors
    have hE : P.branching (j + 1) μ f ≫ lastTwo (P.chainIdem lc) (lpow X j) =
        P.branching (j + 1) μ f := by
      have h1 := hsign j (by omega)
      rwa [T.ePos_last, hTe] at h1
    -- the corner relation
    have hcorner := (P.ladder lc).corner (P.chainIdem lc) (P.lastTwo_comp_z lc j) hjM
    have hs : (P.ladder lc).s (P.chainIdem lc) j ≠ 1 :=
      ((P.ladder lc).chain T (P.chainIdem lc) hι hTe (P.lastTwo_chainIdem lc)
        (P.lastTwo_comp_z lc) hM (j + 1) hjM).s_ne_one hηd (Nat.lt_succ_self j)
    have h1 : P.branching (j + 1) μ f ≫ (P.ladder lc).z (j + 1) ▷ X ≫
        lastTwo (P.chainIdem lc) (lpow X j) ≫ (P.ladder lc).z (j + 1) ▷ X =
        P.branching (j + 1) μ f := by
      rw [← Category.assoc, hD, ← Category.assoc, hE, hD]
    rw [hcorner, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, hD] at h1
    have h2 : P.branching (j + 1) μ f ≫ (P.ladder lc).z (j + 2) = P.branching (j + 1) μ f := by
      have h3 : (1 - (P.ladder lc).s (P.chainIdem lc) j) •
          (P.branching (j + 1) μ f ≫ (P.ladder lc).z (j + 2)) =
          (1 - (P.ladder lc).s (P.chainIdem lc) j) • P.branching (j + 1) μ f :=
        (eq_sub_of_add_eq' h1).trans (by rw [sub_smul, one_smul])
      exact smul_right_injective _ (sub_ne_zero.mpr (Ne.symm hs)) h3
    by_contra hcon
    exact hw (h2.symm.trans (P.comp_ladder_z_eq_zero lc hcon _))

/-- **Trivial vectors live on the chain.** Let `T` be a tower on the endomorphism algebras of
the tensor powers of `X`, with the inclusions `x ↦ x ▷ X`, such that the idempotents of its
complementary tower are the idempotent of a chain of labels, placed on the last two factors;
suppose that the partial trace of the idempotent of `T` is not zero. If a nonzero morphism `w`
from the object of a label `μ` of level `m ≥ 1` to the `m`-th tensor power is killed by all
the idempotents of `T` of the level `m`, then `μ` is the label of the chain, and the chain has
not stopped before the level `m`. -/
theorem eq_chain_of_trivial (hM : 1 ≤ M) (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.compl.e m = lastTwo (P.chainIdem lc) (lpow X m)) (hη : T.η ≠ 0) {m : ℕ}
    (hm : 1 ≤ m) (μ : I m) (w : P.T m μ ⟶ lpow X m) (hw : w ≠ 0)
    (hzero : ∀ i, i + 1 < m → w ≫ T.ePos m i = 0) : (m : ℕ∞) ≤ M ∧ μ = lc.c m := by
  refine P.eq_chain_of_sign lc hM T.compl hι hTe ?_ hm μ w hw fun i hi => ?_
  · rw [Tower.compl_η, Tower.compl_d]
    exact fun h => hη (sub_eq_self.mp h)
  · rw [T.compl_ePos hi]
    have h1 : w ≫ (1 - T.ePos m i : End (lpow X m)) = w ≫ 𝟙 (lpow X m) - w ≫ T.ePos m i :=
      Preadditive.comp_sub _ _ _
    rw [h1, hzero i hi, Category.comp_id, sub_zero]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The composite of a morphism with the image `q - (1 + q) e` of a generator of the Hecke
algebra. -/
theorem comp_heckeHom_T (T : Tower k (fun m => End (lpow X m))) (q : k)
    (hq : T.τ * (1 + q) ^ 2 = q) {m : ℕ} (i : Fin (m - 1)) {Y : C} (w : Y ⟶ lpow X m) :
    w ≫ T.heckeHom q hq m (HeckeAlgebraB.T (q - 1) q i) =
      q • w - (1 + q) • (w ≫ T.ePos m i) := by
  rw [T.heckeHom_T]
  have e1 : w ≫ (q • (1 : End (lpow X m)) - (1 + q) • T.ePos m i) =
      w ≫ (q • (1 : End (lpow X m))) - w ≫ ((1 + q) • T.ePos m i) :=
    Preadditive.comp_sub _ _ _
  have e2 : w ≫ (q • (1 : End (lpow X m))) = q • w :=
    (Linear.comp_smul _ _ _ w q (𝟙 (lpow X m))).trans (by rw [Category.comp_id])
  have e3 : w ≫ ((1 + q) • T.ePos m i) = (1 + q) • (w ≫ T.ePos m i) :=
    Linear.comp_smul _ _ _ _ _ _
  rw [e1, e2, e3]

/-- **Sign vectors live on the chain**, in terms of the Hecke algebra: if every generator acts
by `-1` on a nonzero morphism from the object of a label `μ` of level `m ≥ 1` to the `m`-th
tensor power, then `μ` is the label of the chain. -/
theorem eq_chain_of_forall_T_eq_neg (hM : 1 ≤ M) (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.e m = lastTwo (P.chainIdem lc) (lpow X m)) (hηd : T.η ≠ T.d) (q : k)
    (hq : T.τ * (1 + q) ^ 2 = q) {m : ℕ} (hm : 1 ≤ m) (μ : I m) (w : P.T m μ ⟶ lpow X m)
    (hw : w ≠ 0)
    (hsign : ∀ i : Fin (m - 1), w ≫ T.heckeHom q hq m (HeckeAlgebraB.T (q - 1) q i) = -w) :
    (m : ℕ∞) ≤ M ∧ μ = lc.c m := by
  have hq1 : 1 + q ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hq
    rw [← hq, add_zero] at h0
    exact one_ne_zero h0
  refine P.eq_chain_of_sign lc hM T hι hTe hηd hm μ w hw fun i hi => ?_
  have h := hsign ⟨i, by omega⟩
  rw [comp_heckeHom_T T q hq] at h
  change q • w - (1 + q) • (w ≫ T.ePos m i) = -w at h
  have h2 : (1 + q) • (w ≫ T.ePos m i) = (1 + q) • w := by
    rw [add_smul 1 q w, one_smul, sub_eq_iff_eq_add.mp h]
    abel
  exact smul_right_injective _ hq1 h2

/-- **Trivial vectors live on the chain**, in terms of the Hecke algebra: if every generator
acts by `q` on a nonzero morphism from the object of a label `μ` of level `m ≥ 1` to the
`m`-th tensor power, then `μ` is the label of the chain of the complementary tower. -/
theorem eq_chain_of_forall_T_eq (hM : 1 ≤ M) (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.compl.e m = lastTwo (P.chainIdem lc) (lpow X m)) (hη : T.η ≠ 0) (q : k)
    (hq : T.τ * (1 + q) ^ 2 = q) {m : ℕ} (hm : 1 ≤ m) (μ : I m) (w : P.T m μ ⟶ lpow X m)
    (hw : w ≠ 0)
    (htriv : ∀ i : Fin (m - 1),
      w ≫ T.heckeHom q hq m (HeckeAlgebraB.T (q - 1) q i) = q • w) :
    (m : ℕ∞) ≤ M ∧ μ = lc.c m := by
  have hq1 : 1 + q ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hq
    rw [← hq, add_zero] at h0
    exact one_ne_zero h0
  refine P.eq_chain_of_trivial lc hM T hι hTe hη hm μ w hw fun i hi => ?_
  have h := htriv ⟨i, by omega⟩
  rw [comp_heckeHom_T T q hq, sub_eq_self] at h
  exact (smul_eq_zero.mp h).resolve_left hq1

end PieriSystem

end KazhdanWenzl
