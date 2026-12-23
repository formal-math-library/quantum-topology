/-
Free products of residually finite groups.
-/
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.ResiduallyFinite
import Mathlib.Data.Set.Finite.List

/-!
# Free products of residually finite groups are residually finite

Let finitely many finite groups be given and a bound `n`.  Each of them acts on the reduced words
with at most `n` letters: by left multiplication where this keeps the bound and trivially
elsewhere.  The induced action of the free product carries the empty word to every word with at
most `n` letters, so the free product is residually finite.  For residually finite factors a
reduced word stays reduced in the free product of suitable finite quotients.

## Main results

* `Monoid.CoprodI.residuallyFinite_of_finite`: a free product of finitely many finite groups.
* `Monoid.CoprodI.residuallyFinite`: a free product of finitely many residually finite groups.
* `Monoid.Coprod.residuallyFinite`: a free product of two residually finite groups.
-/

universe u

open Function

namespace Monoid.CoprodI

open Word

variable {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]

/-- A free product of finitely many finite groups is residually finite. -/
theorem residuallyFinite_of_finite [Finite ι] [∀ i, Finite (M i)] :
    Group.ResiduallyFinite (CoprodI M) := by
  classical
  refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun g hg => ?_
  set n := (Word.equiv g).toList.length with hn
  let S := {w : Word M // w.toList.length ≤ n}
  have : Finite {l : List (Σ i, M i) // l.length ≤ n} := (List.finite_length_le _ n).to_subtype
  have : Finite S := Finite.of_injective
    (fun w : S => (⟨w.1.toList, w.2⟩ : {l : List (Σ i, M i) // l.length ≤ n}))
    fun v w h => Subtype.ext (Word.ext (congrArg Subtype.val h :))
  -- multiplication within the bound
  let act : ∀ i, M i → Word M → Word M := fun i m w =>
    if (equivPair i w).tail.toList.length < n then of m • w else w
  have hlen : ∀ i (m : M i) (w : Word M), w.toList.length ≤ n →
      (act i m w).toList.length ≤ n := fun i m w hw => by
    show (if _ then _ else _ : Word M).toList.length ≤ n
    split_ifs with h
    · rw [of_smul_def, rcons]
      split_ifs
      · exact h.le
      · exact h
    · exact hw
  have hone : ∀ i w, act i 1 w = w := fun i w => by
    show (if _ then _ else _) = _
    rw [map_one, one_smul, ite_self]
  have hmul : ∀ i (m m' : M i) w, act i (m * m') w = act i m (act i m' w) := fun i m m' w => by
    show (if _ then _ else _) = act i m (if _ then _ else _)
    by_cases h : (equivPair i w).tail.toList.length < n
    · rw [if_pos h, if_pos h, map_mul, mul_smul]
      show _ = if _ then _ else _
      rw [equivPair_smul_same, if_pos h]
    · rw [if_neg h, if_neg h]
      show _ = if _ then _ else _
      rw [if_neg h]
  let φ : ∀ i, M i →* Equiv.Perm S := fun i =>
    @MulAction.toPermHom (M i) S _
      { smul := fun m w => ⟨act i m w.1, hlen i m w.1 w.2⟩
        one_smul := fun w => Subtype.ext (hone i w.1)
        mul_smul := fun m m' w => Subtype.ext (hmul i m m' w.1) }
  have hφ : ∀ i (m : M i) (w : S), (φ i m w).1 = act i m w.1 := fun _ _ _ => rfl
  -- every word within the bound is reached from the empty word
  have hreach : ∀ w : Word M, w.toList.length ≤ n →
      (lift φ w.prod ⟨Word.empty, Nat.zero_le n⟩).1 = w := fun w => by
    induction w using consRecOn with
    | empty => intro; rw [prod_empty, map_one]; rfl
    | cons i m w h1 h2 ih =>
      intro hw
      have hw' : w.toList.length < n := hw
      rw [prod_cons, map_mul, lift_of, Equiv.Perm.mul_apply, hφ, ih hw'.le, cons_eq_smul]
      show (if _ then _ else _) = _
      rw [equivPair_eq_of_fstIdx_ne h1, if_pos hw']
  refine ⟨(lift φ).ker, Subgroup.finiteIndex_ker _, fun hker => hg ?_⟩
  have h : (lift φ (Word.equiv g).prod ⟨Word.empty, Nat.zero_le n⟩).1 = Word.equiv g :=
    hreach _ hn.ge
  rw [show (Word.equiv g).prod = g from (Word.equiv (M := M)).symm_apply_apply g,
    MonoidHom.mem_ker.1 hker] at h
  refine Word.equiv.injective (h.symm.trans ?_)
  show (Word.empty : Word M) = (1 : CoprodI M) • (Word.empty : Word M)
  rw [one_smul]

/-- A free product of finitely many residually finite groups is residually finite. -/
theorem residuallyFinite [Finite ι] [∀ i, Group.ResiduallyFinite (M i)] :
    Group.ResiduallyFinite (CoprodI M) := by
  classical
  refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun g hg => ?_
  set w := Word.equiv g with hw
  -- finite quotients of the factors which keep the letters
  choose K hK using fun l : {l // l ∈ w.toList} =>
    Group.exists_finiteIndexNormalSubgroup_notMem (G := M l.1.1) l.1.2 (w.ne_one _ l.2)
  let N : ∀ i, Subgroup (M i) := fun i =>
    ⨅ l : {l : {l // l ∈ w.toList} // l.1.1 = i}, l.2 ▸ (K l.1).toSubgroup
  have hN : ∀ l : {l // l ∈ w.toList}, l.1.2 ∉ N l.1.1 := fun l h =>
    hK l (Subgroup.mem_iInf.1 h ⟨l, rfl⟩)
  have hfi : ∀ i, (N i).FiniteIndex := fun i =>
    Subgroup.finiteIndex_iInf fun l => by
      obtain ⟨l, rfl⟩ := l
      exact inferInstanceAs (K l).toSubgroup.FiniteIndex
  have hnor : ∀ i, (N i).Normal := fun i =>
    Subgroup.normal_iInf_normal fun l => by
      obtain ⟨l, rfl⟩ := l
      exact inferInstanceAs (K l).toSubgroup.Normal
  let f : CoprodI M →* CoprodI fun i => M i ⧸ N i :=
    lift fun i => of.comp (QuotientGroup.mk' (N i))
  let v : Word fun i => M i ⧸ N i :=
    { toList := w.toList.map fun l => ⟨l.1, QuotientGroup.mk' (N l.1) l.2⟩
      ne_one := fun l hl h => by
        obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
        exact hN ⟨l', hl'⟩ ((QuotientGroup.eq_one_iff _).1 h)
      chain_ne := (List.isChain_map _).2 w.chain_ne }
  have hfg : f g = v.prod := by
    rw [← show w.prod = g from (Word.equiv (M := M)).symm_apply_apply g]
    simp only [Word.prod, map_list_prod, List.map_map, v]
    refine congrArg List.prod (List.map_congr_left fun l _ => ?_)
    exact lift_of _ _
  have hne : f g ≠ 1 := fun h => hg (Word.equiv.injective ?_)
  · have := residuallyFinite_of_finite (M := fun i => M i ⧸ N i)
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (f g) hne
    exact ⟨((QuotientGroup.mk' H.toSubgroup).comp f).ker, Subgroup.finiteIndex_ker _,
      fun h => hH ((QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 h))⟩
  · have hv : v = Word.empty := by
      refine (Word.equiv (M := fun i => M i ⧸ N i)).symm.injective ?_
      exact (hfg.symm.trans h).trans prod_empty.symm
    have hnil : w.toList = [] := List.map_eq_nil_iff.1 (congrArg Word.toList hv :)
    rw [← hw, show Word.equiv (1 : CoprodI M) = Word.empty from one_smul (CoprodI M) Word.empty]
    exact Word.ext hnil

end Monoid.CoprodI

namespace Monoid.Coprod

/-- A free product of two residually finite groups is residually finite. -/
theorem residuallyFinite {G H : Type u} [Group G] [Group H] [Group.ResiduallyFinite G]
    [Group.ResiduallyFinite H] : Group.ResiduallyFinite (Monoid.Coprod G H) := by
  let F : Bool → Type u := fun b => cond b G H
  let _ : ∀ b, Group (F b) := Bool.rec (‹Group H›) (‹Group G›)
  have : ∀ b, Group.ResiduallyFinite (F b) :=
    Bool.rec (‹Group.ResiduallyFinite H›) (‹Group.ResiduallyFinite G›)
  have := @CoprodI.residuallyFinite Bool F _ _ this
  let f : Monoid.Coprod G H →* CoprodI F :=
    lift (CoprodI.of (M := F) (i := true)) (CoprodI.of (M := F) (i := false))
  let g : CoprodI F →* Monoid.Coprod G H := CoprodI.lift (Bool.rec inr inl)
  have hgf : g.comp f = MonoidHom.id _ := hom_ext
    (MonoidHom.ext fun a => by
      show g (f (inl a)) = inl a
      rw [lift_apply_inl]
      exact CoprodI.lift_of _ _)
    (MonoidHom.ext fun a => by
      show g (f (inr a)) = inr a
      rw [lift_apply_inr]
      exact CoprodI.lift_of _ _)
  refine Group.residuallyFinite_iff_exists_finiteIndex.2 fun x hx => ?_
  obtain ⟨K, hK⟩ := Group.exists_finiteIndexNormalSubgroup_notMem (f x) fun h => hx (by
    rw [show x = g (f x) from (DFunLike.congr_fun hgf x).symm, h, map_one])
  exact ⟨((QuotientGroup.mk' K.toSubgroup).comp f).ker, Subgroup.finiteIndex_ker _,
    fun h => hK ((QuotientGroup.eq_one_iff _).1 (MonoidHom.mem_ker.1 h))⟩

end Monoid.Coprod
