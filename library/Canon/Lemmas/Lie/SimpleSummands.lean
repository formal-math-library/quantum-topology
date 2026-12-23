import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Lie.Semisimple.Basic

/-!
# Direct sums of simple Lie algebras

A Lie algebra that is the direct sum of finitely many simple Lie algebras is semisimple in the
sense of Mathlib's `LieAlgebra.IsSemisimple` (its atoms in the lattice of ideals are independent,
non-abelian and span), and its minimal ideals are the summands, so that they are finite in number.
Conversely a Lie algebra that is semisimple in Mathlib's sense and has finitely many minimal
ideals is the direct sum of these ideals, which are simple Lie algebras.

The direct sum is presented by inclusions `s i : g i → L` and projections `p i : L → g i`, which
are homomorphisms of Lie algebras with `p i ∘ s i = id`, `p j ∘ s i = 0` for `i ≠ j`, and such
that an element all of whose projections vanish is zero.

## Main results

* `LieAlgebra.isSemisimple_of_summands`, `LieAlgebra.finite_setOf_isAtom_of_summands`: the first
  direction, and `LieAlgebra.isSemisimple_of_equiv_directSum`,
  `LieAlgebra.finite_setOf_isAtom_of_equiv_directSum` for an isomorphism onto `⨁ i, g i`.
* `LieAlgebra.IsSemisimple.exists_equiv_directSum`: the converse.
* `LieAlgebra.equivDirectSumFinOne`: a Lie algebra is the direct sum of the family consisting of
  itself alone.
-/

namespace LieAlgebra

open DirectSum

section Summands

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {ι : Type*} {g : ι → Type*} [∀ i, LieRing (g i)] [∀ i, LieAlgebra R (g i)]
  (s : ∀ i, g i →ₗ⁅R⁆ L) (p : ∀ i, L →ₗ⁅R⁆ g i)

/-- The `i`-th summand as an ideal of `L`: the elements whose other projections vanish. -/
def summandIdeal (i : ι) : LieIdeal R L where
  carrier := {x | ∀ j, j ≠ i → p j x = 0}
  add_mem' := fun {x y} hx hy j hj => by rw [map_add, hx j hj, hy j hj, add_zero]
  zero_mem' := fun j _ => map_zero _
  smul_mem' := fun c x hx j hj => by rw [map_smul, hx j hj, smul_zero]
  lie_mem := fun {x m} hm j hj => by rw [LieHom.map_lie, hm j hj, lie_zero]

/-- An element lies in `summandIdeal p i` exactly when all the projections `p j` with `j ≠ i` vanish
on it. -/
theorem mem_summandIdeal {i : ι} {x : L} : x ∈ summandIdeal p i ↔ ∀ j, j ≠ i → p j x = 0 :=
  Iff.rfl

variable (h1 : ∀ i y, p i (s i y) = y) (h2 : ∀ i j, i ≠ j → ∀ y, p j (s i y) = 0)
  (h3 : ∀ x, (∀ i, p i x = 0) → x = 0)

include h2 in
/-- The image of the `i`-th inclusion lies in the `i`-th summand. -/
theorem incl_mem_summandIdeal (i : ι) (y : g i) : s i y ∈ summandIdeal p i :=
  fun j hj => h2 i j (Ne.symm hj) y

include h1 h2 h3

/-- The bracket of any element with an element of the `i`-th summand is computed in the `i`-th
summand. -/
theorem lie_incl (x : L) (i : ι) (y : g i) : ⁅x, s i y⁆ = s i ⁅p i x, y⁆ := by
  rw [← sub_eq_zero]
  refine h3 _ fun j => ?_
  rw [map_sub, LieHom.map_lie, sub_eq_zero]
  by_cases hij : i = j
  · subst hij
    rw [h1, h1]
  · rw [h2 i j hij, h2 i j hij, lie_zero]

/-- An element of the `i`-th summand is the inclusion of its `i`-th projection. -/
theorem eq_incl_proj_of_mem {i : ι} {x : L} (hx : x ∈ summandIdeal p i) : x = s i (p i x) := by
  rw [← sub_eq_zero]
  refine h3 _ fun j => ?_
  rw [map_sub, sub_eq_zero]
  by_cases hij : j = i
  · subst hij
    rw [h1]
  · rw [hx j hij, h2 i j (Ne.symm hij)]

omit h1 h2 in
/-- An element of the `i`-th summand whose `i`-th projection vanishes is zero. -/
theorem eq_zero_of_mem_of_proj_eq_zero {i : ι} {x : L} (hx : x ∈ summandIdeal p i)
    (hxi : p i x = 0) : x = 0 :=
  h3 x fun j => by
    by_cases hj : j = i
    · subst hj
      exact hxi
    · exact hx j hj

/-- Every element is the sum of the inclusions of its projections. -/
theorem sum_incl_proj [Fintype ι] (x : L) : ∑ i, s i (p i x) = x := by
  classical
  rw [← sub_eq_zero]
  refine h3 _ fun j => ?_
  rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single j]
  · rw [h1]
  · intro i _ hij
    exact h2 i j hij _
  · intro h
    exact absurd (Finset.mem_univ j) h

variable [∀ i, IsSimple R (g i)]

/-- An ideal containing an element with non-zero `i`-th projection contains the `i`-th
summand. -/
theorem summandIdeal_le_of_proj_ne_zero (I : LieIdeal R L) {x : L} (hx : x ∈ I) {i : ι}
    (hxi : p i x ≠ 0) : summandIdeal p i ≤ I := by
  have key : I.comap (s i) = ⊤ := by
    refine (IsSimple.eq_bot_or_eq_top (R := R) (I.comap (s i))).resolve_left fun hbot => hxi ?_
    have hc : p i x ∈ LieAlgebra.center R (g i) := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro z
      have hz : ⁅p i x, z⁆ ∈ I.comap (s i) := by
        rw [LieIdeal.mem_comap, ← lie_incl s p h1 h2 h3]
        exact lie_mem_left R L I x _ hx
      rw [hbot, LieSubmodule.mem_bot] at hz
      rw [← lie_skew, hz, neg_zero]
    rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hc
    exact hc
  intro y hy
  rw [eq_incl_proj_of_mem s p h1 h2 h3 hy, ← LieIdeal.mem_comap, key]
  exact LieSubmodule.mem_top _

/-- The summands are minimal ideals. -/
theorem isAtom_summandIdeal (i : ι) : IsAtom (summandIdeal p i) := by
  constructor
  · have := IsSimple.nontrivial R (g i)
    obtain ⟨y, hy⟩ := exists_ne (0 : g i)
    intro hbot
    have hmem := incl_mem_summandIdeal s p h2 i y
    rw [hbot, LieSubmodule.mem_bot] at hmem
    exact hy (by rw [← h1 i y, hmem, map_zero])
  · intro I hI
    by_contra hne
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne ((LieSubmodule.eq_bot_iff I).2 hcon)
    have hxi : p i x ≠ 0 := fun h0 =>
      hx0 (eq_zero_of_mem_of_proj_eq_zero p h3 (hI.le hx) h0)
    exact hI.not_ge (summandIdeal_le_of_proj_ne_zero s p h1 h2 h3 I hx hxi)

/-- Every minimal ideal is one of the summands. -/
theorem exists_eq_summandIdeal_of_isAtom {I : LieIdeal R L} (hI : IsAtom I) :
    ∃ i, I = summandIdeal p i := by
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI.1 ((LieSubmodule.eq_bot_iff I).2 hcon)
  obtain ⟨i, hi⟩ : ∃ i, p i x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx0 (h3 x hcon)
  have hle := summandIdeal_le_of_proj_ne_zero s p h1 h2 h3 I hx hi
  exact ⟨i, ((hI.le_iff.1 hle).resolve_left (isAtom_summandIdeal s p h1 h2 h3 i).1).symm⟩

/-- A Lie algebra with finitely many minimal ideals: the direct sum of finitely many simple Lie
algebras has only the summands as minimal ideals. -/
theorem finite_setOf_isAtom_of_summands [Finite ι] : {I : LieIdeal R L | IsAtom I}.Finite := by
  refine (Set.finite_range (summandIdeal (L := L) p)).subset fun I hI => ?_
  obtain ⟨i, rfl⟩ := exists_eq_summandIdeal_of_isAtom s p h1 h2 h3 hI
  exact ⟨i, rfl⟩

/-- The direct sum of finitely many simple Lie algebras is semisimple in Mathlib's sense. -/
theorem isSemisimple_of_summands [Finite ι] : IsSemisimple R L := by
  classical
  cases nonempty_fintype ι
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    rw [← sum_incl_proj s p h1 h2 h3 x]
    refine sum_mem fun i _ => ?_
    have hle : summandIdeal p i ≤ sSup {I : LieIdeal R L | IsAtom I} :=
      le_sSup (isAtom_summandIdeal s p h1 h2 h3 i)
    exact hle (incl_mem_summandIdeal s p h2 i _)
  · intro a ha
    obtain ⟨i, rfl⟩ := exists_eq_summandIdeal_of_isAtom s p h1 h2 h3 ha
    have hker : sSup ({I : LieIdeal R L | IsAtom I} \ {summandIdeal p i}) ≤ (p i).ker := by
      refine sSup_le ?_
      rintro b ⟨hb, hbi⟩
      obtain ⟨j, rfl⟩ := exists_eq_summandIdeal_of_isAtom s p h1 h2 h3 hb
      have hji : i ≠ j := fun h => hbi (by rw [h]; rfl)
      intro x hx
      rw [LieHom.mem_ker]
      exact hx i hji
    rw [disjoint_iff, eq_bot_iff]
    intro x hx
    rw [LieSubmodule.mem_inf] at hx
    rw [LieSubmodule.mem_bot]
    have hx2 := hker hx.2
    rw [LieHom.mem_ker] at hx2
    exact eq_zero_of_mem_of_proj_eq_zero p h3 hx.1 hx2
  · intro I hI hab
    obtain ⟨i, rfl⟩ := exists_eq_summandIdeal_of_isAtom s p h1 h2 h3 hI
    refine IsSimple.non_abelian (R := R) (L := g i) ⟨fun y z => ?_⟩
    have h0 := hab.trivial ⟨s i y, incl_mem_summandIdeal s p h2 i y⟩
      ⟨s i z, incl_mem_summandIdeal s p h2 i z⟩
    have h' : ⁅s i y, s i z⁆ = 0 := congrArg Subtype.val h0
    rw [← LieHom.map_lie] at h'
    rw [← h1 i ⁅y, z⁆, h', map_zero]

end Summands

section DirectSum

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]
  {ι : Type*} {g : ι → Type*} [∀ i, LieRing (g i)] [∀ i, LieAlgebra R (g i)]

/-- The inclusion of the `i`-th summand along an isomorphism `L ≃ ⨁ i, g i`. -/
noncomputable def summandIncl [DecidableEq ι] (e : L ≃ₗ⁅R⁆ ⨁ i, g i) (i : ι) : g i →ₗ⁅R⁆ L :=
  e.symm.toLieHom.comp (lieAlgebraOf R ι g i)

/-- The projection to the `i`-th summand along an isomorphism `L ≃ ⨁ i, g i`. -/
noncomputable def summandProj (e : L ≃ₗ⁅R⁆ ⨁ i, g i) (i : ι) : L →ₗ⁅R⁆ g i :=
  (lieAlgebraComponent R ι g i).comp e.toLieHom

/-- The projection `summandProj e i` sends `x` to the `i`-th component of `e x`. -/
theorem summandProj_apply (e : L ≃ₗ⁅R⁆ ⨁ i, g i) (i : ι) (x : L) : summandProj e i x = e x i :=
  rfl

/-- The projection to the `i`-th summand is a left inverse of the inclusion of that summand. -/
theorem summandProj_summandIncl [DecidableEq ι] (e : L ≃ₗ⁅R⁆ ⨁ i, g i) (i : ι) (y : g i) :
    summandProj e i (summandIncl e i y) = y := by
  simp [summandProj_apply, summandIncl]

/-- The projection to the `j`-th summand vanishes on the image of the inclusion of the `i`-th
summand for `i ≠ j`. -/
theorem summandProj_summandIncl_of_ne [DecidableEq ι] (e : L ≃ₗ⁅R⁆ ⨁ i, g i) (i j : ι)
    (hij : i ≠ j) (y : g i) : summandProj e j (summandIncl e i y) = 0 := by
  simp [summandProj_apply, summandIncl, DirectSum.of_eq_of_ne _ _ _ hij.symm]

/-- An element on which all the projections `summandProj e i` vanish is zero. -/
theorem eq_zero_of_summandProj_eq_zero (e : L ≃ₗ⁅R⁆ ⨁ i, g i) (x : L)
    (hx : ∀ i, summandProj e i x = 0) : x = 0 := by
  have h0 : e x = 0 := DFinsupp.ext hx
  rw [← e.symm_apply_apply x, h0, map_zero]

/-- A Lie algebra isomorphic to the direct sum of finitely many simple Lie algebras is semisimple
in Mathlib's sense. -/
theorem isSemisimple_of_equiv_directSum [Finite ι] [∀ i, IsSimple R (g i)]
    (e : L ≃ₗ⁅R⁆ ⨁ i, g i) : IsSemisimple R L := by
  classical
  exact isSemisimple_of_summands (summandIncl e) (summandProj e) (summandProj_summandIncl e)
    (summandProj_summandIncl_of_ne e) (eq_zero_of_summandProj_eq_zero e)

/-- A Lie algebra isomorphic to the direct sum of finitely many simple Lie algebras has finitely
many minimal ideals. -/
theorem finite_setOf_isAtom_of_equiv_directSum [Finite ι] [∀ i, IsSimple R (g i)]
    (e : L ≃ₗ⁅R⁆ ⨁ i, g i) : {I : LieIdeal R L | IsAtom I}.Finite := by
  classical
  exact finite_setOf_isAtom_of_summands (summandIncl e) (summandProj e)
    (summandProj_summandIncl e) (summandProj_summandIncl_of_ne e)
    (eq_zero_of_summandProj_eq_zero e)

end DirectSum

section Converse

variable {R : Type*} [CommRing R] {L : Type*} [LieRing L] [LieAlgebra R L]

/-- Elements of two distinct minimal ideals commute. -/
theorem lie_eq_zero_of_isAtom_of_ne {I J : LieIdeal R L} (hI : IsAtom I) (hJ : IsAtom J)
    (hIJ : I ≠ J) {x y : L} (hx : x ∈ I) (hy : y ∈ J) : ⁅x, y⁆ = 0 := by
  rw [← LieSubmodule.mem_bot (R := R) (L := L), ← disjoint_iff.1 (hI.disjoint_of_ne hJ hIJ),
    LieSubmodule.mem_inf]
  exact ⟨lie_mem_left R L I x y hx, lie_mem_right R L J x y hy⟩

/-- A Lie algebra that is semisimple in Mathlib's sense and has finitely many minimal ideals is
isomorphic to the direct sum of its minimal ideals. -/
theorem IsSemisimple.exists_equiv_directSum [IsSemisimple R L]
    (hfin : {I : LieIdeal R L | IsAtom I}.Finite) :
    ∃ (k : ℕ) (I : Fin k → LieIdeal R L),
      (∀ i, IsAtom (I i)) ∧ Nonempty (L ≃ₗ⁅R⁆ ⨁ i, I i) := by
  classical
  have : Finite {I : LieIdeal R L | IsAtom I} := hfin.to_subtype
  let f : Fin (Nat.card {I : LieIdeal R L | IsAtom I}) ≃ {I : LieIdeal R L | IsAtom I} :=
    (Finite.equivFin _).symm
  let I : Fin (Nat.card {I : LieIdeal R L | IsAtom I}) → LieIdeal R L := fun i => (f i).1
  have hatom : ∀ i, IsAtom (I i) := fun i => (f i).2
  have hinj : Function.Injective I := Subtype.val_injective.comp f.injective
  have hcomm : Pairwise fun i j => ∀ (x : I i) (y : I j), ⁅(I i).incl x, (I j).incl y⁆ = 0 :=
    fun i j hij x y => lie_eq_zero_of_isAtom_of_ne (hatom i) (hatom j) (hinj.ne hij) x.2 y.2
  have hind : iSupIndep fun i => (I i).toSubmodule := by
    rw [LieSubmodule.iSupIndep_toSubmodule]
    exact ((sSupIndep_iff _).1 IsSemisimple.sSupIndep_isAtom).comp f.injective
  have htop : (⨆ i, (I i).toSubmodule) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, ← LieSubmodule.top_toSubmodule (R := R) (L := L)]
    congr 1
    rw [← IsSemisimple.sSup_atoms_eq_top (R := R) (L := L), sSup_eq_iSup']
    exact f.surjective.iSup_comp _
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  let Φ : (⨁ i, I i) →ₗ⁅R⁆ L := DirectSum.toLieAlgebra L (fun i => (I i).incl) hcomm
  have hbij : Function.Bijective Φ := hint
  exact ⟨_, I, hatom, ⟨(LieEquiv.ofBijective Φ hbij).symm⟩⟩

variable (R L) in
/-- A Lie algebra is the direct sum of the family consisting of itself alone. -/
noncomputable def equivDirectSumFinOne : L ≃ₗ⁅R⁆ ⨁ _ : Fin 1, L :=
  LieEquiv.ofBijective (lieAlgebraOf R (Fin 1) (fun _ => L) 0)
    ⟨show Function.Injective (DirectSum.of (fun _ : Fin 1 => L) 0) from DirectSum.of_injective 0,
      fun x => ⟨x 0, by
        refine DFinsupp.ext fun i => ?_
        obtain rfl : i = 0 := Subsingleton.elim _ _
        simp⟩⟩

end Converse

end LieAlgebra
