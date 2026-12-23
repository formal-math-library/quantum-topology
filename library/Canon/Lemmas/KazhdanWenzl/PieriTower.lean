import Canon.Lemmas.Hecke.Seminormal.QInt
import Canon.Lemmas.KazhdanWenzl.PartialTraceTensor
import Canon.Lemmas.KazhdanWenzl.PieriRelation
import Canon.Lemmas.KazhdanWenzl.PowerTower

/-!
# The tower of a Pieri system with two chains of labels

Let `P` be a Pieri system for a simple object `X` of a semisimple tensor category over an
algebraically closed field, with two chains of labels: `col`, which stops at the level `n ≥ 2`
(for `SL_n` the columns), and `row` (the rows; for `SL_n` it never stops), such that the two
chains part at the level `2`: `X ⊗ X` is the sum of `T 2 (col.c 2)` and `T 2 (row.c 2)`.

* `KazhdanWenzl.Tower.Chain.tau_eq_of_braid`: in a tower with a chain of length at least `2`,
  the scalar `τ` of the relation between neighbouring idempotents is determined by the relation.
* `KazhdanWenzl.PieriSystem.chain`: the idempotents of a chain of labels form a chain of every
  tower on the tensor powers whose idempotent is the idempotent of the chain of labels.
* `KazhdanWenzl.PieriSystem.chainIdem_eq_one_sub`: the idempotents of the two chains are
  complementary.
* `KazhdanWenzl.PieriSystem.tau_eq_of_braid`: the scalar of the relation `P Q P - τ P = Q P Q - τ Q`
  on the threefold tensor power is the scalar of the tower.
* `KazhdanWenzl.PieriSystem.exists_tower_of_chains`: for `row` of any length at least `2`
  there is a tower on the endomorphism algebras of the tensor powers of `X` with the idempotent
  of `col`, with partial traces `d ≠ 0` of `1` and `η ≠ 0`, `η ≠ d` of the idempotent, with
  `τ ≠ 0`, and such that no partial trace kills a nonzero right ideal.
* `KazhdanWenzl.PieriSystem.exists_tower`: if `row` never stops, there is a tower on the
  endomorphism algebras of the tensor powers of `X` with the idempotent of `col`, whose scalar
  `τ` is not zero and such that every `q` with `τ (1 + q) ^ 2 = q` is generic: no quantum
  integer `1 + q + ⋯ + q ^ j` vanishes.
  So `q` is `1` or not a root of unity, and the Hecke algebras with parameter `q` that act on the
  tensor powers are semisimple.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory TensorCat HeckeAlgebraB.Seminormal

universe w v u

namespace Tower.Chain

variable {F : Type u} [Field F] {A : ℕ → Type v} [∀ k, Ring (A k)] [∀ k, Algebra F (A k)]
  {T : Tower F A} {N : ℕ}

/-- In a tower with a chain of length at least `2` and with different partial traces of `1`
and of `e`, the scalar `τ` is determined by the relation between `e 0` and `e 1`. -/
theorem tau_eq_of_braid (c : T.Chain N) (hN : 2 ≤ N) (hηd : T.η ≠ T.d) {τ' : F}
    (h : T.ι 2 (T.e 0) * T.e 1 * T.ι 2 (T.e 0) - τ' • T.ι 2 (T.e 0) =
      T.e 1 * T.ι 2 (T.e 0) * T.e 1 - τ' • T.e 1) : τ' = T.τ := by
  by_contra hne
  have hb := T.braid 0
  have hxy : T.ι 2 (T.e 0) = T.e 1 := by
    have e1 : T.ι 2 (T.e 0) * T.e 1 * T.ι 2 (T.e 0) - T.e 1 * T.ι 2 (T.e 0) * T.e 1 =
        τ' • (T.ι 2 (T.e 0) - T.e 1) := by
      rw [smul_sub, ← sub_eq_zero]
      have := sub_eq_zero.2 h
      rw [← this]
      abel
    have e2 : T.ι 2 (T.e 0) * T.e 1 * T.ι 2 (T.e 0) - T.e 1 * T.ι 2 (T.e 0) * T.e 1 =
        T.τ • (T.ι 2 (T.e 0) - T.e 1) := by
      rw [smul_sub, ← sub_eq_zero]
      have := sub_eq_zero.2 hb
      rw [← this]
      abel
    have h' : (T.τ - τ') • (T.ι 2 (T.e 0) - T.e 1) = 0 := by
      rw [sub_smul, ← e1, ← e2, sub_self]
    rcases smul_eq_zero.1 h' with h0 | h0
    · exact absurd (sub_eq_zero.1 h0).symm hne
    · exact sub_eq_zero.1 h0
  have hidem : T.ι 2 (T.e 0) * T.ι 2 (T.e 0) = T.ι 2 (T.e 0) := by
    rw [← map_mul, T.e_mul_self]
  have hcorner := c.corner 1 (by omega)
  have hz2 : c.z (1 + 1) = T.e 0 := c.z_two
  rw [hz2, ← hxy, hidem, hidem] at hcorner
  have h3 : (1 - c.s 1) • (T.ι 2 (T.e 0) - c.z (1 + 1 + 1)) = 0 := by
    rw [smul_sub, sub_smul, one_smul, sub_eq_zero]
    calc T.ι 2 (T.e 0) - c.s 1 • T.ι 2 (T.e 0)
        = (c.s 1 • T.ι 2 (T.e 0) + (1 - c.s 1) • c.z (1 + 1 + 1)) - c.s 1 • T.ι 2 (T.e 0) := by
          rw [← hcorner]
      _ = (1 - c.s 1) • c.z (1 + 1 + 1) := by abel
  rcases smul_eq_zero.1 h3 with h0 | h0
  · exact c.s_ne_one hηd (by omega) (sub_eq_zero.1 h0).symm
  · refine c.ι_ne 0 (by omega) ?_
    have hz2' : c.z (0 + 1 + 1) = T.e 0 := c.z_two
    rw [hz2']
    exact sub_eq_zero.1 h0

end Tower.Chain

namespace PieriSystem

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {I : ℕ → Type}
  [∀ m, Fintype (I m)] {edge : ∀ m, I m → I (m + 1) → Prop} {M M' : ℕ∞}
  (P : PieriSystem k X I edge)

/-- **The chain of a chain of labels.** In a tower on the endomorphism algebras of the tensor
powers of `X` whose inclusions are `f ↦ f ▷ X` and whose idempotents are the copies of the
idempotent of a chain of labels on the last two factors, the idempotents `z j` of the chain of
labels form a chain of every length `N ≤ M`. -/
noncomputable def chain (lc : LabelChain edge M) (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.e m = lastTwo (P.chainIdem lc) (lpow X m)) (hM : 1 ≤ M) (N : ℕ)
    (hN : (N : ℕ∞) ≤ M) : T.Chain N :=
  (P.ladder lc).chain T (P.chainIdem lc) hι hTe (P.lastTwo_chainIdem lc) (P.lastTwo_comp_z lc)
    hM N hN

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Complementary chains.** If a chain of labels `lc'` takes at the level `2` the other
successor of the label of level `1` of a chain `lc`, the idempotents of the two chains on
`X ⊗ X` are complementary. -/
theorem chainIdem_eq_one_sub (lc : LabelChain edge M) (lc' : LabelChain edge M') (hM : 1 ≤ M)
    (hM' : 2 ≤ M') (h1 : lc'.c 1 = lc.c 1) (h2 : lc'.c 2 = lc.h 1) :
    P.chainIdem lc' = 𝟙 (X ⊗ X) - P.chainIdem lc := by
  have hw := (P.ladder lc).z_whiskerRight (j := 1) le_rfl (by exact_mod_cast hM)
  rw [(P.ladder lc).z_one hM, id_whiskerRight] at hw
  have hp : (P.ladder lc').z 2 = (P.ladder lc).p 1 := by
    rw [(P.ladder lc').z_of_le (by exact_mod_cast hM')]
    let F : I 0 → I 1 → I 2 → (lpow X 2 ⟶ lpow X 2) := fun i₀ i₁ i₂ =>
      (((eqToIso (congrArg (P.T 0) (P.root_unique i₀)) ≪≫ P.unitIso).inv ▷ X ≫
          P.projR i₀ i₁) ▷ X ≫ P.projR i₁ i₂) ≫
        (P.inclR i₁ i₂ ≫ (P.inclR i₀ i₁ ≫
          (eqToIso (congrArg (P.T 0) (P.root_unique i₀)) ≪≫ P.unitIso).hom ▷ X) ▷ X)
    have e1 : (P.ladder lc').proj 2 ≫ (P.ladder lc').incl 2 = F (lc'.c 0) (lc'.c 1) (lc'.c 2) :=
      rfl
    have e2 : (P.ladder lc).p 1 = F (lc.c 0) (lc.c 1) (lc.h 1) := rfl
    rw [e1, e2, h1, h2, P.root_unique (lc'.c 0), P.root_unique (lc.c 0)]
  have hz : (P.ladder lc).z 2 = 𝟙 ((𝟙_ C ⊗ X) ⊗ X) - (P.ladder lc).p 1 :=
    eq_sub_of_add_eq hw.symm
  unfold chainIdem
  rw [hp, hz, Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp,
    ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight, sub_sub_cancel]

/-- **The scalar of the relation is determined.** Let `T` be a tower on the tensor powers with
the idempotent of a chain of labels that reaches the level `2`. If the two copies `P = e ▷ X`
and `Q = α (X ◁ e) α⁻¹` of the idempotent `e` on `(X ⊗ X) ⊗ X` satisfy
`P Q P - τ' P = Q P Q - τ' Q`, then `τ'` is the scalar of the tower. -/
theorem tau_eq_of_braid (lc : LabelChain edge M) (T : Tower k (fun m => End (lpow X m)))
    (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
    (hTe : ∀ m, T.e m = lastTwo (P.chainIdem lc) (lpow X m)) (hM : 2 ≤ M) (hηd : T.η ≠ T.d)
    {τ' : k}
    (h : P.chainIdem lc ▷ X ≫ ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) ≫
          P.chainIdem lc ▷ X - τ' • P.chainIdem lc ▷ X =
        ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) ≫ P.chainIdem lc ▷ X ≫
          ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv) -
            τ' • ((α_ X X X).hom ≫ X ◁ P.chainIdem lc ≫ (α_ X X X).inv)) :
    τ' = T.τ := by
  have hb := lastTwo_braid k (P.chainIdem lc) τ' h (lpow X 0)
  refine (P.chain lc T hι hTe (le_trans one_le_two hM) 2
    (by exact_mod_cast hM)).tau_eq_of_braid le_rfl hηd ?_
  rw [hι, hTe, hTe]
  change lastTwo (P.chainIdem lc) (lpow X 0) ▷ X ≫ lastTwo (P.chainIdem lc) (lpow X 1) ≫
      lastTwo (P.chainIdem lc) (lpow X 0) ▷ X - τ' • lastTwo (P.chainIdem lc) (lpow X 0) ▷ X =
    lastTwo (P.chainIdem lc) (lpow X 1) ≫ lastTwo (P.chainIdem lc) (lpow X 0) ▷ X ≫
      lastTwo (P.chainIdem lc) (lpow X 1) - τ' • lastTwo (P.chainIdem lc) (lpow X 1)
  exact hb

/-- **The tower of two chains of labels.** Let `X` be a simple object of a semisimple tensor
category over an algebraically closed field, with a Pieri system and two chains of labels
`col`, stopping at the level `n ≥ 2`, and `row`, of length at least `2`, that part at the level
`2`. Then the endomorphism algebras of the tensor powers of `X` form a tower with the inclusions
`f ↦ f ▷ X` and the idempotent of `col` on the last two factors, whose complementary tower has
the idempotent of `row`; the partial traces `d` of `1` and `η` of the idempotent satisfy
`η ≠ d`, `η ≠ 0` and `d ≠ 0`; the scalar `τ` of the relation is not zero; and no partial trace
kills a nonzero right ideal. -/
theorem exists_tower_of_chains [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] [Simple X]
    {n : ℕ} (hn : 2 ≤ n) (col : LabelChain edge (n : ℕ∞)) (row : LabelChain edge M')
    (hM' : 2 ≤ M') (h1 : row.c 1 = col.c 1) (h2 : row.c 2 = col.h 1) :
    ∃ T : Tower k (fun m => End (lpow X m)),
      (∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x) ∧
      (∀ m, T.e m = lastTwo (P.chainIdem col) (lpow X m)) ∧
      (∀ m, T.compl.e m = lastTwo (P.chainIdem row) (lpow X m)) ∧
      T.η ≠ T.d ∧ T.η ≠ 0 ∧ T.d ≠ 0 ∧ T.τ ≠ 0 ∧
      ∀ (m : ℕ) (a : End (lpow X (m + 1))), a ≠ 0 →
        ∃ w : End (lpow X (m + 1)), T.E m (a * w) ≠ 0 := by
  have hcol2 : (2 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hn
  have hcol2' : ((2 : ℕ) : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast hn
  have hcol1 : (1 : ℕ∞) ≤ (n : ℕ∞) := le_trans one_le_two hcol2
  have hrow2' : ((2 : ℕ) : ℕ∞) ≤ M' := by exact_mod_cast hM'
  have hrow := P.chainIdem_eq_one_sub col row hcol1 hM' h1 h2
  obtain ⟨τ, hτ⟩ := P.exists_scalar_chainIdem col hcol2
  -- the splittings of the two idempotents
  let i : P.T 2 (col.c 2) ⟶ X ⊗ X := (P.ladder col).incl 2 ≫ (λ_ X).hom ▷ X
  let r : X ⊗ X ⟶ P.T 2 (col.c 2) := (λ_ X).inv ▷ X ≫ (P.ladder col).proj 2
  let i' : P.T 2 (row.c 2) ⟶ X ⊗ X := (P.ladder row).incl 2 ≫ (λ_ X).hom ▷ X
  let r' : X ⊗ X ⟶ P.T 2 (row.c 2) := (λ_ X).inv ▷ X ≫ (P.ladder row).proj 2
  have he : P.chainIdem col = r ≫ i := by
    unfold chainIdem
    rw [(P.ladder col).z_of_le hcol2']
    simp only [i, r, Category.assoc]
  have he' : P.chainIdem row = r' ≫ i' := by
    unfold chainIdem
    rw [(P.ladder row).z_of_le hrow2']
    simp only [i', r', Category.assoc]
  have hir : i ≫ r = 𝟙 _ := by
    simp only [i, r, Category.assoc]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      (P.ladder col).incl_proj 2 hcol2']
  have hir' : i' ≫ r' = 𝟙 _ := by
    simp only [i', r', Category.assoc]
    rw [← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp,
      (P.ladder row).incl_proj 2 hrow2']
  have hr : r ≠ 0 := fun h0 => P.ne_zero 2 (col.c 2) (by rw [← hir, h0, Limits.comp_zero])
  have hr' : r' ≠ 0 := fun h0 => P.ne_zero 2 (row.c 2) (by rw [← hir', h0, Limits.comp_zero])
  have hsum : r ≫ i + r' ≫ i' = 𝟙 (X ⊗ X) := by
    rw [← he, ← he', hrow, add_sub_cancel]
  have hθ : ((λ_ X).inv ▷ X) ≫ ((λ_ X).hom ▷ X) = 𝟙 (X ⊗ X) := by
    rw [← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight]
  have hi : ∀ f : P.T 2 (col.c 2) ⟶ X ⊗ X, ∃ c : k, f = c • i := by
    intro f
    obtain ⟨c, hc⟩ := (P.exists_eq_smul_incl col 2 hcol2').1 (f ≫ (λ_ X).inv ▷ X)
    refine ⟨c, ?_⟩
    calc f = (f ≫ (λ_ X).inv ▷ X) ≫ (λ_ X).hom ▷ X := by
          rw [Category.assoc, hθ, Category.comp_id]
      _ = c • i := by rw [hc, Linear.smul_comp]
  have hi' : ∀ f : P.T 2 (row.c 2) ⟶ X ⊗ X, ∃ c : k, f = c • i' := by
    intro f
    obtain ⟨c, hc⟩ := (P.exists_eq_smul_incl row 2 hrow2').1 (f ≫ (λ_ X).inv ▷ X)
    refine ⟨c, ?_⟩
    calc f = (f ≫ (λ_ X).inv ▷ X) ≫ (λ_ X).hom ▷ X := by
          rw [Category.assoc, hθ, Category.comp_id]
      _ = c • i' := by rw [hc, Linear.smul_comp]
  obtain ⟨E, d, η, hd, hη, hηd, hE, hE1, hEe, hnd⟩ :=
    exists_partialTrace_of_decomposition k X i r i' r' hsum hr hr' hi hi'
  rw [← he] at hEe
  let T : Tower k (fun m => End (lpow X m)) :=
    powerTower k X (P.chainIdem col) (P.chainIdem_comp col) τ hτ E hE d η hE1 hEe
  have hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x :=
    fun _ _ => rfl
  have hTe : ∀ m, T.e m = lastTwo (P.chainIdem col) (lpow X m) := fun _ => rfl
  -- the chain of `col` stops at the level `n`
  have hτ0 : T.τ ≠ 0 := by
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    refine (P.chain col T hι hTe hcol1 (N + 1) le_rfl).tau_ne_zero ?_ hη hηd
    refine (P.ladder col).z_of_not_le fun hle => ?_
    have : N + 1 + 1 ≤ N + 1 := by exact_mod_cast hle
    omega
  refine ⟨T, hι, hTe, fun m => ?_, hηd, hη, hd, hτ0, fun m a ha => hnd (lpow X m) a ha⟩
  have hs := map_sub (lastTwoAlgHom k X (lpow X m)) (1 : End (X ⊗ X)) (P.chainIdem col)
  rw [map_one] at hs
  rw [hrow]
  exact hs.symm

/-- **The tower of a Pieri system of type `SL_n`.** Let `X` be a simple object of a semisimple
tensor category over an algebraically closed field, with a Pieri system and two chains of
labels `col`, stopping at the level `n ≥ 2`, and `row`, never stopping, that part at the level
`2`. Then the endomorphism algebras of the tensor powers of `X` form a tower with the inclusions
`f ↦ f ▷ X` and the idempotent of `col` on the last two factors, in which the idempotent of
`row` is the complement; the partial traces `d` of `1` and `η` of the idempotent satisfy
`η ≠ d`, `η ≠ 0`; the scalar `τ` of the relation is not zero; and every `q` with
`τ (1 + q) ^ 2 = q` is generic. -/
theorem exists_tower [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] [Simple X] {n : ℕ}
    (hn : 2 ≤ n) (col : LabelChain edge (n : ℕ∞)) (row : LabelChain edge ⊤)
    (h1 : row.c 1 = col.c 1) (h2 : row.c 2 = col.h 1) :
    ∃ T : Tower k (fun m => End (lpow X m)),
      (∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x) ∧
      (∀ m, T.e m = lastTwo (P.chainIdem col) (lpow X m)) ∧
      P.chainIdem row = 𝟙 (X ⊗ X) - P.chainIdem col ∧
      T.η ≠ T.d ∧ T.η ≠ 0 ∧ T.τ ≠ 0 ∧ ∀ q : k, T.τ * (1 + q) ^ 2 = q → IsGeneric q := by
  have hcol1 : (1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast (by omega : 1 ≤ n)
  have hrow := P.chainIdem_eq_one_sub col row hcol1 le_top h1 h2
  obtain ⟨T, hι, hTe, hTe', hηd, hη, -, hτ0, -⟩ :=
    P.exists_tower_of_chains hn col row le_top h1 h2
  refine ⟨T, hι, hTe, hrow, hηd, hη, hτ0, fun q hq => ?_⟩
  -- the chain of the rows never stops, in the complementary tower
  have hηd' : T.compl.η ≠ T.compl.d := fun h0 => hη (sub_eq_self.1 h0)
  have hgeom := Tower.Chain.geom_sum_ne_zero
    (fun N => P.chain row T.compl hι hTe' le_top N le_top) (fun _ _ => rfl) hηd' q hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    rw [add_zero, one_pow, mul_one] at hq
    exact hτ0 hq
  have hnat : ∀ j : ℕ, qInt q ((j + 1 : ℕ) : ℤ) ≠ 0 := fun j => by
    rw [qInt_natCast]
    exact hgeom j
  refine ⟨hq0, fun a ha => ?_⟩
  rcases le_or_gt 0 a with h0 | h0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    exact hnat j
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 h0.le)
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have ha' : a = -((j + 1 : ℕ) : ℤ) := by rw [← hm, neg_neg]
    rw [ha', qInt_neg hq0]
    exact neg_ne_zero.2 (mul_ne_zero (zpow_ne_zero _ hq0) (hnat j))

end PieriSystem

end KazhdanWenzl
