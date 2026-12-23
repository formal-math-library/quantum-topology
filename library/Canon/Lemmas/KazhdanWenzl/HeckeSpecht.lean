/-
The morphisms from the object of a Young diagram to a tensor power form its Specht module.
-/
import Canon.Lemmas.Hecke.Seminormal.Branching
import Canon.Lemmas.KazhdanWenzl.PieriSign
import Canon.Lemmas.KazhdanWenzl.RestrictionShape
import Canon.Lemmas.KazhdanWenzl.YoungChains
import Canon.Lemmas.KazhdanWenzl.YoungLabels

/-!
# The modules of a Pieri system of type `SL_n` are the Specht modules

Let `P` be a Pieri system for an object `X` labelled by the Young diagrams with at most `n ≥ 2`
rows, and `T` a tower on the endomorphism algebras of the tensor powers of `X` whose idempotent
is the idempotent of the chain of the columns, the complementary idempotent being that of the
chain of the rows (`KazhdanWenzl.PieriSystem.exists_tower`). For a generic `q` with
`τ (1 + q) ^ 2 = q` the Hecke algebra `H_m(q)` acts on the `m`-th tensor power through
`KazhdanWenzl.Tower.heckeHom`, hence on the morphisms from the object of a diagram `μ` with `m`
boxes to the tensor power.

* `KazhdanWenzl.PieriSystem.exists_linearEquiv_specht`: this module is the Specht module of
  `μ`.
* `KazhdanWenzl.PieriSystem.heckeHom_surjective`: the Hecke algebra maps onto the endomorphism
  algebra of the tensor power.
* `KazhdanWenzl.PieriSystem.heckeHom_eq_zero_iff`: the kernel consists of the elements that act
  as zero on the Specht modules of the diagrams with at most `n` rows.
* `KazhdanWenzl.PieriSystem.heckeHom_eq_isotypic`,
  `KazhdanWenzl.PieriSystem.heckeHom_eq_ladder_z`: an element of the Hecke algebra that acts as
  the identity on one of these Specht modules and as zero on the others is mapped to the
  central idempotent of the diagram; for the column with `m ≤ n` boxes this is the idempotent
  of the chain of the columns.

The first statement is proved by induction on `m`. Up to `m = 2` the modules are spanned by one
vector, and for `m = 2` the generator acts by `-1` on the module of the column and by `q` on
that of the row. For `m + 1 ≥ 3` the restriction to `H_m(q)` is the product of the Specht
modules of the diagrams contained in `μ`, by the rule for tensoring with `X`
(`KazhdanWenzl.PieriSystem.branching`) and by induction; a module with this restriction is the
Specht module of `μ`, or `μ` is one of `(2, 1)`, `(3, 1)`, `(2, 1, 1)` and the module contains
the Specht module of a row or of a column
(`HeckeAlgebraB.Seminormal.Specht.nonempty_linearEquiv_of_restrict`). The second case does not
occur: a vector that all generators multiply by `q`, or all by `-1`, lives on a row or on a
column (`KazhdanWenzl.PieriSystem.eq_chain_of_trivial`,
`KazhdanWenzl.PieriSystem.eq_chain_of_sign`).
-/

namespace HeckeAlgebraB.Seminormal.Specht

universe u

variable {k : Type u} [Field k] {q : k} {m : ℕ}

/-- A module of the Hecke algebra at a generic parameter that is spanned, over the field, by one
non-zero vector is isomorphic to a Specht module. -/
theorem exists_linearEquiv_of_forall_eq_smul (hq : IsGeneric q) (W : Type*) [AddCommGroup W]
    [Module k W] [Module (HeckeAlgebraB k (q - 1) q m) W]
    [IsScalarTower k (HeckeAlgebraB k (q - 1) q m) W] (w₀ : W) (hw₀ : w₀ ≠ 0)
    (h : ∀ w : W, ∃ c : k, w = c • w₀) :
    ∃ ν : YD m, Nonempty (W ≃ₗ[HeckeAlgebraB k (q - 1) q m] Specht hq ν) := by
  have hsimple : IsSimpleModule (HeckeAlgebraB k (q - 1) q m) W := by
    refine (isSimpleModule_iff_toSpanSingleton_surjective
      (R := HeckeAlgebraB k (q - 1) q m) (M := W)).2 ⟨⟨w₀, 0, hw₀⟩, fun f hf g => ?_⟩
    obtain ⟨c, rfl⟩ := h f
    obtain ⟨d, rfl⟩ := h g
    have hc : c ≠ 0 := fun h0 => hf (by rw [h0, zero_smul])
    refine ⟨(d * c⁻¹) • (1 : HeckeAlgebraB k (q - 1) q m), ?_⟩
    change ((d * c⁻¹) • (1 : HeckeAlgebraB k (q - 1) q m)) • c • w₀ = d • w₀
    rw [smul_assoc, one_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  obtain ⟨ν, ⟨e⟩⟩ := Specht.exists_linearEquiv_of_isSimpleModule (m := m) hq W
  exact ⟨ν, ⟨e.symm⟩⟩

end HeckeAlgebraB.Seminormal.Specht

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory HeckeAlgebraB HeckeAlgebraB.Seminormal

universe w v u

/-- Two Young diagrams with one column and the same number of cells are equal. -/
theorem eq_of_forall_snd_eq_zero {μ ν : YoungDiagram} (hμ : ∀ c ∈ μ, c.2 = 0)
    (hν : ∀ c ∈ ν, c.2 = 0) (h : μ.card = ν.card) : μ = ν := by
  have key : ∀ {μ ν : YoungDiagram}, (∀ c ∈ μ, c.2 = 0) → μ.colLen 0 ≤ ν.colLen 0 → μ ≤ ν := by
    intro μ ν hμ hle x hx
    obtain ⟨a, b⟩ := x
    obtain rfl : b = 0 := hμ _ hx
    exact YoungDiagram.mem_iff_lt_colLen.2
      (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 hx) hle)
  rcases le_total (μ.colLen 0) (ν.colLen 0) with hle | hle
  · exact YoungDiagram.eq_of_le_of_card_le (key hμ hle) h.ge
  · exact (YoungDiagram.eq_of_le_of_card_le (key hν hle) h.le).symm

/-- Two Young diagrams with one row and the same number of cells are equal. -/
theorem eq_of_forall_fst_eq_zero {μ ν : YoungDiagram} (hμ : ∀ c ∈ μ, c.1 = 0)
    (hν : ∀ c ∈ ν, c.1 = 0) (h : μ.card = ν.card) : μ = ν := by
  have key : ∀ {μ ν : YoungDiagram}, (∀ c ∈ μ, c.1 = 0) → μ.rowLen 0 ≤ ν.rowLen 0 → μ ≤ ν := by
    intro μ ν hμ hle x hx
    obtain ⟨a, b⟩ := x
    obtain rfl : a = 0 := hμ _ hx
    exact YoungDiagram.mem_iff_lt_rowLen.2
      (lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.1 hx) hle)
  rcases le_total (μ.rowLen 0) (ν.rowLen 0) with hle | hle
  · exact YoungDiagram.eq_of_le_of_card_le (key hμ hle) h.ge
  · exact (YoungDiagram.eq_of_le_of_card_le (key hν hle) h.le).symm

section Module

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {X : C} (T : Tower k (fun m => End (lpow X m))) (q : k)
  (hq : T.τ * (1 + q) ^ 2 = q) (m : ℕ) (Y : C)

/-- The morphisms from an object to the `m`-th tensor power as a module of the Hecke algebra on
`m` strands, which acts through the Hecke homomorphism of a tower on the endomorphism algebras
of the tensor powers. -/
noncomputable abbrev Tower.heckeModule :
    Module (HeckeAlgebraB k (q - 1) q m) (Y ⟶ lpow X m) :=
  Module.compHom _ (T.heckeHom q hq m).toRingHom

/-- The action of the Hecke algebra through a tower is compatible with the scalars. -/
theorem Tower.isScalarTower_heckeModule :
    letI := T.heckeModule q hq m Y
    IsScalarTower k (HeckeAlgebraB k (q - 1) q m) (Y ⟶ lpow X m) := by
  let _ := T.heckeModule q hq m Y
  refine ⟨fun c x w => ?_⟩
  change w ≫ T.heckeHom q hq m (c • x) = c • (w ≫ T.heckeHom q hq m x)
  rw [map_smul]
  exact Linear.comp_smul _ _ _ w c _

end Module

namespace PieriSystem

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : C} {n : ℕ}
  (P : PieriSystem k X (YDn n) (YDn.edge n)) (hn : 2 ≤ n)
  (T : Tower k (fun m => End (lpow X m)))
  (hι : ∀ (m : ℕ) (x : End (lpow X m)), T.ι m x = whiskerRightAlgHom k (lpow X m) X x)
  (hTe : ∀ m, T.e m = lastTwo (P.chainIdem (YDn.colChain n hn)) (lpow X m))
  (hrow : P.chainIdem (YDn.rowChain n hn) = 𝟙 (X ⊗ X) - P.chainIdem (YDn.colChain n hn))
  (hηd : T.η ≠ T.d) (hη : T.η ≠ 0) {q : k} (hq : T.τ * (1 + q) ^ 2 = q) (hgen : IsGeneric q)

include hTe hrow in
/-- The idempotents of the complementary tower are the copies of the idempotent of the chain of
the rows on the last two factors. -/
theorem compl_e_eq_lastTwo_rowChain (m : ℕ) :
    T.compl.e m = lastTwo (P.chainIdem (YDn.rowChain n hn)) (lpow X m) := by
  have hs := map_sub (lastTwoAlgHom k X (lpow X m)) (1 : End (X ⊗ X))
    (P.chainIdem (YDn.colChain n hn))
  rw [map_one] at hs
  rw [hrow, Tower.compl_e, hTe]
  exact hs.symm

include hι in
/-- The restriction of the module of a diagram `μ` with `m + 1` boxes to the Hecke algebra on
`m` strands is the product of the Specht modules of the diagrams with `m` boxes contained in
`μ`, if the modules of the diagrams with `m` boxes are their Specht modules. -/
theorem exists_restrict_specht (m : ℕ)
    (ih : ∀ i : YDn n m, ∃ e : (P.T m i ⟶ lpow X m) ≃ₗ[k] Specht hgen i.toYD,
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (w : P.T m i ⟶ lpow X m),
        e (w ≫ T.heckeHom q hq m x) = x • e w)
    (μ : YDn n (m + 1)) :
    ∃ f : (P.T (m + 1) μ ⟶ lpow X (m + 1)) ≃ₗ[k]
        (Π ν : {ν : YD m // ν.1 ≤ μ.toYD.1}, Specht hgen ν.1),
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (w : P.T (m + 1) μ ⟶ lpow X (m + 1)),
        f (w ≫ T.heckeHom q hq (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x)) =
          x • f w := by
  classical
  choose e he using ih
  let f₁ : (∀ i : {i : YDn n m // YDn.edge n m i μ}, (P.T m i.1 ⟶ lpow X m)) ≃ₗ[k]
      (Π i : {i : YDn n m // YDn.edge n m i μ}, Specht hgen i.1.toYD) :=
    LinearEquiv.piCongrRight fun i => e i.1
  let f₂ : (Π i : {i : YDn n m // YDn.edge n m i μ}, Specht hgen i.1.toYD) ≃ₗ[k]
      (Π ν : {ν : YD m // ν.1 ≤ μ.toYD.1}, Specht hgen ν.1) :=
    LinearEquiv.piCongrLeft' k (fun i : {i : YDn n m // YDn.edge n m i μ} =>
      Specht hgen i.1.toYD) (YDn.subEquiv μ)
  refine ⟨(P.branching m μ).symm ≪≫ₗ f₁ ≪≫ₗ f₂, fun x w => ?_⟩
  have h1 : (P.branching m μ).symm
      (w ≫ T.heckeHom q hq (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x)) =
      fun i => (P.branching m μ).symm w i ≫ T.heckeHom q hq m x := by
    apply (P.branching m μ).injective
    rw [LinearEquiv.apply_symm_apply, T.heckeHom_incl, hι,
      P.branching_comp m μ ((P.branching m μ).symm w) (T.heckeHom q hq m x),
      LinearEquiv.apply_symm_apply]
    rfl
  funext ν
  change e ((YDn.subEquiv μ).symm ν).1 ((P.branching m μ).symm
      (w ≫ T.heckeHom q hq (m + 1) (HeckeAlgebraB.incl (q - 1) q (Nat.le_succ m) x))
        ((YDn.subEquiv μ).symm ν)) =
    x • e ((YDn.subEquiv μ).symm ν).1 ((P.branching m μ).symm w ((YDn.subEquiv μ).symm ν))
  rw [h1, he]

include hι hTe hrow hηd hη in
/-- The step of the induction: if the modules of the diagrams with `m ≥ 2` boxes are their Specht
modules, so are the modules of the diagrams with `m + 1` boxes. -/
theorem exists_linearEquiv_specht_succ (m : ℕ) (hm : 3 ≤ m + 1)
    (ih : ∀ i : YDn n m, ∃ e : (P.T m i ⟶ lpow X m) ≃ₗ[k] Specht hgen i.toYD,
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (w : P.T m i ⟶ lpow X m),
        e (w ≫ T.heckeHom q hq m x) = x • e w)
    (μ : YDn n (m + 1)) :
    ∃ e : (P.T (m + 1) μ ⟶ lpow X (m + 1)) ≃ₗ[k] Specht hgen μ.toYD,
      ∀ (x : HeckeAlgebraB k (q - 1) q (m + 1)) (w : P.T (m + 1) μ ⟶ lpow X (m + 1)),
        e (w ≫ T.heckeHom q hq (m + 1) x) = x • e w := by
  obtain ⟨f, hf⟩ := P.exists_restrict_specht T hι hq hgen m ih μ
  let _ := T.heckeModule q hq (m + 1) (P.T (m + 1) μ)
  have := T.isScalarTower_heckeModule q hq (m + 1) (P.T (m + 1) μ)
  have : Module.Finite k (P.T (m + 1) μ ⟶ lpow X (m + 1)) :=
    Module.Finite.of_basis (P.inclBasis (m + 1) μ)
  rcases Specht.nonempty_linearEquiv_of_restrict hgen m μ.toYD hm
      (fun ν => Specht.exists_branching hgen ν) (P.T (m + 1) μ ⟶ lpow X (m + 1)) f hf with
    ⟨⟨g⟩⟩ | ⟨-, A, B, ⟨g⟩, hcases⟩
  · exact ⟨g.restrictScalars k, fun x w => g.map_smul x w⟩
  · exfalso
    -- if the first summand is the Specht module of a row, `μ` is a row
    have hrowA : (∀ c ∈ A.1.cells, c.1 = 0) → μ = (YDn.rowChain n hn).c (m + 1) := by
      intro hA
      obtain ⟨v, hv⟩ := exists_ne (0 : Specht hgen A)
      refine (P.eq_chain_of_forall_T_eq (YDn.rowChain n hn) le_top T hι
        (P.compl_e_eq_lastTwo_rowChain hn T hTe hrow) hη q hq (Nat.succ_pos m) μ
        (g.symm (v, 0)) (fun h0 => hv ?_) fun i => ?_).2
      · have h2 := congrArg g h0
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        exact congrArg Prod.fst h2
      · change HeckeAlgebraB.T (q - 1) q i • g.symm (v, 0) = q • g.symm (v, 0)
        have h3 : ((q • v, 0) : Specht hgen A × Specht hgen B) = q • (v, 0) := by
          rw [Prod.smul_mk, smul_zero]
        rw [← map_smul g.symm, Prod.smul_mk, smul_zero, Specht.T_smul_of_row hgen A hA i v, h3]
        exact (g.symm.restrictScalars k).map_smul q (v, 0)
    -- if the second summand is the Specht module of a column, `μ` is a column
    have hcolB : (∀ c ∈ B.1.cells, c.2 = 0) → μ = (YDn.colChain n hn).c (m + 1) := by
      intro hB
      obtain ⟨v, hv⟩ := exists_ne (0 : Specht hgen B)
      refine (P.eq_chain_of_forall_T_eq_neg (YDn.colChain n hn)
        (by exact_mod_cast (by omega : 1 ≤ n)) T hι hTe hηd q hq (Nat.succ_pos m) μ
        (g.symm (0, v)) (fun h0 => hv ?_) fun i => ?_).2
      · have h2 := congrArg g h0
        rw [LinearEquiv.apply_symm_apply, map_zero] at h2
        exact congrArg Prod.snd h2
      · change HeckeAlgebraB.T (q - 1) q i • g.symm (0, v) = -g.symm (0, v)
        rw [← map_smul g.symm, Prod.smul_mk, smul_zero, Specht.T_smul_of_col hgen B hB i v,
          ← map_neg g.symm, Prod.neg_mk, neg_zero]
    have hrow1 : ∀ (a : ℕ) (h : List.SortedGE [a]), ∀ c ∈ (YoungDiagram.ofRowLens [a] h).cells,
        c.1 = 0 := by
      intro a h c hc
      obtain ⟨h1, -⟩ := YoungDiagram.mem_ofRowLens.1 ((YoungDiagram.mem_cells _).1 hc)
      simpa using h1
    rcases hcases with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -, h3⟩
    · refine YDn.rowChain_c_ne_two_one hn (m + 1) ?_
      rw [← hrowA (by rw [h2]; exact hrow1 _ _)]
      exact h1
    · refine YDn.rowChain_c_ne_three_one hn (m + 1) ?_
      rw [← hrowA (by rw [h2]; exact hrow1 _ _)]
      exact h1
    · refine YDn.colChain_c_ne_two_one_one hn (m + 1) ?_
      rw [← hcolB fun c hc => ?_]
      · exact h1
      · rw [h3] at hc
        obtain ⟨h4, h5⟩ := YoungDiagram.mem_ofRowLens.1 ((YoungDiagram.mem_cells _).1 hc)
        have h6 : [1, 1, 1, 1][c.1] ∈ [1, 1, 1, 1] := List.getElem_mem h4
        simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at h6
        omega

/-- The module of a label of a chain of labels is, over the Hecke algebra, a Specht module: it
is spanned by one vector. -/
theorem exists_linearEquiv_specht_of_chain {M : ℕ∞} (lc : LabelChain (YDn.edge n) M) {m : ℕ}
    (hm : (m : ℕ∞) ≤ M) :
    ∃ (ν : YD m) (e : (P.T m (lc.c m) ⟶ lpow X m) ≃ₗ[k] Specht hgen ν),
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (w : P.T m (lc.c m) ⟶ lpow X m),
        e (w ≫ T.heckeHom q hq m x) = x • e w := by
  let _ := T.heckeModule q hq m (P.T m (lc.c m))
  have := T.isScalarTower_heckeModule q hq m (P.T m (lc.c m))
  have hne : (P.ladder lc).incl m ≠ 0 := fun h0 =>
    P.ne_zero m (lc.c m) (by rw [← (P.ladder lc).incl_proj m hm, h0, Limits.zero_comp])
  obtain ⟨ν, ⟨g⟩⟩ := Specht.exists_linearEquiv_of_forall_eq_smul (m := m) hgen
    (P.T m (lc.c m) ⟶ lpow X m) ((P.ladder lc).incl m) hne (P.exists_eq_smul_incl lc m hm).1
  exact ⟨ν, g.restrictScalars k, fun x w => g.map_smul x w⟩

include hTe in
/-- The idempotent of the tower fixes the morphisms from the object of the column with two
boxes to the second tensor power. -/
theorem comp_ePos_colChain (w : P.T 2 ((YDn.colChain n hn).c 2) ⟶ lpow X 2) :
    w ≫ T.ePos 2 0 = w := by
  have h : T.ePos 2 0 = (P.ladder (YDn.colChain n hn)).z 2 := by
    rw [← P.lastTwo_chainIdem (YDn.colChain n hn), ← hTe 0]
    exact T.ePos_last 0
  rw [h]
  exact P.comp_ladder_z (YDn.colChain n hn) (by exact_mod_cast hn) rfl w

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include hTe in
/-- The idempotent of the tower kills the morphisms from the object of the row with two boxes
to the second tensor power. -/
theorem comp_ePos_rowChain (w : P.T 2 ((YDn.rowChain n hn).c 2) ⟶ lpow X 2) :
    w ≫ T.ePos 2 0 = 0 := by
  have h : T.ePos 2 0 = (P.ladder (YDn.colChain n hn)).z 2 := by
    rw [← P.lastTwo_chainIdem (YDn.colChain n hn), ← hTe 0]
    exact T.ePos_last 0
  rw [h]
  refine P.comp_ladder_z_eq_zero (YDn.colChain n hn) (fun h2 => ?_) w
  exact (YDn.colChain n hn).h_ne 1 le_rfl (by exact_mod_cast hn)
    ((YDn.rowChain_c_two hn).symm.trans h2.2)

include hn hι hTe hrow hηd hη in
/-- **The modules of the diagrams are the Specht modules.** Let `P` be a Pieri system for `X`
labelled by the Young diagrams with at most `n ≥ 2` rows, and `T` a tower on the endomorphism
algebras of the tensor powers of `X`, with the inclusions `x ↦ x ▷ X`, whose idempotent is the
idempotent of the columns and whose complementary idempotent is that of the rows. For a
generic `q` with `τ (1 + q) ^ 2 = q`, the morphisms from the object of a diagram `μ` with `m`
boxes to the `m`-th tensor power, with the Hecke algebra on `m` strands acting through the
Hecke homomorphism of the tower, form the Specht module of `μ`. -/
theorem exists_linearEquiv_specht : ∀ (m : ℕ) (μ : YDn n m),
    ∃ e : (P.T m μ ⟶ lpow X m) ≃ₗ[k] Specht hgen μ.toYD,
      ∀ (x : HeckeAlgebraB k (q - 1) q m) (w : P.T m μ ⟶ lpow X m),
        e (w ≫ T.heckeHom q hq m x) = x • e w
  | 0, μ => by
    obtain rfl : μ = (YDn.colChain n hn).c 0 := (P.root_unique μ).trans (P.root_unique _).symm
    obtain ⟨ν, e, he⟩ := P.exists_linearEquiv_specht_of_chain T hq hgen (YDn.colChain n hn)
      (m := 0) (by simp)
    have h0 : ∀ κ : YoungDiagram, κ.card = 0 → ⊥ = κ := fun κ hκ =>
      YoungDiagram.eq_of_le_of_card_le bot_le (by rw [hκ]; exact Nat.zero_le _)
    obtain rfl : ν = ((YDn.colChain n hn).c 0).toYD :=
      Subtype.ext ((h0 _ ν.2).symm.trans (h0 _ ((YDn.colChain n hn).c 0).2.1))
    exact ⟨e, he⟩
  | 1, μ => by
    obtain rfl : μ = (YDn.colChain n hn).c 1 :=
      Subtype.ext ((eq_colDiagram_one μ.2.1).trans
        (eq_colDiagram_one ((YDn.colChain n hn).c 1).2.1).symm)
    obtain ⟨ν, e, he⟩ := P.exists_linearEquiv_specht_of_chain T hq hgen (YDn.colChain n hn)
      (m := 1) (by exact_mod_cast (by omega : 1 ≤ n))
    obtain rfl : ν = ((YDn.colChain n hn).c 1).toYD :=
      Subtype.ext ((eq_colDiagram_one ν.2).trans
        (eq_colDiagram_one ((YDn.colChain n hn).c 1).2.1).symm)
    exact ⟨e, he⟩
  | 2, μ => by
    have h1q := hgen.one_add_ne_zero
    have hedge : YDn.edge n 1 ((YDn.colChain n hn).c 1) μ := by
      intro x hx
      obtain ⟨h1, h2⟩ := (YDn.colChain_c_cells hn (by omega) x).1 hx
      obtain ⟨y, hy⟩ : μ.1.cells.Nonempty := Finset.card_pos.1 (by
        rw [show μ.1.cells.card = 2 from μ.2.1]
        exact Nat.succ_pos 1)
      exact μ.1.isLowerSet (Prod.le_def.2 ⟨by omega, by omega⟩) hy
    rcases ((YDn.colChain n hn).succ 1 le_rfl (by exact_mod_cast (by omega : 1 ≤ n)) μ).mp hedge
      with ⟨rfl, -⟩ | h
    · obtain ⟨ν, e, he⟩ := P.exists_linearEquiv_specht_of_chain T hq hgen (YDn.colChain n hn)
        (m := 2) (by exact_mod_cast hn)
      obtain ⟨v, hv⟩ := exists_ne (0 : Specht hgen ν)
      have hcol := Specht.col_of_T_smul hgen ν hv fun i => by
        have hi : i = (⟨0, Nat.one_pos⟩ : Fin (2 - 1)) := Fin.ext (by have := i.isLt; omega)
        have h1 := comp_heckeHom_T T q hq i (e.symm v)
        rw [hi] at h1 ⊢
        rw [P.comp_ePos_colChain hn T hTe] at h1
        have h2 := he (HeckeAlgebraB.T (q - 1) q ⟨0, Nat.one_pos⟩) (e.symm v)
        rw [LinearEquiv.apply_symm_apply] at h2
        have h3 : q • e.symm v - (1 + q) • e.symm v = -e.symm v := by
          rw [add_smul, one_smul]
          abel
        rw [← h2, h1, h3, map_neg, LinearEquiv.apply_symm_apply]
      obtain rfl : ν = ((YDn.colChain n hn).c 2).toYD :=
        Subtype.ext (eq_of_forall_snd_eq_zero (fun c hc => hcol c ((YoungDiagram.mem_cells c).2 hc))
          (fun c hc => ((YDn.colChain_c_cells hn hn c).1 hc).1)
          (ν.2.trans ((YDn.colChain n hn).c 2).2.1.symm))
      exact ⟨e, he⟩
    · obtain rfl : μ = (YDn.rowChain n hn).c 2 := h.trans (YDn.rowChain_c_two hn).symm
      obtain ⟨ν, e, he⟩ := P.exists_linearEquiv_specht_of_chain T hq hgen (YDn.rowChain n hn)
        (m := 2) le_top
      obtain ⟨v, hv⟩ := exists_ne (0 : Specht hgen ν)
      have hrow' := Specht.row_of_T_smul hgen ν hv fun i => by
        have hi : i = (⟨0, Nat.one_pos⟩ : Fin (2 - 1)) := Fin.ext (by have := i.isLt; omega)
        have h1 := comp_heckeHom_T T q hq i (e.symm v)
        rw [hi] at h1 ⊢
        rw [P.comp_ePos_rowChain hn T hTe, smul_zero, sub_zero] at h1
        have h2 := he (HeckeAlgebraB.T (q - 1) q ⟨0, Nat.one_pos⟩) (e.symm v)
        rw [LinearEquiv.apply_symm_apply] at h2
        rw [← h2, h1, map_smul, LinearEquiv.apply_symm_apply]
      obtain rfl : ν = ((YDn.rowChain n hn).c 2).toYD :=
        Subtype.ext (eq_of_forall_fst_eq_zero
          (fun c hc => hrow' c ((YoungDiagram.mem_cells c).2 hc))
          (fun c hc => ((YDn.rowChain_c_cells hn 2 c).1 hc).1)
          (ν.2.trans ((YDn.rowChain n hn).c 2).2.1.symm))
      exact ⟨e, he⟩
  | m + 3, μ =>
    P.exists_linearEquiv_specht_succ hn T hι hTe hrow hηd hη hq hgen (m + 2) (by omega)
      (fun i => exists_linearEquiv_specht (m + 2) i) μ

section Outputs

variable (m : ℕ)

include hn hι hTe hrow hηd hη hgen in
/-- **The Hecke algebra maps onto the endomorphisms of the tensor powers.** In the setting of
`KazhdanWenzl.PieriSystem.exists_linearEquiv_specht`, the Hecke homomorphism of the tower is
surjective in every level. -/
theorem heckeHom_surjective : Function.Surjective (T.heckeHom q hq m) := by
  choose e he using P.exists_linearEquiv_specht hn T hι hTe hrow hηd hη hq hgen m
  exact Specht.surjective_of_linearEquiv hgen YDn.toYD (YDn.toYD_injective n m)
    (T.heckeHom q hq m) (fun μ : YDn n m => (P.T m μ ⟶ lpow X m))
    (P.action_injective m) e he

include hn hι hTe hrow hηd hη in
/-- **The kernel of the Hecke homomorphism.** In the setting of
`KazhdanWenzl.PieriSystem.exists_linearEquiv_specht`, an element of the Hecke algebra on `m`
strands acts as zero on the `m`-th tensor power if and only if it acts as zero on the Specht
modules of the Young diagrams with `m` boxes and at most `n` rows. -/
theorem heckeHom_eq_zero_iff (x : HeckeAlgebraB k (q - 1) q m) :
    T.heckeHom q hq m x = 0 ↔ ∀ (μ : YDn n m) (v : Specht hgen μ.toYD), x • v = 0 := by
  choose e he using P.exists_linearEquiv_specht hn T hι hTe hrow hηd hη hq hgen m
  exact Specht.map_eq_zero_iff_of_linearEquiv hgen YDn.toYD
    (T.heckeHom q hq m) (fun μ : YDn n m => (P.T m μ ⟶ lpow X m))
    (P.action_injective m) e he x

include hn hι hTe hrow hηd hη in
/-- **The central idempotents.** In the setting of
`KazhdanWenzl.PieriSystem.exists_linearEquiv_specht`, an element of the Hecke algebra that
acts as the identity on the Specht module of a diagram `μ₀` with at most `n` rows and as zero
on the Specht modules of the other diagrams with at most `n` rows is mapped to the central
idempotent of `μ₀`. -/
theorem heckeHom_eq_isotypic (μ₀ : YDn n m) (z : HeckeAlgebraB k (q - 1) q m)
    (h1 : ∀ v : Specht hgen μ₀.toYD, z • v = v)
    (h0 : ∀ μ : YDn n m, μ ≠ μ₀ → ∀ v : Specht hgen μ.toYD, z • v = 0) :
    T.heckeHom q hq m z = P.isotypic m μ₀ := by
  choose e he using P.exists_linearEquiv_specht hn T hι hTe hrow hηd hη hq hgen m
  apply P.action_injective m
  funext μ
  refine LinearMap.ext fun w => ?_
  change w ≫ T.heckeHom q hq m z = w ≫ P.isotypic m μ₀
  by_cases hμ : μ = μ₀
  · subst hμ
    rw [P.comp_isotypic]
    apply (e μ).injective
    rw [he, h1]
  · rw [P.comp_isotypic_of_ne hμ]
    apply (e μ).injective
    rw [he, h0 μ hμ, map_zero]

include hn hι hTe hrow hηd hη in
/-- **The idempotent of the columns.** In the setting of
`KazhdanWenzl.PieriSystem.exists_linearEquiv_specht`, for `m ≤ n` an element of the Hecke
algebra that acts as the identity on the Specht module of the column with `m` boxes and as zero
on the Specht modules of the other diagrams with at most `n` rows is mapped to the idempotent
of the tensor power that belongs to the chain of the columns. -/
theorem heckeHom_eq_ladder_z {m : ℕ} (hm : m ≤ n) (z : HeckeAlgebraB k (q - 1) q m)
    (h1 : ∀ v : Specht hgen ((YDn.colChain n hn).c m).toYD, z • v = v)
    (h0 : ∀ μ : YDn n m, μ ≠ (YDn.colChain n hn).c m → ∀ v : Specht hgen μ.toYD, z • v = 0) :
    T.heckeHom q hq m z = (P.ladder (YDn.colChain n hn)).z m := by
  rw [P.heckeHom_eq_isotypic hn T hι hTe hrow hηd hη hq hgen m _ z h1 h0]
  apply P.action_injective m
  funext μ
  refine LinearMap.ext fun w => ?_
  change w ≫ P.isotypic m ((YDn.colChain n hn).c m) = w ≫ (P.ladder (YDn.colChain n hn)).z m
  by_cases hμ : μ = (YDn.colChain n hn).c m
  · rw [P.comp_ladder_z (YDn.colChain n hn) (by exact_mod_cast hm) hμ]
    subst hμ
    exact P.comp_isotypic w
  · rw [P.comp_isotypic_of_ne hμ, P.comp_ladder_z_eq_zero (YDn.colChain n hn) fun h => hμ h.2]

end Outputs

end PieriSystem

end KazhdanWenzl
