import Canon.Lemmas.LanglandsStatement.Semipurity.CyclicExt
import Canon.Lemmas.LanglandsStatement.Semipurity.MixedNormalForm
import Canon.Lemmas.LanglandsStatement.Semipurity.TransversalRegular
import Mathlib.Logic.Equiv.Fintype

/-!
# Extensions out of the quotient by a mixed family

Let `N` be the quotient of the operators by right multiplications by the `z_i`, `i ∈ C`, and the
other derivations, and let `L` be supported on the zero locus of `m` functions `z_i` containing
those of `C`. The extensions of `N` by `L` vanish
below `m - |C|`, and in that degree they are the horizontal vectors killed by the `m` functions.

## Main results

* `Semipurity.mixedOp_commute`: the mixed family commutes.
* `Semipurity.exists_injective_ext_mixedQuotient`: the vanishing and the degree `m - |C|`.
-/

universe t u

open CategoryTheory Limits Abelian CochainComplex

open scoped ModuleCat

noncomputable section

namespace Semipurity

variable {R D : Type u} [CommRing R] [Ring D] {n : ℕ} (Φ : DifferentialFrame R D n)
  {C : Finset (Fin n)} {z : Fin n → R}

/-- The members of a mixed family commute. -/
theorem mixedOp_commute (hz : ∀ i ∈ C, ∀ l ∉ C, Φ.der l (z i) = 0) (i l : Fin n) :
    Commute (mixedOp Φ C z i) (mixedOp Φ C z l) := by
  have h : ∀ i ∈ C, ∀ l ∉ C, Commute (Φ.coeff (z i)) (Φ.op l) := fun i hi l hl => by
    have := Φ.op_coeff l (z i)
    rw [hz i hi l hl, map_zero, add_zero] at this
    exact this.symm
  rw [mixedOp, mixedOp]
  split_ifs with hi hl hl
  · exact (Commute.all (z i) (z l)).map Φ.coeff
  · exact h i hi l hl
  · exact (h l hl i hi).symm
  · exact Φ.op_commute i l

variable {k : Type t} [Field k] [CharZero k] [Algebra k D] [HasExt.{u} (ModuleCat.{u} D)]
  (hder : ∀ l i, Φ.der l (z i) = if l = i then 1 else 0) {m : ℕ} (e : Fin m ↪ Fin n)
  (hC : ∀ i ∈ C, i ∈ Set.range e) {N : ModuleCat.{u} D} (a : ModuleCat.of D D ⟶ N)
  (hpres : ∀ σ : Equiv.Perm (Fin n),
    IsRegularFamily (fun i => mixedMul Φ (C := C) (z := z) (σ i)) a.hom)
  {L : ModuleCat.{u} D}
  (hnil : ∀ j (ℓ : L), ∃ a : ℕ, Φ.coeff (z (e j) ^ a) • ℓ = 0)

include hder hC hpres hnil in
/-- A map detecting the extensions in degree `m - |C|`, and the vanishing below. -/
theorem exists_injective_ext_mixedQuotient :
    ∃ r, r + C.card = m ∧ (∀ i, i < r → Subsingleton (Ext.{u} N L i)) ∧
      ∃ τ : Ext.{u} N L r →ₗ[k] L, Function.Injective τ ∧
        ∀ ℓ, ℓ ∈ LinearMap.range τ ↔ (∀ j, Φ.coeff (z (e j)) • ℓ = 0) ∧
          ∀ l, l ∉ Set.range e → Φ.op l • ℓ = 0 := by
  classical
  have hzC : ∀ i ∈ C, ∀ l ∉ C, Φ.der l (z i) = 0 := fun i hi l hl => by
    rw [hder, if_neg]
    rintro rfl
    exact hl hi
  let A := (Finset.univ.map e) \ C
  let g : Fin A.card ↪ Fin n := A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hgA : ∀ l, l ∈ Set.range g ↔ l ∈ A := fun l => by
    constructor
    · rintro ⟨i, rfl⟩
      exact (A.equivFin.symm i).2
    · exact fun hl => ⟨A.equivFin ⟨l, hl⟩, by simp [g]⟩
  have hg : ∀ l, l ∈ Set.range g ↔ l ∈ Set.range e ∧ l ∉ C := fun l => by
    rw [hgA]
    simp [A]
  have hcard : A.card + C.card = m := by
    rw [Finset.card_sdiff_add_card_eq_card, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    intro l hl
    simpa using hC l hl
  obtain ⟨hr, σ, hσ, hσ'⟩ : ∃ (hr : A.card ≤ n) (σ : Equiv.Perm (Fin n)),
      (∀ i, σ (Fin.castLE hr i) = g i) ∧ ∀ l : Fin n, A.card ≤ l → σ l ∉ Set.range g := by
    have hr : A.card ≤ n := by simpa using Fintype.card_le_of_embedding g
    let E : {x // x ∈ Set.range (Fin.castLE hr)} ≃ {x // x ∈ Set.range g} :=
      (Equiv.ofInjective _ (Fin.castLE_injective hr)).symm.trans (Equiv.ofInjective _ g.injective)
    refine ⟨hr, E.extendSubtype, fun i => ?_, fun l hl => E.extendSubtype_not_mem l ?_⟩
    · rw [E.extendSubtype_apply_of_mem (Fin.castLE hr i) ⟨i, rfl⟩]
      simp [E]
    · rintro ⟨i, rfl⟩
      exact absurd hl (by simp [i.isLt])
  let P : Fin n → D := fun i => mixedOp Φ C z (σ i)
  let act : D →+* Module.End k L := Module.toModuleEnd k L
  let x : Fin A.card → Module.End k L := fun j => act (Φ.coeff (z (g j)))
  let d : Fin A.card → Module.End k L := fun j => act (Φ.op (g j))
  have hPg : ∀ i, P (Fin.castLE hr i) = Φ.op (g i) := fun i => by
    simp only [P, hσ, mixedOp, if_neg ((hg _).1 ⟨i, rfl⟩).2]
  have hxd : ∀ i j, i ≠ j → Commute (Φ.coeff (z (g i))) (Φ.op (g j)) := fun i j hij => by
    have := Φ.op_coeff (g j) (z (g i))
    rw [hder, if_neg (g.injective.ne hij.symm), map_zero, add_zero] at this
    exact this.symm
  obtain ⟨b, hb, hbsurj, hbker, hbreg⟩ := WeylTorsion.exists_isRegularFamily (x := x) (d := d)
    (fun j => by
      rw [← map_mul, ← map_mul, ← map_sub, Φ.op_coeff, add_sub_cancel_left, hder, if_pos rfl,
        map_one, map_one])
    (fun i j hij => (hxd i j hij).map act)
    (fun i j => ((Commute.all (z (g i)) (z (g j))).map Φ.coeff).map act)
    (fun i j => (Φ.op_commute (g i) (g j)).map act)
    (fun j ℓ => by
      obtain ⟨i, hi⟩ := ((hg _).1 ⟨j, rfl⟩).1
      obtain ⟨a, ha⟩ := hnil i ℓ
      refine ⟨a, ?_⟩
      change (act (Φ.coeff (z (g j))) ^ a) ℓ = 0
      rw [← map_pow, ← map_pow, ← hi]
      exact ha)
  obtain ⟨hlt, τ, hτ, hτr⟩ := ext_cyclicQuotient (k := k) P (fun i l => mixedOp_commute Φ hzC _ _)
    a (hpres σ) hr L b d (fun i ℓ => by rw [hPg]; rfl) hbsurj hbker hbreg
  refine ⟨A.card, hcard, hlt, (Submodule.subtype _).comp τ, Subtype.val_injective.comp hτ,
    fun ℓ => ?_⟩
  have hcomm : ∀ l : Fin n, A.card ≤ l → ∀ ℓ : L, (b (P l • ℓ) : L) = P l • (b ℓ : L) :=
    fun l hl ℓ => by
      have hmem : ℓ - (b ℓ : L) ∈ ⨆ j, LinearMap.range (d j) := by
        rw [← hbker, LinearMap.mem_ker, map_sub, hb, sub_self]
      have hle : (⨆ j, LinearMap.range (d j)) ≤
          (⨆ j, LinearMap.range (d j)).comap (act (P l)) := iSup_le fun j => by
        rintro _ ⟨v, rfl⟩
        refine Submodule.mem_iSup_of_mem j ⟨P l • v, ?_⟩
        change Φ.op (g j) • P l • v = P l • Φ.op (g j) • v
        rw [smul_smul, smul_smul, ← hPg j, (mixedOp_commute Φ hzC _ _).eq]
      have hK : P l • (b ℓ : L) ∈ (⨅ j, LinearMap.ker (x j) : Submodule k L) := by
        refine Submodule.mem_iInf _ |>.2 fun j => ?_
        have hzero : Φ.coeff (z (g j)) • (b ℓ : L) = 0 := (Submodule.mem_iInf _).1 (b ℓ).2 j
        have hc : Commute (Φ.coeff (z (g j))) (P l) := by
          simp only [P, mixedOp]
          split_ifs with hlC
          · exact (Commute.all (z (g j)) (z (σ l))).map Φ.coeff
          · have h := Φ.op_coeff (σ l) (z (g j))
            rw [hder, if_neg fun h => hσ' l hl ⟨j, h.symm⟩, map_zero, add_zero] at h
            exact h.symm
        change Φ.coeff (z (g j)) • P l • (b ℓ : L) = 0
        rw [smul_smul, hc.eq, mul_smul, hzero, smul_zero]
      have h0 : b (act (P l) (ℓ - (b ℓ : L))) = 0 := by
        rw [← LinearMap.mem_ker, hbker]
        exact hle hmem
      rw [map_sub, map_sub, sub_eq_zero] at h0
      exact (congrArg Subtype.val h0).trans (congrArg Subtype.val (hb ⟨_, hK⟩))
  constructor
  · rintro ⟨α, rfl⟩
    obtain ⟨ℓ, hℓb, hℓ⟩ := (hτr (τ α)).1 ⟨α, rfl⟩
    have hP0 : ∀ i : Fin n, i ∉ Set.range g → mixedOp Φ C z i • ((τ α : L)) = 0 := fun i hi => by
      have hl : A.card ≤ (σ.symm i : ℕ) := not_lt.1 fun h => hi
        ⟨⟨σ.symm i, h⟩, ((hσ ⟨σ.symm i, h⟩).symm.trans (σ.apply_symm_apply i))⟩
      have := (hcomm _ hl ℓ).symm.trans (congrArg Subtype.val (hℓ _ hl))
      simp only [P, σ.apply_symm_apply, hℓb] at this
      exact this
    refine ⟨fun j => ?_, fun l hl => ?_⟩
    · by_cases hj : e j ∈ C
      · have := hP0 (e j) fun h => ((hg _).1 h).2 hj
        rwa [mixedOp, if_pos hj] at this
      · obtain ⟨i, hi⟩ := (hg (e j)).2 ⟨⟨j, rfl⟩, hj⟩
        rw [← hi]
        exact (Submodule.mem_iInf _).1 (τ α).2 i
    · have := hP0 l fun h => hl ((hg l).1 h).1
      rwa [mixedOp, if_neg fun h => hl (hC l h)] at this
  · rintro ⟨hz0, hop0⟩
    have hK : ℓ ∈ (⨅ j, LinearMap.ker (x j) : Submodule k L) := by
      refine Submodule.mem_iInf _ |>.2 fun j => ?_
      obtain ⟨i, hi⟩ := ((hg _).1 ⟨j, rfl⟩).1
      change Φ.coeff (z (g j)) • ℓ = 0
      rw [← hi]
      exact hz0 i
    obtain ⟨α, hα⟩ := (hτr ⟨ℓ, hK⟩).2 ⟨ℓ, hb ⟨ℓ, hK⟩, fun l hl => by
      have h0 : P l • ℓ = 0 := by
        simp only [P, mixedOp]
        split_ifs with hlC
        · obtain ⟨j, hj⟩ := hC _ hlC
          rw [← hj]
          exact hz0 j
        · exact hop0 _ fun he => hσ' l hl ((hg _).2 ⟨he, hlC⟩)
      rw [h0, map_zero]⟩
    exact ⟨α, congrArg Subtype.val hα⟩

end Semipurity
