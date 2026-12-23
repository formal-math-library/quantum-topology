/-
The affine datum of the special linear algebra.
-/
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA
import Canon.Lemmas.LieSuper.SlTrace.Simple
import Canon.Lemmas.FurtherProofs.LevelVacua.Dimension.Simple
import Canon.Lemmas.RootSystem.Comark
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# The affine datum of the special linear algebra

The matrix units next to the diagonal and the trace form make `sl(n + 2)` a Lie algebra with the
data of its affine algebra.  The integrable modules of weight zero of these data are integrable
highest weight modules of the affine algebra of `sl(n + 2)`.

## Main definitions

* `FurtherNotions.slDatum`

## Main results

* `FurtherNotions.isIntegrableHighestWeight_of_isIntegrable`
-/

noncomputable section

open CFT LieAlgebra LieAlgebra.SpecialLinear QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions

/-- The first index is not the last. -/
theorem zero_ne_last (n : ℕ) : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) :=
  (Fin.last_pos).ne

/-- The generators of `sl(n + 2)` next to the diagonal. -/
theorem exists_slBasis (n : ℕ) : ∃ (H : LieSubalgebra ℂ (sl (Fin (n + 2)) ℂ))
    (b : LieAlgebra.Basis (Fin (n + 1)) H), b.A = CartanMatrix.A (n + 1) ∧ ∀ i,
      (b.h i : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
        Matrix.single i.castSucc i.castSucc 1 - Matrix.single i.succ i.succ 1 ∧
      (b.e i : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) = Matrix.single i.castSucc i.succ 1 ∧
      (b.f i : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) = Matrix.single i.succ i.castSucc 1 :=
  exists_basis_cartanMatrix_A_coe ℂ (n + 1)

/-- The action of the coroots on matrix units. -/
theorem lie_coroot_single (n : ℕ) (i : Fin (n + 1)) {a b : Fin (n + 2)} (hab : a ≠ b) {m : ℤ}
    (hm : ((if i.castSucc = a then 1 else 0) - if i.castSucc = b then 1 else 0) -
      ((if i.succ = a then 1 else 0) - if i.succ = b then 1 else 0) = m) :
    ⁅(exists_slBasis n).choose_spec.choose.h i, single a b hab (1 : ℂ)⁆ =
      m • single a b hab (1 : ℂ) := by
  refine Subtype.ext (Eq.trans ?_ (map_zsmul (sl (Fin (n + 2)) ℂ).toSubmodule.subtype _ _).symm)
  rw [Submodule.subtype_apply, LieSubalgebra.coe_bracket,
    ((exists_slBasis n).choose_spec.choose_spec.2 i).1, val_single, sub_lie,
    Matrix.lie_single_self_single, Matrix.lie_single_self_single, ← sub_smul, hm]

/-- **The affine datum of `sl(n + 2)`** with the trace form. -/
def slDatum (n : ℕ) : AffineDatum (Fin (n + 1)) (sl (Fin (n + 2)) ℂ) where
  cartan := (exists_slBasis n).choose
  gen := (exists_slBasis n).choose_spec.choose
  form := slTraceForm (n + 2)
  form_inv := slTraceForm_lieInvariant _
  form_symm := slTraceForm_isSymm _
  E := single 0 (Fin.last (n + 1)) (zero_ne_last n) 1
  F := single (Fin.last (n + 1)) 0 (zero_ne_last n).symm 1
  form_E_F := by
    rw [slTraceForm, LieSubalgebra.matrixTraceForm_apply, val_single, val_single]
    simp
  e_lie_E i := by
    refine Subtype.ext ?_
    rw [LieSubalgebra.coe_bracket, ((exists_slBasis n).choose_spec.choose_spec.2 i).2.1,
      val_single, Matrix.lie_single_single, if_neg (Fin.succ_ne_zero i),
      if_neg (Fin.castSucc_lt_last i).ne', sub_zero]
    rfl
  f_lie_F i := by
    refine Subtype.ext ?_
    rw [LieSubalgebra.coe_bracket, ((exists_slBasis n).choose_spec.choose_spec.2 i).2.2,
      val_single, Matrix.lie_single_single, if_neg (Fin.castSucc_lt_last i).ne,
      if_neg (Fin.succ_ne_zero i).symm, sub_zero]
    rfl
  comark _ := 1
  E_lie_F := by
    refine Subtype.ext ?_
    rw [LieSubalgebra.coe_bracket, val_single, val_single, Matrix.lie_single_single, if_pos rfl,
      if_pos rfl]
    simp only [one_smul]
    refine Eq.trans ?_ (map_sum (sl (Fin (n + 2)) ℂ).toSubmodule.subtype _ _).symm
    refine Eq.trans ?_ (Finset.sum_congr rfl fun i _ =>
      ((exists_slBasis n).choose_spec.choose_spec.2 i).1).symm
    have h1 := Fin.sum_univ_castSucc fun i : Fin (n + 2) => Matrix.single i i (1 : ℂ)
    rw [Fin.sum_univ_succ] at h1
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, h1]
  mark i := (if i = 0 then 1 else 0) + if i = Fin.last n then 1 else 0
  h_lie_E i := lie_coroot_single n i (zero_ne_last n) <| by
    rw [if_neg (Fin.castSucc_lt_last i).ne, if_neg (Fin.succ_ne_zero i)]
    simp only [Fin.castSucc_eq_zero_iff, ← Fin.succ_last, Fin.succ_inj]
    ring
  h_lie_F i := by
    rw [← neg_zsmul]
    refine lie_coroot_single n i (zero_ne_last n).symm ?_
    rw [if_neg (Fin.castSucc_lt_last i).ne, if_neg (Fin.succ_ne_zero i)]
    simp only [Fin.castSucc_eq_zero_iff, ← Fin.succ_last, Fin.succ_inj]
    ring
  sum_comark_mul_mark := by simp [Finset.sum_add_distrib]
  ratio _ := 1
  ratio_pos _ := one_pos
  form_e_f i := by
    obtain ⟨-, h, h'⟩ := (exists_slBasis n).choose_spec.choose_spec.2 i
    rw [slTraceForm, LieSubalgebra.matrixTraceForm_apply, h, h']
    simp

/-- A highest weight vector is killed by the Lie algebra of the raising generators. -/
theorem apply_mono_zero_eq_zero {ι L M : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] {D : AffineDatum ι L} {K : ℂ} {ρ : D.LevelModule K M} {w : ι → ℂ}
    {v : M} (h : D.IsHighest ρ w v) {x : L}
    (hx : x ∈ LieSubalgebra.lieSpan ℂ L (Set.range D.gen.e)) :
    ρ.toLieHom (D.mono 0 x) v = 0 := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact h.raise i
  | zero => rw [AffineDatum.mono_zero, map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [AffineDatum.mono_add, map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [AffineDatum.mono_smul, map_smul, LinearMap.smul_apply, hx, smul_zero]
  | lie x y _ _ hx hy =>
    rw [← AffineDatum.mono_zero_lie_mono, LieAlgebra.rep_lie_apply, hx, hy, map_zero, map_zero,
      sub_zero]

/-- **An integrable module of weight zero** of the datum is an integrable highest weight module. -/
theorem isIntegrableHighestWeight_of_isIntegrable {n K : ℕ} {M : Type} [AddCommGroup M] [Module ℂ M]
    {ρ : AffineLaurent.LevelModule (slTraceForm_lieInvariant (n + 2)) (slTraceForm_isSymm (n + 2))
      (K : ℂ) M} {v : M} (h : (slDatum n).IsIntegrable ρ 0 v) :
    IsIntegrableHighestWeight (n + 2) K 0 ρ v := by
  have hb := (exists_slBasis n).choose_spec.choose_spec.2
  have := SlTrace.isSimple_sl n
  refine ⟨(CartanDatum.mem_levelWeights_typeA_iff (by omega)).2 ⟨fun _ => le_rfl, by simp⟩,
    h.ne_zero, fun c hc x => h.pos c x hc, fun i j hij => ?_, fun i => ?_,
    fun S hS => h.eq_bot_or_top hS⟩
  · let S := (LieSubalgebra.lieSpan ℂ _ (Set.range (slDatum n).gen.e)).map (sl (Fin (n + 2)) ℂ).incl
    have hS (i : Fin (n + 1)) : Matrix.single i.castSucc i.succ (1 : ℂ) ∈ S :=
      (LieSubalgebra.mem_map _ _ _).2 ⟨_, LieSubalgebra.subset_lieSpan ⟨i, rfl⟩, (hb i).2.1⟩
    obtain ⟨x, hx, hxe⟩ := (LieSubalgebra.mem_map _ _ _).1
      (single_mem_of_lt hS (j - i - 1) i j (by have := Fin.lt_def.1 hij; omega))
    rw [← show x = single i j hij.ne 1 from Subtype.ext (hxe.trans (val_single _ _ _ _).symm)]
    exact apply_mono_zero_eq_zero h.toIsHighest hx
  · have h1 := h.weight i
    rw [show singleSubSingle (⟨i, by omega⟩ : Fin (n + 2)) ⟨i + 1, by omega⟩ (1 : ℂ) =
      (slDatum n).gen.h i from Subtype.ext ((val_singleSubSingle _ _ _).trans (hb i).1.symm)]
    exact h1.trans (by simp)

/-- The Cartan datum of type `A` is indecomposable. -/
theorem isIndecomposable_typeA (n : ℕ) : (CartanDatum.typeA (n + 1)).IsIndecomposable := by
  refine ⟨⟨0⟩, fun S ⟨i, hi⟩ hS => Finset.eq_univ_of_forall fun j => ?_⟩
  refine SlTrace.forall_of_cartanMatrix_A (· ∈ S) (fun i j hi hij => ?_) hi j
  by_contra hj
  exact hij (((CartanMatrix.A_isSymm (n + 1)).apply i j).trans (hS i hi j hj))

end FurtherNotions
