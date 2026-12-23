/-
Weights of module categories over a graded fusion category.
-/
import Canon.Lemmas.FurtherProofs.StrongFrobenius.GroupMatrices
import Canon.Lemmas.FurtherProofs.StrongFrobenius.ModuleHom
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.GradingFPdim
import Canon.Lemmas.TensorCat.MoritaRestrict

/-!
# Weights of module categories over a graded fusion category

Let `C` be a fusion category with a faithful grading by a finite group `G` and `M` a semisimple
module category over `C` with finitely many classes of simple objects. The weight
`moduleWeight k C m m` of a simple object `m` of `M` is the sum over `g` of the parts
`V g m m = ∑ FPdim i * dim Hom(i ⊙ m, m)`, `i` running through the classes of simple objects of
degree `g`. The matrices `V g` satisfy `V g * V h = N • V (g * h)` for the Frobenius–Perron
dimension `N` of the component of degree `1`, so that the weight is a multiple of its part of
degree `1` by a divisor of the order of `G`.

* `moduleWeight_fullSubcategory`: the weight for a fusion subcategory acting on `M`.
* `exists_dvd_card_moduleWeight_eq`: the theorem.
-/

namespace FurtherProofs.StrongFrobenius

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction Module TensorCat

universe w v₁ u₁ v₂ u₂

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The weight of an object of a module category over a fusion category, for the action of a fusion
subcategory: the sum over the classes of simple objects that lie in the subcategory. -/
theorem moduleWeight_fullSubcategory (P : ObjectProperty C) [IsThickMonoidal P]
    [Fintype (SimpleClass C)] [DecidablePred fun a : SimpleClass C => P a.out] (m n : M) :
    moduleWeight k P.FullSubcategory (M := RestrictAlong P.ι M) m n =
      ∑ a : SimpleClass C, (if P a.out then
        FPdim a.out * (finrank k (a.out ⊙ₗ m ⟶ n) : ℝ) else 0) := by
  have := IsThickMonoidal.isFusion_fullSubcategory k P
  obtain ⟨e, he⟩ := SimpleClass.exists_equiv_fullSubcategory k P
  have h1 : ∀ a : SimpleClass P.FullSubcategory,
      FPdim a.out * (finrank k (a.out.obj ⊙ₗ m ⟶ n) : ℝ) =
        FPdim (e a).1.out * (finrank k ((e a).1.out ⊙ₗ m ⟶ n) : ℝ) := fun a => by
    rw [FPdim_fullSubcategory k P a.out, FrobeniusPerron.FPdim_eq_of_iso (he a).some]
    exact congrArg (fun d : ℕ => FPdim (e a).1.out * (d : ℝ))
      (Linear.homCongr k ((actionRight C m).mapIso (he a).some) (Iso.refl n)).finrank_eq
  refine (finsum_congr h1).trans ?_
  rw [finsum_comp_equiv e (f := fun x : {a : SimpleClass C // P a.out} =>
      FPdim x.1.out * (finrank k (x.1.out ⊙ₗ m ⟶ n) : ℝ)),
    finsum_eq_sum_of_fintype, ← Finset.sum_filter,
    ← Finset.sum_subtype (Finset.univ.filter fun a : SimpleClass C => P a.out)
      (fun a => by simp) (fun a => FPdim a.out * (finrank k (a.out ⊙ₗ m ⟶ n) : ℝ))]

variable [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M] [Finite (SimpleClass M)]

/-- Let `M` be a semisimple module category over a fusion category `C` with a faithful grading by
a finite group `G`. The weight of a simple object `m` of `M`, seen from itself, is a multiple by a
divisor of the order of `G` of its weight for the action of the component of degree `1`. -/
theorem exists_dvd_card_moduleWeight_eq {G : Type} [Group G] [Finite G] (γ : Grading G C)
    (hγ : γ.IsFaithful) (m : M) [Simple m] :
    ∃ s : ℕ, s ∣ Nat.card G ∧ moduleWeight k C m m = s * moduleWeight k
      (γ.component 1).FullSubcategory (M := RestrictAlong (γ.component 1).ι M) m m := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  let _ : Fintype G := Fintype.ofFinite G
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hsM := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)
  choose deg hdeg using fun a : SimpleClass C => γ.exists_component_of_simple a.out
  let H : SimpleClass C → SimpleClass M → SimpleClass M → ℝ :=
    fun a m n => (finrank k (a.out ⊙ₗ m.out ⟶ n.out) : ℝ)
  let V : G → SimpleClass M → SimpleClass M → ℝ :=
    fun g n m => ∑ a, if deg a = g then FPdim a.out * H a m n else 0
  have hpos : ∀ a : SimpleClass C, 0 < FPdim a.out := fun a =>
    lt_of_lt_of_le one_pos (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))
  have hone : deg (SimpleClass.unit k C) = 1 := by
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg _) (γ.of_iso e.symm γ.unit_mem)
  have hN : 0 < ∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0) :=
    Finset.sum_pos' (fun b _ => by split_ifs <;> positivity)
      ⟨SimpleClass.unit k C, Finset.mem_univ _, by rw [if_pos hone]; exact pow_pos (hpos _) 2⟩
  have hnn : ∀ g i j, 0 ≤ V g i j := fun g i j => Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact mul_nonneg (hpos a).le (Nat.cast_nonneg _)
    · exact le_rfl
  have hmul := sum_mul_sum_eq_of_fusion deg (fun a => FPdim a.out)
    (fun b a e => (finrank k (e.out ⟶ b.out ⊗ a.out) : ℝ)) H
    (∑ b : SimpleClass C, (if deg b = 1 then FPdim b.out ^ 2 else 0))
    (fun b a m n => by
      have h1 := finrank_hom_action_eq_sum_right k b.out (a.out ⊙ₗ m.out) n.out
      have h2 := finrank_hom_action_eq_sum k (b.out ⊗ a.out) m.out n.out
      rw [(Linear.homCongr k (αₗ b.out a.out m.out) (Iso.refl n.out)).finrank_eq, h1] at h2
      simp only [H]
      exact_mod_cast (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h2)
    (fun b e => (sum_finrank_hom_tensor_out_mul_FPdim k e.out b.out))
    (fun b a e h => γ.eq_mul_of_fusionCoeff_ne_zero k hdeg fun h0 => h (by
      exact_mod_cast h0))
    (fun g => γ.sum_FPdim_sq_eq_one k hγ hdeg g)
  have hinv : ∀ g i j, V g⁻¹ i j = V g j i := fun g i j => by
    refine (Equiv.sum_comp (SimpleClass.dual_involutive k (C := C)).toPerm _).symm.trans
      (Finset.sum_congr rfl fun a _ => ?_)
    change (if deg (SimpleClass.dual k a) = g⁻¹ then FPdim (SimpleClass.dual k a).out *
      H (SimpleClass.dual k a) j i else 0) = _
    obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
    have hd : deg (SimpleClass.dual k a) = (deg a)⁻¹ :=
      γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg _)
        (γ.of_exactPairing_right a.out (SimpleClass.dual k a).out (hdeg a))
    rw [hd, FrobeniusPerron.FPdim_dual_out k a]
    refine if_congr inv_inj ?_ rfl
    have h3 := finrank_hom_action_right k a.out (SimpleClass.dual k a).out j.out i.out
    simp only [H]
    rw [← h3, finrank_hom_symm_of_split k hsM]
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso m
  have ha : V 1 (SimpleClass.mk m) (SimpleClass.mk m) ≠ 0 := by
    obtain ⟨e'⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    refine (Finset.sum_pos' (fun a _ => ?_) ⟨SimpleClass.unit k C, Finset.mem_univ _, ?_⟩).ne'
    · split_ifs
      · exact mul_nonneg (hpos a).le (Nat.cast_nonneg _)
      · exact le_rfl
    · rw [if_pos hone]
      refine mul_pos (hpos _) (Nat.cast_pos.2 ?_)
      have hf := fun X Y : M => IsLocallyFinite.finite_hom (k := k) X Y
      let f : (SimpleClass.unit k C).out ⊙ₗ (SimpleClass.mk m).out ≅ (SimpleClass.mk m).out :=
        (actionRight C (SimpleClass.mk m).out).mapIso e' ≪≫ λₗ (SimpleClass.mk m).out
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨f.hom, fun h0 =>
        id_nonzero (SimpleClass.mk m).out (by rw [← f.inv_hom_id, h0, comp_zero])⟩
  obtain ⟨s, hs, hsum⟩ := exists_dvd_card_sum_diag_eq hN hnn hmul hinv ha
  have h1 : moduleWeight k C m m = ∑ g, V g (SimpleClass.mk m) (SimpleClass.mk m) := by
    rw [← moduleWeight_eq_of_iso k C e e, moduleWeight, finsum_eq_sum_of_fintype, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => by simp [H]
  have h2 : moduleWeight k (γ.component 1).FullSubcategory
      (M := RestrictAlong (γ.component 1).ι M) m m = V 1 (SimpleClass.mk m) (SimpleClass.mk m) := by
    let e' : @Iso (RestrictAlong (γ.component 1).ι M) _ (SimpleClass.mk m).out m := e
    refine (moduleWeight_eq_of_iso k (γ.component 1).FullSubcategory e' e').symm.trans
      ((moduleWeight_fullSubcategory k (γ.component 1) _ _).trans ?_)
    refine Finset.sum_congr rfl fun a _ => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · exact γ.eq_of_mem_of_mem (Simple.not_isZero _) (hdeg a) h
    · rw [← h]
      exact hdeg a
  exact ⟨s, hs, by rw [h1, h2, hsum]⟩

end FurtherProofs.StrongFrobenius
