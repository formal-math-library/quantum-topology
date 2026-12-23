import Canon.Lemmas.Hopf.FDRepGroupAlgebra
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# A spherical category with an object of dimension two

The complex representations of the symmetric group on three letters are a finite semisimple
spherical category of dimension `6` with three classes of simple objects, of dimensions `1`, `1`
and `2`.

* `FurtherTheory.exists_finrank_ne_one`: the simple representations of an algebra that is not
  commutative are not all lines.
* `FurtherTheory.PermThreeRep`: the category.
* `FurtherTheory.PermThreeRep.exists_simples`: its simple objects.
-/

open CategoryTheory MonoidalCategory Hopf

noncomputable section

namespace FurtherTheory

/-- The simple representations of an algebra that is not commutative are not all lines. -/
theorem exists_finrank_ne_one {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [Module.Finite k A] {J : Type*} {S : J → FDRep k A} (h : IsSplittingFamily k S) {a b : A}
    (hab : a * b ≠ b * a) : ∃ j, Module.finrank k (S j).V ≠ 1 := by
  by_contra! hd
  have comm (j : J) : (S j).ρ (a * b) = (S j).ρ (b * a) := by
    obtain ⟨c, hc, -⟩ := ((S j).ρ a).existsUnique_eq_smul_id_of_finrank_eq_one (hd j)
    rw [map_mul, map_mul, hc]
    ext x
    simp
  obtain ⟨n, m, hm⟩ := h.exists_sum_comp_eq_id (FDRep.regular k A)
  have split (x : (FDRep.regular k A).V) : x = ∑ i, (m i).2.2.1 ((m i).2.1.1 x) := by
    have e (s : Finset (Fin n)) : (∑ i ∈ s, (m i).2.1 ≫ (m i).2.2).1 x =
        ∑ i ∈ s, (m i).2.2.1 ((m i).2.1.1 x) := by
      induction s using Finset.cons_induction with
      | empty => rfl
      | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
    exact (LinearMap.congr_fun (congrArg Subtype.val hm) x).symm.trans (e _)
  have e : (FDRep.regular k A).ρ (a * b) (FDRep.regularEquiv k A 1) =
      (FDRep.regular k A).ρ (b * a) (FDRep.regularEquiv k A 1) := by
    rw [split ((FDRep.regular k A).ρ (a * b) _), split ((FDRep.regular k A).ρ (b * a) _)]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (((m i).2.1.2.apply _ _).trans
      ((LinearMap.congr_fun (comm _) _).trans ((m i).2.1.2.apply _ _).symm))
  rw [FDRep.regular_ρ_apply, FDRep.regular_ρ_apply, mul_one, mul_one] at e
  exact hab ((FDRep.regularEquiv k A).injective e)

/-- Positive numbers, not all `1`, whose squares add up to `6` are `1`, `1` and `2`. -/
theorem exists_equiv_of_sum_sq_eq_six {ι : Type*} [Fintype ι] (d : ι → ℕ) (h : ∑ i, d i ^ 2 = 6)
    (h0 : ∀ i, d i ≠ 0) (h1 : ∃ i, d i ≠ 1) :
    ∃ e : Fin 3 ≃ ι, d (e 0) = 1 ∧ d (e 1) = 1 ∧ d (e 2) = 2 := by
  classical
  obtain ⟨c, hc⟩ := h1
  have hsum := Finset.add_sum_erase Finset.univ (fun i => d i ^ 2) (Finset.mem_univ c)
  rw [h] at hsum
  have hc2 : d c = 2 := by
    have := h0 c
    have : d c < 3 := by
      by_contra! hlt
      have := Nat.pow_le_pow_left hlt 2
      omega
    omega
  have hrest : ∑ i ∈ Finset.univ.erase c, d i ^ 2 = 2 := by
    simp only [hc2] at hsum
    omega
  have hone : ∀ i ∈ Finset.univ.erase c, d i = 1 := fun i hi => by
    have h3 := Finset.single_le_sum (f := fun i => d i ^ 2) (fun _ _ => Nat.zero_le _) hi
    rw [hrest] at h3
    have := h0 i
    by_contra hne
    have := Nat.pow_le_pow_left (show 2 ≤ d i by omega) 2
    omega
  rw [Finset.sum_congr rfl fun i hi => by rw [hone i hi, one_pow], Finset.sum_const, smul_eq_mul,
    mul_one, Finset.card_eq_two] at hrest
  obtain ⟨a, b, hab, hs⟩ := hrest
  have ha : a ∈ Finset.univ.erase c := by simp [hs]
  have hb : b ∈ Finset.univ.erase c := by simp [hs]
  have hac := (Finset.mem_erase.1 ha).1
  have hbc := (Finset.mem_erase.1 hb).1
  refine ⟨Equiv.ofBijective ![a, b, c] ⟨?_, fun i => ?_⟩, hone a ha, hone b hb, hc2⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  · by_cases hi : i = c
    · exact ⟨2, hi.symm⟩
    · have : i ∈ Finset.univ.erase c := Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩
      rw [hs, Finset.mem_insert, Finset.mem_singleton] at this
      exact this.elim (fun h => ⟨0, h.symm⟩) fun h => ⟨1, h.symm⟩

/-- The complex representations of the symmetric group on three letters. -/
def PermThreeRep : Type 1 :=
  FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))

namespace PermThreeRep

instance : Category.{0} PermThreeRep :=
  inferInstanceAs (Category (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : MonoidalCategory PermThreeRep :=
  inferInstanceAs (MonoidalCategory (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : RightRigidCategory PermThreeRep :=
  inferInstanceAs (RightRigidCategory (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : PivotalCategoryB PermThreeRep :=
  FDRep.pivotalCategory (isPivotalElem_one_iff.2
    (isInvolutory_monoidAlgebra ℂ (Equiv.Perm (Fin 3))))

instance : Preadditive PermThreeRep :=
  inferInstanceAs (Preadditive (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : Linear ℂ PermThreeRep :=
  inferInstanceAs (Linear ℂ (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : MonoidalPreadditive PermThreeRep :=
  inferInstanceAs (MonoidalPreadditive (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : MonoidalLinear ℂ PermThreeRep :=
  inferInstanceAs (MonoidalLinear ℂ (FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))))

instance : IsAdditiveSpherical ℂ PermThreeRep :=
  FDRep.isAdditiveSpherical (isInvolutory_monoidAlgebra ℂ (Equiv.Perm (Fin 3)))

theorem natCard_perm_three : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem isFiniteSemisimpleSpherical : IsFiniteSemisimpleSpherical ℂ PermThreeRep :=
  FDRep.isFiniteSemisimpleSpherical_monoidAlgebra ℂ (Equiv.Perm (Fin 3))
    (by rw [natCard_perm_three]; norm_num)

/-- The dimension of the category is the order of the group. -/
theorem categoryDim_eq : IsAdditiveSpherical.categoryDim ℂ PermThreeRep = 6 := by
  refine (@FDRep.categoryDim_monoidAlgebra ℂ _ (Equiv.Perm (Fin 3)) _ _ _
    (by rw [natCard_perm_three]; norm_num)
    (inferInstanceAs (IsAdditiveSpherical ℂ PermThreeRep))).trans ?_
  rw [natCard_perm_three]
  norm_num

/-- **The simple objects**, one of each isomorphism class, have dimensions `1`, `1` and `2`. -/
theorem exists_simples : ∃ S : Fin 3 → {Y : PermThreeRep // IsSimpleObject ℂ Y},
    (∀ Y : PermThreeRep, IsSimpleObject ℂ Y → ∃! i, Nonempty (Y ≅ (S i : PermThreeRep))) ∧
      PivotalCategoryB.scalarDim ℂ (S 0 : PermThreeRep) = 1 ∧
      PivotalCategoryB.scalarDim ℂ (S 1 : PermThreeRep) = 1 ∧
      PivotalCategoryB.scalarDim ℂ (S 2 : PermThreeRep) = 2 := by
  have hinv := isInvolutory_monoidAlgebra ℂ (Equiv.Perm (Fin 3))
  have hdim (M : FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3)))) :
      PivotalCategoryB.scalarDim ℂ (show PermThreeRep from M) = Module.finrank ℂ M.V :=
    FDRep.scalarDim_one hinv M
  obtain ⟨J, hJ⟩ := isFiniteSemisimpleSpherical.1.2.2
  have hfin : Finite J := isFiniteSemisimpleSpherical.finite hJ.isSimpleObject hJ.2.1
  have := Fintype.ofFinite J
  let F : J → FDRep ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 3))) := fun j => j.1
  have hF : IsSplittingFamily ℂ F := hJ
  have hsum : ∑ j, Module.finrank ℂ (F j).V ^ 2 = 6 := by
    have h := (IsAdditiveSpherical.categoryDim_eq_of_complete hJ.isSimpleObject hJ.2.1
      fun X hX => hJ.exists_iso hX).symm.trans categoryDim_eq
    rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at h
    have e (j : J) : PivotalCategoryB.scalarDim ℂ (j : PermThreeRep) = Module.finrank ℂ (F j).V :=
      hdim (F j)
    simp only [e] at h
    exact_mod_cast h
  have hpos (j : J) : Module.finrank ℂ (F j).V ≠ 0 := by
    have := FDRep.nontrivial_of_id_ne_zero (hF.id_ne_zero j)
    exact Module.finrank_pos.ne'
  have hne : MonoidAlgebra.of ℂ _ (Equiv.swap (0 : Fin 3) 1) *
      MonoidAlgebra.of ℂ _ (Equiv.swap 1 2) ≠
        MonoidAlgebra.of ℂ _ (Equiv.swap 1 2) * MonoidAlgebra.of ℂ _ (Equiv.swap 0 1) := fun h => by
    rw [← map_mul, ← map_mul] at h
    exact absurd (MonoidAlgebra.of_injective h) (by decide)
  obtain ⟨e, h0, h1, h2⟩ := exists_equiv_of_sum_sq_eq_six _ hsum hpos
    (exists_finrank_ne_one hF hne)
  refine ⟨fun i => ⟨(e i).1, hJ.isSimpleObject (e i)⟩, fun Y hY => ?_, ?_, ?_, ?_⟩
  · obtain ⟨j, hj, hu⟩ := hJ.existsUnique_iso hY
    refine ⟨e.symm j, ?_, fun i hi => e.eq_symm_apply.2 (hu _ hi)⟩
    change Nonempty (Y ≅ (e (e.symm j)).1)
    rwa [e.apply_symm_apply]
  · exact (hdim _).trans (by exact_mod_cast h0)
  · exact (hdim _).trans (by exact_mod_cast h1)
  · exact (hdim _).trans (by exact_mod_cast h2)

end PermThreeRep

end FurtherTheory

end
