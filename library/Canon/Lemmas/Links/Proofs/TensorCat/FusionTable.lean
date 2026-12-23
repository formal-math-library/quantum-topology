import Canon.Lemmas.SharedLemmasB.FusionTables
import Canon.Lemmas.TensorCat.FusionSystem

/-!
# Fusion tables and fusion rules

The library describes the fusion of the simple objects of a category in two ways.
`TensorCat.HasFusionRules k N X` says that the family `X` labels the simple objects of a fusion
category, the unit object with the label `0`, and that `N` lists the fusion multiplicities.
`TensorCat.Ocneanu.HasFusionTable k C τ` says that in some labelling of the simple objects by
`Fin n` the first list of `τ` consists of the fusion multiplicities and the second list of the
multiplicities of the simple objects in the unit object. It makes sense in a multifusion category,
where the unit object need not be simple.

## Main results

* `Published.Links.FusionTable.hasFusionTable_iff`: a fusion category has the fusion table `τ`
  exactly when the second list of `τ` singles out a label and the first list gives fusion rules of
  the category with this label for the unit object.
* `Published.Links.FusionTable.hasFusionTable_ofRules_iff`: a fusion category has fusion rules `N`
  on the labels `Fin n` exactly when it has the fusion table of `N`.
* `Published.Links.FusionTable.isFusion_iff`: the multifusion categories with a given fusion table
  are fusion categories exactly when the second list of the table singles out a label.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Published.Links.FusionTable

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- **Fusion tables are fusion rules.** A fusion category has the fusion table `τ`,
`TensorCat.Ocneanu.HasFusionTable`, exactly when the second list of `τ` is one at a single label
`z` and zero elsewhere, and the first list of `τ` gives fusion rules of the category,
`TensorCat.HasFusionRules`, for which `z` is the label of the unit object. -/
theorem hasFusionTable_iff [IsFusion k C] {n L : ℕ} (τ : Ocneanu.FusionTable n L) :
    Ocneanu.HasFusionTable k C τ ↔
      ∃ z : Fin n, (∀ i, (τ.2 i : ℕ) = if i = z then 1 else 0) ∧
        letI : Zero (Fin n) := ⟨z⟩
        ∃ X : Fin n → C, HasFusionRules k (fun i j l => (τ.1 i j l : ℕ)) X :=
  SharedLemmasB.hasFusionTable_iff k C τ

/-- The fusion table of fusion rules on the labels `Fin n` with multiplicities at most `L + 1`:
the second list is one at the label `0` and zero elsewhere. -/
def ofRules {n L : ℕ} [NeZero n] (N : Fin n → Fin n → Fin n → ℕ) (hN : ∀ i j l, N i j l ≤ L + 1) :
    Ocneanu.FusionTable n (L + 1) :=
  (fun i j l => ⟨N i j l, Nat.lt_succ_of_le (hN i j l)⟩, fun i => if i = 0 then 1 else 0)

/-- **Fusion rules are fusion tables.** A fusion category has the fusion rules `N` on the labels
`Fin n`, `TensorCat.HasFusionRules`, for some family of simple objects, exactly when it has the
fusion table of `N`, `TensorCat.Ocneanu.HasFusionTable`. -/
theorem hasFusionTable_ofRules_iff [IsFusion k C] {n L : ℕ} [NeZero n]
    (N : Fin n → Fin n → Fin n → ℕ) (hN : ∀ i j l, N i j l ≤ L + 1) :
    Ocneanu.HasFusionTable k C (ofRules N hN) ↔ ∃ X : Fin n → C, HasFusionRules k N X := by
  have hval : ∀ i, ((ofRules N hN).2 i : ℕ) = if i = 0 then 1 else 0 := fun i => by
    by_cases hi : i = 0 <;> simp [ofRules, hi]
  rw [hasFusionTable_iff]
  refine ⟨fun ⟨z, hz, X, hX⟩ => ?_, fun ⟨X, hX⟩ => ⟨0, hval, X, hX⟩⟩
  obtain rfl : 0 = z := by
    by_contra h
    simpa [h] using (hval 0).symm.trans (hz 0)
  exact ⟨X, hX⟩

/-- **The fusion tables of fusion categories.** A multifusion category with the fusion table `τ`
is a fusion category exactly when the second list of `τ` is one at a single label and zero
elsewhere, that is, when the unit object is simple. -/
theorem isFusion_iff [IsMultifusion k C] {n L : ℕ} {τ : Ocneanu.FusionTable n L}
    (h : Ocneanu.HasFusionTable k C τ) :
    IsFusion k C ↔ ∃ z : Fin n, ∀ i, (τ.2 i : ℕ) = if i = z then 1 else 0 := by
  refine ⟨fun _ => ?_, fun ⟨z, hz⟩ => ?_⟩
  · obtain ⟨z, hz, -⟩ := (hasFusionTable_iff k C τ).1 h
    exact ⟨z, hz⟩
  · obtain ⟨f, -, hf⟩ := h
    have : Fintype (SimpleClass C) := Fintype.ofEquiv _ f
    have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
    have := IsLocallyFinite.hasKernels k C
    have hsplit : ∀ X : C, Simple X → ∀ g : X ⟶ X, ∃ c : k, g = c • 𝟙 X := fun X _ g =>
      (endomorphism_simple_eq_smul_id k g).imp fun _ => Eq.symm
    have h1 : Module.finrank k (End (𝟙_ C)) = 1 := by
      refine (finrank_hom_eq_sum_simpleClass k hsplit (𝟙_ C) (𝟙_ C)).trans ?_
      rw [← f.sum_comp, Finset.sum_eq_single z]
      · rw [finrank_hom_symm_of_split k hsplit, hf, hz, if_pos rfl]
      · intro i _ hi
        rw [hf, hz, if_neg hi, mul_zero]
      · simp
    have : Nontrivial (End (𝟙_ C)) := Module.nontrivial_of_finrank_pos (R := k) (h1 ▸ one_pos)
    refine ⟨(algebraMap k (End (𝟙_ C))).injective, fun g => ?_⟩
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one h1 one_ne_zero g
    exact ⟨c, (Algebra.algebraMap_eq_smul_one c).trans hc⟩

end Published.Links.FusionTable
