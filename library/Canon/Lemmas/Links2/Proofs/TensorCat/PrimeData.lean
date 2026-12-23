import Canon.Lemmas.TensorCat.LowRank.PrimeData

/-!
# Prime modular categories and prime modular data

`ModularData.IsPrimeData` is a condition on a fusion rule, a unit label and an `S`-matrix.  For the
numbers of a modular category it says that the category is prime in the sense of
`TensorCat.IsPrimeModular`, except that it also holds of the category of vector spaces, which is
not counted as prime.

## Main results

* `Published2.Links.PrimeData.isPrimeModular_iff`
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.PrimeData

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]

/-- A modular category over an algebraically closed field is prime in the sense of
`TensorCat.IsPrimeModular` exactly when it has a simple object that is not isomorphic to the unit
object and its fusion rule and `S`-matrix are prime in the sense of `ModularData.IsPrimeData`. -/
theorem isPrimeModular_iff [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsModular k θ) :
    IsPrimeModular k θ ↔ (∃ a : SimpleClass C, a ≠ SimpleClass.unit k C) ∧
      ModularData.IsPrimeData (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
        (SimpleClass.unit k C) (sMatrix k θ) := by
  obtain ⟨e₁⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  constructor
  · intro h
    obtain ⟨X, hX, hne⟩ := h.2.1
    refine ⟨⟨SimpleClass.mk X, fun he => ?_⟩, h.isPrimeData k⟩
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [he] at e
    exact hne.false (e.symm ≪≫ e₁)
  · rintro ⟨⟨a, ha⟩, h⟩
    refine ⟨hθ, ⟨a.out, inferInstance, ⟨fun e => ha ?_⟩⟩, fun P hP => ?_⟩
    · exact SimpleClass.eq_of_nonempty_out_iso ⟨e ≪≫ e₁.symm⟩
    · obtain ⟨hT, hd, -⟩ := (isModularSubcategory_iff_isThickMonoidal k θ P).1 hP
      have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
      let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
      classical
      let K : Finset (SimpleClass C) := Finset.univ.filter fun a => P a.out
      have hK (a) : a ∈ K ↔ P a.out := by simp [K]
      have h1 : SimpleClass.unit k C ∈ K := (hK _).2 (P.prop_of_iso e₁.symm P.prop_unit)
      have hfus (i j l : SimpleClass C) (hi : i ∈ K) (hj : j ∈ K)
          (hl : fusionCoeff k i.out j.out l.out ≠ 0) : l ∈ K :=
        (hK l).2 (prop_out_of_finrank_ne_zero k P
          (fun X hX => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX)
          (P.prop_tensor ((hK i).1 hi) ((hK j).1 hj)) l hl)
      refine (h K h1 hfus ((isModularSubcategory_iff_isUnit_det k θ P hd hθ.1 K hK).1 hP)).imp
        (fun hu X hX hs => ?_)
        fun hu X => IsThickMonoidal.prop_of_forall_out k P fun a _ => (hK a).1 (hu a)
      obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
      have := hu _ ((hK (SimpleClass.mk X)).2 (P.prop_of_iso e.symm hX))
      rw [this] at e
      exact ⟨e.symm ≪≫ e₁⟩

end Published2.Links.PrimeData
