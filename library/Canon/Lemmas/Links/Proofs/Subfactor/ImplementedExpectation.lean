import Canon.Lemmas.BMW.BasicConstruction
import Canon.Published.Subfactor.ImplementedExpectation

/-!
# The conditional expectation of a basic construction

Let `i : A → B` and `j : B → C` be homomorphisms of algebras over a field and `e` an element of `C`
with `e * j b * e = j (i (E b)) * e` for a map `E` of `B` to `A`. `SandwichIdeal.expectLin` is the
map `E`, on the algebras `A` and `B` themselves. `Published.Subfactor.implementedExpectation` is the
same map for subalgebras of `C`. Here the one is carried to the other, in both directions.

## Main results

* `Published.Links.ImplementedExpectation.implementsExpectation_iff`: when the images of `A` and `B`
  in `C` are as `Published.Subfactor.ImplementsExpectation` asks.
* `Published.Links.ImplementedExpectation.expectLin_eq`: the two conditional expectations agree.
* `Published.Links.ImplementedExpectation.implementedExpectation_eq`: every conditional expectation
  in the sense of `Published.Subfactor.implementedExpectation` over a field is an instance of
  `SandwichIdeal.expectLin`.
* `Published.Links.ImplementedExpectation.exists_not_implementsExpectation`:
  `SandwichIdeal.expectLin` is defined also for elements `e` that do not commute with `A`.
-/

namespace Published.Links.ImplementedExpectation

open SandwichIdeal Subfactor

variable {F A B C : Type*} [Field F] [Ring A] [Ring B] [Ring C] [Algebra F A] [Algebra F B]
  [Algebra F C]

section Hom

variable {i : A →ₐ[F] B} {j : B →ₐ[F] C} {e : C}

/-- The defining property of the conditional expectation implemented by `e`. -/
theorem implementedExpectation_mul {A B : Subalgebra F C} {e : C} (h : ImplementsExpectation A B e)
    (b : B) : (implementedExpectation h b : C) * e = e * b * e :=
  (h.exists_mul_eq b b.2).choose_spec.2

/-- An algebra `A` is embedded by a map `a ↦ j (i a)` if `j (i a) * e` vanishes only for `a = 0`. -/
theorem injective_comp (hinj : ∀ a, j (i a) * e = 0 → a = 0) : Function.Injective (j.comp i) :=
  (injective_iff_map_eq_zero _).2 fun a ha => hinj a (by rw [show j (i a) = 0 from ha, zero_mul])

/-- The conditions of `SandwichIdeal.expectLin` on `e`, together with the commutation of `e` with
`A`, say that `A` is embedded in `C` and that `e` implements a conditional expectation of the image
of `B` onto the image of `A`. -/
theorem implementsExpectation_iff :
    ((∀ a, e * j (i a) = j (i a) * e) ∧ (∀ b, ∃ a, e * j b * e = j (i a) * e) ∧
        ∀ a, j (i a) * e = 0 → a = 0) ↔
      Function.Injective (j.comp i) ∧ ImplementsExpectation (j.comp i).range j.range e := by
  constructor
  · rintro ⟨hcomm, hexp, hinj⟩
    refine ⟨injective_comp hinj, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨i a, rfl⟩
    · rintro _ ⟨a, rfl⟩
      exact (hcomm a).symm
    · rintro _ ⟨a, rfl⟩ _ ⟨a', rfl⟩ h
      have h0 : a - a' = 0 := hinj _ (by
        rw [map_sub, map_sub, sub_mul]
        exact sub_eq_zero.2 h)
      rw [sub_eq_zero.1 h0]
    · rintro _ ⟨b, rfl⟩
      obtain ⟨a, ha⟩ := hexp b
      exact ⟨_, ⟨a, rfl⟩, ha.symm⟩
  · rintro ⟨hi, h⟩
    refine ⟨fun a => (h.commute _ ⟨a, rfl⟩).symm, fun b => ?_, fun a ha => hi ?_⟩
    · obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h.exists_mul_eq _ ⟨b, rfl⟩
      exact ⟨a, ha.symm⟩
    · rw [map_zero]
      exact h.injOn ⟨a, rfl⟩ (zero_mem _) (by simpa using ha)

/-- `SandwichIdeal.expectLin` is the conditional expectation
`Published.Subfactor.implementedExpectation` of the image of `B` onto the image of `A` in `C`, for
every element `e` that commutes with the image of `A`. -/
theorem expectLin_eq (hexp : ∀ b, ∃ a, e * j b * e = j (i a) * e)
    (hinj : ∀ a, j (i a) * e = 0 → a = 0) (hcomm : ∀ a, e * j (i a) = j (i a) * e) :
    expectLin hexp hinj =
      (AlgEquiv.ofInjective (j.comp i) (injective_comp hinj)).symm.toLinearMap ∘ₗ
        implementedExpectation (implementsExpectation_iff.1 ⟨hcomm, hexp, hinj⟩).2 ∘ₗ
          j.rangeRestrict.toLinearMap := by
  refine LinearMap.ext fun b => expect_eq hexp hinj ?_
  have h := (implementsExpectation_iff.1 ⟨hcomm, hexp, hinj⟩).2
  let ι := AlgEquiv.ofInjective (j.comp i) (injective_comp hinj)
  have hι (x : (j.comp i).range) : j (i (ι.symm x)) = x :=
    congrArg Subtype.val (ι.apply_symm_apply x)
  exact ((congrArg (· * e) (hι (implementedExpectation h (j.rangeRestrict b)))).trans
    (implementedExpectation_mul h (j.rangeRestrict b))).symm

end Hom

/-- Let `e` implement a conditional expectation of a subalgebra `B` of an algebra over a field onto
a subalgebra `A`. Then `Published.Subfactor.implementedExpectation` is `SandwichIdeal.expectLin` for
the inclusions of `A` in `B` and of `B` in the algebra. -/
theorem implementedExpectation_eq {A B : Subalgebra F C} {e : C} (h : ImplementsExpectation A B e) :
    implementedExpectation h = expectLin (i := Subalgebra.inclusion h.le) (j := B.val) (e := e)
      (fun b => by
        obtain ⟨a, ha, hab⟩ := h.exists_mul_eq b b.2
        exact ⟨⟨a, ha⟩, hab.symm⟩)
      fun a ha => Subtype.ext (h.injOn a.2 (zero_mem _) (by simpa using ha)) := by
  refine LinearMap.ext fun b => Eq.symm ?_
  apply expect_eq
  · exact fun a ha => Subtype.ext (h.injOn a.2 (zero_mem _) (by simpa using ha))
  · exact (implementedExpectation_mul h b).symm

/-- `SandwichIdeal.expectLin` does not ask that `e` commute with `A`. For the algebra of all
matrices of size two and an invertible matrix `e` it is the multiplication by `e`; if `e` is not
central, it implements no conditional expectation. -/
theorem exists_not_implementsExpectation :
    ∃ (e : Matrix (Fin 2) (Fin 2) ℚ)
      (hexp : ∀ b, ∃ a, e * AlgHom.id ℚ _ b * e = AlgHom.id ℚ _ (AlgHom.id ℚ _ a) * e)
      (hinj : ∀ a, AlgHom.id ℚ _ (AlgHom.id ℚ _ a) * e = 0 → a = 0),
      (∀ b, expectLin hexp hinj b = e * b) ∧ ¬ImplementsExpectation (R := ℚ) ⊤ ⊤ e := by
  have he : !![(1 : ℚ), 0; 0, 2] * !![1, 0; 0, 1 / 2] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hinj (a : Matrix (Fin 2) (Fin 2) ℚ) (ha : a * !![1, 0; 0, 2] = 0) : a = 0 := by
    rw [← mul_one a, ← he, ← mul_assoc, ha, zero_mul]
  refine ⟨!![1, 0; 0, 2], fun b => ⟨!![1, 0; 0, 2] * b, rfl⟩, hinj, fun b => ?_, fun h => ?_⟩
  · apply expect_eq
    · exact hinj
    · rfl
  · have := congrFun (congrFun (h.commute !![0, 1; 0, 0] trivial).eq 0) 1
    simp at this

end Published.Links.ImplementedExpectation
