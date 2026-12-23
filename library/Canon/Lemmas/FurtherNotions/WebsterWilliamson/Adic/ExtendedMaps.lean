import Canon.Lemmas.StatementNotions.WebsterWilliamson.BaseChange.Equivalence
import Mathlib.RingTheory.Flat.Basic

/-!
# Maps that a functor kills after an extension of scalars

## Main results

* `FurtherNotions.WebsterWilliamson.mapKaroubi_eq_zero_of_comp`: if a functor detects whether the values
  of another functor at maps are torsion, then its extension to larger coefficients detects whether
  they are zero.
* `FurtherNotions.WebsterWilliamson.faithful_mapKaroubi`: the extension of a fully faithful functor is
  faithful.
-/

open CategoryTheory Idempotents TensorProduct WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- If numbers that are invertible in `A` kill the elements of a module, then its extension of
scalars to `A` is zero. -/
theorem eq_zero_of_forall_exists_smul {M : Type*} [AddCommGroup M] [Module R M]
    (h : ∀ x : M, ∃ r : R, IsUnit (algebraMap R A r) ∧ r • x = 0) (x : A ⊗[R] M) : x = 0 := by
  induction x with
  | zero => rfl
  | add x y hx hy => rw [hx, hy, add_zero]
  | tmul a x =>
    obtain ⟨r, hr, hx⟩ := h x
    obtain ⟨b, rfl⟩ := hr.dvd (a := a)
    rw [← Algebra.smul_def, smul_tmul, hx, tmul_zero]

variable [Module.Flat R A]

/-- If a linear map is injective up to torsion on the image of another one, then it is injective
there after a flat extension of scalars. -/
theorem lTensor_eq_zero_of_comp {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (h : ∀ x, g (f x) = 0 → ∃ r : R, IsUnit (algebraMap R A r) ∧ r • f x = 0) {x : A ⊗[R] M}
    (hx : g.lTensor A (f.lTensor A x) = 0) : f.lTensor A x = 0 := by
  have h₁ : f.lTensor A x = f.range.subtype.lTensor A (f.rangeRestrict.lTensor A x) := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rfl
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact A
    (LinearMap.exact_subtype_ker_map (g ∘ₗ f.range.subtype)) (f.rangeRestrict.lTensor A x)).1 (by
      rw [LinearMap.lTensor_comp, LinearMap.comp_apply, ← h₁, hx])
  rw [h₁, ← hy, eq_zero_of_forall_exists_smul (fun ⟨⟨_, z, hz⟩, hz'⟩ ↦ ?_) y, map_zero, map_zero]
  subst hz
  exact (h z hz').imp fun r hr ↦ ⟨hr.1, Subtype.ext (Subtype.ext hr.2)⟩

variable {C D D' : Type*} [Category* C] [Preadditive C] [Linear R C] [Category* D] [Preadditive D]
  [Linear R D] [Category* D'] [Preadditive D'] [Linear R D'] {G : C ⥤ D} [G.Additive] [G.Linear R]
  {H : D ⥤ D'} [H.Additive] [H.Linear R] {M N : C}

/-- Let a functor `H` detect whether the values of a functor `G` at the maps between two objects are
torsion. Then its extension detects whether they are zero for the direct summands after an extension
of scalars. -/
theorem mapKaroubi_eq_zero_of_comp (h : ∀ f : M ⟶ N, H.map (G.map f) = 0 →
      ∃ r : R, IsUnit (algebraMap R A r) ∧ r • G.map f = 0)
    {X Y : Karoubi (ScalarExtension R A C)}
    (r : Retract X ((ScalarExtension.of R A C ⋙ toKaroubi _).obj M))
    (s : Retract Y ((ScalarExtension.of R A C ⋙ toKaroubi _).obj N))
    {G' : Karoubi (ScalarExtension R A C) ⥤ Karoubi (ScalarExtension R A D)}
    {H' : Karoubi (ScalarExtension R A D) ⥤ Karoubi (ScalarExtension R A D')}
    (hG : G' = ScalarExtension.mapKaroubi R A G) (hH : H' = ScalarExtension.mapKaroubi R A H)
    {f : X ⟶ Y} (hf : H'.map (G'.map f) = 0) : G'.map f = 0 := by
  subst hG hH
  let G' := ScalarExtension.mapKaroubi R A G
  let H' := ScalarExtension.mapKaroubi R A H
  have h₁ : G'.map (r.r ≫ f ≫ s.i) = 0 := by
    refine Karoubi.hom_ext _ _ (lTensor_eq_zero_of_comp (f := G.mapLinearMap R)
      (g := H.mapLinearMap R) h (congrArg Karoubi.Hom.f (?_ : H'.map (G'.map (r.r ≫ f ≫ s.i)) = 0)))
    rw [G'.map_comp, G'.map_comp, H'.map_comp, H'.map_comp, hf, Limits.zero_comp, Limits.comp_zero]
  have h₂ : f = r.i ≫ (r.r ≫ f ≫ s.i) ≫ s.r := by simp
  rw [h₂, Functor.map_comp, Functor.map_comp, h₁, Limits.zero_comp, Limits.comp_zero]

omit [Module.Flat R A] in
/-- The extension of a fully faithful functor to extensions of scalars is faithful. -/
theorem faithful_mapKaroubi (T : C ⥤ D) [T.Additive] [T.Linear R] [T.Full] [T.Faithful] :
    (ScalarExtension.mapKaroubi R A T).Faithful where
  map_injective {X Y f g} h := by
    let e : (X.X.obj ⟶ Y.X.obj) ≃ₗ[R] (T.obj X.X.obj ⟶ T.obj Y.X.obj) :=
      .ofBijective (T.mapLinearMap R) ⟨T.map_injective, T.map_surjective⟩
    exact Karoubi.hom_ext _ _ ((e.lTensor A).injective (congrArg Karoubi.Hom.f h))

end

end FurtherNotions.WebsterWilliamson
