import Canon.Lemmas.FurtherNotions.CharacterDual.Representation
import Mathlib.Algebra.Category.Grp.Injective

/-!
# Characters of the maps out of a compact object

For an object `s` of an additive category and an abelian group `M`, the homomorphisms to `M` from
the group of maps `s ⟶ X` form a contravariant functor of `X`. It is cohomological when `M` is
divisible and `s` is compact, so Brown representability applies.

## Main results

* `FurtherNotions.CharacterDual.characters`: the functor.
* `FurtherNotions.CharacterDual.isCohomological_characters`: it is cohomological.
* `FurtherNotions.CharacterDual.factorsFiniteSums_obj`: an equivalence preserves compact objects.
-/

universe w v u m

open CategoryTheory Category Limits Opposite Triangulated.CompactThick

namespace FurtherNotions.CharacterDual

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A homomorphism to a divisible group that vanishes on the kernel of `φ` factors through `φ`. -/
theorem exists_comp_eq_of_ker_le {A B M : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup M] (hM : Module.Baer ℤ M) (φ : A →+ B) (χ : A →+ M)
    (h : ∀ a, φ a = 0 → χ a = 0) : ∃ ζ : B →+ M, ζ.comp φ = χ := by
  obtain ⟨ζ, hζ⟩ := hM.extension_property_addMonoidHom (QuotientAddGroup.kerLift φ)
    (QuotientAddGroup.kerLift_injective φ) (QuotientAddGroup.lift φ.ker χ h)
  exact ⟨ζ, AddMonoidHom.ext fun a => DFunLike.congr_fun hζ (QuotientAddGroup.mk a)⟩

section Characters

variable (s : C) (M : Type m) [AddCommGroup M]

/-- The homomorphisms to `M` from the group of maps `s ⟶ X`, as a contravariant functor. -/
def characters : Cᵒᵖ ⥤ AddCommGrpCat.{max v m} where
  obj X := AddCommGrpCat.of ((s ⟶ X.unop) →+ M)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun χ => χ.comp (Preadditive.rightComp s f.unop)) fun _ _ => rfl)
  map_id X := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (χ : (s ⟶ X.unop) →+ M) =>
    AddMonoidHom.ext fun x => (congrArg χ (comp_id x) :))
  map_comp {X _ _} f g := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (χ : (s ⟶ X.unop) →+ M) =>
    AddMonoidHom.ext fun x => (congrArg χ (assoc x g.unop f.unop).symm :))

instance : (characters s M).Additive where
  map_add {X _ f g} := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun (χ : (s ⟶ X.unop) →+ M) =>
    AddMonoidHom.ext fun x => ((congrArg χ (Preadditive.comp_add _ _ _ x f.unop g.unop)).trans
      (χ.map_add (x ≫ f.unop) (x ≫ g.unop)) :))

variable {s M}

/-- The characters of the maps out of a compact object with values in a divisible group form a
cohomological functor. -/
theorem isCohomological_characters (S : C ⥤ C) [HasCoproducts.{w} C]
    (hs : factorsFiniteSums.{w} C s) (hM : Module.Baer ℤ M) :
    IsCohomological.{w} S (characters s M) where
  exact {X Y Z f g δ} h (χ : (s ⟶ Y) →+ M) hχ := by
    obtain ⟨ζ, hζ⟩ := exists_comp_eq_of_ker_le hM (Preadditive.rightComp s g) χ fun a ha => by
      obtain ⟨b, rfl⟩ := h.in₁ a ha
      exact DFunLike.congr_fun (F := (s ⟶ X) →+ M) hχ b
    exact ⟨ζ, hζ⟩
  sum_ext {J} X (χ : (s ⟶ ∐ X) →+ M) hχ := AddMonoidHom.ext fun x => by
    change χ x = 0
    obtain ⟨a, ha⟩ := hs X x
    rw [← ha, sigmaRestrict, Preadditive.comp_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← assoc]
    exact DFunLike.congr_fun (F := (s ⟶ X j) →+ M) (hχ j) (x ≫ sigmaProj X j)
  exists_sum {J} X χ := by
    let χ' (j : J) : (s ⟶ X j) →+ M := χ j
    have fin (x : s ⟶ ∐ X) : (Function.support fun j => χ' j (x ≫ sigmaProj X j)).Finite := by
      obtain ⟨a, ha⟩ := hs X x
      refine a.finite_toSet.subset fun j hj => ?_
      by_contra hja
      refine hj ?_
      change χ' j (x ≫ sigmaProj X j) = 0
      rw [← ha, sigmaRestrict, Preadditive.comp_sum, Preadditive.sum_comp,
        Finset.sum_eq_zero fun k hk => ?_, map_zero]
      have hkj : k ≠ j := fun e => hja (e ▸ hk)
      rw [assoc, assoc, ι_sigmaProj_of_ne X hkj, comp_zero, comp_zero]
    refine ⟨AddMonoidHom.mk' (fun x => ∑ᶠ j, χ' j (x ≫ sigmaProj X j)) fun x y => ?_, fun j =>
      AddMonoidHom.ext fun x => ?_⟩
    · rw [← finsum_add_distrib (fin x) (fin y)]
      exact finsum_congr fun j => by rw [Preadditive.add_comp, map_add]
    · refine (finsum_eq_single _ j fun k hk => ?_).trans ?_
      · change χ' k ((x ≫ Sigma.ι X j) ≫ sigmaProj X k) = 0
        rw [assoc, ι_sigmaProj_of_ne X hk.symm, comp_zero, map_zero]
      · change χ' j ((x ≫ Sigma.ι X j) ≫ sigmaProj X j) = χ' j x
        rw [assoc, ι_sigmaProj_self, comp_id]

end Characters

/-- An equivalence preserves the objects whose maps into coproducts factor through finitely many
summands. -/
theorem factorsFiniteSums_obj [HasCoproducts.{w} C] (e : C ≌ C) {X : C}
    (hX : factorsFiniteSums.{w} C X) : factorsFiniteSums.{w} C (e.functor.obj X) := by
  intro J Y _ f
  let Y' : J → C := fun j => e.inverse.obj (Y j)
  let c : ∐ Y' ⟶ e.inverse.obj (∐ Y) := sigmaComparison e.inverse Y
  have : IsIso c := inferInstanceAs (IsIso (sigmaComparison e.inverse Y))
  obtain ⟨s, hs⟩ := hX Y' (e.unit.app X ≫ e.inverse.map f ≫ inv c)
  refine ⟨s, e.inverse.map_injective ?_⟩
  have hc : sigmaRestrict Y' s ≫ c = c ≫ e.inverse.map (sigmaRestrict Y s) := by
    refine Sigma.hom_ext _ _ fun j => ?_
    have hj : Sigma.ι Y' j ≫ c = e.inverse.map (Sigma.ι Y j) :=
      ι_comp_sigmaComparison e.inverse Y j
    rw [← assoc, ← assoc, hj]
    by_cases h : j ∈ s
    · rw [ι_sigmaRestrict_of_mem Y' h, hj, ← Functor.map_comp, ι_sigmaRestrict_of_mem Y h]
    · rw [ι_sigmaRestrict_of_notMem Y' h, zero_comp, ← Functor.map_comp,
        ι_sigmaRestrict_of_notMem Y h, Functor.map_zero]
  have h₁ := congrArg (fun g => g ≫ c) hs
  simp only [assoc, IsIso.inv_hom_id, comp_id, hc, IsIso.inv_hom_id_assoc] at h₁
  rw [Functor.map_comp, ← cancel_epi (e.unit.app X)]
  exact h₁

end FurtherNotions.CharacterDual
