import Canon.Bridge.Proofs.Braid.Group
import Canon.Lemmas.PropertyF.Basic
import Canon.Other.Proofs.Category.Fusion.PropertyF

/-!
# Finite braid group images and property F

Both properties are about the action of the braid group `B_n` on the tensor powers of an object of a
braided category.  The two ways to write this action, `Canon.tensorPowBraidRep` and `BraidRep.rep`,
are the same, so the two forms of each property can be compared.

## Main results

* `Published.Links.PropertyF.rep_eq`: the two actions of the braid groups agree.
* `Published.Links.PropertyF.hasFiniteBraidGroupImages_iff`: the two definitions of finite braid
  group images agree, for every braided category.
* `Published.Links.PropertyF.hasPropertyF_iff`: `PropertyF.HasPropertyF` is `Canon.HasPropertyF`
  restricted to fusion categories.
* `Published.Links.PropertyF.lines_hasPropertyF`: outside fusion categories the two differ.
-/

open CategoryTheory MonoidalCategory

namespace Published.Links.PropertyF

universe w v u

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The two tensor powers of an object, both bracketed to the right, are equal. -/
theorem tensorPow_eq (X : C) : ∀ n, Canon.tensorPow X n = BraidRep.tensorPow X n
  | 0 => rfl
  | n + 1 => congrArg (X ⊗ ·) (tensorPow_eq X n)

/-- The identification of two tensor powers with one more factor is the identity of the new factor
times the identification of the old ones. -/
theorem eqToIso_tensorPow_succ (X : C) (n : ℕ) :
    eqToIso (tensorPow_eq X (n + 1)) = whiskerLeftIso X (eqToIso (tensorPow_eq X n)) :=
  Iso.ext (whiskerLeft_eqToHom X (tensorPow_eq X n)).symm

variable [BraidedCategory C]

/-- The braiding of the two leading factors is natural in the other factors. -/
theorem conjAut_headBraiding (X : C) {Y Y' : C} (e : Y ≅ Y') :
    (whiskerLeftIso X (whiskerLeftIso X e)).conjAut (Canon.headBraiding X Y) =
      BraidRep.braidFirst X Y' := by
  refine Iso.ext ?_
  change X ◁ X ◁ e.inv ≫ (Canon.headBraiding X Y).hom ≫ X ◁ X ◁ e.hom =
    (Canon.headBraiding X Y').hom
  rw [← Canon.headBraiding_naturality, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp, e.inv_hom_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The generators of the braid groups act on the two tensor powers in the same way. -/
theorem conjAut_tensorPowBraiding (X : C) : ∀ (n : ℕ) (i : Fin n),
    (eqToIso (tensorPow_eq X (n + 1))).conjAut (Canon.tensorPowBraiding X (n + 1) i) =
      BraidRep.gen X n i
  | 0, i => i.elim0
  | n + 1, i => by
    induction i using Fin.cases with
    | zero =>
      rw [eqToIso_tensorPow_succ, eqToIso_tensorPow_succ]
      exact conjAut_headBraiding X (eqToIso (tensorPow_eq X n))
    | succ i =>
      rw [eqToIso_tensorPow_succ]
      have h := congrArg (whiskerLeftIso X) (conjAut_tensorPowBraiding X n i)
      refine Eq.trans (Iso.ext ?_) h
      change X ◁ _ ≫ X ◁ _ ≫ X ◁ _ = X ◁ (_ ≫ _ ≫ _)
      rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
      rfl

/-- **The actions of the braid groups on tensor powers agree.** The automorphism of the tensor power
`X^{⊗n}` by which a braid acts is the same for `Canon.tensorPowBraidRep` and for `BraidRep.rep`. -/
theorem rep_eq (X : C) (n : ℕ) (b : Braid.BraidGroup n) :
    BraidRep.rep X n b = (eqToIso (tensorPow_eq X n)).conjAut
      (Canon.tensorPowBraidRep X n (Bridge.Braid.groupEquiv n b)) := by
  suffices h : BraidRep.rep X n = (eqToIso (tensorPow_eq X n)).conjAut.toMonoidHom.comp
      ((Canon.tensorPowBraidRep X n).comp (Bridge.Braid.groupEquiv n).toMonoidHom) from
    DFunLike.congr_fun h b
  refine Braid.BraidGroup.hom_ext fun i => ?_
  cases n with
  | zero => exact i.elim0
  | succ n =>
    change BraidRep.rep X (n + 1) (Braid.BraidGroup.σ i) =
      (eqToIso (tensorPow_eq X (n + 1))).conjAut (Canon.tensorPowBraidRep X (n + 1)
        (Bridge.Braid.groupEquiv (n + 1) (Braid.BraidGroup.σ i)))
    rw [BraidRep.rep_σ, Bridge.Braid.groupEquiv_σ]
    exact (conjAut_tensorPowBraiding X n i).symm.trans
      (congrArg _ (Canon.BraidGroup.lift_σ
        (fun i : Fin n => Canon.tensorPowBraiding X (n + 1) i) _ _ i).symm)

/-- The images of the braid group in the automorphisms of the two tensor powers correspond. -/
theorem range_rep (X : C) (n : ℕ) :
    Set.range (BraidRep.rep X n) = (eqToIso (tensorPow_eq X n)).conjAut ''
      (Canon.tensorPowBraidRep X n).range := by
  rw [MonoidHom.coe_range, ← Set.range_comp]
  ext g
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨Bridge.Braid.groupEquiv n b, (rep_eq X n b).symm⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(Bridge.Braid.groupEquiv n).symm b, by
      rw [rep_eq, MulEquiv.apply_symm_apply, Function.comp_apply]⟩

variable (C) in
/-- **Finite braid group images agree.** A braided category has finite braid group images in the
sense of `Canon.HasFiniteBraidGroupImages` exactly when it has them in the sense of
`PropertyF.HasFiniteBraidGroupImages`. -/
theorem hasFiniteBraidGroupImages_iff :
    Canon.HasFiniteBraidGroupImages C ↔ PropertyF.HasFiniteBraidGroupImages C := by
  refine forall_congr' fun X => forall_congr' fun n => ?_
  rw [range_rep, Set.finite_image_iff (EquivLike.injective _).injOn]
  rfl

end Braided

section Linear

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

variable {C} in
/-- The braid group has finite image on the morphisms from a tensor power of `X` into `s` for
`Canon.homBraidRep` exactly when composition with the automorphisms `BraidRep.rep X n b` gives
finitely many maps. -/
theorem finite_range_homBraidRep_iff (X s : C) (n : ℕ) :
    (Set.range (Canon.homBraidRep k X n s)).Finite ↔
      (Set.range fun b : Braid.BraidGroup n =>
        Linear.leftComp k s (BraidRep.rep X n b).hom).Finite := by
  have h := rep_eq X n
  generalize BraidRep.rep X n = ρ at h ⊢
  generalize tensorPow_eq X n = hX at h
  generalize BraidRep.tensorPow X n = Y at ρ hX h ⊢
  subst hX
  have hρ (b : Braid.BraidGroup n) : (ρ b).hom =
      (Canon.tensorPowBraidRep X n (Bridge.Braid.groupEquiv n b⁻¹)).inv := by
    rw [h, map_inv, map_inv]
    exact (Category.id_comp _).trans (Category.comp_id _)
  refine iff_of_eq (congrArg Set.Finite (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨b, rfl⟩
    refine ⟨((Bridge.Braid.groupEquiv n).symm b)⁻¹, ?_⟩
    dsimp only
    rw [hρ, inv_inv, MulEquiv.apply_symm_apply]
    rfl
  · rintro ⟨b, rfl⟩
    exact ⟨Bridge.Braid.groupEquiv n b⁻¹, congrArg (Linear.leftComp k s) (hρ b).symm⟩

/-- **Property F agrees on fusion categories.** A braided linear category over a field has property
F in the sense of `PropertyF.HasPropertyF` exactly when it is a fusion category and has property F
in the sense of `Canon.HasPropertyF`, which does not ask for a fusion category. -/
theorem hasPropertyF_iff :
    PropertyF.HasPropertyF k C ↔ TensorCat.IsFusion k C ∧ Canon.HasPropertyF C k := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  · have := h.1
    intro X n s hs
    exact (finite_range_homBraidRep_iff k X s n).mpr
      ((PropertyF.hasPropertyF_iff_finite_range_leftComp k).mp h X n s hs)
  · exact (PropertyF.hasPropertyF_iff_finite_range_leftComp k).mpr fun X n s hs =>
      (finite_range_homBraidRep_iff k X s n).mp (h₂ X n s hs)

variable {C} in
/-- Finite braid group images imply property F in the sense of `Canon.HasPropertyF`, for every
braided linear category. -/
theorem hasPropertyF_of_hasFiniteBraidGroupImages (h : Canon.HasFiniteBraidGroupImages C) :
    Canon.HasPropertyF C k := fun X n s _ => by
  have hX : (Set.range (Canon.tensorPowBraidRep X n)).Finite := h X n
  refine (hX.image fun g => Linear.leftComp k s g.inv).subset ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨_, ⟨b, rfl⟩, rfl⟩

/-- Outside fusion categories the two forms of property F differ: the graded lines over a field,
with the trivial braiding, satisfy `Canon.HasPropertyF` and not `PropertyF.HasPropertyF`. -/
theorem lines_hasPropertyF (A : Type u) [AddCommMonoid A] :
    Canon.HasPropertyF (GradedLines.Lines (0 : A →+ A →+ Additive kˣ)) k ∧
      ¬ PropertyF.HasPropertyF k (GradedLines.Lines (0 : A →+ A →+ Additive kˣ)) := by
  refine ⟨hasPropertyF_of_hasFiniteBraidGroupImages k ?_, GradedLines.not_hasPropertyF_lines _⟩
  rw [hasFiniteBraidGroupImages_iff, GradedLines.hasFiniteBraidGroupImages_lines_iff]
  exact fun _ => IsOfFinOrder.one

end Linear

end Published.Links.PropertyF
