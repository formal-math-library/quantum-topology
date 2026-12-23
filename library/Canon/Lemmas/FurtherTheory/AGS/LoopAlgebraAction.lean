import Canon.Lemmas.FurtherTheory.AGS.CurveMonodromy
import Canon.Lemmas.FurtherTheory.AGS.GeneratorExt

/-!
# Automorphisms of the free group act on the loop algebra in one way

An automorphism of the free group on the loops induces at most one endomorphism of the algebra of
a gluing pattern, for every root `κ` the same, and these endomorphisms compose as the automorphisms
do.  So a group of automorphisms that all induce endomorphisms acts on the algebra.

## Main results

* `FurtherTheory.AGS.IsMonodromyEndomorphism.root`: any root gives the same endomorphism.
* `FurtherTheory.AGS.IsMonodromyEndomorphism.unique`: an automorphism induces one endomorphism.
* `FurtherTheory.AGS.exists_monodromyAction`: the action on the loop algebra.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BraidedCategory
open _root_.AGS (Monodromy generator)
open DefectTQFT.AGS (IsCurveMonodromy endWeight)

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] {F : CoendAlgebra C} {n : ℕ}
  {P : GluingPattern n} {θ : 𝟭 C ≅ 𝟭 C}

/-- A curve has at most one monodromy. -/
theorem isCurveMonodromy_unique {w : FreeGroup (Fin n)}
    {M M' : Monodromy (GluingPattern.algebra P F).X} (h : IsCurveMonodromy θ P F w M)
    (h' : IsCurveMonodromy θ P F w M') : M = M' := by
  obtain ⟨u, hu, hM⟩ := h
  obtain ⟨u', hu', hM'⟩ := h'
  obtain rfl : u = u' := funext fun j => Units.ext ((hu j).trans (hu' j).symm)
  exact funext fun V => (hM V).trans (hM' V).symm

omit [BraidedCategory C] [∀ X : C, (tensorLeft X).IsLeftAdjoint] in
/-- The ratio of two roots of one automorphism of the identity functor is its own inverse. -/
theorem scale_scale_root {κ κ' : 𝟭 C ≅ 𝟭 C} (h : κ ≪≫ κ = κ' ≪≫ κ') {A : C} (M : Monodromy A) :
    Monodromy.scale κ' (-1) (Monodromy.scale κ 1 M) =
      Monodromy.scale κ' 1 (Monodromy.scale κ (-1) M) := by
  funext V
  have key : ∀ {W : C} (a b : Aut V) (f : W ⊗ V ⟶ A), a * a = b * b →
      W ◁ (b ^ (-1 : ℤ)).hom ≫ W ◁ (a ^ (1 : ℤ)).hom ≫ f =
        W ◁ (b ^ (1 : ℤ)).hom ≫ W ◁ (a ^ (-1 : ℤ)).hom ≫ f := fun {W} a b f hab => by
    have e : a ^ (1 : ℤ) * b ^ (-1 : ℤ) = a ^ (-1 : ℤ) * b ^ (1 : ℤ) := by
      rw [zpow_one, zpow_one, zpow_neg_one, zpow_neg_one, eq_inv_mul_iff_mul_eq, ← mul_assoc, hab,
        mul_inv_cancel_right]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    exact congrArg (fun c : Aut V => W ◁ c.hom ≫ f) e
  exact key (κ.app V) (κ'.app V) (M V)
    (Iso.ext (congrArg (fun e : 𝟭 C ≅ 𝟭 C => e.hom.app V) h))

/-- The monodromies for two roots differ by the ratio of the roots. -/
theorem isPathMonodromy_root {κ κ' : 𝟭 C ≅ 𝟭 C} (hκ : κ ≪≫ κ = θ.symm)
    (hκ' : κ' ≪≫ κ' = θ.symm) {w : FreeGroup (Fin n)} (hw : w ≠ 1)
    {M M' : Monodromy (GluingPattern.algebra P F).X} (h : IsPathMonodromy κ P F w M)
    (h' : IsPathMonodromy κ' P F w M') :
    M' = Monodromy.scale κ' (-1) (Monodromy.scale κ 1 M) := by
  have e := isCurveMonodromy_unique (isCurveMonodromy_scale hκ h) (isCurveMonodromy_scale hκ' h')
  have e' : M' = Monodromy.scale κ' (-endWeight P w) (Monodromy.scale κ (endWeight P w) M) := by
    rw [e, Monodromy.scale_scale, neg_add_cancel, Monodromy.scale_zero]
  rw [e']
  rcases endWeight_eq_one_or_neg_one P hw with h1 | h1 <;> rw [h1]
  rw [scale_scale_root (hκ.trans hκ'.symm), neg_neg]

/-- Any root `κ` of the ribbon element gives the endomorphism induced by an automorphism. -/
theorem IsMonodromyEndomorphism.root {ρ : MulAut (FreeGroup (Fin n))}
    {φ : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F}
    (h : IsMonodromyEndomorphism θ P F ρ.toMonoidHom φ) {κ' : 𝟭 C ≅ 𝟭 C}
    (hκ' : κ' ≪≫ κ' = θ.symm) {M' : FreeGroup (Fin n) → Monodromy (GluingPattern.algebra P F).X}
    (hM' : ∀ w, IsPathMonodromy κ' P F w (M' w)) (w : FreeGroup (Fin n)) (V : C) :
    M' w V ≫ φ.hom = M' (ρ w) V := by
  obtain ⟨κ, hκ, M, hM, hφ⟩ := h
  by_cases hw : w = 1
  · subst hw
    have h1 : M' 1 = M 1 := by
      rw [(hM 1).2, (hM' 1).2, map_one, map_one]
      exact (Monodromy.scale_zero κ' _).trans (Monodromy.scale_zero κ _).symm
    rw [map_one, h1]
    exact (hφ 1 V).trans (by rw [map_one])
  · have hρw : ρ w ≠ 1 := fun h => hw (ρ.map_eq_one_iff.1 h)
    rw [isPathMonodromy_root hκ hκ' hw (hM w) (hM' w),
      isPathMonodromy_root hκ hκ' hρw (hM _) (hM' _), scale_comp]
    refine congrFun (congrArg (Monodromy.scale κ' (-1)) (funext fun W => ?_)) V
    rw [scale_comp]
    exact congrFun (congrArg (Monodromy.scale κ 1) (funext (hφ w))) W

/-- **An automorphism induces at most one endomorphism of the loop algebra.** -/
theorem IsMonodromyEndomorphism.unique {ρ : MulAut (FreeGroup (Fin n))}
    {φ φ' : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F}
    (h : IsMonodromyEndomorphism θ P F ρ.toMonoidHom φ)
    (h' : IsMonodromyEndomorphism θ P F ρ.toMonoidHom φ') : φ = φ' := by
  obtain ⟨κ, hκ, M, hM, hφ'⟩ := h'
  refine Mon.Hom.ext (algebra_hom_ext P F fun i V => ?_)
  obtain ⟨-, x, hx, e⟩ := (isPathMonodromy_iff κ (.of i) _).1 (hM (.of i))
  have hi := (h.root hκ hM (.of i) V).trans (hφ' (.of i) V).symm
  rw [e, FreeGroup.lift_apply_of, hx] at hi
  simp only [Monodromy.scale] at hi
  exact (cancel_epi (whiskerLeftIso (Vᘁ : C) ((show Aut V from κ.app V) ^ _)).hom).1
    ((Category.assoc _ _ _).symm.trans (hi.trans (Category.assoc _ _ _)))

/-- Induced endomorphisms compose in the order of the automorphisms. -/
theorem IsMonodromyEndomorphism.mul {ρ ρ' : MulAut (FreeGroup (Fin n))}
    {φ φ' : GluingPattern.algebra P F ⟶ GluingPattern.algebra P F}
    (h : IsMonodromyEndomorphism θ P F ρ.toMonoidHom φ)
    (h' : IsMonodromyEndomorphism θ P F ρ'.toMonoidHom φ') :
    IsMonodromyEndomorphism θ P F (ρ * ρ').toMonoidHom (φ' ≫ φ) := by
  obtain ⟨κ, hκ, M, hM, hφ'⟩ := h'
  refine ⟨κ, hκ, M, hM, fun w V => ?_⟩
  refine (Category.assoc (M w V) φ'.hom φ.hom).symm.trans ?_
  rw [hφ']
  exact h.root hκ hM (ρ' w) V

/-- **The action on the loop algebra.**  A group of automorphisms that all induce endomorphisms
acts on the loop algebra by them. -/
theorem exists_monodromyAction {G : Subgroup (MulAut (FreeGroup (Fin n)))}
    (h : ∀ ρ ∈ G, ∃ φ, IsMonodromyEndomorphism θ P F ρ.toMonoidHom φ) :
    ∃ Φ : G →* Aut (GluingPattern.algebra P F), ∀ ρ : G,
      IsMonodromyEndomorphism θ P F ρ.1.toMonoidHom (Φ ρ).hom := by
  choose f hf using fun ρ : G => h ρ.1 ρ.2
  have h1 : IsMonodromyEndomorphism θ P F (1 : MulAut (FreeGroup (Fin n))).toMonoidHom (𝟙 _) := by
    obtain ⟨κ, hκ, M, hM, -⟩ := hf 1
    exact ⟨κ, hκ, M, hM, fun w V => Category.comp_id _⟩
  have hinv : ∀ ρ, f ρ ≫ f ρ⁻¹ = 𝟙 _ := fun ρ =>
    IsMonodromyEndomorphism.unique (by simpa using (hf ρ⁻¹).mul (hf ρ)) h1
  exact ⟨{ toFun := fun ρ => ⟨f ρ, f ρ⁻¹, hinv ρ, by simpa using hinv ρ⁻¹⟩
           map_one' := Iso.ext ((hf 1).unique h1)
           map_mul' := fun ρ ρ' => Iso.ext ((hf (ρ * ρ')).unique ((hf ρ).mul (hf ρ'))) }, hf⟩

end FurtherTheory.AGS
