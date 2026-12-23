/-
The word category of an autonomous signature as the free autonomous category.
-/
import Canon.Lemmas.Autonomous.WordFree

/-!
# The word category as the free autonomous category

An autonomous category with an interpretation of a signature is free over it exactly when it is the
word category, up to a strong monoidal equivalence that respects the interpretations.

## Main results

* `Published3.Links.FreeAutonomous.isFree_of_equivalence`: free categories are carried to free ones.
* `Published3.Links.FreeAutonomous.isFree_iff`: the comparison with the word category.
-/

universe u u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory Autonomous

namespace Published3.Links.FreeAutonomous

variable {S : Signature.{u}} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RigidCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [RigidCategory D]

/-- The identity functor carries an interpretation to itself. -/
theorem isComparison_id (i : Interpretation S C) :
    i.IsComparison (𝟭 C) i fun t => Iso.refl (t.eval i.obj) := by
  refine ⟨?_, fun s t => ?_, fun t => ?_, fun t => ?_, fun f => ?_⟩
  · ext
    simp
    rfl
  · ext
    simp
    rfl
  · simp
    exact (Category.comp_id _).symm
  · simp
    exact (Category.comp_id _).symm
  · simp

/-- The inverse of a strong monoidal equivalence that carries one interpretation to another carries
the second to the first. -/
theorem exists_isComparison_inverse {i : Interpretation S C} {j : Interpretation S D} (e : C ≌ D)
    [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    {φ : ∀ t : ObjTerm S.Obj, e.functor.obj (t.eval i.obj) ≅ t.eval j.obj}
    (hφ : i.IsComparison e.functor j φ) :
    ∃ ψ : ∀ t : ObjTerm S.Obj, e.inverse.obj (t.eval j.obj) ≅ t.eval i.obj,
      j.IsComparison e.inverse i ψ := by
  let σ : ∀ a : S.Obj, e.inverse.obj (j.obj a) ≅ i.obj a := fun a =>
    e.inverse.mapIso (φ (.var a)).symm ≪≫ (e.unitIso.app (i.obj a)).symm
  let χ := compIso e.inverse σ
  -- the comparison with the interpretation of the morphism variables moved along `χ`
  let k : Interpretation S C :=
    ⟨i.obj, fun f => (χ (S.dom f)).inv ≫ e.inverse.map (j.hom f) ≫ (χ (S.cod f)).hom⟩
  have hk : j.IsComparison e.inverse k χ :=
    (j.isComparison_iff _ k _).2 ⟨fun t => rfl, fun f => by simp [k]⟩
  have h1 := ((i.isComparison_iff _ k _).1 (hφ.comp hk)).1
  have hu : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  have h2 : ∀ t : ObjTerm S.Obj, e.inverse.map (φ t).hom ≫ (χ t).hom =
      e.unitIso.inv.app (t.eval i.obj) := fun t => by
    have h3 : e.unitIso.inv.app (t.eval i.obj) ≫
        (compIso (𝟭 C) (fun a => Iso.refl (i.obj a)) t).hom =
        (compIso (e.functor ⋙ e.inverse) (fun a => e.inverse.mapIso (φ (.var a)) ≪≫ σ a) t).hom :=
      compIso_comp_of_family (F := e.functor ⋙ e.inverse) (G := 𝟭 C)
        (NatTrans.IsMonoidal.isMonoidalFamily e.unitIso.inv)
        (fun X => e.unitIso.inv.naturality _) (fun X => e.unitIso.inv.naturality _) _ _
        (fun a => (Category.comp_id _).trans
          ((e.inverse.mapIso (φ (.var a))).hom_inv_id_assoc (e.unitIso.inv.app (i.obj a))).symm) t
    have h4 : Iso.refl _ = compIso (𝟭 C) (fun a => Iso.refl (i.obj a)) t :=
      ((i.isComparison_iff _ i _).1 (isComparison_id i)).1 t
    rw [← h4] at h3
    exact (congrArg Iso.hom (h1 t)).trans (h3.symm.trans (Category.comp_id _))
  refine ⟨χ, (j.isComparison_iff _ i _).2 ⟨fun t => rfl, fun f => ?_⟩⟩
  have h3 := congrArg e.inverse.map (hφ.2.2.2.2 f)
  rw [e.inverse.map_comp, e.inverse.map_comp] at h3
  rw [← cancel_epi (e.inverse.map (φ (S.dom f)).hom), ← Category.assoc, ← h3, Category.assoc, h2,
    ← Category.assoc, h2]
  exact e.unitIso.inv.naturality (i.hom f)

/-- A strong monoidal equivalence that carries an interpretation to another one carries free
autonomous categories to free ones. -/
theorem isFree_of_equivalence {i : Interpretation S C} {j : Interpretation S D} (e : C ≌ D)
    [e.functor.Monoidal] [e.inverse.Monoidal] [e.IsMonoidal]
    {φ : ∀ t : ObjTerm S.Obj, e.functor.obj (t.eval i.obj) ≅ t.eval j.obj}
    (hφ : i.IsComparison e.functor j φ) (hi : IsFree.{u, u₁, v₁, u₃, v₃} i) :
    IsFree.{u, u₂, v₂, u₃, v₃} j := by
  obtain ⟨ψ, hψ⟩ := exists_isComparison_inverse e hφ
  refine fun E _ _ _ k => ⟨?_, fun P Q _ _ p q hp hq => ?_⟩
  · obtain ⟨⟨K, _, κ, hκ⟩, -⟩ := hi E k
    exact ⟨e.inverse ⋙ K, inferInstance, _, hψ.comp hκ⟩
  · obtain ⟨θ, ⟨hθ, hθv⟩, hu⟩ := (hi E k).2 (e.functor ⋙ P) (e.functor ⋙ Q) _ _ (hφ.comp hp)
      (hφ.comp hq)
    -- compatibility at the variables can be read off before and after the equivalence
    have hv : ∀ (τ : P ≅ Q) (a : S.Obj), τ.hom.app (j.obj a) ≫ (q (.var a)).hom = (p (.var a)).hom ↔
        τ.hom.app (e.functor.obj (i.obj a)) ≫ Q.map (φ (.var a)).hom ≫ (q (.var a)).hom =
          P.map (φ (.var a)).hom ≫ (p (.var a)).hom := fun τ a =>
      (cancel_epi (P.map (φ (.var a)).hom)).symm.trans
        (Eq.congr_left (τ.hom.naturality_assoc (φ (.var a)).hom _))
    let τ : P ≅ Q := P.leftUnitor.symm ≪≫ Functor.isoWhiskerRight e.counitIso.symm P ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft e.inverse θ ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso Q ≪≫ Q.leftUnitor
    have hτ : ∀ X, τ.hom.app (e.functor.obj X) = θ.hom.app X := fun X => by
      have h : P.map (e.functor.map (e.unit.app X)) ≫ θ.hom.app (e.inverse.obj (e.functor.obj X)) =
          θ.hom.app X ≫ Q.map (e.functor.map (e.unit.app X)) := θ.hom.naturality (e.unit.app X)
      have h' : τ.hom.app (e.functor.obj X) = P.map (e.counitInv.app (e.functor.obj X)) ≫
          θ.hom.app (e.inverse.obj (e.functor.obj X)) ≫ Q.map (e.counit.app (e.functor.obj X)) := by
        simp [τ]
      rw [h', e.counitInv_app_functor, reassoc_of% h, e.counit_app_functor, ← Q.map_comp,
        ← e.functor.map_comp]
      simp
    have hc : NatTrans.IsMonoidal e.counitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.counit)
    have hm : NatTrans.IsMonoidal τ.hom := inferInstanceAs (NatTrans.IsMonoidal
      (P.leftUnitor.inv ≫ Functor.whiskerRight e.counitIso.inv P ≫ (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft e.inverse θ.hom ≫ (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight e.counitIso.hom Q ≫ Q.leftUnitor.hom))
    refine ⟨τ, ⟨hm, fun a => (hv τ a).2 ?_⟩, fun τ' ⟨hm', hv'⟩ => ?_⟩
    · rw [hτ]
      exact hθv a
    · have h := hu (Functor.isoWhiskerLeft e.functor τ')
        ⟨inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft e.functor τ'.hom)),
          fun a => (hv τ' a).1 (hv' a)⟩
      refine Iso.ext (NatTrans.ext (funext fun Y => ?_))
      have h' : τ'.hom.app (e.functor.obj (e.inverse.obj Y)) =
          τ.hom.app (e.functor.obj (e.inverse.obj Y)) := by
        rw [hτ, ← h]
        rfl
      rw [← cancel_epi (P.map (e.counit.app Y))]
      exact (τ'.hom.naturality _).trans ((congrArg (· ≫ _) h').trans (τ.hom.naturality _).symm)

/-- **The free autonomous category.**  An autonomous category with an interpretation `i` of the
signature `S` is free over `S` exactly when a strong monoidal equivalence with the word category
carries the interpretation of `S` by strands and boxes to `i`. -/
theorem isFree_iff {C : Type u} [Category.{u} C] [MonoidalCategory C] [RigidCategory C]
    (i : Interpretation S C) :
    IsFree.{u, u, u, u, u} i ↔ ∃ (e : WordCat.Obj S.wordSig ≌ C) (_ : e.functor.Monoidal)
      (φ : ∀ t : ObjTerm S.Obj, e.functor.obj (t.eval (wordInterp S).obj) ≅ t.eval i.obj),
      (wordInterp S).IsComparison e.functor i φ := by
  constructor
  · intro hi
    have hw := isFree_wordInterp.{u, u, u} S
    obtain ⟨F, m, φ, hF⟩ := (hw C i).1
    obtain ⟨G, _, ψ, hG⟩ := (hi _ (wordInterp S)).1
    obtain ⟨η, -, -⟩ := (hw _ (wordInterp S)).2 (𝟭 _) (F ⋙ G) _ _ (isComparison_id _) (hF.comp hG)
    obtain ⟨ε, -, -⟩ := (hi C i).2 (G ⋙ F) (𝟭 C) _ _ (hG.comp hF) (isComparison_id i)
    exact ⟨CategoryTheory.Equivalence.mk F G η ε, m, φ, hF⟩
  · rintro ⟨e, _, φ, hφ⟩
    let := e.inverseMonoidal
    have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
    exact isFree_of_equivalence e hφ (isFree_wordInterp S)

end Published3.Links.FreeAutonomous
