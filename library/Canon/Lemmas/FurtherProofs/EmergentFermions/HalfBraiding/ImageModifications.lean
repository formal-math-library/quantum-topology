/-
Invertible modifications are determined on the image of a biequivalence.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.MateSquare
import Canon.Lemmas.Bicategory.WhiskerEquivalence
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality

/-!
# Modifications from the image of a biequivalence

Let `θ` and `θ'` be transformations between pseudofunctors on a bicategory `M`. An invertible 2-cell
between their components at the target of an equivalence of `M` gives exactly one at its source with
which the equivalence commutes. So an invertible modification from `θ` to `θ'` may be given on the
image of a biequivalence.

## Main results

* `CategoryTheory.Pseudofunctor.StrongTrans.exists_isoFamily_of_biequivalence`
-/

universe w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {N : Type u₂} [Bicategory.{w₂, v₂} N]
  {F F' : M ⥤ᵖ N} {θ θ' : F ⟶ F'} {X Y : M}

/-- An invertible 2-cell between the components at the target of an equivalence gives one at its
source. -/
theorem exists_commutes_source (w : Bicategory.Equivalence X Y) (q : θ.app Y ≅ θ'.app Y) :
    ∃ p : θ.app X ≅ θ'.app X, F.map w.hom ◁ q.hom ≫ (θ'.naturality w.hom).hom =
      (θ.naturality w.hom).hom ≫ p.hom ▷ F'.map w.hom := by
  let E := whiskerRightIsoEquiv (F'.mapUnitIso w.unit) (F'.mapCounitIso w.counit)
    (θ.app X) (θ'.app X)
  let r := (θ.naturality w.hom).symm ≪≫ whiskerLeftIso _ q ≪≫ θ'.naturality w.hom
  have h : (E.symm r).hom ▷ F'.map w.hom = r.hom := congrArg Iso.hom (E.apply_symm_apply r)
  exact ⟨E.symm r, by rw [h]; simp [r]⟩

/-- The 2-cell at the source of an equivalence is unique. -/
theorem eq_of_commutes_source {w : X ⟶ Y} (hw : Bicategory.IsEquivalence w)
    {p p' : θ.app X ⟶ θ'.app X} {q : θ.app Y ⟶ θ'.app Y}
    (h : F.map w ◁ q ≫ (θ'.naturality w).hom = (θ.naturality w).hom ≫ p ▷ F'.map w)
    (h' : F.map w ◁ q ≫ (θ'.naturality w).hom = (θ.naturality w).hom ≫ p' ▷ F'.map w) : p = p' := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := hw
  exact IsEquivalence.whiskerRight_injective (f := F'.map w)
    ⟨F'.map g, ⟨F'.mapUnitIso η⟩, ⟨F'.mapCounitIso ε⟩⟩
    ((cancel_epi (θ.naturality w).hom).1 (h.symm.trans h'))

/-- **Invertible modifications from the image of a biequivalence.** -/
theorem exists_isoFamily_of_biequivalence {C : Type u₀} [Bicategory.{w₀, v₀} C] {e : C ⥤ᵖ M}
    (he : e.IsBiequivalence) (q : ∀ c, θ.app (e.obj c) ≅ θ'.app (e.obj c))
    (hq : ∀ {c c' : C} (f : c ⟶ c'), F.map (e.map f) ◁ (q c').hom ≫ (θ'.naturality (e.map f)).hom =
      (θ.naturality (e.map f)).hom ≫ (q c).hom ▷ F'.map (e.map f)) :
    ∃ m : ∀ X, θ.app X ≅ θ'.app X,
      (∀ {X Y : M} (f : X ⟶ Y), F.map f ◁ (m Y).hom ≫ (θ'.naturality f).hom =
        (θ.naturality f).hom ≫ (m X).hom ▷ F'.map f) ∧ ∀ c, m (e.obj c) = q c := by
  have hq' {c c' : C} (g : e.obj c ⟶ e.obj c') : F.map g ◁ (q c').hom ≫ (θ'.naturality g).hom =
      (θ.naturality g).hom ≫ (q c).hom ▷ F'.map g := by
    have := he.2 c c'
    exact commutes_of_iso ((e.mapFunctor c c').objObjPreimageIso g) (hq _)
  have hw (X : M) : ∃ (c : C) (w : Bicategory.Equivalence X (e.obj c)) (p : θ.app X ≅ θ'.app X),
      F.map w.hom ◁ (q c).hom ≫ (θ'.naturality w.hom).hom =
        (θ.naturality w.hom).hom ≫ p.hom ▷ F'.map w.hom := by
    obtain ⟨c, ⟨w⟩⟩ := he.1 X
    obtain ⟨p, hp⟩ := exists_commutes_source w.symm (q c)
    exact ⟨c, w.symm, p, hp⟩
  choose c w m hm using hw
  refine ⟨m, fun {X Y} f => ?_, fun d => Iso.ext ?_⟩
  · have h₁ := commutes_of_adjunction ⟨(w Y).unit.hom, (w Y).counit.hom, (w Y).left_triangle_hom,
      (w Y).right_triangle_hom⟩ (hm Y)
    have h₂ := commutes_comp _ _ (hm X) (hq' ((w X).inv ≫ f ≫ (w Y).hom))
    have h₃ := commutes_comp _ _ h₂ h₁
    refine commutes_of_iso ?_ h₃
    exact Iso.refl _ ≪⊗≫ whiskerRightIso (w X).unit.symm (f ≫ (w Y).hom ≫ (w Y).inv) ≪⊗≫
      whiskerLeftIso f (w Y).unit.symm ≪⊗≫ Iso.refl _
  · exact eq_of_commutes_source (w := (w (e.obj d)).hom) ⟨_, ⟨(w _).unit⟩, ⟨(w _).counit⟩⟩ (hm _)
      (hq' _)

end CategoryTheory.Pseudofunctor.StrongTrans
