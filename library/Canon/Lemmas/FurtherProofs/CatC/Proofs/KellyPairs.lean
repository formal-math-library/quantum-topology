/-
Kelly products of two disjoint groups of variables.
-/
import Canon.Lemmas.FurtherProofs.CatC.Proofs.Diagonal
import Canon.Lemmas.FurtherProofs.CatC.Proofs.Slots
import Canon.Lemmas.FieldTheoryResults.TVRT.FiniteKelly.Universal

/-!
# Kelly products of two disjoint groups of variables

The tensor product of Kelly products of two disjoint groups of variables is a Kelly product of all
of them.

## Main results

* `FurtherProofs.CatC.IsKelly.prod'`: the product of two Kelly products.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Prod FieldTheoryResults.TVRT

namespace FurtherProofs.CatC

variable {ι : Type} {A : ι → Type} [∀ i, SmallCategory (A i)] [∀ i, Preadditive (A i)]
  [∀ i, Linear ℂ (A i)] [∀ i, HasFiniteColimits (A i)] {S S' : Set ι}

variable {K K' : Type} [SmallCategory K] [Preadditive K] [Linear ℂ K] [SmallCategory K']
  [Preadditive K'] [Linear ℂ K'] {q : (∀ i, A i) ⥤ K} {q' : (∀ i, A i) ⥤ K'}

/-- A functor that is right exact in each of two variables, at functors of disjoint groups of
variables. -/
theorem isMultiRex_prod' {E : Type*} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    {C : K ⥤ K' ⥤ E} (hC : ∀ k, IsRex (C.obj k)) (hC' : ∀ k, IsRex (C.flip.obj k))
    (hS : Disjoint S S') (hq : IsMultiRex S q) (hq' : IsMultiRex S' q') :
    IsMultiRex (S ∪ S') (q.prod' q' ⋙ Functor.uncurry.obj C) where
  isRex i hi φ hφ := by
    rcases hi with hi | hi
    · obtain ⟨c, ⟨e⟩⟩ := hq'.exists_iso_const (Set.disjoint_left.1 hS hi) hφ
      refine ((hq.isRex i hi φ hφ).comp (hC' c)).of_iso ?_
      exact NatIso.ofComponents (fun a => ((C.obj _).mapIso (e.app a)).symm) fun {a b} f => by
        have h : e.inv.app b = e.inv.app a ≫ q'.map (φ.map f) := by simpa using e.inv.naturality f
        simp [h]
    · obtain ⟨c, ⟨e⟩⟩ := hq.exists_iso_const (Set.disjoint_right.1 hS hi) hφ
      refine ((hq'.isRex i hi φ hφ).comp (hC c)).of_iso ?_
      exact NatIso.ofComponents (fun a => ((C.mapIso (e.app a)).app _).symm) fun {a b} f => by
        have h : e.inv.app b = e.inv.app a ≫ q.map (φ.map f) := by simpa using e.inv.naturality f
        simp [h]
  isIso_map f hf := by
    have := hq.isIso_map f fun i hi => hf i (Or.inl hi)
    have := hq'.isIso_map f fun i hi => hf i (Or.inr hi)
    exact inferInstanceAs (IsIso ((C.map (q.map f)).app _ ≫ (C.obj _).map (q'.map f)))

variable [HasFiniteColimits K] [HasFiniteColimits K']

/-- Right exact functors on a product of two categories are determined by their restriction to
pairs. -/
theorem bijective_whiskerLeft_box {E : Type*} [Category.{0} E] [Preadditive E] [Linear ℂ E]
    {F F' : Generated ℂ K K' ⥤ E} (hF : IsRex F) (hF' : IsRex F') :
    Function.Bijective
      (Functor.whiskerLeft (Functor.uncurry.obj (box ℂ K K')) : (F ⟶ F') → _) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hF'
  refine (Function.bijective_iff_existsUnique _).2 fun η => ?_
  let η' : boxComp F ⟶ boxComp F' :=
    { app := fun a =>
        { app := fun b => η.app (a, b)
          naturality := fun b b' g => by
            simpa using η.naturality (X := (a, b)) (Y := (a, b')) (𝟙 a ×ₘ g) }
      naturality := fun a a' f => NatTrans.ext (funext fun b => by
        simpa using η.naturality (X := (a, b)) (Y := (a', b)) (f ×ₘ 𝟙 b)) }
  obtain ⟨θ, hθ, hu⟩ := existsUnique_natTrans F F' η'
  exact ⟨θ, NatTrans.ext (funext fun p => hθ p.1 p.2), fun θ' h => hu θ' fun a b =>
    NatTrans.congr_app h (a, b)⟩

/-- The box is right exact in the second variable. -/
theorem isRex_box_obj (k : K) : IsRex ((box ℂ K K').obj k) :=
  ⟨additive_box_obj k, linear_box_obj k, preservesFiniteColimits_box_obj k⟩

/-- The box is right exact in the first variable. -/
theorem isRex_box_flip_obj (k : K') : IsRex ((box ℂ K K').flip.obj k) :=
  ⟨additive_box_flip_obj k, linear_box_flip_obj k, preservesFiniteColimits_box_flip_obj k⟩

/-- The product of Kelly products of two disjoint groups of variables is a Kelly product of all
of them. -/
theorem IsKelly.prod' (hS : Disjoint S S') (hq : IsKelly S q) (hq' : IsKelly S' q') :
    IsKelly (S ∪ S') (q.prod' q' ⋙ Functor.uncurry.obj (box ℂ K K')) where
  isMultiRex :=
    isMultiRex_prod' isRex_box_obj isRex_box_flip_obj hS hq.isMultiRex hq'.isMultiRex
  existsUnique {E _ _ _ G G'} hG hG' := by
    let e := Functor.currying.unitIso.app (box ℂ K K')
    have h₁ {G : Generated ℂ K K' ⥤ E} (hG : IsRex G) (k : K') :
        IsRex (Prod.sectL K k ⋙ Functor.uncurry.obj (box ℂ K K') ⋙ G) :=
      ((isRex_box_flip_obj k).comp hG).of_iso
        (Functor.isoWhiskerRight (((flipFunctor _ _ _).mapIso e).app k) G)
    have h₂ {G : Generated ℂ K K' ⥤ E} (hG : IsRex G) (k : K) :
        IsRex (Prod.sectR k K' ⋙ Functor.uncurry.obj (box ℂ K K') ⋙ G) :=
      ((isRex_box_obj k).comp hG).of_iso (Functor.isoWhiskerRight (e.app k) G)
    have h₃ (G : Generated ℂ K K' ⥤ E) {a b : (∀ i, A i) × (∀ i, A i)} (f : a ⟶ b)
        (hf : ∀ i ∈ S, IsIso (f.1 i)) (hf' : ∀ i ∈ S', IsIso (f.2 i)) :
        IsIso ((q.prod q' ⋙ Functor.uncurry.obj (box ℂ K K') ⋙ G).map f) := by
      have : IsIso ((q.prod q').map f) :=
        (isIso_prod_iff _ _).2 ⟨hq.isMultiRex.isIso_map _ hf, hq'.isMultiRex.isIso_map _ hf'⟩
      exact inferInstanceAs
        (IsIso ((Functor.uncurry.obj (box ℂ K K') ⋙ G).map ((q.prod q').map f)))
    exact (Function.bijective_iff_existsUnique _).1 <| Function.Bijective.comp
      (bijective_whiskerLeft_prod'
        (fun k k' => hq.bijective_whiskerLeft (h₁ hG k) (h₁ hG' k'))
        (fun k k' => hq'.bijective_whiskerLeft (h₂ hG k) (h₂ hG' k'))
        (bijective_whiskerLeft_diag hS (h₃ G) (h₃ G')))
      (bijective_whiskerLeft_box hG hG')
  exists_extension {E _ _ _ _ T} hT := by
    obtain ⟨B, hB, hB', ⟨e⟩⟩ := IsMultiRex.exists_family hS.symm (Set.union_comm S S' ▸ hT)
    obtain ⟨C, hC, hC', ⟨e'⟩⟩ :=
      hq'.exists_extension_family (B := Functor.curry.obj B) (fun J _ _ => inferInstance) hB hB'
    obtain ⟨D, hD, hD', ⟨e''⟩⟩ :=
      hq.exists_extension_family (B := C.flip) (fun J _ _ => inferInstance) hC' hC
    replace hD (k : K') : IsRex (D.flip.obj k) := hD k
    have := fun k => (hD' k).additive
    have := fun k => (hD k).additive
    have := fun k => (hD' k).linear
    have := fun k => (hD k).linear
    have := fun k => (hD' k).preservesFiniteColimits
    have := fun k => (hD k).preservesFiniteColimits
    obtain ⟨F, hF, hF', hF'', ⟨i⟩⟩ := FieldTheoryResults.TVRT.exists_extension (k := ℂ) D
    refine ⟨F, ⟨hF, hF', hF''⟩, ⟨?_⟩⟩
    let i₁ : (q.prod' q' ⋙ Functor.uncurry.obj (box ℂ K K')) ⋙ F ≅
        q.prod' q' ⋙ Functor.uncurry.obj (boxComp F) :=
      NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp
    let i₂ : q.prod' q' ⋙ Functor.uncurry.obj (boxComp F) ≅
        (𝟭 _).prod' q' ⋙ Functor.uncurry.obj (q ⋙ D) :=
      Functor.isoWhiskerLeft (q.prod' q') (Functor.uncurry.mapIso i)
    let i₃ : (𝟭 _).prod' q' ⋙ Functor.uncurry.obj (q ⋙ D) ≅
        Functor.diag _ ⋙ Functor.uncurry.obj (q' ⋙ C) :=
      Functor.isoWhiskerLeft ((𝟭 _).prod' q')
        (Functor.uncurry.mapIso e'' ≪≫ Functor.uncurryObjFlip C)
    exact i₁ ≪≫ i₂ ≪≫ i₃ ≪≫ Functor.isoWhiskerLeft _
      (Functor.uncurry.mapIso e' ≪≫ Functor.currying.counitIso.app B) ≪≫ e

end FurtherProofs.CatC
