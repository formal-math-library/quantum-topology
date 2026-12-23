import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.CompletionSplits
import Canon.Lemmas.HigherFusion.Suspension.CompletionEssSurj

/-!
# Objects of the completion that are equivalent to identity monads

A separable monad that is equivalent in the idempotent completion to the identity monad of an
object is split through that object by an adjunction with split counit: the completion splits it
through itself, the equivalence moves this splitting, and the inclusion is fully faithful on
2-morphisms. The converse is `nonempty_equivalence_trivial` of the tests of the completion.

## Main results

* `HigherFusion.SplitsThrough.trans_equivalence`: splittings move along equivalences.
* `HigherFusion.exists_monadSplitting_of_equivalence_trivial`: the splitting.
-/

universe w v u

open CategoryTheory Bicategory MonadBimod IdempotentCompletion
open CategoryTheory.Bicategory.SeparableMonad

namespace HigherFusion

/-- A monad split through an object is split through every equivalent one. -/
theorem SplitsThrough.trans_equivalence {B : Type u} [Bicategory.{w, v} B] {a c c' : B}
    {t : a ⟶ a} {m : t ≫ t ⟶ t} (h : SplitsThrough t m c) (e : Bicategory.Equivalence c c') :
    SplitsThrough t m c' := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  let adj₀ : Bicategory.Adjunction e.hom e.inv :=
    { unit := e.unit.hom
      counit := e.counit.hom
      left_triangle := e.left_triangle_hom
      right_triangle := e.right_triangle_hom }
  let φ : (l ≫ e.hom) ≫ e.inv ≫ r ≅ l ≫ r :=
    α_ _ _ _ ≪≫ whiskerLeftIso l ((α_ _ _ _).symm ≪≫ whiskerRightIso e.unit.symm r ≪≫ λ_ r)
  refine ⟨l ≫ e.hom, e.inv ≫ r, adj.comp adj₀,
    ⟨𝟙 _ ⊗≫ e.counit.inv ⊗≫ e.inv ◁ s ▷ e.hom ⊗≫ 𝟙 _, ?_⟩, φ ≪≫ ψ, ?_⟩
  · calc _ = 𝟙 _ ⊗≫ e.counit.inv ⊗≫ e.inv ◁ (s ≫ adj.counit) ▷ e.hom ⊗≫ e.counit.hom := by
          simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, adj₀]
          bicategory
      _ = 𝟙 _ ⊗≫ (e.counit.inv ≫ e.counit.hom) ⊗≫ 𝟙 _ := by rw [hs]; bicategory
      _ = _ := by rw [e.counit.inv_hom_id]; bicategory
  · have hε : e.hom ◁ e.counit.hom =
        (α_ _ _ _).inv ≫ e.unit.inv ▷ e.hom ≫ (λ_ e.hom).hom ≫ (ρ_ e.hom).inv := by
      calc e.hom ◁ e.counit.hom = (α_ _ _ _).inv ≫ (e.unit.inv ≫ e.unit.hom) ▷ e.hom ≫
            (α_ _ _ _).hom ≫ e.hom ◁ e.counit.hom := by simp
        _ = (α_ _ _ _).inv ≫ e.unit.inv ▷ e.hom ≫
              leftZigzag e.unit.hom e.counit.hom := by rw [leftZigzag]; bicategory
        _ = _ := by rw [e.left_triangle_hom]
    calc adjunctionMul (adj.comp adj₀) ≫ (φ ≪≫ ψ).hom
        = 𝟙 _ ⊗≫ (l ≫ e.hom ≫ e.inv) ◁ adj.counit ▷ (e.hom ≫ e.inv ≫ r) ⊗≫
            l ◁ (e.hom ◁ e.counit.hom) ▷ (e.inv ≫ r) ⊗≫ l ◁ e.unit.inv ▷ r ⊗≫ ψ.hom := by
          simp only [adjunctionMul, Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit,
            adj₀, φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
          bicategory
      _ = 𝟙 _ ⊗≫ l ◁ (((e.hom ≫ e.inv) ◁ adj.counit ≫ e.unit.inv ▷ 𝟙 c) ▷
            (e.hom ≫ e.inv ≫ r)) ⊗≫ l ◁ e.unit.inv ▷ r ⊗≫ ψ.hom := by
          rw [hε]; bicategory
      _ = 𝟙 _ ⊗≫ l ◁ e.unit.inv ▷ (r ≫ l ≫ e.hom ≫ e.inv ≫ r) ⊗≫
            l ◁ (adj.counit ▷ (e.hom ≫ e.inv) ≫ 𝟙 c ◁ e.unit.inv) ▷ r ⊗≫ ψ.hom := by
          rw [whisker_exchange]; bicategory
      _ = φ.hom ▷ _ ≫ _ ◁ φ.hom ≫ adjunctionMul adj ≫ ψ.hom := by
          rw [← whisker_exchange]
          simp only [adjunctionMul, φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
            Iso.symm_hom]
          bicategory
      _ = _ := by
          rw [hψ]
          simp only [Iso.trans_hom, comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
          rw [whisker_exchange_assoc]

/-- A splitting may replace its two 1-morphisms by isomorphic ones. -/
theorem exists_adjunction_of_iso_legs {B : Type u} [Bicategory.{w, v} B] {a c : B}
    {t : a ⟶ a} {m : t ≫ t ⟶ t} {l l' : a ⟶ c} {r r' : c ⟶ a}
    (adj : Bicategory.Adjunction l r) {s : 𝟙 c ⟶ r ≫ l} (hs : s ≫ adj.counit = 𝟙 (𝟙 c))
    (ψ : l ≫ r ≅ t) (hψ : adjunctionMul adj ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ t ◁ ψ.hom ≫ m)
    (el : l' ≅ l) (er : r' ≅ r) :
    ∃ adj' : Bicategory.Adjunction l' r', (∃ s' : 𝟙 c ⟶ r' ≫ l', s' ≫ adj'.counit = 𝟙 (𝟙 c)) ∧
      ∃ ψ' : l' ≫ r' ≅ t,
        adjunctionMul adj' ≫ ψ'.hom = ψ'.hom ▷ (l' ≫ r') ≫ t ◁ ψ'.hom ≫ m := by
  let adj' : Bicategory.Adjunction l' r' :=
    { unit := adj.unit ≫ el.inv ▷ r ≫ l' ◁ er.inv
      counit := er.hom ▷ l' ≫ r ◁ el.hom ≫ adj.counit
      left_triangle := by
        calc _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ el.inv ▷ r ▷ l' ⊗≫
              l' ◁ ((er.inv ≫ er.hom) ▷ l') ⊗≫ l' ◁ r ◁ el.hom ⊗≫ l' ◁ adj.counit ⊗≫ 𝟙 _ := by
              rw [leftZigzag]; bicategory
          _ = 𝟙 _ ⊗≫ adj.unit ▷ l' ⊗≫ (el.inv ▷ (r ≫ l') ≫ l' ◁ r ◁ el.hom) ⊗≫
              l' ◁ adj.counit ⊗≫ 𝟙 _ := by rw [er.inv_hom_id]; bicategory
          _ = 𝟙 _ ⊗≫ (adj.unit ▷ l' ≫ (l ≫ r) ◁ el.hom) ⊗≫
              (el.inv ▷ (r ≫ l) ≫ l' ◁ adj.counit) ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange el.inv]; bicategory
          _ = 𝟙 _ ⊗≫ el.hom ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ el.inv ⊗≫ 𝟙 _ := by
              rw [← whisker_exchange adj.unit, ← whisker_exchange el.inv, leftZigzag]; bicategory
          _ = 𝟙 _ ⊗≫ (el.hom ≫ el.inv) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
          _ = _ := by rw [el.hom_inv_id]; bicategory
      right_triangle := by
        calc _ = 𝟙 _ ⊗≫ r' ◁ adj.unit ⊗≫ r' ◁ (el.inv ▷ r ≫ l' ◁ er.inv) ⊗≫
              er.hom ▷ (l' ≫ r') ⊗≫ r ◁ el.hom ▷ r' ⊗≫ adj.counit ▷ r' ⊗≫ 𝟙 _ := by
              rw [rightZigzag]; bicategory
          _ = 𝟙 _ ⊗≫ (r' ◁ (adj.unit ≫ el.inv ▷ r ≫ l' ◁ er.inv) ≫ er.hom ▷ (l' ≫ r')) ⊗≫
              r ◁ el.hom ▷ r' ⊗≫ adj.counit ▷ r' ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ er.hom ⊗≫ r ◁ adj.unit ⊗≫ r ◁ el.inv ▷ r ⊗≫
              r ◁ (l' ◁ er.inv ≫ el.hom ▷ r') ⊗≫ adj.counit ▷ r' ⊗≫ 𝟙 _ := by
              rw [whisker_exchange]; bicategory
          _ = 𝟙 _ ⊗≫ er.hom ⊗≫ r ◁ adj.unit ⊗≫ r ◁ (el.inv ≫ el.hom) ▷ r ⊗≫
              ((r ≫ l) ◁ er.inv ≫ adj.counit ▷ r') ⊗≫ 𝟙 _ := by
              rw [whisker_exchange]; bicategory
          _ = 𝟙 _ ⊗≫ er.hom ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ er.inv ⊗≫ 𝟙 _ := by
              rw [el.inv_hom_id, whisker_exchange, rightZigzag]; bicategory
          _ = 𝟙 _ ⊗≫ (er.hom ≫ er.inv) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
          _ = _ := by rw [er.hom_inv_id]; bicategory }
  let φ : l' ≫ r' ≅ l ≫ r := whiskerRightIso el r' ≪≫ whiskerLeftIso l er
  refine ⟨adj', ⟨s ≫ er.inv ▷ l ≫ r' ◁ el.inv, ?_⟩, φ ≪≫ ψ, ?_⟩
  · simp only [adj', Category.assoc]
    rw [← whisker_exchange_assoc er.inv, ← comp_whiskerRight_assoc, er.inv_hom_id,
      id_whiskerRight, Category.id_comp, ← Bicategory.whiskerLeft_comp_assoc, el.inv_hom_id,
      Bicategory.whiskerLeft_id, Category.id_comp, hs]
  · have key : adjunctionMul adj' ≫ φ.hom = φ.hom ▷ _ ≫ _ ◁ φ.hom ≫ adjunctionMul adj := by
      calc _ = 𝟙 _ ⊗≫ l' ◁ (er.hom ▷ l' ≫ r ◁ el.hom) ▷ r' ⊗≫
            (l' ◁ adj.counit ≫ el.hom ▷ 𝟙 c) ▷ r' ⊗≫ l ◁ er.hom ⊗≫ 𝟙 _ := by
            simp only [adjunctionMul, adj', φ, Iso.trans_hom, whiskerLeftIso_hom,
              whiskerRightIso_hom]
            bicategory
        _ = 𝟙 _ ⊗≫ (l' ◁ ((er.hom ▷ l' ≫ r ◁ el.hom) ▷ r') ≫ el.hom ▷ ((r ≫ l) ≫ r')) ⊗≫
            l ◁ (adj.counit ▷ r' ≫ 𝟙 c ◁ er.hom) ⊗≫ 𝟙 _ := by
            rw [whisker_exchange el.hom adj.counit]
            bicategory
        _ = _ := by
            rw [whisker_exchange el.hom, ← whisker_exchange adj.counit]
            simp only [adjunctionMul, φ, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
            bicategory
    rw [Iso.trans_hom, reassoc_of% key, hψ]
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [whisker_exchange_assoc]

/-- A pseudofunctor that is fully faithful on 2-morphisms reflects splittings by images. -/
theorem SplitsThrough.of_map_legs {B : Type u} [Bicategory.{w, v} B] {D : Type*} [Bicategory D]
    (F : B ⥤ᵖ D) (hF : ∀ {a b : B} (f g : a ⟶ b), Function.Bijective (fun η : f ⟶ g => F.map₂ η))
    {a c : B} {t : a ⟶ a} {m : t ≫ t ⟶ t} {l : a ⟶ c} {r : c ⟶ a}
    (adj : Bicategory.Adjunction (F.map l) (F.map r)) {s : 𝟙 (F.obj c) ⟶ F.map r ≫ F.map l}
    (hs : s ≫ adj.counit = 𝟙 (𝟙 (F.obj c))) (ψ : F.map l ≫ F.map r ≅ F.map t)
    (hψ : adjunctionMul adj ≫ ψ.hom =
      ψ.hom ▷ (F.map l ≫ F.map r) ≫ F.map t ◁ ψ.hom ≫ mapMul F m) :
    SplitsThrough t m c := by
  obtain ⟨η, hη⟩ := (hF _ _).2 ((F.mapId a).hom ≫ adj.unit ≫ (F.mapComp l r).inv)
  obtain ⟨ε, hε⟩ := (hF _ _).2 ((F.mapComp r l).hom ≫ adj.counit ≫ (F.mapId c).inv)
  obtain ⟨σ, hσ⟩ := (hF _ _).2 ((F.mapId c).hom ≫ s ≫ (F.mapComp r l).inv)
  obtain ⟨φ, hφ⟩ := (hF _ _).2 ((F.mapComp l r).hom ≫ ψ.hom)
  obtain ⟨φ', hφ'⟩ := (hF _ _).2 (ψ.inv ≫ (F.mapComp l r).inv)
  simp only at hη hε hσ hφ hφ'
  have hl : η ▷ l ≫ (α_ l r l).hom ≫ l ◁ ε ≫ (ρ_ l).hom = (λ_ l).hom := by
    refine (hF _ _).1 ?_
    have h' : adj.unit ▷ F.map l ≫ (α_ (F.map l) (F.map r) (F.map l)).hom ≫
        F.map l ◁ adj.counit ≫ (ρ_ (F.map l)).hom = (λ_ (F.map l)).hom := by
      calc _ = leftZigzag adj.unit adj.counit ≫ (ρ_ (F.map l)).hom := by
            rw [leftZigzag]; bicategory
        _ = _ := by rw [adj.left_triangle]; simp
    simp [F.map₂_whisker_left, F.map₂_whisker_right, F.map₂_associator, F.map₂_left_unitor,
      F.map₂_right_unitor, hη, hε, h']
  have hr : r ◁ η ≫ (α_ r l r).inv ≫ ε ▷ r ≫ (λ_ r).hom = (ρ_ r).hom := by
    refine (hF _ _).1 ?_
    have h' : F.map r ◁ adj.unit ≫ (α_ (F.map r) (F.map l) (F.map r)).inv ≫
        adj.counit ▷ F.map r ≫ (λ_ (F.map r)).hom = (ρ_ (F.map r)).hom := by
      calc _ = rightZigzag adj.unit adj.counit ≫ (λ_ (F.map r)).hom := by
            rw [rightZigzag]; bicategory
        _ = _ := by rw [adj.right_triangle]; simp
    simp [F.map₂_whisker_left, F.map₂_whisker_right, map₂_associator_inv', F.map₂_left_unitor,
      F.map₂_right_unitor, hη, hε, h']
  let ψ' : l ≫ r ≅ t :=
    { hom := φ
      inv := φ'
      hom_inv_id := (hF _ _).1 (by simp [hφ, hφ'])
      inv_hom_id := (hF _ _).1 (by simp [hφ, hφ']) }
  refine ⟨l, r, adjunctionOfTriangles η ε hl hr,
    ⟨σ, (hF _ _).1 (by simp [adjunctionOfTriangles, hσ, hε, reassoc_of% hs])⟩,
    ψ', (hF _ _).1 ?_⟩
  have hm : F.map₂ m = (F.mapComp t t).hom ≫ mapMul F m := by simp [mapMul]
  simp [adjunctionOfTriangles, adjunctionMul, ψ', hφ, hε, hm, F.map₂_whisker_left,
    F.map₂_whisker_right, F.map₂_associator, map₂_associator_inv', F.map₂_left_unitor]
  simp [adjunctionMul] at hψ
  rw [← associator_naturality_right_assoc, hψ, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc]

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

/-- A separable monad equivalent in the completion to an identity monad splits through the
object of that monad. -/
theorem exists_monadSplitting_of_equivalence_trivial (P : SeparableMonad B) {b : B}
    (e : Bicategory.Equivalence P (SeparableMonad.trivial b)) :
    ∃ (l : P.obj ⟶ b) (r : b ⟶ P.obj) (S : MonadSplitting P.p l r), IsSplitEpi S.adj.counit := by
  obtain ⟨L, R, adj, ⟨s, hs⟩, ψ, hψ⟩ := (splitsThrough_inclusion P).trans_equivalence e
  obtain ⟨l, ⟨el⟩⟩ := exists_ofHom_iso L
  obtain ⟨r, ⟨er⟩⟩ := exists_ofHom_iso R
  obtain ⟨adj', ⟨s', hs'⟩, ψ', hψ'⟩ := exists_adjunction_of_iso_legs adj hs ψ hψ el er
  exact exists_monadSplitting_of_splitsThrough P.p
    (SplitsThrough.of_map_legs (IdempotentCompletion.inclusion B)
      (fun f g => ⟨fun η θ h => congrArg MonadBimod.Hom.hom h,
        fun θ => ⟨θ.hom, MonadBimod.Hom.ext rfl⟩⟩) adj' hs' ψ' hψ') 

end HigherFusion
