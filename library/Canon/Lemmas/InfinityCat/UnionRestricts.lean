import Canon.Lemmas.InfinityCat.DiagramPointsLocal
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.InfinityCat.LocalComparison
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Locality of a union of parts of a left fibration

Let `T₁` and `T₂` be sets of points of a left fibration closed under targets of edges, each of
them local along a map of diagrams and stable under extensions along it.  If every diagram in
their union lies in one of them, the union is local along the map.

## Main results

* `InfinityCat.LeftLocalization.restricts_fullSubcomplex_union`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} {K K' W : Over S}

/-- **A union of parts is local when each part is and diagrams lie in one part.** -/
theorem restricts_fullSubcomplex_union (g : K ⟶ K') [Mono g.left] (hW : SSet.leftFibrations W.hom)
    (T₁ T₂ : Set (W.left _⦋0⦌)) (hT₁ : ∀ x y, SSet.Edge x y → x ∈ T₁ → y ∈ T₁)
    (hT₂ : ∀ x y, SSet.Edge x y → x ∈ T₂ → y ∈ T₂)
    (h₁ : Restricts g (Over.mk ((fullSubcomplex W.left T₁).ι ≫ W.hom)))
    (h₂ : Restricts g (Over.mk ((fullSubcomplex W.left T₂).ι ≫ W.hom)))
    (he₁ : ∀ b : K' ⟶ W, (∀ k, (g.left ≫ b.left).app _ k ∈ T₁) → ∀ k', b.left.app _ k' ∈ T₁)
    (he₂ : ∀ b : K' ⟶ W, (∀ k, (g.left ≫ b.left).app _ k ∈ T₂) → ∀ k', b.left.app _ k' ∈ T₂)
    (hor : ∀ y : K ⟶ W, (∀ k, y.left.app _ k ∈ T₁ ∪ T₂) →
      (∀ k, y.left.app _ k ∈ T₁) ∨ ∀ k, y.left.app _ k ∈ T₂) :
    Restricts g (Over.mk ((fullSubcomplex W.left (T₁ ∪ T₂)).ι ≫ W.hom)) := by
  let M : Over S := Over.mk ((fullSubcomplex W.left (T₁ ∪ T₂)).ι ≫ W.hom)
  have hM : SSet.leftFibrations M.hom := MorphismProperty.comp_mem SSet.leftHornInclusions.rlp _ _
    (leftFibrations_fullSubcomplex_ι _ fun x y d hx => hx.imp (hT₁ x y d) (hT₂ x y d)) hW
  let ι : M.left ⟶ W.left := (fullSubcomplex W.left (T₁ ∪ T₂)).ι
  refine SSet.leftFibrations.rlp_monomorphisms_of_fibres
    (hM.leftFibrations_precomp g.left (Over.w g)) fun z n u hu => ?_
  let V : K.left ⊗ (Δ[n] : SSet.{u}) ⟶ W.left :=
    (K.left ◁ (SSet.const z : Δ[n] ⟶ _)) ≫ mapOver.ev K.hom M.hom ≫ ι
  let U : K'.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left :=
    (K'.left ◁ u) ≫ mapOver.ev K'.hom M.hom ≫ ι
  have hV : V ≫ W.hom = fst _ _ ≫ K.hom := by
    simp only [V, Category.assoc]
    exact (congrArg (_ ≫ ·) (mapOver.ev_comp K.hom M.hom)).trans (whiskerLeft_fst_assoc _ _ _)
  have hU : U ≫ W.hom = fst _ _ ≫ K'.hom := by
    simp only [U, Category.assoc]
    exact (congrArg (_ ≫ ·) (mapOver.ev_comp K'.hom M.hom)).trans (whiskerLeft_fst_assoc _ _ _)
  have hUV : (g.left ▷ (∂Δ[n] : SSet.{u})) ≫ U =
      (K.left ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) ≫ V := by
    simp only [U, V]
    rw [← whisker_exchange_assoc, ← Category.assoc (g.left ▷ _),
      ← mapOver.whiskerLeft_precomp_ev g.left (Over.w g), Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    refine congrArg (fun f => (K.left ◁ f) ≫ mapOver.ev K.hom M.hom ≫ ι) ?_
    rw [SSet.comp_const]
    exact hu
  let y : K ⟶ W := Over.homMk
    (lift (𝟙 _) (SSet.const z) ≫ mapOver.ev K.hom M.hom ≫ ι) (by
      simp only [Category.assoc]
      exact ((congrArg (_ ≫ ·) (mapOver.ev_comp K.hom M.hom)).trans (lift_fst_assoc _ _ _)).trans
        (Category.id_comp _))
  have hVy : ∀ (k : K.left _⦋0⦌) (a : (Δ[n] : SSet.{u}) _⦋0⦌),
      V.app _ (k, a) = y.left.app _ k := fun k a => by
    have e : V = fst _ _ ≫ y.left := by
      simp only [V, y, Over.homMk_left, ← Category.assoc]
      refine congrArg (fun f => (f ≫ mapOver.ev K.hom M.hom) ≫ ι)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp [SSet.comp_const]
    rw [← (lift_comp_app_vertex k a V).1, e, ← Category.assoc, lift_fst, Category.id_comp]
  have key : ∀ (T : Set (W.left _⦋0⦌)) (_ : T ⊆ T₁ ∪ T₂)
      (_ : Restricts g (Over.mk ((fullSubcomplex W.left T).ι ≫ W.hom)))
      (_ : ∀ b : K' ⟶ W, (∀ k, (g.left ≫ b.left).app _ k ∈ T) → ∀ k', b.left.app _ k' ∈ T),
      (∀ k, y.left.app _ k ∈ T) →
      ∃ w : Δ[n] ⟶ mapOver K'.hom M.hom,
        (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ w = u ∧ w ≫ restr g M = SSet.const z := by
    intro T hTle hT he hy
    let ιT : (fullSubcomplex W.left T : SSet.{u}) ⟶ W.left := (fullSubcomplex W.left T).ι
    have hle : fullSubcomplex W.left T ≤ fullSubcomplex W.left (T₁ ∪ T₂) :=
      fun _ _ hx v => hTle (hx v)
    have hUT : ∀ p, U.app _ p ∈ T := by
      rintro ⟨l, a⟩
      let b : K' ⟶ W := Over.homMk (lift (𝟙 _) (SSet.const a) ≫ U) (by
        rw [Category.assoc, hU, lift_fst_assoc, Category.id_comp])
      have hb : ∀ l', b.left.app _ l' = U.app _ (l', a) := fun l' =>
        (lift_comp_app_vertex l' a U).1
      refine hb l ▸ he b (fun k => ?_) l
      have hk := congrArg
        (fun F : K.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left =>
          (lift (𝟙 _) (SSet.const a) ≫ F).app (op ⦋0⦌) k) hUV
      have e : b.left.app _ (g.left.app _ k) = y.left.app _ k :=
        (hb _).trans (((lift_comp_app_vertex k a _).1.symm.trans
          (hk.trans (lift_comp_app_vertex k a _).1)).trans (hVy k _))
      change b.left.app _ (g.left.app _ k) ∈ T
      rw [e]
      exact hy k
    have hVT : ∀ p, V.app _ p ∈ T := fun ⟨k, a⟩ => (hVy k a).symm ▸ hy k
    obtain ⟨w, hw, hwu, hwv⟩ := exists_extension
      (hT (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
        (MorphismProperty.monomorphisms.infer_property _))
      (SSet.Subcomplex.lift U (range_le_fullSubcomplex _ hUT) :
        _ ⟶ (fullSubcomplex W.left T : SSet.{u}))
      (SSet.Subcomplex.lift V (range_le_fullSubcomplex _ hVT) :
        _ ⟶ (fullSubcomplex W.left T : SSet.{u}))
      hU hV ((cancel_mono ιT).1 hUV)
    let j : (fullSubcomplex W.left T : SSet.{u}) ⟶ M.left := SSet.Subcomplex.homOfLE hle
    refine ⟨mapOver.curry K'.hom M.hom (w ≫ j) ((Category.assoc _ _ _).trans hw), ?_, ?_⟩
    · refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
      refine (cancel_mono ι).1 ?_
      simp only [Category.assoc]
      exact ((reassoc_of% hwu) ιT).trans (SSet.Subcomplex.lift_ι _ _)
    · refine mapOver.hom_ext _ _ ?_
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
        whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev]
      refine (cancel_mono ι).1 ?_
      simp only [Category.assoc]
      exact ((reassoc_of% hwv) ιT).trans (SSet.Subcomplex.lift_ι _ _)
  have hy : ∀ k, y.left.app _ k ∈ T₁ ∪ T₂ := fun k =>
    (vertex_mem_fullSubcomplex_iff _).1
      ((lift (𝟙 _) (SSet.const z) ≫ mapOver.ev K.hom M.hom).app _ k).2
  rcases hor y hy with h | h
  · exact key T₁ Set.subset_union_left h₁ he₁ h
  · exact key T₂ Set.subset_union_right h₂ he₂ h

end InfinityCat.LeftLocalization

end
