import Canon.Lemmas.InfinityCat.UnionRestricts

/-!
# Locality of a left fibration exhausted by local parts

Let every diagram in a left fibration lie in a part that is local along a map of diagrams and
stable under extensions along it.  Then the left fibration is local along the map.

## Main results

* `InfinityCat.LeftLocalization.restricts_of_parts`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} {K K' W : Over S}

/-- **A left fibration is local when every diagram lies in a local part.** -/
theorem restricts_of_parts (g : K ⟶ K') [Mono g.left] (hW : SSet.leftFibrations W.hom)
    (h : ∀ y : K ⟶ W, ∃ T : Set (W.left _⦋0⦌), (∀ k, y.left.app _ k ∈ T) ∧
      Restricts g (Over.mk ((fullSubcomplex W.left T).ι ≫ W.hom)) ∧
      ∀ b : K' ⟶ W, (∀ k, (g.left ≫ b.left).app _ k ∈ T) → ∀ k', b.left.app _ k' ∈ T) :
    Restricts g W := by
  refine SSet.leftFibrations.rlp_monomorphisms_of_fibres
    (hW.leftFibrations_precomp g.left (Over.w g)) fun z n u hu => ?_
  let V : K.left ⊗ (Δ[n] : SSet.{u}) ⟶ W.left :=
    (K.left ◁ (SSet.const z : Δ[n] ⟶ _)) ≫ mapOver.ev K.hom W.hom
  let U : K'.left ⊗ (∂Δ[n] : SSet.{u}) ⟶ W.left := (K'.left ◁ u) ≫ mapOver.ev K'.hom W.hom
  have hV : V ≫ W.hom = fst _ _ ≫ K.hom := by
    simp only [V, Category.assoc]
    exact (congrArg (_ ≫ ·) (mapOver.ev_comp K.hom W.hom)).trans (whiskerLeft_fst_assoc _ _ _)
  have hU : U ≫ W.hom = fst _ _ ≫ K'.hom := by
    simp only [U, Category.assoc]
    exact (congrArg (_ ≫ ·) (mapOver.ev_comp K'.hom W.hom)).trans (whiskerLeft_fst_assoc _ _ _)
  have hUV : (g.left ▷ (∂Δ[n] : SSet.{u})) ≫ U =
      (K.left ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) ≫ V := by
    simp only [U, V]
    rw [← whisker_exchange_assoc, ← mapOver.whiskerLeft_precomp_ev g.left (Over.w g),
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
    refine congrArg (fun f => (K.left ◁ f) ≫ mapOver.ev K.hom W.hom) ?_
    rw [SSet.comp_const]
    exact hu
  let y : K ⟶ W := Over.homMk (lift (𝟙 _) (SSet.const z) ≫ mapOver.ev K.hom W.hom) (by
    rw [Category.assoc]
    exact ((congrArg (_ ≫ ·) (mapOver.ev_comp K.hom W.hom)).trans (lift_fst_assoc _ _ _)).trans
      (Category.id_comp _))
  have hVy : ∀ (k : K.left _⦋0⦌) (a : (Δ[n] : SSet.{u}) _⦋0⦌),
      V.app _ (k, a) = y.left.app _ k := fun k a => by
    have e : V = fst _ _ ≫ y.left := by
      simp only [V, y, Over.homMk_left, ← Category.assoc]
      refine congrArg (· ≫ mapOver.ev K.hom W.hom)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
      simp [SSet.comp_const]
    rw [← (lift_comp_app_vertex k a V).1, e, ← Category.assoc, lift_fst, Category.id_comp]
  obtain ⟨T, hy, hT, he⟩ := h y
  let ιT : (fullSubcomplex W.left T : SSet.{u}) ⟶ W.left := (fullSubcomplex W.left T).ι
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
  refine ⟨mapOver.curry K'.hom W.hom (w ≫ ιT) ((Category.assoc _ _ _).trans hw), ?_, ?_⟩
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev]
    exact ((reassoc_of% hwu) ιT).trans (SSet.Subcomplex.lift_ι _ _)
  · refine mapOver.hom_ext _ _ ?_
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
      whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev]
    exact ((reassoc_of% hwv) ιT).trans (SSet.Subcomplex.lift_ι _ _)

end InfinityCat.LeftLocalization

end
