/-
The action of the endomorphisms of the source of the counit through a splitting of the unit.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.InductionFromAdjunction

/-!
# The action through a splitting

Let `F` and `R` be objects of a bicategory in which every morphism has adjoints, the
endomorphisms of `F` being read in `Φ`, and let the identity of `R` be the coproduct of
`Pᵢ ≫ Qᵢ`, with `Qᵢ ≫ Pᵢ` the identity and `Qᵢ ≫ Pⱼ` zero. A morphism from `F` to `R` is then
read as the family of its composites with the `Pᵢ`. If the transpose of `a ≫ h` is the composite
of a transpose of `a` with `W h`, and `Qⱼ ≫ W h` is the transpose of `h` followed by `uⱼ`, then
`a` acts as the action of its family on the transpose of `h`.

* `HigherFusion.isIso_of_isColimit_cofan`: a coproduct with one nonzero term.
* `HigherFusion.exists_splitting_action`: the action.
-/

universe w₁ w v u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace HigherFusion

/-- The inclusion of the only nonzero term of a coproduct is invertible. -/
theorem isIso_of_isColimit_cofan {D : Type u} [Category.{v} D] [HasZeroMorphisms D]
    {ι : Type w} {f : ι → D} {P : D} (g : ∀ j, f j ⟶ P) (h : IsColimit (Cofan.mk P g)) (i : ι)
    (hz : ∀ j, j ≠ i → IsZero (f j)) : IsIso (g i) := by
  classical
  let t := Cofan.mk (f i) fun j => if h : j = i then eqToHom (congrArg f h) else 0
  have e : g i ≫ h.desc t = 𝟙 _ := (h.fac t ⟨i⟩).trans (by simp [t])
  refine ⟨h.desc t, e, h.hom_ext fun ⟨j⟩ => ?_⟩
  rcases eq_or_ne j i with rfl | hj
  · exact (reassoc_of% e) (g j) |>.trans (Category.comp_id _).symm
  · exact (hz j hj).eq_of_src _ _

/-- Cofans that differ by isomorphisms are colimits together. -/
def isColimitOfCofanIso {D : Type u} [Category.{v} D] {ι : Type w} {f f' : ι → D} {P P' : D}
    (g : ∀ j, f j ⟶ P) (g' : ∀ j, f' j ⟶ P') (h : IsColimit (Cofan.mk P g))
    (e : ∀ j, f' j ≅ f j) (p : P ≅ P') (w : ∀ j, g' j = (e j).hom ≫ g j ≫ p.hom) :
    IsColimit (Cofan.mk P' g') :=
  Cofan.IsColimit.mk _ (fun s => p.inv ≫ h.desc (Cofan.mk _ fun j => (e j).inv ≫ s.inj j))
    (fun s j => by
      have := h.fac (Cofan.mk _ fun j => (e j).inv ≫ s.inj j) ⟨j⟩
      simp only [Cofan.mk_pt, Cofan.mk_ι_app] at this
      simp [w, this])
    (fun s m hm => by
      rw [← cancel_epi p.hom, Iso.hom_inv_id_assoc]
      refine h.hom_ext fun ⟨j⟩ => ?_
      have := h.fac (Cofan.mk _ fun j => (e j).inv ≫ s.inj j) ⟨j⟩
      simp only [Cofan.mk_pt, Cofan.mk_ι_app] at this
      have hj := hm j
      simp only [cofan_mk_inj, w, Category.assoc] at hj
      simp [this, ← hj])

section Bicategory

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {F R : M}
  {ι : Type w} (P : ι → (R ⟶ F)) (Q : ι → (F ⟶ R)) (c : ∀ i, P i ≫ Q i ⟶ 𝟙 R)

/-- The counit of a splitting at a morphism into its middle. -/
def splitCounit (i : ι) : (Bicategory.postcomposing F R F).obj (P i) ⋙
    (Bicategory.postcomposing F F R).obj (Q i) ⟶ 𝟭 (F ⟶ R) :=
  (Bicategory.associatorNatIsoLeft F (P i) (Q i)).hom ≫
    (Bicategory.postcomposing F R R).map (c i) ≫ (Bicategory.rightUnitorNatIso F R).hom

variable (hc : IsColimit (Cofan.mk (𝟙 R) c))
  (hadj : ∀ {a b : M} (x : a ⟶ b), ∃ l r : b ⟶ a,
    Nonempty (Bicategory.Adjunction l x) ∧ Nonempty (Bicategory.Adjunction x r))

include hc hadj

/-- At every morphism the splitting gives a coproduct. -/
theorem nonempty_isColimit_splitCounit (k : F ⟶ R) :
    Nonempty (IsColimit (Cofan.mk k (fun i => (splitCounit P Q c i).app k) :
      Cofan fun i => (k ≫ P i) ≫ Q i)) := by
  obtain ⟨l, -, ⟨a⟩, -⟩ := hadj k
  have := (precompAdjunction a R).isLeftAdjoint
  exact ⟨isColimitOfCofanIso _ _ (isColimitCofanMkObjOfIsColimit (Bicategory.precomp R k) _ c hc)
    (fun i => Bicategory.associator k (P i) (Q i)) (Bicategory.rightUnitor k) fun i => rfl⟩

variable [Fintype ι] {Φ : Type u} [Category.{v} Φ] [Preadditive Φ] [MonoidalCategory Φ]
  [MonoidalPreadditive Φ] [HasFiniteBiproducts Φ] (E : (F ⟶ F) ⥤ Φ) [E.IsEquivalence]
  (hE : ∀ y, Nonempty ((Bicategory.postcomposing F F F).obj y ⋙ E ≅ E ⋙ tensorLeft (E.obj y)))
  (δ : ∀ i, Q i ≫ P i ≅ 𝟙 F) (hz : ∀ i j, i ≠ j → IsZero (E.obj (Q i ≫ P j)))

include hE δ hz

/-- **The action through a splitting.** -/
theorem exists_splitting_action {Kp : Type u₂} [Category.{v₂} Kp] {Kq : Type u₃} [Category.{v₃} Kq]
    (S : Kp ⥤ (F ⟶ R)) [S.IsEquivalence] (T : Kq ⥤ (F ⟶ F)) (W : Kq → (R ⟶ F))
    (post : Kq → Kp ⥤ Kq)
    (hT : ∀ h, Nonempty (post h ⋙ T ≅ S ⋙ (Bicategory.postcomposing F R F).obj (W h)))
    (u : ι → (F ⟶ F)) (hu : ∀ h j, Nonempty (Q j ≫ W h ≅ T.obj h ≫ u j)) :
    ∃ Te : Kp ⥤ (ι → Φ), Te.Full ∧ Te.Faithful ∧
      (∀ (i : ι) (x : Φ), ∃ a, Nonempty ((Te.obj a) i ≅ x) ∧
        ∀ j, j ≠ i → IsZero ((Te.obj a) j)) ∧
      ∀ h, Nonempty (post h ⋙ T ⋙ E ≅
        Te ⋙ (actionSum fun j => E.obj (u j)).obj (E.obj (T.obj h))) := by
  let L (i : ι) := (Bicategory.postcomposing F R F).obj (P i)
  let Rg (i : ι) := (Bicategory.postcomposing F F R).obj (Q i)
  let cc (k : F ⟶ R) := (nonempty_isColimit_splitCounit P Q c hc hadj k).some
  -- composites through two different terms are zero
  have hzero : ∀ i j, i ≠ j → ∀ x : F ⟶ F, IsZero (E.obj ((x ≫ Q i) ≫ P j)) := fun i j hij x => by
    refine IsZero.of_iso ?_ (E.mapIso (Bicategory.associator x (Q i) (P j)) ≪≫
      (hE (Q i ≫ P j)).some.app x)
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (E.obj (Q i ≫ P j) ⊗ E.obj x) = 0
    rw [← id_whiskerRight, (hz i j hij).eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.zero_whiskerRight]
  -- the counit becomes invertible at its own term
  have hiso : ∀ i k, IsIso ((L i).map ((splitCounit P Q c i).app k)) := fun i k => by
    obtain ⟨-, r, -, ⟨a⟩⟩ := hadj (P i)
    have : (L i).IsLeftAdjoint := (postcompAdjunction a F).isLeftAdjoint
    have : IsIso (E.map ((L i).map ((splitCounit P Q c i).app k))) :=
      isIso_of_isColimit_cofan (fun j => E.map ((L i).map ((splitCounit P Q c j).app k)))
        (isColimitCofanMkObjOfIsColimit (L i ⋙ E) _ _ (cc k)) i
        fun j hj => hzero j i hj _
    exact isIso_of_fully_faithful E _
  let δ' (i : ι) : Rg i ⋙ L i ≅ 𝟭 (F ⟶ F) :=
    Bicategory.associatorNatIsoLeft F (Q i) (P i) ≪≫
      (Bicategory.postcomposing F F F).mapIso (δ i) ≪≫ Bicategory.rightUnitorNatIso F F
  let Te : Kp ⥤ (ι → Φ) := S ⋙ Functor.pi' fun i => L i ⋙ E
  have hfull : (Functor.pi' fun i => L i ⋙ E : (F ⟶ R) ⥤ (ι → Φ)).Full :=
    ⟨fun {k k'} ψ => by
      let χ (i : ι) : (L i).obj k ⟶ (L i).obj k' := E.preimage (ψ i)
      let φ (i : ι) : (L i).obj k ⟶ (L i).obj k' :=
        (δ' i).inv.app ((L i).obj k) ≫ (L i).map ((splitCounit P Q c i).app k) ≫ χ i ≫
          @inv _ _ _ _ ((L i).map ((splitCounit P Q c i).app k')) (hiso i k') ≫
            (δ' i).hom.app ((L i).obj k')
      refine ⟨(cc k).desc (Cofan.mk k' fun i =>
        (Rg i).map (φ i) ≫ (splitCounit P Q c i).app k'), funext fun i => ?_⟩
      have h₁ := congrArg (L i).map ((cc k).fac (Cofan.mk k' fun i =>
        (Rg i).map (φ i) ≫ (splitCounit P Q c i).app k') ⟨i⟩)
      have h₂ := (δ' i).hom.naturality (φ i)
      simp only [Functor.map_comp, Cofan.mk_ι_app, Functor.comp_map, Functor.id_map] at h₁ h₂
      rw [← cancel_mono ((δ' i).inv.app _), Category.assoc, Category.assoc,
        Iso.hom_inv_id_app, Category.comp_id] at h₂
      have := hiso i k
      have := hiso i k'
      change E.map ((L i).map _) = ψ i
      rw [← E.map_preimage (ψ i)]
      refine congrArg E.map ((cancel_epi ((L i).map ((splitCounit P Q c i).app k))).1 ?_)
      refine h₁.trans (((L i).map_comp _ _).trans ((congrArg (· ≫ _) h₂).trans ?_))
      simp [φ, χ]
      exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
        (IsIso.inv_hom_id _))).trans (Category.comp_id _))⟩
  have hfaith : (Functor.pi' fun i => L i ⋙ E : (F ⟶ R) ⥤ (ι → Φ)).Faithful :=
    ⟨fun {k k' f g} e => (cc k).hom_ext fun ⟨i⟩ => by
      have n₁ := (splitCounit P Q c i).naturality f
      have n₂ := (splitCounit P Q c i).naturality g
      exact n₁.symm.trans ((congrArg (fun t => (Rg i).map t ≫ _)
        (E.map_injective (congrFun e i))).trans n₂)⟩
  refine ⟨Te, inferInstance, inferInstance, fun i x =>
    ⟨S.objPreimage ((Rg i).obj (E.objPreimage x)),
    ⟨(L i ⋙ E).mapIso (S.objObjPreimageIso _) ≪≫ E.mapIso ((δ' i).app _) ≪≫
      E.objObjPreimageIso x⟩,
    fun j hj => (hzero i j (Ne.symm hj) (E.objPreimage x)).of_iso
      ((L j ⋙ E).mapIso (S.objObjPreimageIso _))⟩, fun h => ?_⟩
  let post' : (F ⟶ R) ⥤ (F ⟶ F) := (Bicategory.postcomposing F R F).obj (W h)
  obtain ⟨-, r, -, ⟨a⟩⟩ := hadj (W h)
  have : post'.IsLeftAdjoint := (postcompAdjunction a F).isLeftAdjoint
  let N (j : ι) : Rg j ⋙ post' ⋙ E ≅
      E ⋙ tensorLeft (E.obj (T.obj h)) ⋙ tensorLeft (E.obj (u j)) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Bicategory.associatorNatIsoLeft F (Q j) (W h) ≪≫
        (Bicategory.postcomposing F F F).mapIso (hu h j).some) E ≪≫
      (hE _).some ≪≫ Functor.isoWhiskerLeft E
        ((tensoringLeft Φ).mapIso ((hE (u j)).some.app (T.obj h)) ≪≫ tensorLeftTensor _ _)
  let g (k : F ⟶ R) (j : ι) : E.obj (u j) ⊗ (E.obj (T.obj h) ⊗ E.obj ((L j).obj k)) ⟶
      (post' ⋙ E).obj k :=
    (N j).inv.app ((L j).obj k) ≫ (post' ⋙ E).map ((splitCounit P Q c j).app k)
  have hg : ∀ k, IsIso (biproduct.desc (g k)) := fun k => by
    let hcol := isColimitOfCofanIso _ (g k) (isColimitCofanMkObjOfIsColimit (post' ⋙ E) _ _ (cc k))
      (fun j => ((N j).app ((L j).obj k)).symm) (Iso.refl _)
      (fun j => congrArg (_ ≫ ·) (Category.comp_id _).symm)
    have : biproduct.desc (g k) =
        ((biproduct.isColimit _).coconePointUniqueUpToIso hcol).hom := by
      refine biproduct.hom_ext' _ _ fun j => (biproduct.ι_desc _ _).trans ?_
      exact ((biproduct.isColimit _).comp_coconePointUniqueUpToIso_hom hcol ⟨j⟩).symm
    rw [this]
    exact Iso.isIso_hom _
  let J : Functor.pi' (fun i => L i ⋙ E) ⋙
      (actionSum fun j => E.obj (u j)).obj (E.obj (T.obj h)) ≅ post' ⋙ E :=
    NatIso.ofComponents (fun k => @asIso _ _ _ _ (biproduct.desc (g k)) (hg k)) fun {k k'} f => by
      refine biproduct.hom_ext' _ _ fun j => ?_
      have n₁ := (N j).inv.naturality ((L j).map f)
      have n₂ := congrArg (post' ⋙ E).map ((splitCounit P Q c j).naturality f)
      simp only [Functor.map_comp] at n₂
      change biproduct.ι (fun j => E.obj (u j) ⊗ (E.obj (T.obj h) ⊗ E.obj ((L j).obj k))) j ≫
          biproduct.map (fun j => E.obj (u j) ◁ E.obj (T.obj h) ◁ E.map ((L j).map f)) ≫
            biproduct.desc (g k') =
        biproduct.ι (fun j => E.obj (u j) ⊗ (E.obj (T.obj h) ⊗ E.obj ((L j).obj k))) j ≫
          biproduct.desc (g k) ≫ (post' ⋙ E).map f
      rw [biproduct.ι_map_assoc, biproduct.ι_desc, biproduct.ι_desc_assoc, Category.assoc]
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) n₁)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) n₂))
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (hT h).some E ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S J.symm ≪≫
      (Functor.associator _ _ _).symm⟩

end Bicategory

end HigherFusion
