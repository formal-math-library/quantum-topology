import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.KanExtension.ContractionNerve
import Canon.Lemmas.InfinityCat.KanExtension.LeftUnique
import Canon.Lemmas.InfinityCat.SectionKan.Supports

/-!
# Sections of a wide subcategory with supports

Let every arrow of `B` have a support in a wide subcategory `W`, and let `p` be a coCartesian
fibration.  A section on `W` whose supports become coCartesian along the arrows that they support is
the restriction of a section on `B`, its left Kan extension, and only of one, up to natural
equivalence over the base.  So algebras over partial maps are the same as those over total maps
that send inclusions to inert ones.

## Main results

* `InfinityCat.SectionKan.exists_extension_of_isSupport`: existence.
* `InfinityCat.SectionKan.areNaturallyEquivalentOver_of_isSupport`: uniqueness.
* `InfinityCat.SectionKan.SupportsBecomeCoCartesian.isCoCartesianEdge`: the arrows that the
  extension sends to coCartesian edges.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

noncomputable section

namespace InfinityCat.SectionKan

variable {B D : Type u} [Category.{0} B] [Category.{0} D] {W : MorphismProperty B}
  [W.IsMultiplicative] {X : SSet.{u}} {p : X ⟶ nerve D} {G : B ⥤ D}

/-- A section on `W` sends supports to edges that become coCartesian along the arrows they
support. -/
def SupportsBecomeCoCartesian (p : X ⟶ nerve D) (G : B ⥤ D)
    (s : nerve (WideSubcategory W) ⟶ X) : Prop :=
  ∀ ⦃r a : WideSubcategory W⦄ (ι : r ⟶ a) ⦃b : B⦄ (f : a.obj ⟶ b), IsSupport W ι.hom f →
    BecomesCoCartesian p (s.app _ (ComposableArrows.mk₁ ι)) (ComposableArrows.mk₁ (G.map f))

/-- The cone in the base at an object of time `1`. -/
abbrev baseCone (W : MorphismProperty B) [W.IsMultiplicative] (G : B ⥤ D) (b : B) :
    Join (KanExtension.Below.{0, u} (Stage.IsBottom (fun _ ↦ True) W) ((Stage.top _ W).obj b))
      (Fin 1) ⥤ D :=
  KanExtension.cone (Stage.IsBottom _ W) (ComposableArrows.mk₀ ((Stage.top _ W).obj b)) ⋙
    Stage.proj _ W ⋙ G

theorem baseCone_edge (b : B)
    (k : KanExtension.Below.{0, u} (Stage.IsBottom (fun _ ↦ True) W) ((Stage.top _ W).obj b)) :
    ComposableArrows.mk₁ ((baseCone W G b).map (Join.edge k (0 : Fin 1))) =
      ComposableArrows.mk₁ (G.map k.hom.1) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  exact congrArg G.map (Category.comp_id k.hom.1)

variable (W) in
/-- The wide subcategory, at time `0`. -/
def wideStart : WideSubcategory W ⥤ Stage.Bottom (fun _ ↦ True) W where
  obj a := ⟨⟨a.obj, 0, fun _ ↦ trivial⟩, rfl⟩
  map f := ObjectProperty.homMk ⟨f.hom, le_rfl, fun _ ↦ f.property⟩

variable (W) in
/-- The part at time `0` is the wide subcategory. -/
def bottomToWide : Stage.Bottom (fun _ ↦ True) W ⥤ WideSubcategory W where
  obj a := ⟨a.obj.obj⟩
  map {_ b} f := ⟨f.hom.1, f.hom.2.2 b.property⟩

/-- The edges of a contraction become coCartesian along the cone. -/
theorem SupportsBecomeCoCartesian.contraction {s : nerve (WideSubcategory W) ⟶ X}
    (hs : SupportsBecomeCoCartesian p G s) {b : B}
    {k k' : KanExtension.Below.{0, u} (Stage.IsBottom (fun _ ↦ True) W) ((Stage.top _ W).obj b)}
    (ε : k' ⟶ k) (hε : IsSupport W ε.left.hom.1 k.hom.1) :
    BecomesCoCartesian p
      ((nerveMap (CostructuredArrow.proj (Stage.bottom _ W) ((Stage.top _ W).obj b)) ≫
        nerveMap (bottomToWide W) ≫ s).app _ (ComposableArrows.mk₁ ε))
      (ComposableArrows.mk₁ ((baseCone W G b).map (Join.edge k (0 : Fin 1)))) := by
  rw [baseCone_edge]
  refine (congrArg (BecomesCoCartesian p · _) ?_).mp (hs ((bottomToWide W).map ε.left) k.hom.1 hε)
  exact congrArg (s.app _) (ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- An object of time `1`. -/
theorem exists_top_obj_eq {b : Stage (fun _ ↦ True) W} (hb : ¬ Stage.IsBottom _ W b) :
    ∃ c, (Stage.top (fun _ ↦ True) W).obj c = b :=
  ⟨b.obj, Stage.ext rfl (by
    have h : b.time ≠ 0 := hb
    change 1 = b.time
    omega)⟩

/-- A section on `W` whose supports become coCartesian extends to the stage, with coCartesian maps
from time `0` to time `1`. -/
theorem exists_stage_extension (hp : IsCoCartesianFibration p)
    (hW : ∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ (r : B) (ι : r ⟶ a), IsSupport W ι f)
    (s : nerve (WideSubcategory W) ⟶ X) (hsp : s ≫ p = nerveMap (wideSubcategoryInclusion W ⋙ G))
    (hs : SupportsBecomeCoCartesian p G s) :
    ∃ t : nerve (Stage (fun _ ↦ True) W) ⟶ X,
      nerveMap (Stage.bottom _ W) ≫ t = nerveMap (bottomToWide W) ≫ s ∧
      t ≫ p = nerveMap (Stage.proj _ W ⋙ G) ∧
      ∀ b, IsCoCartesianEdge p (t.app _ (ComposableArrows.mk₁ (identityBelow W b).hom)) := by
  have := hp.1
  let O : B → Prop := fun _ ↦ True
  choose r ε hε ht using fun b ↦ exists_contraction_of_isSupport (W := W) (b := b) fun f ↦ hW f
  obtain ⟨t, htR, htp, htc⟩ := KanExtension.exists_extension_single (Y := Stage.IsBottom O W)
    (q := p) (KanExtension.chainsIn fun c : (Stage O W)ᵒᵖ ↦ Stage.IsBottom O W c.unop)
    (fun x hx ↦ hx) (fun r x hx hxR ↦ absurd (hxR 0) hx)
    ((KanExtension.chainsInIso (Stage.IsBottom O W)).hom ≫ nerveMap (bottomToWide W) ≫ s)
    (nerveMap (Stage.proj O W ⋙ G)) (by rw [Category.assoc, Category.assoc, hsp]; rfl) fun b hb ↦ by
      obtain ⟨b, rfl⟩ := exists_top_obj_eq hb
      obtain ⟨F, hF, hFp, hFc, -⟩ := NerveCone.exists_isColimitOver_of_becomesCoCartesian hp (ε b)
        (ht b).some (baseCone W G b) (nerveMap (CostructuredArrow.proj (Stage.bottom O W)
          ((Stage.top O W).obj b)) ≫ nerveMap (bottomToWide W) ≫ s)
        (by rw [Category.assoc, Category.assoc, hsp]; rfl) fun k ↦ hs.contraction _ (hε b k)
      refine ⟨F, hFp, hFc, fun d x hx ↦ ?_⟩
      obtain ⟨y, rfl⟩ := NerveCone.exists_comp_inclLeft_eq
        (x : ComposableArrows (Join (KanExtension.Below (Stage.IsBottom O W) _) (Fin 1)) d.unop.len)
        fun i ↦ by
          rcases hxi : (x : ComposableArrows _ d.unop.len).obj i with c | j
          · exact ⟨c, rfl⟩
          · refine absurd ?_ hb
            obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
            have h := hx i
            change Stage.IsBottom O W ((KanExtension.cone _ _).obj
              ((x : ComposableArrows _ d.unop.len).obj i)) at h
            rw [hxi] at h
            exact h
      exact (congrArg (fun φ ↦ φ.app d y) hF).trans
        (congrArg (s.app d) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl))
  have hbot : nerveMap (Stage.bottom O W) ≫ t = nerveMap (bottomToWide W) ≫ s := by
    ext d x
    exact congrArg (fun φ ↦ φ.app d ⟨(nerveMap (Stage.bottom O W)).app d x,
      fun i ↦ ((x : ComposableArrows (Stage.Bottom O W) _).obj i).property⟩) htR
  refine ⟨t, hbot, htp, fun b ↦ ?_⟩
  have h := (htc ((Stage.top O W).obj b) (show (1 : Fin 2) ≠ 0 by decide)
    ).isCoCartesianEdge_of_contraction hp (ε b) (ht b).some (γ := baseCone W G b)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) htp)) fun k ↦ by
        refine (congrArg (BecomesCoCartesian p · _) ?_).mp (hs.contraction _ (hε b k))
        rw [← hbot]
        exact congrArg (t.app _) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  refine (congrArg (fun z ↦ IsCoCartesianEdge p (t.app _ z)) ?_).mp h
  refine ComposableArrows.ext₁ rfl rfl (Stage.hom_ext ?_)
  change 𝟙 b ≫ 𝟙 b = 𝟙 b ≫ 𝟙 b ≫ 𝟙 b
  simp only [Category.comp_id]

/-- **Sections of a wide subcategory with supports extend.**  If every arrow has a support in `W`,
a section on `W` whose supports become coCartesian is the restriction of a section, up to natural
equivalence over the base. -/
theorem exists_extension_of_isSupport (hp : IsCoCartesianFibration p)
    (hW : ∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ (r : B) (ι : r ⟶ a), IsSupport W ι f)
    (s : nerve (WideSubcategory W) ⟶ X) (hsp : s ≫ p = nerveMap (wideSubcategoryInclusion W ⋙ G))
    (hs : SupportsBecomeCoCartesian p G s) :
    ∃ F : nerve B ⟶ X, F ≫ p = nerveMap G ∧
      AreNaturallyEquivalentOver p s (nerveMap (wideSubcategoryInclusion W) ≫ F) := by
  have := hp.1
  have := quasicategory_of_innerFibration p
  obtain ⟨t, hts, htp, htc⟩ := exists_stage_extension hp hW s hsp hs
  let S : WideSubcategory W ⥤ Stage (fun _ ↦ True) W := wideStart W ⋙ Stage.bottom _ W
  let H : nerve (WideSubcategory W) ⊗ Δ[1] ⟶ X :=
    nerveMap S ▷ Δ[1] ≫ HigherCat.nerveHomotopyMap (Stage.toTop _ W) ≫ t
  have hS : nerveMap S ≫ t = s := by
    have e : nerveMap S ≫ t = nerveMap (wideStart W) ≫ nerveMap (Stage.bottom _ W) ≫ t := rfl
    rw [e, hts]
    rfl
  have hHp : H ≫ p = fst _ _ ≫ s ≫ p := by
    have e : nerveMap (Stage.proj (fun _ : B ↦ True) W ⋙ G) =
      nerveMap (Stage.proj _ W) ≫ nerveMap G := rfl
    rw [← hS]
    simp only [H, Category.assoc, htp, e]
    rw [← Category.assoc (HigherCat.nerveHomotopyMap _), Stage.toTop_comp_proj, Category.assoc,
      whiskerRight_fst_assoc]
  refine ⟨nerveMap (Stage.top _ W) ≫ t, by rw [Category.assoc, htp]; rfl,
    areNaturallyEquivalentOver_of_transformation H ?_ ?_ hHp fun v ↦
      (isInvertibleEdge_iff_edge _).2 (NerveCone.isInvertibleEdge_of_vertical hp hHp v ?_)⟩
  · rw [SSet.ι₀_comp_assoc, ← Category.assoc ι₀, HigherCat.nerveHomotopyMap_ι₀]
    exact hS
  · rw [SSet.ι₁_comp_assoc, ← Category.assoc ι₁, HigherCat.nerveHomotopyMap_ι₁]
    rfl
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective v
    refine (congrArg (IsCoCartesianEdge p) ?_).mp (htc a.obj)
    refine Eq.trans ?_ (NerveCone.component_whiskerRight (nerveMap S) _
      (ComposableArrows.ext₀ rfl : _ = nerveEquiv.symm (S.obj a))).symm
    refine Eq.trans (congrArg (t.app _) ?_) ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _)))
    refine ComposableArrows.ext₁ rfl rfl ?_
    change (Stage.toTop _ W).app (S.obj a) = 𝟙 _ ≫
      (HigherCat.natTransCylinder (Stage.toTop _ W)).map (X := ((0 : Fin 2), S.obj a))
        (Y := ((1 : Fin 2), S.obj a)) (homOfLE (Fin.zero_le _), 𝟙 _) ≫ 𝟙 _
    simp [HigherCat.natTransCylinder]

/-- A section on `B` whose supports become coCartesian is a left Kan extension. -/
theorem isColimitOver_of_supportsBecomeCoCartesian (hp : IsCoCartesianFibration p)
    (hW : ∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ (r : B) (ι : r ⟶ a), IsSupport W ι f) {F : nerve B ⟶ X}
    (hFp : F ≫ p = nerveMap G)
    (hF : SupportsBecomeCoCartesian p G (nerveMap (wideSubcategoryInclusion W) ≫ F))
    (b : Stage (fun _ ↦ True) W) (hb : ¬ Stage.IsBottom _ W b) :
    NerveCone.IsColimitOver p (nerveMap (KanExtension.cone (Stage.IsBottom _ W)
      (ComposableArrows.mk₀ b)) ≫ nerveMap (Stage.proj _ W) ≫ F) := by
  have := hp.1
  obtain ⟨b, rfl⟩ := exists_top_obj_eq hb
  obtain ⟨r, ε, hε, ⟨ht⟩⟩ := exists_contraction_of_isSupport (W := W) (b := b) fun f ↦ hW f
  refine NerveCone.isColimitOver_of_becomesCoCartesian hp ε ht (γ := baseCone W G b) ?_
    (fun k ↦ ?_) ?_
  · exact congrArg (fun φ ↦ nerveMap (KanExtension.cone (Stage.IsBottom _ W)
      (ComposableArrows.mk₀ ((Stage.top _ W).obj b))) ≫ nerveMap (Stage.proj _ W) ≫ φ) hFp
  · refine (congrArg (BecomesCoCartesian p · _) ?_).mp (hF.contraction _ (hε k))
    exact congrArg (F.app _) (CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)
  · refine (congrArg (IsCoCartesianEdge p) ?_).mpr (isCoCartesianEdge_of_invStruct p
      (e := X.σ 0 (F.app _ (nerveEquiv.symm b))) ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩)
    refine (congrArg (F.app _) ?_).trans (σ_naturality_apply F 0 _)
    refine Eq.trans ?_ (nerve.σ₀_mk₀_eq b).symm
    refine ComposableArrows.ext₁ rfl rfl ?_
    change 𝟙 b ≫ 𝟙 b = 𝟙 b ≫ 𝟙 b ≫ 𝟙 b
    simp only [Category.comp_id]

/-- **Sections are determined by their restrictions to a wide subcategory with supports**, up to
natural equivalence over the base. -/
theorem areNaturallyEquivalentOver_of_isSupport (hp : IsCoCartesianFibration p)
    (hW : ∀ ⦃a b : B⦄ (f : a ⟶ b), ∃ (r : B) (ι : r ⟶ a), IsSupport W ι f) {F F' : nerve B ⟶ X}
    (hFp : F ≫ p = nerveMap G) (hF'p : F' ≫ p = nerveMap G)
    (hF : SupportsBecomeCoCartesian p G (nerveMap (wideSubcategoryInclusion W) ≫ F))
    (h : AreNaturallyEquivalentOver p (nerveMap (wideSubcategoryInclusion W) ≫ F)
      (nerveMap (wideSubcategoryInclusion W) ≫ F')) :
    AreNaturallyEquivalentOver p F F' := by
  have := hp.1
  have hF' : SupportsBecomeCoCartesian p G (nerveMap (wideSubcategoryInclusion W) ≫ F') :=
    fun r a ι b f hι ↦ .of_areNaturallyEquivalentOver hp
      (CatTransfer.areNaturallyEquivalentOver_symm hp h) (hF ι f hι)
  have key := KanExtension.areNaturallyEquivalentOver_of_isColimitOver hp
    (Y := Stage.IsBottom _ W) (F := nerveMap (Stage.proj _ W) ≫ F)
    (F' := nerveMap (Stage.proj _ W) ≫ F') (by rw [Category.assoc, Category.assoc, hFp, hF'p])
    (isColimitOver_of_supportsBecomeCoCartesian hp hW hFp hF)
    (isColimitOver_of_supportsBecomeCoCartesian hp hW hF'p hF')
    (CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (bottomToWide W)) h)
  exact CatTransfer.areNaturallyEquivalentOver_comp_left (nerveMap (Stage.top _ W)) key

/-- An arrow goes to a coCartesian edge if its composite with a support does. -/
theorem SupportsBecomeCoCartesian.isCoCartesianEdge (hp : IsCoCartesianFibration p)
    {F : nerve B ⟶ X} (hFp : F ≫ p = nerveMap G)
    (hF : SupportsBecomeCoCartesian p G (nerveMap (wideSubcategoryInclusion W) ≫ F)) {r a b : B}
    {ι : r ⟶ a} {f : a ⟶ b} (hι : IsSupport W ι f)
    (h : IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ (ι ≫ f)))) :
    IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ f)) := by
  let t : X _⦋2⦌ := F.app _ (ComposableArrows.mk₂ ι f)
  have h₂ : X.δ 2 t = F.app (op ⦋1⦌) (ComposableArrows.mk₁ ι) :=
    (δ_naturality_apply F 2 _).symm.trans (congrArg (F.app _) (nerve.δ₂_mk₂_eq ι f))
  have h₁ : X.δ 1 t = F.app (op ⦋1⦌) (ComposableArrows.mk₁ (ι ≫ f)) :=
    (δ_naturality_apply F 1 _).symm.trans (congrArg (F.app _) (nerve.δ₁_mk₂_eq ι f))
  have h₀ : X.δ 0 t = F.app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    (δ_naturality_apply F 0 _).symm.trans (congrArg (F.app _) (nerve.δ₀_mk₂_eq ι f))
  rw [← h₀]
  refine BecomesCoCartesian.second_of_triangle hp t ?_ (h₁ ▸ h)
  have key := hF (r := ⟨r⟩) (a := ⟨a⟩) ⟨ι, hι.mem⟩ f hι
  refine (congrArg₂ (BecomesCoCartesian p) ?_ ?_).mp key
  · rw [h₂]
    exact congrArg (F.app _) (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  · have hG : (nerveMap G).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (G.map f) :=
      ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
    rw [h₀]
    exact hG.symm.trans (congrArg (fun φ : nerve B ⟶ nerve D ↦ φ.app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)) hFp).symm

/-- Supports become coCartesian for equivalent sections. -/
theorem SupportsBecomeCoCartesian.of_areNaturallyEquivalentOver (hp : IsCoCartesianFibration p)
    {s s' : nerve (WideSubcategory W) ⟶ X} (hs : SupportsBecomeCoCartesian p G s)
    (h : AreNaturallyEquivalentOver p s s') : SupportsBecomeCoCartesian p G s' :=
  fun _ _ ι _ f hι ↦ .of_areNaturallyEquivalentOver hp
    (CatTransfer.areNaturallyEquivalentOver_symm hp h) (hs ι f hι)

end InfinityCat.SectionKan
