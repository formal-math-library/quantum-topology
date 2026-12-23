import Canon.Lemmas.LanglandsTheory.ChainMoves.Basic
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.LanglandsTheory.Spherical.SectionMaps

/-!
# Images of sections along morphisms of chains

A morphism of chains takes a section at a node that restricts to the lift of a node of the target
to a section at that node, functorially, and moves to moves.  A morphism is fixed by the image of
one section at a cut, and one over an isomorphism of algebras that matches the labels has all
sections at nodes equal to lifts as images.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.LoopFamilies.imageSection`: the image.

## Main results

* `LanglandsTheory.LoopFamilies.imageSection_comp`, `LanglandsTheory.LoopFamilies.isMove_image`.
* `LanglandsTheory.LoopFamilies.isIso_imageMap`: the map of discs to a lift.
* `LanglandsTheory.LoopFamilies.exists_imageSection_eq`: sections that are images.
* `LanglandsTheory.LoopFamilies.chainHom_eq_of_imageSection`: morphisms agreeing on a section.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory.ChainMoves
open scoped MonObj

namespace LanglandsTheory.LoopFamilies

section General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B C : ChainPoint.{u, w} X G}
  (f : ChainPoint.Hom A B) {n : ChainNode A.operation} {m : ChainNode B.operation}

/-- The disc of a node of the target in that of a node restricting to its lift. -/
abbrev imageHom (h : n ≤ m.lift f.operation) : n.disc A.points ⟶ m.disc B.points :=
  ChainNode.discHom A.disjoint h ≫ ChainPoint.liftDiscHom f.operation f.map f.points_eq m

/-- The map of test schemes of `imageHom`. -/
abbrev imageMap (h : n ≤ m.lift f.operation) : Disc B m ⟶ Disc A n :=
  functionsTestHom X (imageHom f h)

/-- Its map of algebras is that of the morphism. -/
theorem imageHom_map (h : n ≤ m.lift f.operation) : (imageHom f h).map = f.map :=
  Category.id_comp _

/-- It is the composite. -/
theorem imageMap_eq (h : n ≤ m.lift f.operation) :
    functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq m) ≫ discMap h =
      imageMap f h :=
  ChainPoint.functionsTestHom_comp _ _ _ rfl

/-- The map of bundles over it. -/
abbrev imageOver (h : n ≤ m.lift f.operation) :
    SchemeTorsor.MapOver (imageMap f h) (B.torsor m) (A.torsor n) :=
  (f.torsor m).compOver (A.restrict h) (imageMap_eq f h)

/-- The image of a section. -/
def imageSection (h : n ≤ m.lift f.operation) (s : Disc A n ⟶ (A.torsor n).tot)
    (hs : s ≫ (A.torsor n).proj = 𝟙 _) : Disc B m ⟶ (B.torsor m).tot :=
  (imageOver f h).isPullback.lift (imageMap f h ≫ s) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, hs]; exact Category.comp_id _)

variable {h : n ≤ m.lift f.operation} {s : Disc A n ⟶ (A.torsor n).tot}
  {hs : s ≫ (A.torsor n).proj = 𝟙 _}

/-- It is a section. -/
theorem imageSection_proj : imageSection f h s hs ≫ (B.torsor m).proj = 𝟙 _ :=
  (imageOver f h).isPullback.lift_snd _ _ _

/-- It goes to the section. -/
theorem imageSection_hom :
    imageSection f h s hs ≫ (f.torsor m).hom ≫ (A.restrict h).hom = imageMap f h ≫ s :=
  (imageOver f h).isPullback.lift_fst _ _ _

/-- It is the only one. -/
theorem eq_imageSection {σ : Disc B m ⟶ (B.torsor m).tot} (hσ : σ ≫ (B.torsor m).proj = 𝟙 _)
    (e : σ ≫ (f.torsor m).hom ≫ (A.restrict h).hom = imageMap f h ≫ s) :
    σ = imageSection f h s hs :=
  (imageOver f h).isPullback.hom_ext (e.trans (imageSection_hom f).symm)
    (hσ.trans (imageSection_proj f).symm)

/-- Images restrict to images. -/
theorem sectionAt_imageSection {N : ChainNode A.operation} {M : ChainNode B.operation}
    (hN : N ≤ M.lift f.operation) (hn : n ≤ N) (hm : m ≤ M) :
    sectionAt hm (imageSection f h s hs) (imageSection_proj f) =
      imageSection f hN (sectionAt hn s hs) (sectionAt_proj hn s hs) := by
  refine eq_imageSection f (sectionAt_proj _ _ _) ?_
  apply (A.restrict hn).isPullback.hom_ext
  · rw [Category.assoc, Category.assoc, A.restrict_trans, ← A.restrict_trans h
      (ChainNode.lift_monotone f.operation hm), ← Category.assoc (f.torsor M).hom,
      ← f.naturality hm, Category.assoc, ← Category.assoc, sectionAt_restrict, Category.assoc,
      imageSection_hom, Category.assoc, sectionAt_restrict, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ s) ((ChainPoint.functionsTestHom_comp _ _
      (imageHom f h ≫ ChainNode.discHom B.disjoint hm) rfl).trans
      (ChainPoint.functionsTestHom_comp _ _ _
        (show 𝟙 _ ≫ (imageHom f hN).map = (imageHom f h).map ≫ 𝟙 _ by
          rw [imageHom_map, imageHom_map, Category.id_comp, Category.comp_id])).symm)
  · rw [Category.assoc (imageMap f hN), sectionAt_proj, Category.comp_id, Category.assoc]
    exact (congrArg (sectionAt hm _ _ ≫ ·) (imageOver f hN).isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (sectionAt_proj _ _ _)).trans
        (Category.id_comp _)))

/-- **The image of an image is the image along the composite.** -/
theorem imageSection_comp (g : ChainPoint.Hom B C) {l : ChainNode C.operation}
    (h' : m ≤ l.lift g.operation) (h'' : n ≤ l.lift (ChainPoint.Hom.comp f g).operation) :
    imageSection g h' (imageSection f h s hs) (imageSection_proj f) =
      imageSection (ChainPoint.Hom.comp f g) h'' s hs := by
  refine eq_imageSection _ (imageSection_proj g) ?_
  have hl := (ChainNode.lift_comp_le f.operation g.operation l).1
  have h₂ : n ≤ ChainNode.lift (f.operation ≫ g.operation) l := h''
  show _ ≫ (((g.torsor l).hom ≫ (f.torsor _).hom) ≫ (A.restrict hl).hom) ≫
    (A.restrict h₂).hom = _
  have e : (f.torsor (l.lift g.operation)).hom ≫ (A.restrict hl).hom ≫ (A.restrict h₂).hom =
      (B.restrict h').hom ≫ (f.torsor m).hom ≫ (A.restrict h).hom := by
    rw [← Category.assoc (B.restrict h').hom, f.naturality h', Category.assoc]
    exact congrArg (_ ≫ ·) ((A.restrict_trans _ _).trans (A.restrict_trans _ _).symm)
  rw [Category.assoc, Category.assoc, e, ← Category.assoc, ← Category.assoc,
    Category.assoc (imageSection g h' _ _), imageSection_hom, Category.assoc,
    imageSection_hom, ← Category.assoc]
  exact congrArg (· ≫ s) (ChainPoint.functionsTestHom_comp _ _ _
    (show (imageHom f h).map ≫ (imageHom g h').map = (imageHom (f.comp g) h'').map by
      rw [imageHom_map, imageHom_map, imageHom_map]; rfl))

/-- **Moves go to moves.** -/
theorem isMove_image {n₀ n₁ N : ChainNode A.operation} {hn₀ : n₀ ≤ N} {hn₁ : n₁ ≤ N}
    {m₀ m₁ M : ChainNode B.operation} {hm₀ : m₀ ≤ M} {hm₁ : m₁ ≤ M}
    (h₀ : n₀ ≤ m₀.lift f.operation) (h₁ : n₁ ≤ m₁.lift f.operation) (hN : N ≤ M.lift f.operation)
    {s : Disc A n₀ ⟶ (A.torsor n₀).tot} {hs : s ≫ (A.torsor n₀).proj = 𝟙 _}
    {t : Disc A n₁ ⟶ (A.torsor n₁).tot} {ht : t ≫ (A.torsor n₁).proj = 𝟙 _}
    {b : Disc A N ⟶ G} (hb : IsMove hn₀ hn₁ hs ht b) :
    IsMove hm₀ hm₁ (imageSection_proj f (h := h₀) (hs := hs))
      (imageSection_proj f (h := h₁) (hs := ht)) (imageMap f hN ≫ b) := by
  rw [IsMove] at hb ⊢
  rw [sectionAt_imageSection f hN hn₀ hm₀, sectionAt_imageSection f hN hn₁ hm₁]
  refine eq_imageSection f (act_proj_eq_id M (imageSection_proj f) _) ?_
  rw [Category.assoc]
  refine ((congrArg (_ ≫ ·) (imageOver f hN).act_hom).trans ?_)
  rw [comp_lift_assoc, lift_fst_assoc, lift_snd]
  show lift (_ ≫ (f.torsor M).hom ≫ (A.restrict hN).hom) _ ≫ _ = _
  rw [imageSection_hom, ← comp_lift_assoc, hb]

/-- The map of discs of a node of the target and its lift is invertible along a morphism over an
isomorphism of algebras. -/
theorem isIso_imageMap [IsIso f.map] (hn : m.lift f.operation = n) : IsIso (imageMap f hn.ge) := by
  subst hn
  let d : m.disc B.points ⟶ (m.lift f.operation).disc A.points :=
    { map := inv f.map
      exists_eq := fun q hq => by
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
        refine ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩, ?_⟩
        rw [f.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
          PuncturedDiscData.testHom_id, Category.id_comp]
      mem_punctured := fun p hp => by
        obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
        refine Or.inl ((ChainNode.mem_pointsAt _).2 ⟨_, ⟨i, hi, rfl⟩, ?_⟩)
        rw [f.points_eq, ← Category.assoc, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id,
          PuncturedDiscData.testHom_id, Category.id_comp] }
  refine ⟨functionsTestHom X d, ?_, ?_⟩
  · refine (ChainPoint.functionsTestHom_comp d _ (𝟙 _) ?_).trans ?_
    · show inv f.map ≫ (imageHom f _).map = 𝟙 _
      rw [imageHom_map, IsIso.inv_hom_id]
    · rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]
  · refine (ChainPoint.functionsTestHom_comp _ d (𝟙 _) ?_).trans ?_
    · show (imageHom f _).map ≫ inv f.map = 𝟙 _
      rw [imageHom_map, IsIso.hom_inv_id]
    · rw [functionsTestHom, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

/-- **A section at a lifted node is an image** along a morphism over an isomorphism of algebras
that matches the labels. -/
theorem exists_imageSection_eq [IsIso f.map] (hn : m.lift f.operation = n)
    (σ : Disc B m ⟶ (B.torsor m).tot) (hσ : σ ≫ (B.torsor m).proj = 𝟙 _) :
    ∃ (s : Disc A n ⟶ (A.torsor n).tot) (hs : s ≫ (A.torsor n).proj = 𝟙 _),
      imageSection f hn.ge s hs = σ := by
  subst hn
  have := isIso_imageMap f (n := m.lift f.operation) rfl
  refine ⟨inv (imageMap f (le_refl (m.lift f.operation))) ≫ σ ≫ (imageOver f (le_refl _)).hom,
    ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, (imageOver f (le_refl _)).isPullback.w,
      ← Category.assoc σ, hσ, Category.id_comp, IsIso.inv_hom_id]
  · refine (eq_imageSection f hσ ?_).symm
    rw [IsIso.hom_inv_id_assoc]
    rfl

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

/-- **A morphism is fixed by the image of one section at a cut**, with its operation and algebra
map. -/
theorem chainHom_eq_of_imageSection {f g : ChainPoint.Hom A B} (ho : f.operation = g.operation)
    (hm : f.map = g.map) (h' : (FactorisationOperation.colour B.operation).isHecke = true)
    {c : ChainNode B.operation} {n : ChainNode A.operation}
    (hn : (aroundAll c ∅).lift g.operation = n) (hn' : n ≤ (aroundAll c ∅).lift f.operation)
    {s : Disc A n ⟶ (A.torsor n).tot} {hs : s ≫ (A.torsor n).proj = 𝟙 _}
    (e : imageSection f hn' s hs = imageSection g hn.ge s hs) : f = g := by
  obtain ⟨o, φ, hp, θ, hθ⟩ := f
  obtain ⟨o', φ', hp', θ', hθ'⟩ := g
  dsimp only at ho hm
  subst ho hm hn
  refine Hecke.chainHom_ext_top h' rfl rfl ((ChainPoint.comp_restrict_self _ _).trans ?_)
  have hc := Hecke.le_topNode h' c ∅
  have hcut : θ (aroundAll c ∅) = θ' (aroundAll c ∅) := by
    refine mapOver_ext_of_section _ (imageSection_proj _ (h := hn') (hs := hs)) ?_
    have h₁ := imageSection_hom (⟨o, φ, hp, θ, hθ⟩ : ChainPoint.Hom A B) (h := hn') (hs := hs)
    have h₂ := imageSection_hom (⟨o, φ, hp, θ', hθ'⟩ : ChainPoint.Hom A B) (h := hn') (hs := hs)
    rw [show (A.restrict hn').hom = 𝟙 _ from A.restrict_refl _, Category.comp_id] at h₁ h₂
    exact h₁.trans (h₂.symm.trans (congrArg (· ≫ _) e.symm))
  exact congrArg SchemeTorsor.MapOver.hom (SchemeTorsor.MapOver.hom_ext_of_comp
    (A.restrict (ChainNode.lift_monotone o hc))
    ((hθ hc).symm.trans ((congrArg (fun m => (B.restrict hc).hom ≫
      SchemeTorsor.MapOver.hom m) hcut).trans (hθ' hc))))

end LanglandsTheory.LoopFamilies

end
