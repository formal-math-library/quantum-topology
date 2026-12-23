import Canon.Lemmas.InfinityCat.CompactObjects.Spans
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.LeftClasses.Basic

/-!
# Weak pushouts in homotopy categories through left fibrations

In a left fibration the classes of edges out of a vertex are determined, up to isomorphisms over
identities, by their images.  So a pairing of left fibrations gives weak coproducts in the
homotopy category of their base, and through a model of a slice these give weak pushouts in the
homotopy category below it: squares under a span factor through one square, not necessarily
uniquely.

## Main results

* `InfinityCat.imageClass`: the class of the image of a class.
* `InfinityCat.exists_iso_lift`: isomorphisms of the base lift.
* `InfinityCat.exists_weakCoproduct`: weak coproducts from a pairing of left fibrations.
* `InfinityCat.exists_weakPushout_of_slice`: weak pushouts from weak coproducts in a model of
  the slice.
-/

universe u

open CategoryTheory Simplicial Opposite SSet
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat

variable {X B Y : SSet.{u}}

/-- The class of the image of a class. -/
def imageClass (f : X ⟶ B) {x y : X _⦋0⦌} (a : hoObj x ⟶ hoObj y) :
    hoObj (f.app _ x) ⟶ hoObj (f.app _ y) :=
  (hoFunctor.map f).toFunctor.map a

/-- The image of the class of an edge. -/
theorem imageClass_edgeClass (f : X ⟶ B) {x y : X _⦋0⦌} (e : Edge x y) :
    imageClass f (edgeClass e) = edgeClass (e.map f) :=
  rfl

/-- Images of classes compose. -/
theorem imageClass_comp (f : X ⟶ B) {x y z : X _⦋0⦌} (a : hoObj x ⟶ hoObj y)
    (b : hoObj y ⟶ hoObj z) : imageClass f (a ≫ b) = imageClass f a ≫ imageClass f b :=
  (hoFunctor.map f).toFunctor.map_comp a b

instance isIso_imageClass (f : X ⟶ B) {x y : X _⦋0⦌} (a : hoObj x ⟶ hoObj y) [IsIso a] :
    IsIso (imageClass f a) :=
  inferInstanceAs (IsIso ((hoFunctor.map f).toFunctor.map a))

/-- Images along a composite. -/
theorem imageClass_imageClass [Quasicategory X] (f : X ⟶ B) (g : B ⟶ Y) {x y : X _⦋0⦌}
    (a : hoObj x ⟶ hoObj y) : imageClass g (imageClass f a) = imageClass (f ≫ g) a := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  rfl

/-- Equal maps have equal images. -/
theorem imageClass_congr {f g : X ⟶ B} (h : f = g) {x y : X _⦋0⦌} (a : hoObj x ⟶ hoObj y) :
    imageClass f a ≫ eqToHom (congrArg (fun φ => hoObj (φ.app _ y)) h) =
      eqToHom (congrArg (fun φ => hoObj (φ.app _ x)) h) ≫ imageClass g a := by
  subst h
  simp

/-- Edges with the same simplex have the same class, up to the equalities of their ends. -/
theorem edgeClass_comp_eqToHom {a b a' b' : B _⦋0⦌} (e : Edge a b) (e' : Edge a' b')
    (h : e.edge = e'.edge) (ha : a = a') (hb : b = b') :
    edgeClass e ≫ eqToHom (congrArg hoObj hb) = eqToHom (congrArg hoObj ha) ≫ edgeClass e' := by
  subst ha hb
  obtain rfl := Edge.ext h
  exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- An arrow over an image of an image is one over the image along the composite. -/
theorem imageClass_comp_eqToHom [Quasicategory X] {Z : SSet.{u}} [Quasicategory Z] {g : Z ⟶ X}
    {f : X ⟶ B} {f₀ : Z ⟶ B} (h : g ≫ f = f₀) {x y : Z _⦋0⦌} (c : hoObj x ⟶ hoObj y)
    {v : X _⦋0⦌} (hv : g.app _ y = v) {s t : B _⦋0⦌} (hs : f.app _ (g.app _ x) = s)
    (hs₀ : f₀.app _ x = s) (ht : f.app _ v = t) (a : hoObj s ⟶ hoObj t) (ht₀ : f₀.app _ y = t)
    (hc : imageClass f₀ c ≫ eqToHom (congrArg hoObj ht₀) =
      eqToHom (congrArg hoObj hs₀) ≫ a) :
    imageClass f (imageClass g c ≫ eqToHom (congrArg hoObj hv)) ≫ eqToHom (congrArg hoObj ht) =
      eqToHom (congrArg hoObj hs) ≫ a := by
  subst h hv hs ht
  refine Eq.trans ?_ hc
  exact (Category.comp_id _).trans ((congrArg (imageClass f) (Category.comp_id _)).trans
    ((imageClass_imageClass g f c).trans (Category.comp_id _).symm))

/-- Classes out of a strongly initial vertex are equal. -/
theorem IsStronglyInitial.hom_eq [Quasicategory X] {x y : X _⦋0⦌} (hx : IsStronglyInitial x)
    (a b : hoObj x ⟶ hoObj y) : a = b := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq b
  exact homMk_eq_of_isHomInitial hx.isHomInitial e e'

variable {q : X ⟶ B}

/-- A class of the base lifts from any vertex over its source. -/
theorem exists_hom_lift [Quasicategory B] (hq : leftFibrations q) (x : X _⦋0⦌) {w : B _⦋0⦌}
    (p : hoObj (q.app _ x) ⟶ hoObj w) :
    ∃ (y : X _⦋0⦌) (h : q.app _ y = w) (a : hoObj x ⟶ hoObj y),
      imageClass q a ≫ eqToHom (congrArg hoObj h) = p := by
  obtain ⟨f, rfl⟩ := TwoCells.exists_homMk_eq p
  obtain ⟨y, hy, e, he⟩ := LeftClass.exists_edge_from hq (t := x) rfl f
  subst hy
  refine ⟨y, rfl, edgeClass e, ?_⟩
  obtain rfl : e.map q = f := Edge.ext he
  exact Category.comp_id _

/-- **Classes out of one vertex with equal images differ by an edge over an identity.** -/
theorem exists_edge_over [Quasicategory B] [Quasicategory X] (hq : leftFibrations q)
    {x y y' : X _⦋0⦌} (h : q.app _ y = q.app _ y') (a : hoObj x ⟶ hoObj y)
    (a' : hoObj x ⟶ hoObj y') (hqa : imageClass q a ≫ eqToHom (congrArg hoObj h) = imageClass q a') :
    ∃ j : Edge y y', q.app _ j.edge = B.σ 0 (q.app _ y) ∧ a ≫ edgeClass j = a' := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  obtain ⟨e', rfl⟩ := TwoCells.exists_homMk_eq a'
  let i : Edge (q.app _ y) (q.app _ y') := (Edge.id (q.app _ y)).ofEq rfl h
  have hi : edgeClass i = eqToHom (congrArg hoObj h) := by
    have := TwoCells.eqToHom_homMk_eqToHom (Edge.id (q.app _ y)).toTruncated i.toTruncated rfl rfl
      (congrArg hoObj h)
    exact this.symm.trans ((Category.id_comp _).trans ((congrArg (· ≫ _)
      (HomotopyCategory.homMk_id _)).trans (Category.id_comp _)))
  obtain ⟨σ⟩ := (TwoCells.nonempty_compStruct_iff (e.map q) i (e'.map q)).2
    ((congrArg (imageClass q (edgeClass e) ≫ ·) hi).trans hqa)
  obtain ⟨τ, h₂, h₁, hτ⟩ := hq.exists_triangle e.edge e'.edge σ.simplex
    (e.src_eq.trans e'.src_eq.symm) σ.d₂ σ.d₁
  let j : Edge y y' := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) h₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (X.δ 0) h₁).trans e'.tgt_eq))
  exact ⟨j, (δ_naturality_apply q 0 τ).trans ((congrArg (B.δ 0) hτ).trans σ.d₀),
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk τ h₂ rfl h₁).toTruncated⟩

/-- The class of an edge over an identity maps to that identity. -/
theorem imageClass_of_edge_over {y y' : X _⦋0⦌} (h : q.app _ y = q.app _ y') (j : Edge y y')
    (hj : q.app _ j.edge = B.σ 0 (q.app _ y)) :
    imageClass q (edgeClass j) = eqToHom (congrArg hoObj h) := by
  have h' := edgeClass_comp_eqToHom (j.map q) (Edge.id (q.app _ y)) hj rfl h.symm
  have h'' : edgeClass (j.map q) ≫ eqToHom (congrArg hoObj h.symm) = 𝟙 _ :=
    h'.trans ((Category.id_comp _).trans (HomotopyCategory.homMk_id _))
  exact ((comp_eqToHom_iff _ _ _).1 h'').trans (Category.id_comp _)

/-- **Classes out of one vertex with equal images differ by an isomorphism over the identity.** -/
theorem exists_iso_over [Quasicategory B] [Quasicategory X] (hq : leftFibrations q)
    {x y y' : X _⦋0⦌} (h : q.app _ y = q.app _ y') (a : hoObj x ⟶ hoObj y)
    (a' : hoObj x ⟶ hoObj y') (hqa : imageClass q a ≫ eqToHom (congrArg hoObj h) = imageClass q a') :
    ∃ j : hoObj y ⟶ hoObj y', IsIso j ∧ imageClass q j = eqToHom (congrArg hoObj h) ∧
      a ≫ j = a' := by
  obtain ⟨j, hj, hja⟩ := exists_edge_over hq h a a' hqa
  have hqj := imageClass_of_edge_over h j hj
  refine ⟨edgeClass j, (isInvertibleEdge_iff_isIso_homMk j).1 (hq.isInvertibleEdge_of_map ?_),
    hqj, hja⟩
  refine (isInvertibleEdge_iff_isIso_homMk (j.map q)).2 ?_
  show IsIso (edgeClass (j.map q))
  rw [← imageClass_edgeClass, hqj]
  exact inferInstanceAs (IsIso (eqToIso (congrArg hoObj h)).hom)

/-- A left fibration reflects isomorphisms. -/
theorem isIso_of_isIso_imageClass [Quasicategory B] [Quasicategory X] (hq : leftFibrations q)
    {x y : X _⦋0⦌} (a : hoObj x ⟶ hoObj y) [hiso : IsIso (imageClass q a)] : IsIso a := by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq a
  exact (isInvertibleEdge_iff_isIso_homMk e).1
    (hq.isInvertibleEdge_of_map ((isInvertibleEdge_iff_isIso_homMk (e.map q)).2 hiso))

/-- An isomorphism of the base between the images of two vertices under one lifts. -/
theorem exists_iso_lift [Quasicategory B] [Quasicategory X] (hq : leftFibrations q)
    {x u y : X _⦋0⦌} (k : hoObj x ⟶ hoObj u) (e : hoObj x ⟶ hoObj y)
    (s : hoObj (q.app _ u) ⟶ hoObj (q.app _ y)) [IsIso s]
    (h : imageClass q k ≫ s = imageClass q e) :
    ∃ σ : hoObj u ⟶ hoObj y, IsIso σ ∧ imageClass q σ = s ∧ k ≫ σ = e := by
  obtain ⟨z, hz, l, hl⟩ := exists_hom_lift hq u s
  have e₁ : imageClass q l = s ≫ eqToHom (congrArg hoObj hz.symm) := by
    rw [← hl, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  have : IsIso (imageClass q l) := by
    rw [e₁]
    infer_instance
  have := isIso_of_isIso_imageClass hq l
  obtain ⟨j, hj, hqj, hlj⟩ := exists_iso_over hq hz (k ≫ l) e
    (by rw [imageClass_comp, Category.assoc, hl, h])
  exact ⟨l ≫ j, inferInstance, by rw [imageClass_comp, hqj, hl],
    (Category.assoc _ _ _).symm.trans hlj⟩

/-- An equivalence preserves weak coproducts. -/
theorem exists_fac_of_isEquivalence {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    [F.IsEquivalence] {a b m : C} (i₁ : a ⟶ m) (i₂ : b ⟶ m)
    (hw : ∀ (w : C) (p₁ : a ⟶ w) (p₂ : b ⟶ w), ∃ t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂) (w : D)
    (p₁ : F.obj a ⟶ w) (p₂ : F.obj b ⟶ w) :
    ∃ t, F.map i₁ ≫ t = p₁ ∧ F.map i₂ ≫ t = p₂ := by
  obtain ⟨t, h₁, h₂⟩ := hw (F.objPreimage w) (F.preimage (p₁ ≫ (F.objObjPreimageIso w).inv))
    (F.preimage (p₂ ≫ (F.objObjPreimageIso w).inv))
  refine ⟨F.map t ≫ (F.objObjPreimageIso w).hom, ?_, ?_⟩
  · rw [← Category.assoc, ← F.map_comp, h₁, F.map_preimage, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · rw [← Category.assoc, ← F.map_comp, h₂, F.map_preimage, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]

/-- An equivalence of quasicategories preserves weak coproducts. -/
theorem exists_fac_imageClass {Φ : X ⟶ B} (hΦ : IsEquivalence Φ) {a b m : X _⦋0⦌}
    (i₁ : hoObj a ⟶ hoObj m) (i₂ : hoObj b ⟶ hoObj m)
    (hw : ∀ (w : X _⦋0⦌) (p₁ : hoObj a ⟶ hoObj w) (p₂ : hoObj b ⟶ hoObj w),
      ∃ t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂) {w : B _⦋0⦌}
    (p₁ : hoObj (Φ.app _ a) ⟶ hoObj w) (p₂ : hoObj (Φ.app _ b) ⟶ hoObj w) :
    ∃ t : hoObj (Φ.app _ m) ⟶ hoObj w,
      imageClass Φ i₁ ≫ t = p₁ ∧ imageClass Φ i₂ ≫ t = p₂ :=
  have := isEquivalence_hoFunctor_map hΦ
  exists_fac_of_isEquivalence (hoFunctor.map Φ).toFunctor i₁ i₂ (fun w => hw w.as.as) (hoObj w)
    p₁ p₂

/-- **Weak coproducts from a pairing.**  If pairs of vertices of two left fibrations over the
same vertex of `B` come from vertices of a simplicial set `M` with a strongly initial vertex,
that vertex gives a weak coproduct of the images of strongly initial vertices. -/
theorem exists_weakCoproduct {X₁ X₂ M : SSet.{u}} [Quasicategory B] [Quasicategory X₁]
    [Quasicategory X₂] [Quasicategory M] {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B} (hr₁ : leftFibrations r₁)
    (hr₂ : leftFibrations r₂) {π₁ : M ⟶ X₁} {π₂ : M ⟶ X₂} (hπ : π₁ ≫ r₁ = π₂ ≫ r₂)
    (hpair : ∀ (x₁ : X₁ _⦋0⦌) (x₂ : X₂ _⦋0⦌), r₁.app _ x₁ = r₂.app _ x₂ →
      ∃ τ : M _⦋0⦌, π₁.app _ τ = x₁ ∧ π₂.app _ τ = x₂)
    {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌} {μ : M _⦋0⦌} (h₁ : IsStronglyInitial ι₁)
    (h₂ : IsStronglyInitial ι₂) (hμ : IsStronglyInitial μ)
    (k₁ : hoObj ι₁ ⟶ hoObj (π₁.app _ μ)) (k₂ : hoObj ι₂ ⟶ hoObj (π₂.app _ μ))
    (hv : r₂.app _ (π₂.app _ μ) = r₁.app _ (π₁.app _ μ)) (w : B _⦋0⦌)
    (p₁ : hoObj (r₁.app _ ι₁) ⟶ hoObj w) (p₂ : hoObj (r₂.app _ ι₂) ⟶ hoObj w) :
    ∃ t : hoObj (r₁.app _ (π₁.app _ μ)) ⟶ hoObj w,
      imageClass r₁ k₁ ≫ t = p₁ ∧
        (imageClass r₂ k₂ ≫ eqToHom (congrArg hoObj hv)) ≫ t = p₂ := by
  obtain ⟨x₁, rfl, a₁, rfl⟩ := exists_hom_lift hr₁ ι₁ p₁
  obtain ⟨x₂, hx, a₂, rfl⟩ := exists_hom_lift hr₂ ι₂ p₂
  obtain ⟨τ, rfl, rfl⟩ := hpair x₁ x₂ hx.symm
  let m : hoObj μ ⟶ hoObj τ := edgeClass (hμ.nonempty_edge τ).some
  refine ⟨imageClass r₁ (imageClass π₁ m), ?_, ?_⟩
  · rw [← imageClass_comp, h₁.hom_eq (k₁ ≫ imageClass π₁ m) a₁, eqToHom_refl, Category.comp_id]
  · rw [← h₂.hom_eq (k₂ ≫ imageClass π₂ m) a₂, imageClass_comp, Category.assoc, Category.assoc]
    refine congrArg (imageClass r₂ k₂ ≫ ·) ?_
    rw [imageClass_imageClass π₁ r₁, imageClass_imageClass π₂ r₂]
    exact (imageClass_congr hπ.symm m).symm

/-- **Weak pushouts from a model of the slice.**  Let `r : U ⟶ S` be a left fibration with a
strongly initial vertex over the image of `x`, with a weak coproduct of two vertices whose arrows
model those of `f` and `a`.  Then the span of `f` and `a` has a weak pushout, one of whose legs
lies over a leg of that coproduct up to isomorphisms. -/
theorem exists_weakPushout_of_slice {P Q S U : SSet.{u}} [Quasicategory S] [Quasicategory P]
    [Quasicategory Q] [Quasicategory U] {q : P ⟶ S} (hq : leftFibrations q) {ρ : Q ⟶ P}
    (hρ : leftFibrations ρ) {ι : Q _⦋0⦌} (hι : IsStronglyInitial ι) {r : U ⟶ S}
    (hr : leftFibrations r) {ι₀ : U _⦋0⦌} (hι₀ : IsStronglyInitial ι₀)
    (h₀ : r.app _ ι₀ = q.app _ (ρ.app _ ι)) {u₁ u₂ m : U _⦋0⦌}
    (i₁ : hoObj u₁ ⟶ hoObj m) (i₂ : hoObj u₂ ⟶ hoObj m)
    (hw : ∀ (w : U _⦋0⦌) (p₁ : hoObj u₁ ⟶ hoObj w) (p₂ : hoObj u₂ ⟶ hoObj w),
      ∃ t, i₁ ≫ t = p₁ ∧ i₂ ≫ t = p₂)
    (k₁ : hoObj ι₀ ⟶ hoObj u₁) (k₂ : hoObj ι₀ ⟶ hoObj u₂) {x' c : P _⦋0⦌}
    (f : hoObj (ρ.app _ ι) ⟶ hoObj x') (a : hoObj (ρ.app _ ι) ⟶ hoObj c)
    (s₁ : hoObj (r.app _ u₁) ⟶ hoObj (q.app _ x')) [hi₁ : IsIso s₁]
    (s₂ : hoObj (r.app _ u₂) ⟶ hoObj (q.app _ c)) [hi₂ : IsIso s₂]
    (hs₁ : imageClass r k₁ ≫ s₁ = eqToHom (congrArg hoObj h₀) ≫ imageClass q f)
    (hs₂ : imageClass r k₂ ≫ s₂ = eqToHom (congrArg hoObj h₀) ≫ imageClass q a) :
    ∃ (d : P _⦋0⦌) (i : hoObj x' ⟶ hoObj d) (j : hoObj c ⟶ hoObj d),
      f ≫ i = a ≫ j ∧
      (∀ (w : P _⦋0⦌) (p : hoObj x' ⟶ hoObj w) (p' : hoObj c ⟶ hoObj w), f ≫ p = a ≫ p' →
        ∃ t, i ≫ t = p ∧ j ≫ t = p') ∧
      ∃ s₃ : hoObj (r.app _ m) ⟶ hoObj (q.app _ d), IsIso s₃ ∧
        s₂ ≫ imageClass q j = imageClass r i₂ ≫ s₃ := by
  have hπ : leftFibrations (ρ ≫ q) :=
    MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hρ hq
  obtain ⟨Φ, hΦ, hΦι⟩ := hπ.exists_map_of_isStronglyInitial r hι₀ ι h₀.symm
  have hF : IsEquivalence Φ :=
    leftFibrations.isEquivalence_of_isStronglyInitial hr hπ Φ hΦ hι₀ (hΦι.symm ▸ hι)
  subst hΦ hΦι
  obtain ⟨yf, rfl, ef, rfl⟩ := exists_hom_lift hρ (Φ.app _ ι₀) f
  obtain ⟨ya, rfl, ea, rfl⟩ := exists_hom_lift hρ (Φ.app _ ι₀) a
  simp only [eqToHom_refl, Category.comp_id] at hs₁ hs₂ ⊢
  have hk : ∀ {u v : U _⦋0⦌} (k : hoObj u ⟶ hoObj v),
      imageClass (Φ ≫ ρ ≫ q) k = imageClass (ρ ≫ q) (imageClass Φ k) :=
    fun k => (imageClass_imageClass Φ (ρ ≫ q) k).symm
  obtain ⟨σ₁, hσ₁, -, -⟩ := @exists_iso_lift _ _ _ _ _ hπ _ _ _ (imageClass Φ k₁) ef s₁ hi₁
    ((congrArg (· ≫ s₁) (hk k₁)).symm.trans
      (hs₁.trans ((Category.id_comp _).trans (imageClass_imageClass ρ q ef))))
  obtain ⟨σ₂, hσ₂, hqσ₂, -⟩ := @exists_iso_lift _ _ _ _ _ hπ _ _ _ (imageClass Φ k₂) ea s₂ hi₂
    ((congrArg (· ≫ s₂) (hk k₂)).symm.trans
      (hs₂.trans ((Category.id_comp _).trans (imageClass_imageClass ρ q ea))))
  let I : hoObj yf ⟶ hoObj (Φ.app _ m) := inv σ₁ ≫ imageClass Φ i₁
  let J : hoObj ya ⟶ hoObj (Φ.app _ m) := inv σ₂ ≫ imageClass Φ i₂
  refine ⟨ρ.app _ (Φ.app _ m), imageClass ρ I, imageClass ρ J, ?_, fun w p p' hpp => ?_, 𝟙 _,
    IsIso.id _, ?_⟩
  · rw [← imageClass_comp, ← imageClass_comp, hι.hom_eq (ef ≫ I) (ea ≫ J)]
  · obtain ⟨z, rfl, pz, rfl⟩ := exists_hom_lift hρ yf p
    obtain ⟨z', hz', pz', rfl⟩ := exists_hom_lift hρ ya p'
    obtain ⟨j, -, hρj, -⟩ := exists_iso_over hρ hz' (ea ≫ pz') (ef ≫ pz) (by
      rw [imageClass_comp, imageClass_comp, Category.assoc, ← hpp, eqToHom_refl, Category.comp_id])
    obtain ⟨T, h₁, h₂⟩ := exists_fac_imageClass hF i₁ i₂ hw (σ₁ ≫ pz) (σ₂ ≫ pz' ≫ j)
    refine ⟨imageClass ρ T, ?_, ?_⟩
    · rw [← imageClass_comp, eqToHom_refl, Category.comp_id]
      exact congrArg (imageClass ρ) (by rw [Category.assoc, h₁, IsIso.inv_hom_id_assoc])
    · rw [← imageClass_comp, ← hρj, ← imageClass_comp]
      exact congrArg (imageClass ρ) (by rw [Category.assoc, h₂, IsIso.inv_hom_id_assoc])
  · refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.trans ?_ (hk i₂).symm
    rw [imageClass_imageClass ρ q, ← hqσ₂]
    exact (imageClass_comp (ρ ≫ q) σ₂ J).symm.trans
      (congrArg (imageClass (ρ ≫ q)) (IsIso.hom_inv_id_assoc σ₂ _))

end InfinityCat

end
