import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamEquivalence
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares
import Canon.Lemmas.InfinityCat.NerveLeftFibration

/-!
# De Rham prestacks and 2-fibre products of prestacks in groupoids

A morphism of prestacks in groupoids is, up to equivalence, the projection from the points with
an isomorphism from their image, whose nerve is a left fibration, and the 2-fibre product is a
strict base change of that projection.  So the de Rham prestack of a 2-fibre product has the
sheaves of the fibre product by paths of the de Rham prestacks.

## Main results

* `LanglandsSpectral.isEquivalence_sheafPullback_lift_deRhamMap`: the comparison, along any
  strictly commutative square whose map to the 2-fibre product is an equivalence over reduced
  algebras.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open DerivedGeometry DerivedGeometry.Prestack
open DerivedGeometry.ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd fiberProductMap
  pointsMap fiberInclusion_comp_eq)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X U V T : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ V.toBasedCategory) (G : U.toBasedCategory ⥤ᵇ V.toBasedCategory)

/-- Identifications around a map cancel. -/
theorem eqToHom_conj_conj {C : Type*} [Category C] {A A' B B' : C} (m : A ⟶ B) (a : A = A')
    (b : A' = A) (c : B = B') (d : B' = B) :
    eqToHom a ≫ (eqToHom b ≫ m ≫ eqToHom c) ≫ eqToHom d = m := by
  subst a c
  simp

/-- Maps read at equal objects compose. -/
theorem eqToHom_conj_comp {C : Type*} [Category C] {A A' B B' D D' : C} (m : A ⟶ B) (n : B ⟶ D)
    (a : A' = A) (b : B = B') (b' : B' = B) (c : D = D') :
    (eqToHom a ≫ m ≫ eqToHom b) ≫ eqToHom b' ≫ n ≫ eqToHom c =
      eqToHom a ≫ (m ≫ n) ≫ eqToHom c := by
  subst a b c
  simp

/-- An identification before a map cancels. -/
theorem eq_eqToHom_conj {C : Type*} [Category C] {A A' B : C} (a : A = A') (g : A ⟶ B) :
    g = eqToHom a ≫ (eqToHom a.symm ≫ g) ≫ eqToHom (rfl : B = B) := by
  simp

/-- An identity, read at an equal object. -/
theorem eq_eqToHom_conj_id {C : Type*} [Category C] {A A' : C} (a : A = A') {m : A ⟶ A}
    (h : m = 𝟙 A) : m = eqToHom a ≫ 𝟙 A' ≫ eqToHom a.symm := by
  simp [h]

/-- The points of a morphism with an isomorphism from their image. -/
abbrev imagePoints : ClassicalPrestack k :=
  fiberProduct F (BasedFunctor.id V.toBasedCategory)

/-- A point with the identity of its image. -/
def toImagePoints : X.toBasedCategory ⥤ᵇ (imagePoints F).toBasedCategory where
  obj x :=
    { fst := x
      snd := F.obj x
      iso := Iso.refl _
      isHomLift := by
        have : V.p.IsHomLift (𝟙 (X.p.obj x)) (𝟙 (F.obj x)) := IsHomLift.id (F.w_obj x)
        exact this }
  map f := { fst := f, snd := F.map f, w := (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id x := ClassicalPrestack.FiberProductPoint.Hom.ext rfl (F.map_id x)
  map_comp f g := ClassicalPrestack.FiberProductPoint.Hom.ext rfl (F.map_comp f g)
  w := rfl

/-- The morphism factors through the points with an isomorphism from their image. -/
theorem toImagePoints_snd :
    (toImagePoints F).comp (fiberProductSnd F (BasedFunctor.id V.toBasedCategory)) = F :=
  rfl

/-- Points with an isomorphism from their image are equivalent to points, over each algebra. -/
theorem isEquivalence_fiber_toImagePoints (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (fiberInclusion_comp_eq (toImagePoints F) R)).IsEquivalence := by
  let E := Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq (toImagePoints F) R)
  have : E.Faithful := ⟨fun h => Subtype.ext
    (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst (congrArg Subtype.val h) :)⟩
  have : E.Full := ⟨fun {x y} f => by
    refine ⟨⟨f.1.fst, ?_⟩, Subtype.ext (ClassicalPrestack.FiberProductPoint.Hom.ext rfl ?_)⟩
    · exact IsHomLift.of_fac' X.p _ _ x.2 y.2
        (@IsHomLift.fac' _ _ _ _ (imagePoints F).p _ _ _ _ _ f.1 f.2)
    · exact ((Category.comp_id _).symm.trans (f.1.w.trans (Category.id_comp _)))⟩
  have : E.EssSurj := ⟨fun P => by
    let Q : ClassicalPrestack.FiberProductPoint F (BasedFunctor.id V.toBasedCategory) := P.1
    have := Q.isHomLift
    have hinv := IsHomLift.lift_id_inv V.p (X.p.obj Q.fst) Q.iso
    let e : (toImagePoints F).obj Q.fst ≅ Q :=
      { hom := ⟨𝟙 _, Q.iso.hom, congrArg (· ≫ Q.iso.hom) (F.map_id _)⟩
        inv := ⟨𝟙 _, Q.iso.inv, (Category.comp_id _).trans
          ((F.map_id _).trans Q.iso.hom_inv_id.symm)⟩
        hom_inv_id := ClassicalPrestack.FiberProductPoint.Hom.ext (Category.id_comp _)
          Q.iso.hom_inv_id
        inv_hom_id := ClassicalPrestack.FiberProductPoint.Hom.ext (Category.id_comp _)
          Q.iso.inv_hom_id }
    refine ⟨⟨Q.fst, P.2⟩, ⟨⟨⟨e.hom, IsHomLift.of_fac' (imagePoints F).p _ _ P.2 P.2
        (eq_eqToHom_conj_id P.2 (X.p.map_id _))⟩,
      ⟨e.inv, IsHomLift.of_fac' (imagePoints F).p _ _ P.2 P.2 
        (eq_eqToHom_conj_id P.2 (X.p.map_id _))⟩,
      Subtype.ext e.hom_inv_id, Subtype.ext e.inv_hom_id⟩⟩⟩⟩
  exact { }

/-- The nerve of the projection from points with an isomorphism is a left fibration. -/
theorem leftFibrations_pointsMap_imagePoints :
    SSet.leftFibrations (pointsMap (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))) := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique
    (fiberProductSnd F (BasedFunctor.id V.toBasedCategory)).toFunctor (fun P S f => ?_)
    fun {P Q} φ T g w h => ?_
  · revert f
    change ∀ f : P.snd ⟶ S, _
    intro f
    obtain ⟨a, α, hα⟩ := X.exists_lift P.fst (eqToHom P.base_eq.symm ≫ V.p.map f)
    have := P.isHomLift
    have hinv := IsHomLift.lift_id_inv V.p (X.p.obj P.fst) P.iso
    have hf : V.p.IsHomLift (eqToHom P.base_eq.symm ≫ V.p.map f) (P.iso.hom ≫ f) := by
      have : V.p.IsHomLift (eqToHom P.base_eq.symm ≫ V.p.map f) f :=
        IsHomLift.of_fac' V.p _ f P.base_eq rfl (eq_eqToHom_conj P.base_eq (V.p.map f))
      exact @IsHomLift.comp_lift_id_left' _ _ _ _ V.p _ _ _ _ P.iso.hom P.isHomLift _ _ _ f this
    have := V.isStronglyCocartesian_of_isHomLift (eqToHom P.base_eq.symm ≫ V.p.map f) (F.map α)
    let χ := Functor.IsCocartesian.map V.p (eqToHom P.base_eq.symm ≫ V.p.map f) (F.map α)
      (P.iso.hom ≫ f)
    have := V.isStronglyCocartesian_of_isHomLift (𝟙 (V.p.obj S)) χ
    have hiso : IsIso χ :=
      Functor.IsStronglyCocartesian.isIso_of_base_isIso V.p (𝟙 (V.p.obj S)) χ
    have ha : X.p.obj a = V.p.obj S := IsHomLift.codomain_eq X.p
      (eqToHom P.base_eq.symm ≫ V.p.map f) α
    let m : P ⟶ (⟨a, S, @asIso _ _ _ _ χ hiso,
        ha ▸ (inferInstance : V.p.IsHomLift (𝟙 (V.p.obj S)) χ)⟩ :
          ClassicalPrestack.FiberProductPoint F (BasedFunctor.id V.toBasedCategory)) :=
      { fst := α, snd := f, w := Functor.IsCocartesian.fac V.p
          (eqToHom P.base_eq.symm ≫ V.p.map f) (F.map α) (P.iso.hom ≫ f) }
    exact ⟨_, m, IsHomLift.map
      (fiberProductSnd F (BasedFunctor.id V.toBasedCategory)).toFunctor m⟩
  · have hside : (imagePoints F).p.map φ ≫ eqToHom Q.base_eq.symm ≫ V.p.map w ≫
        eqToHom T.base_eq = (imagePoints F).p.map g := by
      have hφ := ClassicalPrestack.FiberProductPoint.isHomLift_snd φ
      have hg := ClassicalPrestack.FiberProductPoint.isHomLift_snd g
      change X.p.map φ.fst ≫ _ = X.p.map g.fst
      rw [IsHomLift.fac V.p (X.p.map φ.fst) φ.snd, IsHomLift.fac V.p (X.p.map g.fst) g.snd]
      have e : V.p.map g.snd = V.p.map φ.snd ≫ V.p.map w :=
        (congrArg V.p.map (show φ.snd ≫ w = g.snd from h).symm).trans (V.p.map_comp _ _)
      exact (eqToHom_conj_comp _ _ _ _ _ _).trans
        (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) e.symm)
    obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := (imagePoints F).existsUnique_factor φ g _ hside
    refine ⟨χ, ⟨?_, hc⟩, fun χ' hχ' => hu χ' ⟨?_, hχ'.2⟩⟩
    · have : φ.snd ≫ χ.snd = φ.snd ≫ w :=
        (congrArg ClassicalPrestack.FiberProductPoint.Hom.snd hc).trans h.symm
      have := V.isStronglyCocartesian φ.snd
      have hw : V.p.map χ.snd = V.p.map w := by
        have := ClassicalPrestack.FiberProductPoint.isHomLift_snd χ
        have e : X.p.map χ.fst = _ := hχ
        refine (IsHomLift.fac' V.p (X.p.map χ.fst) χ.snd).trans ?_
        exact (congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) e).trans
          (eqToHom_conj_conj _ _ _ _ _)
      have : V.p.IsHomLift (V.p.map w) χ.snd := hw ▸ IsHomLift.map V.p χ.snd
      change χ.snd = w
      exact @Functor.IsStronglyCocartesian.ext _ _ _ _ V.p _ _ _ _ (V.p.map φ.snd) φ.snd
        (V.isStronglyCocartesian φ.snd) _ _ (V.p.map w) _ _ this (IsHomLift.map V.p w)
        (by assumption)
    · have := ClassicalPrestack.FiberProductPoint.isHomLift_snd χ'
      change X.p.map χ'.fst = _
      refine (IsHomLift.fac V.p (X.p.map χ'.fst) χ'.snd).trans ?_
      exact congrArg (fun m => eqToHom _ ≫ V.p.map m ≫ eqToHom _)
        (show χ'.snd = w from hχ'.1)

/-- **The 2-fibre product is a strict base change of the points with an isomorphism.** -/
theorem isPullback_pointsMap_fiberProduct :
    IsPullback (pointsMap (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G))
      (pointsMap (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory))))
      (pointsMap (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))) (pointsMap G) := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro H H' ⟨h₁, h₂⟩
    let K : Fin (n.unop.len + 1) ⥤
        ClassicalPrestack.FiberProductPoint F (G.comp (BasedFunctor.id V.toBasedCategory)) := H
    let K' : Fin (n.unop.len + 1) ⥤
        ClassicalPrestack.FiberProductPoint F (G.comp (BasedFunctor.id V.toBasedCategory)) := H'
    change K = K'
    have e₁ : K ⋙ (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G).toFunctor =
        K' ⋙ (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G).toFunctor := h₁
    have e₂ : K ⋙ (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory))).toFunctor =
        K' ⋙ (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory))).toFunctor := h₂
    have inj : ∀ x y : ClassicalPrestack.FiberProductPoint F
        (G.comp (BasedFunctor.id V.toBasedCategory)),
        (⟨x.fst, G.obj x.snd, x.iso, x.isHomLift⟩ :
          ClassicalPrestack.FiberProductPoint F (BasedFunctor.id V.toBasedCategory)) =
            ⟨y.fst, G.obj y.snd, y.iso, y.isHomLift⟩ → x.snd = y.snd → x = y := by
      rintro ⟨x₁, x₂, x₃, _⟩ ⟨y₁, y₂, y₃, _⟩ h (rfl : x₂ = y₂)
      injection h with h₁ h₂ h₃
      subst h₁
      obtain rfl : x₃ = y₃ := eq_of_heq h₃
      rfl
    have hobj : ∀ i, K.obj i = K'.obj i := fun i =>
      inj _ _ (Functor.congr_obj e₁ i) (Functor.congr_obj e₂ i)
    refine Functor.hext hobj fun i j u => ?_
    have a : (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G).map (K.map u) ≍
        (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G).map (K'.map u) :=
      Functor.hcongr_hom e₁ u
    have b : (K.map u).snd ≍ (K'.map u).snd := Functor.hcongr_hom e₂ u
    revert a b
    generalize K.map u = f
    generalize K'.map u = f'
    revert f f'
    rw [hobj i, hobj j]
    exact fun f' f a b => heq_of_eq (ClassicalPrestack.FiberProductPoint.Hom.ext
      (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst (eq_of_heq a) :) (eq_of_heq b))
  · intro y x hxy
    let s₀ : Fin (n.unop.len + 1) ⥤
        ClassicalPrestack.FiberProductPoint F (BasedFunctor.id V.toBasedCategory) := y
    let t : Fin (n.unop.len + 1) ⥤ U.obj := x
    have hp : s₀ ⋙ (fiberProductSnd F (BasedFunctor.id V.toBasedCategory)).toFunctor =
        t ⋙ G.toFunctor := hxy
    have hobj : ∀ i, ∃ (θ : F.obj (s₀.obj i).fst ≅ G.obj (t.obj i))
        (hθ : V.p.IsHomLift (𝟙 (X.p.obj (s₀.obj i).fst)) θ.hom),
        s₀.obj i = ⟨(s₀.obj i).fst, G.obj (t.obj i), θ, hθ⟩ := fun i => by
      have h : (s₀.obj i).snd = G.obj (t.obj i) := Functor.congr_obj hp i
      generalize s₀.obj i = p at h ⊢
      obtain ⟨p₁, p₂, p₃, hp₄⟩ := p
      obtain rfl : p₂ = G.obj (t.obj i) := h
      exact ⟨p₃, hp₄, rfl⟩
    choose θ hθ hs using hobj
    let s : Fin (n.unop.len + 1) ⥤
        ClassicalPrestack.FiberProductPoint F (BasedFunctor.id V.toBasedCategory) :=
      s₀.copyObj (fun i => ⟨(s₀.obj i).fst, G.obj (t.obj i), θ i, hθ i⟩) fun i =>
        eqToIso (hs i)
    have hy : s = s₀ := CategoryTheory.Functor.ext (fun i => (hs i).symm) fun i j u => by
      simp [s, Functor.copyObj]
    have hsnd : ∀ {i j} (u : i ⟶ j), (s.map u).snd = G.map (t.map u) := fun {i j} u => by
      have e : s ⋙ (fiberProductSnd F (BasedFunctor.id V.toBasedCategory)).toFunctor =
          t ⋙ G.toFunctor := by
        rw [hy]
        exact hp
      exact eq_of_heq (Functor.hcongr_hom e u)
    refine ⟨{ obj := fun i => ⟨(s₀.obj i).fst, t.obj i, θ i, hθ i⟩
              map := fun {i j} u => ⟨(s.map u).fst, t.map u,
                (s.map u).w.trans (congrArg (_ ≫ ·) (hsnd u))⟩
              map_id := fun i => ClassicalPrestack.FiberProductPoint.Hom.ext
                (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst (s.map_id i) :) (t.map_id i)
              map_comp := fun u v => ClassicalPrestack.FiberProductPoint.Hom.ext
                (congrArg ClassicalPrestack.FiberProductPoint.Hom.fst (s.map_comp u v) :)
                (t.map_comp u v) }, ?_, rfl⟩
    change _ ⋙ (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G).toFunctor = s₀
    refine Eq.trans ?_ hy
    refine Functor.hext (fun i => rfl) fun i j u => heq_of_eq ?_
    exact ClassicalPrestack.FiberProductPoint.Hom.ext rfl (hsnd u).symm

/-- The strict base change square commutes. -/
theorem fiberProductMap_snd :
    (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G).comp
        (fiberProductSnd F (BasedFunctor.id V.toBasedCategory)) =
      (fiberProductSnd F (G.comp (BasedFunctor.id V.toBasedCategory))).comp G :=
  rfl

variable {F G}

/-- Maps of de Rham prestacks compose. -/
theorem deRhamMap_comp' {A B C : ClassicalPrestack k}
    (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) 
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) :
    ClassicalPrestack.deRhamMap (F.comp G) =
      ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G :=
  rfl

variable [Algebra ℚ k] [InnerFibration (moduleFamilyProj k)]
  [SSet.Quasicategory (moduleFamily k)]

/-- **Sheaves on the de Rham prestack of a 2-fibre product** are those on the fibre product by
paths: along a strictly commutative square that is 2-cartesian over reduced algebras, pullback
along the map of de Rham prestacks to the fibre product by paths is an equivalence. -/
theorem isEquivalence_sheafPullback_lift_deRhamMap {a : T.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {b : T.toBasedCategory ⥤ᵇ U.toBasedCategory}
    (i : T.toBasedCategory ⥤ᵇ (fiberProduct F (G.comp (BasedFunctor.id _))).toBasedCategory)
    (hi₁ : i.comp (fiberProductMap F (BasedFunctor.id _) G) = a.comp (toImagePoints F))
    (hi₂ : i.comp (fiberProductSnd F (G.comp (BasedFunctor.id _))) = b)
    (hi : ∀ R : CommAlgCat.{u} k, IsReduced R →
      (Functor.Fiber.inducedFunctor (fiberInclusion_comp_eq i R)).IsEquivalence)
    (w : ClassicalPrestack.deRhamMap a ≫ ClassicalPrestack.deRhamMap F =
      ClassicalPrestack.deRhamMap b ≫ ClassicalPrestack.deRhamMap G) :
    (sheafPullback (fibreProduct.lift (ClassicalPrestack.deRhamMap a)
      (ClassicalPrestack.deRhamMap b) w)).IsEquivalence := by
  let e := ClassicalPrestack.deRhamMap (toImagePoints F)
  let F₁ := ClassicalPrestack.deRhamMap (fiberProductSnd F (BasedFunctor.id V.toBasedCategory))
  let t₁ := ClassicalPrestack.deRhamMap (fiberProductMap F (BasedFunctor.id V.toBasedCategory) G)
  let b₁ := ClassicalPrestack.deRhamMap (fiberProductSnd F (G.comp (BasedFunctor.id _)))
  have he : e ≫ F₁ = ClassicalPrestack.deRhamMap F :=
    (deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap (toImagePoints_snd F))
  have hw₁ : t₁ ≫ F₁ = b₁ ≫ ClassicalPrestack.deRhamMap G :=
    (deRhamMap_comp' _ _).symm.trans ((congrArg ClassicalPrestack.deRhamMap
      (fiberProductMap_snd F G)).trans (deRhamMap_comp' _ _))
  have hsq := isPointwiseEquivalence_lift_left
    (ClassicalPrestack.leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_imagePoints F))
    (ClassicalPrestack.isPullback_points_deRhamMap (isPullback_pointsMap_fiberProduct F G) hw₁)
    hw₁
  have hdi : IsPointwiseEquivalence (ClassicalPrestack.deRhamMap i) :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap i hi
  have hde : IsPointwiseEquivalence e :=
    ClassicalPrestack.isWeakEquivalence_fibre_deRhamMap (toImagePoints F)
      fun R _ => isEquivalence_fiber_toImagePoints F R
  let m := fibreProduct.mapLeft (g := ClassicalPrestack.deRhamMap G)
    (f := ClassicalPrestack.deRhamMap F) e he
  let L := fibreProduct.lift (ClassicalPrestack.deRhamMap a) (ClassicalPrestack.deRhamMap b) w
  have hm : (sheafPullback m).IsEquivalence := by
    have key : ∀ {f : ClassicalPrestack.deRham X ⟶ ClassicalPrestack.deRham V}
        (h : e ≫ F₁ = f),
        (sheafPullback (fibreProduct.mapLeft (g := ClassicalPrestack.deRhamMap G) (f := f) e
          h)).IsEquivalence := by
      rintro _ rfl
      exact hde.isEquivalence_qcohHo_map_mapLeft F₁ _
    exact key he
  have hc : L ≫ m = ClassicalPrestack.deRhamMap i ≫ fibreProduct.lift t₁ b₁ hw₁ := by
    have h₁ : ClassicalPrestack.deRhamMap i ≫ t₁ = ClassicalPrestack.deRhamMap a ≫ e :=
      ((deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap hi₁)).trans
        (deRhamMap_comp' _ _)
    have h₂ : ClassicalPrestack.deRhamMap i ≫ b₁ = ClassicalPrestack.deRhamMap b :=
      (deRhamMap_comp' _ _).symm.trans (congrArg ClassicalPrestack.deRhamMap hi₂)
    refine fibreProduct.hom_ext ?_ ?_ ?_
    · simp only [L, m, Category.assoc, fibreProduct.mapLeft_fst, fibreProduct.lift_fst_assoc]
      exact h₁.symm.trans
        (congrArg (ClassicalPrestack.deRhamMap i ≫ ·)
          (fibreProduct.lift_fst t₁ b₁ hw₁)).symm
    · simp only [L, m, Category.assoc, fibreProduct.mapLeft_snd, fibreProduct.lift_snd]
      exact h₂.symm
    · have h : ClassicalPrestack.deRhamMap a ≫ ClassicalPrestack.deRhamMap F =
          ClassicalPrestack.deRhamMap i ≫ t₁ ≫ F₁ := by
        rw [reassoc_of% h₁, he]
      simp [L, m, fibreProduct.mapLeft_path, fibreProduct.lift_path, h]
      exact congrArg (_ ≫ ·) (fibreProduct.lift_path t₁ b₁ hw₁).symm
  have := hm
  have h3 : (sheafPullback (L ≫ m)).IsEquivalence := by
    rw [hc, sheafPullback_comp]
    have := hdi.isEquivalence_qcohHo_map
    have := hsq.isEquivalence_qcohHo_map
    infer_instance
  rw [sheafPullback_comp] at h3
  exact Functor.isEquivalence_of_comp_left (sheafPullback m) (sheafPullback L)

end LanglandsSpectral
