/-
Consequences of the universal property of a Deligne–Kelly product: natural transformations
are given on the products of objects, and these products generate.
-/
import Canon.TensorCat.DeligneKelly
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.Data.Fintype.Sigma

/-!
# Deligne–Kelly products: extension of natural transformations, and generation

Let `T : C ⥤ D ⥤ P` exhibit `P` as a Deligne–Kelly product. Its universal property is stated
for groupoids of right exact functors. We deduce:

* `HigherFusion.exists_factorization_of_isDeligneKellyProduct`: bilinear functors factor;
* `HigherFusion.natTrans_ext_of_isDeligneKellyProduct` and
  `HigherFusion.exists_natTrans_of_isDeligneKellyProduct`: natural transformations, invertible
  or not, between right exact functors out of `P` correspond to those after composing with `T`
  (a transformation `F ⟶ G` becomes a shear automorphism of `F ⊞ G`);
* `HigherFusion.exists_natIso_of_isDeligneKellyProduct`: the same for isomorphisms;
* `HigherFusion.exists_epi_of_isDeligneKellyProduct`: every object is a quotient of a finite
  sum of objects `(T.obj c).obj d`;
* `HigherFusion.exists_retract_of_projective`: a projective object is a retract of such a sum.
-/

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

variable {k : Type w} [CommRing k]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

/-- A bilinear functor out of the factors of a Deligne–Kelly product factors through it by a
right exact functor. -/
theorem exists_factorization_of_isDeligneKellyProduct {T : C ⥤ D ⥤ P}
    (h : IsDeligneKellyProduct k T) (B : C ⥤ D ⥤ E) (hB : rexBifunctors k C D E B) :
    ∃ G : P ⥤ E, rexFunctors k P E G ∧
      Nonempty (T ⋙ (Functor.whiskeringRight D P E).obj G ≅ B) := by
  have := h.isEquivalence E
  obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := (restrictRex k E T h.rexBifunctor).core)
    ⟨⟨B, hB⟩⟩
  exact ⟨X.of.obj, X.of.property,
    ⟨(rexBifunctors k C D E).ι.mapIso ((Core.inclusion _).mapIso e)⟩⟩

/-- A natural isomorphism between the composites of `T` with two right exact functors comes from
exactly one natural isomorphism between the functors. -/
theorem exists_natIso_of_isDeligneKellyProduct {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T)
    {F G : P ⥤ E} (hF : rexFunctors k P E F) (hG : rexFunctors k P E G)
    (β : T ⋙ (Functor.whiskeringRight D P E).obj F ≅
      T ⋙ (Functor.whiskeringRight D P E).obj G) :
    ∃! θ : F ≅ G, ∀ c d, θ.hom.app ((T.obj c).obj d) = (β.hom.app c).app d := by
  have := h.isEquivalence E
  let X : Core (rexFunctors k P E).FullSubcategory := ⟨⟨F, hF⟩⟩
  let X' : Core (rexFunctors k P E).FullSubcategory := ⟨⟨G, hG⟩⟩
  let Φ := (restrictRex k E T h.rexBifunctor).core
  let g : Φ.obj X ⟶ Φ.obj X' := ⟨ObjectProperty.isoMk _ β⟩
  obtain ⟨f, hf⟩ := Φ.map_surjective g
  have e : ∀ c d, ((rexFunctors k P E).ι.mapIso f.iso).hom.app ((T.obj c).obj d) =
      (β.hom.app c).app d := fun c d =>
    congrArg (fun t : Φ.obj X ⟶ Φ.obj X' => (t.iso.hom.hom.app c).app d) hf
  refine ⟨(rexFunctors k P E).ι.mapIso f.iso, e, fun θ hθ => ?_⟩
  let f' : X ⟶ X' := ⟨ObjectProperty.isoMk _ θ⟩
  have hff : f' = f := Φ.map_injective (Core.hom_ext (ObjectProperty.hom_ext _ (by
    ext c d
    exact (hθ c d).trans (e c d).symm)))
  rw [← hff]
  exact Iso.ext rfl

section Shear

variable [HasBinaryBiproducts E]

/-- The pointwise biproduct of two functors, the carrier of shear automorphisms. -/
noncomputable def biprodFunctor (F G : P ⥤ E) : P ⥤ E where
  obj p := F.obj p ⊞ G.obj p
  map f := biprod.map (F.map f) (G.map f)

omit [Linear k P] [Linear k E] [HasFiniteColimits E] in
/-- The shear endomorphism of `F ⊞ G` given by a family of morphisms from `F` to `G`, with
inverse the shear of the opposite family. -/
noncomputable def shearIso (F G : P ⥤ E) (p : P) (t : F.obj p ⟶ G.obj p) :
    F.obj p ⊞ G.obj p ≅ F.obj p ⊞ G.obj p where
  hom := 𝟙 _ + biprod.fst ≫ t ≫ biprod.inr
  inv := 𝟙 _ - biprod.fst ≫ t ≫ biprod.inr
  hom_inv_id := by simp
  inv_hom_id := by simp

omit [HasFiniteColimits E] in
/-- The pointwise biproduct of two right exact functors is right exact. -/
theorem rexFunctors_biprodFunctor {F G : P ⥤ E} (hF : rexFunctors k P E F)
    (hG : rexFunctors k P E G) : rexFunctors k P E (biprodFunctor F G) := by
  obtain ⟨_, _, _⟩ := hF
  obtain ⟨_, _, _⟩ := hG
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩,
      ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩⟩⟩
  · have key : biprod.map (F.map f + F.map g) (G.map f + G.map g) =
        biprod.map (F.map f) (G.map f) + biprod.map (F.map g) (G.map g) := by
      ext <;> simp
    change biprod.map (F.map (f + g)) (G.map (f + g)) = _
    rw [Functor.map_add, Functor.map_add]
    exact key
  · have key : biprod.map (r • F.map f) (r • G.map f) = r • biprod.map (F.map f) (G.map f) := by
      ext <;> simp
    change biprod.map (F.map (r • f)) (G.map (r • f)) = _
    rw [Functor.map_smul, Functor.map_smul]
    exact key
  · let sF (s : Cocone (K ⋙ biprodFunctor F G)) : Cocone (K ⋙ F) :=
      { pt := s.pt
        ι :=
          { app := fun j => biprod.inl ≫ s.ι.app j
            naturality := fun i j f => by
              have := s.ι.naturality f
              simp only [biprodFunctor, Functor.comp_obj, Functor.comp_map,
                Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this ⊢
              rw [← this, biprod.inl_map_assoc] } }
    let sG (s : Cocone (K ⋙ biprodFunctor F G)) : Cocone (K ⋙ G) :=
      { pt := s.pt
        ι :=
          { app := fun j => biprod.inr ≫ s.ι.app j
            naturality := fun i j f => by
              have := s.ι.naturality f
              simp only [biprodFunctor, Functor.comp_obj, Functor.comp_map,
                Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id] at this ⊢
              rw [← this, biprod.inr_map_assoc] } }
    exact
      { desc := fun s => biprod.desc ((isColimitOfPreserves F hc).desc (sF s))
          ((isColimitOfPreserves G hc).desc (sG s))
        fac := fun s j => by
          apply biprod.hom_ext'
          · have := (isColimitOfPreserves F hc).fac (sF s) j
            simp only [sF, Functor.mapCocone_ι_app] at this
            simp only [biprodFunctor, Functor.mapCocone_ι_app, biprod.inl_map_assoc,
              biprod.inl_desc]
            exact this
          · have := (isColimitOfPreserves G hc).fac (sG s) j
            simp only [sG, Functor.mapCocone_ι_app] at this
            simp only [biprodFunctor, Functor.mapCocone_ι_app, biprod.inr_map_assoc,
              biprod.inr_desc]
            exact this
        uniq := fun s m hm => by
          apply biprod.hom_ext'
          · rw [biprod.inl_desc]
            refine (isColimitOfPreserves F hc).uniq (sF s) _ fun j => ?_
            exact (biprod.inl_map_assoc (F.map (c.ι.app j)) (G.map (c.ι.app j)) _).symm.trans
              (congrArg (biprod.inl ≫ ·) (hm j))
          · rw [biprod.inr_desc]
            refine (isColimitOfPreserves G hc).uniq (sG s) _ fun j => ?_
            exact (biprod.inr_map_assoc (F.map (c.ι.app j)) (G.map (c.ι.app j)) _).symm.trans
              (congrArg (biprod.inr ≫ ·) (hm j)) }

/-- A natural transformation gives a shear automorphism of the pointwise biproduct. -/
noncomputable def shearNatIso {F G : P ⥤ E} (η : F ⟶ G) : biprodFunctor F G ≅ biprodFunctor F G :=
  NatIso.ofComponents (fun p => shearIso F G p (η.app p)) fun {p q} f => by
    simp [biprodFunctor, shearIso, η.naturality_assoc]

/-- Natural transformations between right exact functors out of a Deligne–Kelly product are
determined by their values on the products of objects. -/
theorem natTrans_ext_of_isDeligneKellyProduct {T : C ⥤ D ⥤ P} (h : IsDeligneKellyProduct k T)
    {F G : P ⥤ E} (hF : rexFunctors k P E F) (hG : rexFunctors k P E G) {η η' : F ⟶ G}
    (he : ∀ c d, η.app ((T.obj c).obj d) = η'.app ((T.obj c).obj d)) : η = η' := by
  have hH := rexFunctors_biprodFunctor hF hG
  obtain ⟨θ, -, huniq⟩ := exists_natIso_of_isDeligneKellyProduct h hH hH
    (Functor.isoWhiskerLeft T ((Functor.whiskeringRight D P E).mapIso (shearNatIso η)))
  have e : shearNatIso η = shearNatIso η' :=
    (huniq _ fun c d => rfl).trans (huniq _ fun c d => by
      change (shearIso F G _ (η'.app _)).hom = (shearIso F G _ (η.app _)).hom
      rw [he]).symm
  ext p
  have e' : (shearIso F G p (η.app p)).hom = (shearIso F G p (η'.app p)).hom :=
    congrArg (fun t : biprodFunctor F G ≅ biprodFunctor F G => t.hom.app p) e
  simpa [shearIso] using congrArg (fun t => biprod.inl ≫ t ≫ biprod.snd) e'

/-- A natural family of morphisms on the products of objects extends to a natural
transformation of right exact functors out of a Deligne–Kelly product. -/
theorem exists_natTrans_of_isDeligneKellyProduct {T : C ⥤ D ⥤ P}
    (h : IsDeligneKellyProduct k T) {F G : P ⥤ E} (hF : rexFunctors k P E F)
    (hG : rexFunctors k P E G)
    (β : T ⋙ (Functor.whiskeringRight D P E).obj F ⟶
      T ⋙ (Functor.whiskeringRight D P E).obj G) :
    ∃ η : F ⟶ G, ∀ c d, η.app ((T.obj c).obj d) = (β.app c).app d := by
  have hH := rexFunctors_biprodFunctor hF hG
  let B : T ⋙ (Functor.whiskeringRight D P E).obj (biprodFunctor F G) ≅
      T ⋙ (Functor.whiskeringRight D P E).obj (biprodFunctor F G) :=
    NatIso.ofComponents
      (fun c => NatIso.ofComponents (fun d => shearIso F G _ ((β.app c).app d)) fun {d d'} f => by
        have := (β.app c).naturality f
        simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map] at this
        simp [biprodFunctor, shearIso, reassoc_of% this])
      fun {c c'} f => by
        ext d
        have := congrArg (fun t => NatTrans.app t d) (β.naturality f)
        simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
          Functor.whiskeringRight_obj_map, NatTrans.comp_app, Functor.whiskerRight_app] at this
        simp [biprodFunctor, shearIso, reassoc_of% this]
  obtain ⟨θ, hθ, -⟩ := exists_natIso_of_isDeligneKellyProduct h hH hH B
  refine ⟨{ app := fun p => biprod.inl ≫ θ.hom.app p ≫ biprod.snd, naturality := ?_ },
    fun c d => ?_⟩
  · intro p q f
    have h1 := θ.hom.naturality f
    change F.map f ≫ biprod.inl ≫ θ.hom.app q ≫ biprod.snd = _
    erw [← biprod.inl_map_assoc (g := G.map f), reassoc_of% h1]
    simp [biprodFunctor]
  · have := hθ c d
    simp only at this ⊢
    rw [this]
    simp [B, shearIso, biprodFunctor]

end Shear

section Generation

/-- The objects that are quotients of finite sums of products of objects. -/
def boxQuotient (T : C ⥤ D ⥤ P) : ObjectProperty P := fun X =>
  ∃ (n : ℕ) (c : Fin n → C) (d : Fin n → D) (a : ∀ i, (T.obj (c i)).obj (d i) ⟶ X),
    ∀ {Z : P} (f g : X ⟶ Z), (∀ i, a i ≫ f = a i ≫ g) → f = g

omit [Preadditive C] [Preadditive D] [Preadditive P] in
/-- A finite colimit of quotients of finite sums of products of objects is again one. -/
theorem boxQuotient_of_isColimit (T : C ⥤ D ⥤ P) {J : Type} [SmallCategory J] [FinCategory J]
    {K : J ⥤ P} {c : Cocone K} (hc : IsColimit c) (hK : ∀ j, boxQuotient T (K.obj j)) :
    boxQuotient T c.pt := by
  classical
  choose n x y a ha using hK
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty ((Σ j, Fin (n j)) ≃ Fin m) := ⟨_, ⟨Fintype.equivFin _⟩⟩
  refine ⟨m, fun i => x _ (e.symm i).2, fun i => y _ (e.symm i).2,
    fun i => a _ (e.symm i).2 ≫ c.ι.app _, fun f g hfg => ?_⟩
  refine hc.hom_ext fun j => ha j _ _ fun t => ?_
  have key := hfg (e ⟨j, t⟩)
  simp only [Category.assoc] at key
  generalize hs : e.symm (e ⟨j, t⟩) = s at key
  rw [Equiv.symm_apply_apply] at hs
  subst hs
  exact key

omit [Preadditive C] [Preadditive D] [Preadditive P] in
/-- Being a quotient of a finite sum of products is invariant under isomorphism. -/
theorem boxQuotient_of_iso (T : C ⥤ D ⥤ P) {X Y : P} (e : X ≅ Y) (h : boxQuotient T X) :
    boxQuotient T Y := by
  obtain ⟨n, c, d, a, ha⟩ := h
  refine ⟨n, c, d, fun i => a i ≫ e.hom, fun f g hfg => ?_⟩
  exact (cancel_epi e.hom).1 (ha _ _ fun i => by simpa using hfg i)

variable {T : C ⥤ D ⥤ P}

/-- Every object of a Deligne–Kelly product is a quotient of a finite sum of products of
objects: these objects form a subcategory closed under finite colimits through which the
universal functor factors. -/
theorem exists_epi_of_isDeligneKellyProduct (h : IsDeligneKellyProduct k T) (X : P) :
    boxQuotient T X := by
  have := h.hasFiniteColimits
  have hcl : ∀ (J : Type) [SmallCategory J] [FinCategory J],
      (boxQuotient T).IsClosedUnderColimitsOfShape J :=
    fun J _ _ => .mk fun Y ⟨p⟩ => boxQuotient_of_isColimit T p.isColimit p.prop_diag_obj
  let Q := (boxQuotient T).FullSubcategory
  have hcre : ∀ (J : Type) [SmallCategory J] [FinCategory J],
      CreatesColimitsOfShape J (boxQuotient T).ι := fun J _ _ => inferInstance
  have hfc : HasFiniteColimits Q :=
    ⟨fun J _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape (boxQuotient T).ι⟩
  have hι : rexFunctors k Q P (boxQuotient T).ι :=
    ⟨inferInstance, inferInstance, ⟨fun J _ _ => inferInstance⟩⟩
  let B : C ⥤ D ⥤ Q :=
    { obj := fun c => (boxQuotient T).lift (T.obj c) fun d =>
        ⟨1, fun _ => c, fun _ => d, fun _ => 𝟙 _, fun f g hfg => by simpa using hfg 0⟩
      map := fun f =>
        { app := fun d => ObjectProperty.homMk ((T.map f).app d)
          naturality := fun d d' g => ObjectProperty.hom_ext _ ((T.map f).naturality g) }
      map_id := fun c => by ext d; exact congrArg (fun t => NatTrans.app t d) (T.map_id c)
      map_comp := fun f g => by
        ext d; exact congrArg (fun t => NatTrans.app t d) (T.map_comp f g) }
  have hB : rexBifunctors k C D Q B := by
    have hrex : ∀ {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] (F : A ⥤ Q),
        rexFunctors k A P (F ⋙ (boxQuotient T).ι) → rexFunctors k A Q F := by
      intro A _ _ _ F ⟨h₁, h₂, h₃⟩
      refine ⟨⟨fun {_ _ f g} => ObjectProperty.hom_ext _ (h₁.map_add (f := f) (g := g))⟩,
        ⟨fun f r => ObjectProperty.hom_ext _ (h₂.map_smul f r)⟩, ⟨fun J _ _ => ?_⟩⟩
      exact preservesColimitsOfShape_of_reflects_of_preserves F (boxQuotient T).ι
    exact ⟨fun c => hrex _ (h.rexBifunctor.1 c), fun d => hrex _ (h.rexBifunctor.2 d)⟩
  obtain ⟨G, hG, ⟨i⟩⟩ := exists_factorization_of_isDeligneKellyProduct h B hB
  obtain ⟨θ, -, -⟩ := exists_natIso_of_isDeligneKellyProduct h
    (rexFunctors_comp k P hG hι) (⟨inferInstance, inferInstance, inferInstance⟩ :
      rexFunctors k P P (𝟭 P))
    (Functor.isoWhiskerRight i ((Functor.whiskeringRight D Q P).obj (boxQuotient T).ι))
  exact boxQuotient_of_iso T (θ.app X) (G.obj X).property

/-- A projective object of a Deligne–Kelly product is a retract of a finite sum of products of
objects. -/
theorem exists_retract_of_projective (h : IsDeligneKellyProduct k T) (U : P) [Projective U] :
    ∃ (n : ℕ) (c : Fin n → C) (d : Fin n → D) (a : ∀ i, U ⟶ (T.obj (c i)).obj (d i))
      (b : ∀ i, (T.obj (c i)).obj (d i) ⟶ U), ∑ i, a i ≫ b i = 𝟙 U := by
  obtain ⟨n, c, d, b, hb⟩ := exists_epi_of_isDeligneKellyProduct h U
  have := h.hasFiniteColimits
  have : HasFiniteBiproducts P := HasFiniteBiproducts.of_hasFiniteCoproducts
  let S : Fin n → P := fun i => (T.obj (c i)).obj (d i)
  have : Epi (biproduct.desc (f := S) b) :=
    ⟨fun f g hfg => hb f g fun i => by
      simpa [S, biproduct.ι_desc_assoc] using congrArg (biproduct.ι S i ≫ ·) hfg⟩
  refine ⟨n, c, d, fun i => Projective.factorThru (𝟙 U) (biproduct.desc (f := S) b) ≫
    biproduct.π S i, b, ?_⟩
  calc _ = Projective.factorThru (𝟙 U) (biproduct.desc (f := S) b) ≫
        ∑ i, biproduct.π S i ≫ b i := by simp [Preadditive.comp_sum, S]
    _ = _ := by rw [← biproduct.desc_eq, Projective.factorThru_comp]

end Generation

end HigherFusion
