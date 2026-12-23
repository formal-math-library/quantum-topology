/-
The Deligne–Kelly product of semisimple categories.
-/
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.TensorCat.DeligneKelly
import Mathlib.CategoryTheory.Preadditive.LeftExact
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The Deligne–Kelly product of semisimple categories

An additive functor out of a locally finite semisimple category preserves finite colimits,
whatever its target, since every cokernel splits. So over an algebraically closed field the
completion under finite direct sums of two such categories is their product in the 2-category
of finitely cocomplete categories, and in every such product the pure tensors generate up to
direct summands and have sums of pure tensors as morphisms.

* `HigherFusion.preservesFiniteColimits_of_isSemisimple`: the exactness.
* `HigherFusion.isDeligneKellyProduct_of_isDeligneProduct`: the completion under sums is a
  Deligne–Kelly product.
* `HigherFusion.exists_retract_pure_tensors`, `HigherFusion.exists_sum_pure_tensors`: the objects
  and the morphisms of a Deligne–Kelly product of semisimple categories.
-/

noncomputable section

universe w v v' u u'

open CategoryTheory CategoryTheory.Limits TensorCat

namespace HigherFusion

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

include k in
/-- An additive functor out of a locally finite semisimple category preserves finite colimits:
every cokernel in the source is split. -/
theorem preservesFiniteColimits_of_isSemisimple [IsLocallyFinite k C] [IsSemisimple C]
    {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D] (F : C ⥤ D) [F.Additive] :
    PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hproj : ∀ X : C, Projective X := fun X =>
    CategoryTheory.Semisimple.projective_of_isSemisimple
      (fun X => IsSemisimple.isSemisimpleObject X) X
  have : ∀ {X Y : C} (f : X ⟶ Y), PreservesColimit (parallelPair f 0) F := fun {X Y} f => by
    have := hproj (cokernel f)
    obtain ⟨s, hs⟩ : ∃ s : cokernel f ⟶ Y, s ≫ cokernel.π f = 𝟙 _ :=
      ⟨_, Projective.factorThru_comp (𝟙 (cokernel f)) (cokernel.π f)⟩
    have := hproj (Abelian.image f)
    have hh : (𝟙 Y - cokernel.π f ≫ s) ≫ cokernel.π f = 0 := by
      rw [Preadditive.sub_comp, Category.assoc, hs, Category.comp_id, Category.id_comp, sub_self]
    let t : Y ⟶ Abelian.image f := kernel.lift _ _ hh
    have ht : (t ≫ Projective.factorThru (𝟙 (Abelian.image f)) (Abelian.factorThruImage f)) ≫ f =
        𝟙 Y - cokernel.π f ≫ s := by
      conv_lhs => enter [2]; rw [← Abelian.image.fac f]
      rw [Category.assoc, Projective.factorThru_comp_assoc, Category.id_comp]
      exact kernel.lift_ι _ _ _
    have hfπ : F.map f ≫ F.map (cokernel.π f) = 0 := by
      rw [← F.map_comp, cokernel.condition, F.map_zero]
    have key : ∀ {Z : D} (h : F.obj Y ⟶ Z), F.map f ≫ h = 0 →
        F.map (cokernel.π f) ≫ F.map s ≫ h = h := fun {Z} h hh' => by
      have h1 := congrArg (fun z => F.map z ≫ h) ht
      simp only [F.map_comp, F.map_sub, F.map_id, Category.assoc, hh', comp_zero,
        Preadditive.sub_comp, Category.id_comp] at h1
      exact (sub_eq_zero.1 h1.symm).symm
    have hcol : IsColimit (CokernelCofork.ofπ (F.map (cokernel.π f)) hfπ) :=
      CokernelCofork.IsColimit.ofπ _ hfπ (fun h _ => F.map s ≫ h) (fun h hh' => key h hh')
        fun h hh' m hm => by
          rw [← hm, ← F.map_comp_assoc, hs, F.map_id, Category.id_comp]
    exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel f)
      ((CokernelCofork.isColimitMapCoconeEquiv _ F).symm hcol)
  exact Functor.preservesFiniteColimits_of_preservesCokernels F

section Product

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]
  {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E] [HasFiniteColimits E]

/-- A finitely cocomplete preadditive category has finite biproducts. -/
theorem hasFiniteBiproducts_of_hasFiniteColimits : HasFiniteBiproducts E :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

include k in
/-- A functor of two variables that is linear in each, out of semisimple categories, is right
exact in each. -/
theorem rexBifunctors_of_isBilinearCurried (B : C ⥤ D ⥤ E) [IsBilinearCurried k B] :
    rexBifunctors k C D E B := by
  have := hasFiniteBiproducts_of_hasFiniteColimits (E := E)
  refine ⟨fun x => ?_, fun y => ?_⟩
  · have := IsBilinearCurried.additive_obj (k := k) B x
    exact ⟨this, IsBilinearCurried.linear_obj (k := k) B x,
      preservesFiniteColimits_of_isSemisimple (k := k) _⟩
  · have := IsBilinearCurried.additive_obj (k := k) B.flip y
    exact ⟨this, IsBilinearCurried.linear_obj (k := k) B.flip y,
      preservesFiniteColimits_of_isSemisimple (k := k) _⟩

omit [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]
  [HasFiniteColimits E] in
/-- A functor of two variables that is right exact in each is linear in each. -/
theorem isBilinearCurried_of_rexBifunctors {B : C ⥤ D ⥤ E} (h : rexBifunctors k C D E B) :
    IsBilinearCurried k B where
  add_left {x x'} f f' y := (h.2 y).1.map_add
  smul_left {x x'} a f y := by
    have := (h.2 y).2.1
    exact (B.flip.obj y).map_smul a f
  add_right x _ _ g g' := (h.1 x).1.map_add
  smul_right x _ _ a g := by
    have := (h.1 x).2.1
    exact (B.obj x).map_smul a g

end Product

section Semisimple

variable [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [IsLocallyFinite k C] [IsSemisimple C] [IsLocallyFinite k D] [IsSemisimple D]

/-- The lists of pairs of objects of two locally finite semisimple categories are locally finite
and semisimple. -/
theorem isLocallyFinite_and_isSemisimple_deligneSum :
    IsLocallyFinite k (DeligneSum k C D) ∧ IsSemisimple (DeligneSum k C D) := by
  have hT := DeligneSum.isDeligneProduct_box k C D
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  have := hT.hasFiniteBiproducts
  let S : TensorCat.SimpleClass C × TensorCat.SimpleClass D → DeligneSum k C D :=
    fun p => (DeligneSum.box k C D).obj (p.1.out, p.2.out)
  have o : HomOrthogonal S :=
    hT.homOrthogonal TensorCat.SimpleClass.homOrthogonal_out TensorCat.SimpleClass.homOrthogonal_out
  have hsC : ∀ (a : TensorCat.SimpleClass C) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙
      a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have hsD : ∀ (a : TensorCat.SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙
      a.out := fun a f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple k a.out inferInstance f
  have hschur := SemisimpleAbelian.eq_zero_or_isIso_of_split k S
    (fun p => hT.exists_eq_smul_id (hsC p.1) (hsD p.2)) fun i j hij f => o.eq_zero hij f
  have hdec : ∀ X : DeligneSum k C D, ∃ (n : ℕ) (c : Fin n → TensorCat.SimpleClass C ×
      TensorCat.SimpleClass D)
      (b : Bicone fun a => S (c a)), Nonempty b.IsBilimit ∧ Nonempty (X ≅ b.pt) := fun X => by
    obtain ⟨DX⟩ := hT.nonempty_decomposition TensorCat.SimpleClass.homOrthogonal_out
      TensorCat.SimpleClass.homOrthogonal_out hsC hsD (TensorCat.nonempty_decomposition_out k)
      (TensorCat.nonempty_decomposition_out k) X
    obtain ⟨b, hb, hbil⟩ := DX.exists_bicone
    exact ⟨DX.n, DX.idx, b, hbil, ⟨eqToIso hb.symm⟩⟩
  refine ⟨SemisimpleAbelian.isLocallyFinite_of_family k S hschur (fun i j => ?_) hdec,
    SemisimpleAbelian.isSemisimple_of_family S hschur hdec⟩
  exact DeligneSum.finiteDimensional_hom k C D (IsLocallyFinite.finite_hom (k := k) (C := C))
    (IsLocallyFinite.finite_hom (k := k) (C := D)) (S i) (S j)

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

omit [IsAlgClosed k] in
/-- The completion of two semisimple categories under finite direct sums, semisimple and locally
finite itself, is their product in the 2-category of finitely cocomplete categories. -/
theorem isDeligneKellyProduct_of_isDeligneProduct [IsLocallyFinite k P] [IsSemisimple P]
    {T : C × D ⥤ P} (h : IsDeligneProduct k T) :
    IsDeligneKellyProduct k (Functor.curry.obj T) := by
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := P)
  subst hab
  have := h.isBilinearCurried
  refine ⟨inferInstance, rexBifunctors_of_isBilinearCurried (Functor.curry.obj T),
    fun L _ _ _ _ => ?_⟩
  have := hasFiniteBiproducts_of_hasFiniteColimits (E := L)
  let Φ := restrictRex k L (Functor.curry.obj T)
    (rexBifunctors_of_isBilinearCurried (k := k) (Functor.curry.obj T))
  have hfaith : Φ.Faithful := ⟨fun {G G'} α β hαβ => by
    have := G.property.1
    apply ObjectProperty.hom_ext
    exact IsDeligneProduct.app_ext (k := k) G.obj G'.obj h fun p =>
      congrArg (fun t => (t.hom.app p.1).app p.2) hαβ⟩
  have hfull : Φ.Full := ⟨fun {G G'} τ => by
    have := G.property.1
    have := G'.property.1
    let θ : ∀ p : C × D, G.obj.obj (T.obj p) ⟶ G'.obj.obj (T.obj p) :=
      fun p => (τ.hom.app p.1).app p.2
    have hθ : ∀ {p q : C × D} (f : p ⟶ q),
        G.obj.map (T.map f) ≫ θ q = θ p ≫ G'.obj.map (T.map f) := fun {p q} f => by
      have h1 := congrArg (fun t => t.app p.2) (τ.hom.naturality f.1)
      have h2 := (τ.hom.app q.1).naturality f.2
      change G.obj.map (T.map (Prod.mkHom f.1 (𝟙 p.2))) ≫ θ (q.1, p.2) =
        θ p ≫ G'.obj.map (T.map (Prod.mkHom f.1 (𝟙 p.2))) at h1
      change G.obj.map (T.map (Prod.mkHom (𝟙 q.1) f.2)) ≫ θ q =
        θ (q.1, p.2) ≫ G'.obj.map (T.map (Prod.mkHom (𝟙 q.1) f.2)) at h2
      have e : f = (show p ⟶ (q.1, p.2) from Prod.mkHom f.1 (𝟙 p.2)) ≫
          (show (q.1, p.2) ⟶ q from Prod.mkHom (𝟙 q.1) f.2) :=
        Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
      rw [e, T.map_comp, G.obj.map_comp, G'.obj.map_comp, Category.assoc, h2,
        reassoc_of% h1]
    refine ⟨⟨IsDeligneProduct.extend (k := k) G.obj G'.obj θ h hθ⟩, ?_⟩
    refine ObjectProperty.hom_ext (h := NatTrans.ext (funext fun x => NatTrans.ext
      (funext fun y => ?_)))
    exact IsDeligneProduct.extend_app_obj (k := k) G.obj G'.obj θ h hθ (x, y)⟩
  have hess : Φ.EssSurj := ⟨fun B => by
    have := isBilinearCurried_of_rexBifunctors B.property
    obtain ⟨G, _, _, _, ⟨i⟩⟩ :=
      h.exists_functor_isEquivalence (DeligneSum.isDeligneProduct_box k C D)
    let H : P ⥤ L := G ⋙ DeligneSum.extend (k := k) B.obj
    refine ⟨⟨H, inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple (k := k) H⟩, ⟨ObjectProperty.isoMk _ ?_⟩⟩
    exact Functor.curry.mapIso ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i _ ≪≫ eqToIso (DeligneSum.box_comp_extend (k := k) B.obj)) ≪≫
      (Functor.currying.unitIso.app B.obj).symm⟩
  exact
    { faithful := ⟨fun {X Y} f g hfg => Core.hom_ext (Φ.map_injective
        (congrArg (fun t : CoreHom _ _ => t.iso.hom) hfg))⟩
      full := ⟨fun {X Y} g => ⟨⟨Φ.preimageIso g.iso⟩, Core.hom_ext (Φ.map_preimage g.iso.hom)⟩⟩
      essSurj := ⟨fun B => ⟨⟨Φ.objPreimage B.of⟩, ⟨Core.isoMk (Φ.objObjPreimageIso B.of)⟩⟩⟩ }

variable [HasFiniteBiproducts P] {T : C ⥤ D ⥤ P}

/-- A Deligne–Kelly product of semisimple categories is the image of the lists of pairs: the
extension of `T` to them has a section up to isomorphism, which takes a pure tensor to the
one-member list of its factors. -/
theorem exists_section_extend (hT : IsDeligneKellyProduct k T) :
    letI := isBilinearCurried_of_rexBifunctors hT.rexBifunctor
    ∃ (G : P ⥤ DeligneSum k C D) (e : ∀ x y,
      G.obj ((T.obj x).obj y) ≅ (DeligneSum.box k C D).obj (x, y))
      (θ : G ⋙ DeligneSum.extend (k := k) T ≅ 𝟭 P),
      ∀ x y, θ.hom.app ((T.obj x).obj y) = (DeligneSum.extend (k := k) T).map (e x y).hom := by
  let _ := isBilinearCurried_of_rexBifunctors hT.rexBifunctor
  have := hT.hasFiniteColimits
  obtain ⟨_, _⟩ := isLocallyFinite_and_isSemisimple_deligneSum (k := k) (C := C) (D := D)
  have hS := isDeligneKellyProduct_of_isDeligneProduct (DeligneSum.isDeligneProduct_box k C D)
  have := hS.hasFiniteColimits
  have h₁ := hT.isEquivalence (DeligneSum k C D)
  have h₂ := hT.isEquivalence P
  let B : Core (rexBifunctors k C D (DeligneSum k C D)).FullSubcategory :=
    ⟨⟨DeligneSum.boxCurried k C D, hS.rexBifunctor⟩⟩
  obtain ⟨⟨G⟩, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (restrictRex k (DeligneSum k C D) T hT.rexBifunctor).core) B
  have := G.property.1
  have := G.property.2.1
  let L := DeligneSum.extend (k := k) T
  have hGL : rexFunctors k P P (G.obj ⋙ L) := rexFunctors_comp k P G.property
    ⟨inferInstance, inferInstance, preservesFiniteColimits_of_isSemisimple (k := k) L⟩
  let e' : T ⋙ (Functor.whiskeringRight D P _).obj G.obj ≅ DeligneSum.boxCurried k C D :=
    (ObjectProperty.ι _).mapIso ((Core.inclusion _).mapIso e)
  let φ : T ⋙ (Functor.whiskeringRight D P P).obj (G.obj ⋙ L) ≅
      T ⋙ (Functor.whiskeringRight D P P).obj (𝟭 P) :=
    NatIso.ofComponents
      (fun x => NatIso.ofComponents (fun y => L.mapIso ((e'.app x).app y))
        fun {y y'} g => by
          change L.map (G.obj.map ((T.obj x).map g)) ≫ L.map ((e'.hom.app x).app y') =
            L.map ((e'.hom.app x).app y) ≫ (T.obj x).map g
          have hn := congrArg L.map ((e'.hom.app x).naturality g)
          rw [L.map_comp, L.map_comp] at hn
          refine hn.trans (congrArg (L.map ((e'.hom.app x).app y) ≫ ·) ?_)
          exact (DeligneSum.extend_map_box (k := k) T (𝟙 x) g).trans (by simp; rfl))
      fun {x x'} f => by
        ext y
        change L.map (G.obj.map ((T.map f).app y)) ≫ L.map ((e'.hom.app x').app y) =
          L.map ((e'.hom.app x).app y) ≫ (T.map f).app y
        have hn := congrArg (fun z => L.map (z.app y)) (e'.hom.naturality f)
        simp only [NatTrans.comp_app, L.map_comp] at hn
        refine hn.trans (congrArg (L.map ((e'.hom.app x).app y) ≫ ·) ?_)
        exact (DeligneSum.extend_map_box (k := k) T f (𝟙 y)).trans (by simp; rfl)
  let X : Core (rexFunctors k P P).FullSubcategory := ⟨⟨G.obj ⋙ L, hGL⟩⟩
  let X' : Core (rexFunctors k P P).FullSubcategory :=
    ⟨⟨𝟭 P, inferInstance, inferInstance, inferInstance⟩⟩
  let i : (restrictRex k P T hT.rexBifunctor).core.obj X ≅
      (restrictRex k P T hT.rexBifunctor).core.obj X' := Core.isoMk (ObjectProperty.isoMk _ φ)
  let ψ : { j : X ≅ X' // (restrictRex k P T hT.rexBifunctor).core.map j.hom = i.hom } :=
    ⟨(restrictRex k P T hT.rexBifunctor).core.preimageIso i, Functor.map_preimage _ _⟩
  exact ⟨G.obj, fun x y => (e'.app x).app y,
    (ObjectProperty.ι _).mapIso ((Core.inclusion _).mapIso ψ.1), fun x y =>
      (congrArg (fun t : CoreHom _ _ => ((t.iso.hom.hom).app x).app y) ψ.2).trans rfl⟩

/-- In a Deligne–Kelly product of semisimple categories every object is a direct summand of a
finite sum of pure tensors. -/
theorem exists_retract_pure_tensors (hT : IsDeligneKellyProduct k T) (Z : P) :
    ∃ (n : ℕ) (p : Fin n → C) (q : Fin n → D) (ι : ∀ i, Z ⟶ (T.obj (p i)).obj (q i))
      (π : ∀ i, (T.obj (p i)).obj (q i) ⟶ Z), ∑ i, ι i ≫ π i = 𝟙 Z := by
  let _ := isBilinearCurried_of_rexBifunctors hT.rexBifunctor
  let L := DeligneSum.extend (k := k) T
  obtain ⟨G, -, θ, -⟩ := exists_section_extend hT
  obtain ⟨n, p, q, ι, π, hsum⟩ :=
    (DeligneSum.isDeligneProduct_box k C D).exists_sum_comp_eq_id (G.obj Z)
  refine ⟨n, p, q, fun i => θ.inv.app Z ≫ L.map (ι i), fun i => L.map (π i) ≫ θ.hom.app Z, ?_⟩
  change ∑ i, (θ.inv.app Z ≫ L.map (ι i)) ≫ L.map (π i) ≫ θ.hom.app Z = 𝟙 Z
  have h : ∀ i, (θ.inv.app Z ≫ L.map (ι i)) ≫ L.map (π i) ≫ θ.hom.app Z =
      θ.inv.app Z ≫ L.map (ι i ≫ π i) ≫ θ.hom.app Z := fun i => by simp [L]
  rw [Finset.sum_congr rfl fun i _ => h i, ← Preadditive.comp_sum, ← Preadditive.sum_comp,
    ← L.map_sum, hsum, L.map_id]
  exact (congrArg (θ.inv.app Z ≫ ·) (Category.id_comp _)).trans (θ.inv_hom_id_app Z)

/-- In a Deligne–Kelly product of semisimple categories every morphism between pure tensors is a
sum of pure tensors of morphisms. -/
theorem exists_sum_pure_tensors (hT : IsDeligneKellyProduct k T) {x p : C} {y q : D}
    (u : (T.obj x).obj y ⟶ (T.obj p).obj q) :
    ∃ (n : ℕ) (f : Fin n → (x ⟶ p)) (g : Fin n → (y ⟶ q)),
      u = ∑ i, (T.map (f i)).app y ≫ (T.obj p).map (g i) := by
  let _ := isBilinearCurried_of_rexBifunctors hT.rexBifunctor
  let L := DeligneSum.extend (k := k) T
  obtain ⟨G, e, θ, hθ⟩ := exists_section_extend hT
  obtain ⟨ε, hε⟩ := (DeligneSum.isDeligneProduct_box k C D).exists_homEquiv x p y q
  obtain ⟨n, f, g, hw⟩ : ∃ (n : ℕ) (f : Fin n → (x ⟶ p)) (g : Fin n → (y ⟶ q)),
      ε.symm ((e x y).inv ≫ G.map u ≫ (e p q).hom) = ∑ i, f i ⊗ₜ[k] g i := by
    obtain ⟨S, hS⟩ :=
      TensorProduct.exists_finset (ε.symm ((e x y).inv ≫ G.map u ≫ (e p q).hom))
    exact ⟨S.card, fun i => (S.equivFin.symm i).1.1, fun i => (S.equivFin.symm i).1.2, hS.trans
      ((S.sum_coe_sort _).symm.trans (S.equivFin.symm.sum_comp fun z => z.1.1 ⊗ₜ[k] z.1.2).symm)⟩
  refine ⟨n, f, g, ?_⟩
  have hu : L.map ((e x y).inv ≫ G.map u ≫ (e p q).hom) = u := by
    rw [L.map_comp, L.map_comp, ← hθ p q]
    have hn : L.map (G.map u) ≫ θ.hom.app _ = L.map (e x y).hom ≫ u :=
      (θ.hom.naturality u).trans (congrArg (· ≫ u) (hθ x y))
    refine (congrArg (L.map (e x y).inv ≫ ·) hn).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ u) (L.mapIso (e x y)).inv_hom_id).trans (Category.id_comp u))
  conv_lhs => rw [← hu, ← ε.apply_symm_apply ((e x y).inv ≫ G.map u ≫ (e p q).hom), hw]
  simp only [map_sum, Functor.map_sum, hε]
  exact Finset.sum_congr rfl fun i _ => DeligneSum.extend_map_box (k := k) T (f i) (g i)

end Semisimple

end HigherFusion
