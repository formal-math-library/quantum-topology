import Canon.Lemmas.LanglandsSatake.Convolution.ClopenProjection
import Canon.Lemmas.LanglandsSatake.Convolution.PartBicone
import Canon.Lemmas.LanglandsSatake.Convolution.PartBound

/-!
# The shifted parts together give the direct image

For a smooth morphism `f : X ⟶ Y` and finitely many relative dimensions `r a` exhausting those
that occur, a module is the sum of its extensions from the parts, and the right adjoint of the
inverse image takes their sum with the shifts `r a - δ` to the de Rham direct image of the module
shifted by `-δ`. This compares the universal families of classes with the direct image.

## Main results

* `LanglandsSatake.nonempty_parts_biproduct_iso`
* `LanglandsSatake.exists_kInjectiveDerived_parts_iso`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Split

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- **A module is the sum of its extensions from finitely many disjoint closed opens covering the
space.** -/
theorem nonempty_parts_biproduct_iso {κ : Type} [Finite κ] {P : κ → Opens T}
    (hP : ∀ a, IsClosed (P a : Set T)) (hd : Pairwise fun a b => P a ⊓ P b = ⊥)
    (hc : ⨆ a, P a = ⊤) (M : SheafOfModules.{u} R) :
    Nonempty ((⨁ fun a => (extendFromOpen (P a) R).obj M) ≅ M) := by
  have := Fintype.ofFinite κ
  classical
  let u a := (extendFromOpenUnit (P a) R).app M
  let s a := extendFromClopenSection R (hP a) M
  refine ⟨⟨biproduct.desc s, biproduct.lift u, ?_, ?_⟩⟩
  · refine biproduct.hom_ext _ _ fun b => biproduct.hom_ext' _ _ fun a => ?_
    rw [Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc, Category.id_comp]
    by_cases hab : a = b
    · subst hab
      rw [biproduct.ι_π_self, extendFromClopenSection_unit]
    · rw [biproduct.ι_π_ne _ hab]
      have h1 : s a ≫ (clopenProjection R (hP a)).app M = s a := by
        change s a ≫ u a ≫ s a = s a
        rw [← Category.assoc, extendFromClopenSection_unit, Category.id_comp]
      have h2 : (clopenProjection R (hP a)).app M ≫ (clopenProjection R (hP b)).app M = 0 := by
        rw [← NatTrans.comp_app, clopenProjection_comp,
          clopenProjection_congr (hd hab) _ (by rw [Opens.coe_bot]; exact isClosed_empty),
          clopenProjection_bot]
        rfl
      show s a ≫ u b = 0
      rw [← h1, ← show (clopenProjection R (hP b)).app M ≫ u b = u b from
        clopenProjection_unit (hP b) M]
      rw [Category.assoc, reassoc_of% h2, zero_comp, comp_zero]
  · rw [biproduct.lift_desc]
    have htop : (Finset.univ : Finset κ).sup P = ⊤ := by rw [Finset.sup_univ_eq_iSup, hc]
    have h := sum_clopenProjection (R := R) Finset.univ hP hd
      (by rw [htop, Opens.coe_top]; exact isClosed_univ)
    rw [clopenProjection_congr htop _ (by rw [Opens.coe_top]; exact isClosed_univ),
      clopenProjection_top] at h
    exact (NatTrans.app_sum _ _ _).symm.trans (congrArg (fun τ => τ.app M) h)

end Split

section Natural

variable {A : Type*} [Category A] [Preadditive A] {D E : Type*} [Category D] [Category E]
  [Preadditive D] [Preadditive E] [HasFiniteBiproducts A] [HasFiniteBiproducts D]
  [HasFiniteBiproducts E] {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Functorial parts with functorial isomorphisms give a functorial isomorphism of the totals. -/
theorem exists_natural_iso_of_parts (R : D ⥤ E) [R.Additive] (G : A ⥤ E) [G.Additive]
    (Q : κ → A ⥤ A) (T : κ → A ⥤ D) (p : ∀ a, 𝟭 A ⟶ Q a) (s : ∀ a, Q a ⟶ 𝟭 A)
    (hsp : ∀ N a b, (s a).app N ≫ (p b).app N =
      if h : a = b then eqToHom (congrArg (fun c => (Q c).obj N) h) else 0)
    (htot : ∀ N, ∑ a, (p a).app N ≫ (s a).app N = 𝟙 N) (ε : ∀ a, T a ⋙ R ≅ Q a ⋙ G) :
    ∃ e : ∀ N, R.obj (⨁ fun a => (T a).obj N) ≅ G.obj N,
      ∀ {N N'} (g : N ⟶ N'), R.map (biproduct.map fun a => (T a).map g) ≫ (e N').hom =
        (e N).hom ≫ G.map g := by
  let eN : ∀ N : A, ⨁ (fun a => (Q a).obj N) ≅ N := fun N =>
    { hom := biproduct.desc fun a => (s a).app N
      inv := biproduct.lift fun a => (p a).app N
      hom_inv_id := biproduct.hom_ext _ _ fun b => biproduct.hom_ext' _ _ fun a => by
        simp [hsp, biproduct.ι_π]
      inv_hom_id := by rw [biproduct.lift_desc]; exact htot N }
  let e : ∀ N, R.obj (⨁ fun a => (T a).obj N) ≅ G.obj N := fun N =>
    R.mapBiproduct _ ≪≫ biproduct.mapIso (fun a => (ε a).app N) ≪≫
      (G.mapBiproduct fun a => (Q a).obj N).symm ≪≫ G.mapIso (eN N)
  refine ⟨e, fun {N N'} g => ?_⟩
  have he : ∀ M, (e M).hom = ∑ a, R.map (biproduct.π _ a) ≫ (ε a).hom.app M ≫
      G.map ((s a).app M) := fun M => by
    simp only [e, eN, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, biproduct.mapIso_hom,
      Functor.mapBiproduct_hom, Functor.mapBiproduct_inv, Iso.app_hom]
    erw [← Category.assoc, biproduct.lift_map, ← Category.assoc, biproduct.lift_desc,
      Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Category.assoc, Category.assoc, ← G.map_comp]
    exact congrArg (fun t => R.map _ ≫ (ε a).hom.app M ≫ G.map t) (biproduct.ι_desc _ _)
  rw [he, he, Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hn := (ε a).hom.naturality g
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, ← R.map_comp, biproduct.map_π, R.map_comp, Category.assoc,
    reassoc_of% hn, ← G.map_comp]
  simp

/-- Functorial parts with isomorphisms up to shifts give a functorial isomorphism of the sum of
the shifted parts with a shift of the total. -/
theorem exists_natural_iso_of_shifted_parts [HasShift D ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive] (S : A ⥤ D)
    [S.Additive] (R : D ⥤ E) [R.Additive] [R.CommShift ℤ] (F : D ⥤ E) [F.Additive]
    (Q : κ → A ⥤ A) (r : κ → ℤ) (δ : ℤ) (p : ∀ a, 𝟭 A ⟶ Q a) (s : ∀ a, Q a ⟶ 𝟭 A)
    (hsp : ∀ N a b, (s a).app N ≫ (p b).app N =
      if h : a = b then eqToHom (congrArg (fun c => (Q c).obj N) h) else 0)
    (htot : ∀ N, ∑ a, (p a).app N ≫ (s a).app N = 𝟙 N)
    (π : ∀ a, Q a ⋙ S ⋙ R ≅ Q a ⋙ S ⋙ F ⋙ shiftFunctor E (-r a)) :
    ∃ e : ∀ N, R.obj (⨁ fun a => (S.obj ((Q a).obj N))⟦r a - δ⟧) ≅ (F.obj (S.obj N))⟦-δ⟧,
      ∀ {N N'} (g : N ⟶ N'), R.map (biproduct.map fun a => (S.map ((Q a).map g))⟦r a - δ⟧' ) ≫
        (e N').hom = (e N).hom ≫ (F.map (S.map g))⟦-δ⟧' :=
  exists_natural_iso_of_parts R (S ⋙ F ⋙ shiftFunctor E (-δ)) Q
    (fun a => Q a ⋙ S ⋙ shiftFunctor D (r a - δ)) p s hsp htot fun a =>
      Functor.isoWhiskerLeft (Q a) (Functor.isoWhiskerLeft S (R.commShiftIso (r a - δ))) ≪≫
        Functor.isoWhiskerRight (π a) (shiftFunctor E (r a - δ)) ≪≫
        Functor.isoWhiskerLeft (Q a) (Functor.isoWhiskerLeft (S ⋙ F)
          (shiftFunctorAdd' E (-r a) (r a - δ) (-δ) (by omega)).symm)

end Natural

section Clopen

variable {T : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {D E : Type*} [Category D] [Category E] [Preadditive D] [Preadditive E]
  [HasFiniteBiproducts D] [HasFiniteBiproducts E] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
  {κ : Type} [Fintype κ]

/-- The sum of the shifted extensions from disjoint closed opens covering the space goes to a
shift of the image of the module, when each extension goes to a shift of its image. -/
theorem exists_natural_iso_of_clopen_parts (S : SheafOfModules.{u} O ⥤ D) [S.Additive] (R : D ⥤ E)
    [R.Additive] [R.CommShift ℤ] (F : D ⥤ E) [F.Additive] (U : κ → Opens T)
    (hU : ∀ a, IsClosed (U a : Set T)) (hd : Pairwise fun a b => U a ⊓ U b = ⊥)
    (hc : ⨆ a, U a = ⊤) (r : κ → ℤ) (δ : ℤ)
    (π : ∀ a, extendFromOpen (U a) O ⋙ S ⋙ R ≅
      extendFromOpen (U a) O ⋙ S ⋙ F ⋙ shiftFunctor E (-r a)) :
    ∃ e : ∀ N, R.obj (⨁ fun a => (S.obj ((extendFromOpen (U a) O).obj N))⟦r a - δ⟧) ≅
        (F.obj (S.obj N))⟦-δ⟧,
      ∀ {N N'} (g : N ⟶ N'), R.map (biproduct.map fun a =>
          (S.map ((extendFromOpen (U a) O).map g))⟦r a - δ⟧' ) ≫
        (e N').hom = (e N).hom ≫ (F.map (S.map g))⟦-δ⟧' := by
  classical
  exact exists_natural_iso_of_shifted_parts S R F (fun a => extendFromOpen (U a) O) r δ
    (fun a => extendFromOpenUnit (U a) O)
    (fun a => { app := fun N => extendFromClopenSection O (hU a) N
                naturality := fun _ _ g => extendFromClopenSection_naturality O (hU a) g })
    (fun N => (partBicone hU hd N).ι_π)
    (fun N => IsBilimit.total (isBilimitPartBicone hU hd hc N)) π

end Clopen

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y) [Smooth f.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]

/-- **`RHom(D_{X→Y}, ⊕ (e_{U_r} N)[r - δ]) ≅ (f_* N)[-δ]`**, the sum over the relative dimensions
that occur, naturally in `N`. -/
theorem exists_kInjectiveDerived_parts_iso (δ : ℤ) {κ : Type} [Fintype κ] {r : κ → ℤ}
    (hr : Function.Injective r) (hr' : ∀ i, relativeDimensionPart f i ≠ ⊥ → ∃ a, r a = i) :
    ∃ E : ∀ N : SheafOfModules.{u} (differentialOperatorSheaf X),
      (kInjectiveDerived (transferBimodule f).sheafHom).obj (⨁ fun a =>
          ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart f (r a))
            (differentialOperatorSheaf X)).obj N))⟦r a - δ⟧) ≅
        ((directImage f).obj ((singleFunctor _ 0).obj N))⟦-δ⟧,
      ∀ {N N'} (g : N ⟶ N'), (kInjectiveDerived (transferBimodule f).sheafHom).map
          (biproduct.map fun a => ((singleFunctor _ 0).map ((extendFromOpen
            (relativeDimensionPart f (r a)) (differentialOperatorSheaf X)).map g))⟦r a - δ⟧' ) ≫
          (E N').hom =
        (E N).hom ≫ ((directImage f).map ((singleFunctor _ 0).map g))⟦-δ⟧' := by
  have hc : ⨆ a, relativeDimensionPart f (r a) = ⊤ := by
    refine top_le_iff.1 ((iSup_relativeDimensionPart f).ge.trans (iSup_le fun i => ?_))
    by_cases hi : relativeDimensionPart f i = ⊥
    · exact hi.le.trans bot_le
    · obtain ⟨a, rfl⟩ := hr' i hi
      exact le_iSup (fun a => relativeDimensionPart f (r a)) a
  have π := fun a => Classical.choice (nonempty_kInjectiveDerived_part_iso f (r a))
  exact exists_natural_iso_of_clopen_parts (O := differentialOperatorSheaf X)
    (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0)
    (kInjectiveDerived (transferBimodule f).sheafHom) (directImage f)
    (fun a => relativeDimensionPart f (r a)) (fun a => isClosed_relativeDimensionPart f (r a))
    ((pairwise_disjoint_relativeDimensionPart f).comp_of_injective hr) hc r δ π

end LanglandsSatake

end
