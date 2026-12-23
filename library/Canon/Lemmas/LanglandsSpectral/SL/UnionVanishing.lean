import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.IndProper.CoverFibreProducts
import Canon.Lemmas.DerivedGeometry.IndProper.FunctorUnionSheaves
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicCoverDescent

/-!
# Vanishing of morphisms of sheaves on the de Rham prestack of a functor covered by opens

Over a point of any base, sheaves on the de Rham prestack of a union of two subfunctors glue from
those on the two.  So a morphism from `X` to `Y` there vanishes as soon as all morphisms from the
shifts `X⟦n⟧`, `n ≥ 0`, to `Y` vanish on the two and on their intersection.  Inductively, morphisms
vanish when the shifts have none to `Y` on all intersections of a finite family of opens covering
the functor over reduced algebras.  This reduces connectivity statements for a curve to affine
charts.

## Main definitions and results

* `LanglandsSpectral.HasNoShiftedArrowsOn`: the vanishing on a subfunctor.
* `LanglandsSpectral.hasNoShiftedArrowsOn_sup`: unions of two.
* `LanglandsSpectral.subsingleton_hom_of_cover`: finite covers by opens.
-/

universe u v

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

open CategoryTheory.Triangulated CategoryTheory.Triangulated.GluedPair

universe v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

open Pretriangulated

variable {C : Type u₀} [Category.{v₀} C] {C₀ : Type u₁} [Category.{v₁} C₀] [Preadditive C₀]
  {C₁ : Type u₂} [Category.{v₂} C₁] [Preadditive C₁] {C₀₁ : Type u₃} [Category.{v₃} C₀₁]
  [Preadditive C₀₁] {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  (P : GluedPair R₀ R₁ S₀ S₁) [S₀.Additive] [S₁.Additive]
  [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₁.CommShift ℤ] [R₀.IsTriangulated]
  [R₁.IsTriangulated] [S₁.IsTriangulated]

include P in
/-- There are no morphisms when there are none on the parts and none from the shifted object on
the intersection. -/
theorem subsingleton_hom_glued {X Y : C} (h₀ : Subsingleton (R₀.obj X ⟶ R₀.obj Y))
    (h₁ : Subsingleton (R₁.obj X ⟶ R₁.obj Y))
    (h₀₁ : Subsingleton (S₀.obj (R₀.obj (X⟦(1 : ℤ)⟧)) ⟶ S₁.obj (R₁.obj Y))) :
    Subsingleton (X ⟶ Y) := by
  suffices h : ∀ f : X ⟶ Y, f = 0 from ⟨fun f g => (h f).trans (h g).symm⟩
  intro f
  obtain ⟨w, hw, -⟩ := P.exists_forall_comp_eq_zero f (Subsingleton.elim _ _)
    (Subsingleton.elim _ _)
  have h := hw (𝟙 Y) ⟨0, Subsingleton.elim _ _⟩
  rwa [Category.comp_id] at h

end LanglandsSpectral

namespace LanglandsSpectral

open DerivedGeometry.Prestack.fibreProduct

variable {k : Type u} [CommRing k] {X X' X'' U V : Prestack k} {g : U ⟶ V}

/-- Maps of the first factor compose. -/
theorem mapLeft_mapLeft {f : X ⟶ V} {f' : X' ⟶ V} {f'' : X'' ⟶ V} (a : X ⟶ X') (ha : a ≫ f' = f)
    (b : X' ⟶ X'') (hb : b ≫ f'' = f') {c : X ⟶ X''} (hc : c ≫ f'' = f) (h : a ≫ b = c) :
    mapLeft (g := g) a ha ≫ mapLeft b hb = mapLeft c hc := by
  subst h
  refine hom_ext ?_ ?_ ?_
  · rw [Category.assoc, mapLeft_fst, ← Category.assoc, mapLeft_fst, Category.assoc, mapLeft_fst]
  · rw [Category.assoc, mapLeft_snd, mapLeft_snd, mapLeft_snd]
  · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (mapLeft_path b hb)).trans
      ((mapLeft_path a ha).trans (mapLeft_path (a ≫ b) hc).symm))

end LanglandsSpectral

namespace LanglandsSpectral

/-- Absence of morphisms from a shift is kept by replacing equal composites, one of them with a
functor that commutes with shifts. -/
theorem subsingleton_hom_of_comp_eq {C D E E' K : Type*} [Category* C] [Category* D] [Category* E]
    [Category* E'] [Category* K] [HasShift C ℤ] [HasShift D ℤ] {R : C ⥤ D} [R.CommShift ℤ]
    {R₀ : D ⥤ E} {S₀ : E ⥤ K} {R₁ : D ⥤ E'} {S₁ : E' ⥤ K} {RA : C ⥤ K}
    (h : (R ⋙ R₀) ⋙ S₀ = RA) (h' : (R ⋙ R₁) ⋙ S₁ = RA) {X Y : C} {a b : ℤ} (hab : a + 1 = b)
    (hs : Subsingleton (RA.obj (X⟦b⟧) ⟶ RA.obj Y)) :
    Subsingleton (S₀.obj (R₀.obj ((R.obj (X⟦a⟧))⟦(1 : ℤ)⟧)) ⟶ S₁.obj (R₁.obj (R.obj Y))) := by
  have : Subsingleton (S₀.obj (R₀.obj (R.obj (X⟦b⟧))) ⟶ S₁.obj (R₁.obj (R.obj Y))) :=
    ((eqToIso (Functor.congr_obj h (X⟦b⟧))).homCongr
      (eqToIso (Functor.congr_obj h' Y))).subsingleton
  let e : (R.obj (X⟦a⟧))⟦(1 : ℤ)⟧ ≅ R.obj (X⟦b⟧) :=
    ((R.commShiftIso (1 : ℤ)).app (X⟦a⟧)).symm ≪≫
      R.mapIso ((shiftFunctorAdd' C a 1 b hab).app X).symm
  exact ((S₀.mapIso (R₀.mapIso e)).homCongr (Iso.refl _)).subsingleton

variable {k : Type u} [CommRing k] [Algebra ℚ k] {F : CommAlgCat.{u} k ⥤ Type u} {V T : Prestack k}
  (g : deRhamOfFunctor.obj F ⟶ V) (t : T ⟶ V)

/-- Restriction of sheaves to the de Rham prestack of a subfunctor, over a point of the base. -/
abbrev subfunctorRestriction (A : Subfunctor F) :
    qcohHo.obj (op (fibreProduct g t)) ⥤
      qcohHo.obj (op (fibreProduct (deRhamOfFunctor.map A.ι ≫ g) t)) :=
  sheafPullback (fibreProduct.mapLeft (g := t) (deRhamOfFunctor.map A.ι) rfl)

omit [Algebra ℚ k] in
/-- The inclusions of subfunctors compose. -/
theorem map_homOfLe_comp {A B : Subfunctor F} (h : A ≤ B) :
    deRhamOfFunctor.map (Subfunctor.homOfLe h) ≫ deRhamOfFunctor.map B.ι ≫ g =
      deRhamOfFunctor.map A.ι ≫ g := by
  rw [← Category.assoc, ← Functor.map_comp, Subfunctor.homOfLe_ι]

/-- Restriction to a smaller subfunctor factors through a larger one. -/
theorem subfunctorRestriction_comp {A B : Subfunctor F} (h : A ≤ B) :
    subfunctorRestriction g t B ⋙
        sheafPullback (fibreProduct.mapLeft (g := t) _ (map_homOfLe_comp g h)) =
      subfunctorRestriction g t A := by
  rw [← sheafPullback_comp]
  exact congrArg sheafPullback (mapLeft_mapLeft _ _ _ _ rfl
    (by rw [← Functor.map_comp, Subfunctor.homOfLe_ι]))

variable [∀ T : Prestack k, HasShift (qcohHo.obj (op T)) ℤ]

/-- No morphisms from the shifts `X⟦n⟧`, `n ≥ 0`, to `Y` on a subfunctor. -/
def HasNoShiftedArrowsOn (X Y : qcohHo.obj (op (fibreProduct g t))) (A : Subfunctor F) : Prop :=
  ∀ n : ℕ, Subsingleton
    ((subfunctorRestriction g t A).obj (X⟦(n : ℤ)⟧) ⟶ (subfunctorRestriction g t A).obj Y)

variable [∀ T : Prestack k, Preadditive (qcohHo.obj (op T))]
  [∀ T : Prestack k, HasZeroObject (qcohHo.obj (op T))]
  [∀ (T : Prestack k) (n : ℤ), (shiftFunctor (qcohHo.obj (op T)) n).Additive]
  [∀ T : Prestack k, Pretriangulated (qcohHo.obj (op T))]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).CommShift ℤ]
  [∀ {S T : Prestack k} (φ : S ⟶ T), (sheafPullback φ).IsTriangulated]

variable {g t} {X Y : qcohHo.obj (op (fibreProduct g t))}

/-- **Vanishing on a union of two subfunctors** from that on both and on the intersection. -/
theorem hasNoShiftedArrowsOn_sup {A B : Subfunctor F} (hA : HasNoShiftedArrowsOn g t X Y A)
    (hB : HasNoShiftedArrowsOn g t X Y B) (hAB : HasNoShiftedArrowsOn g t X Y (A ⊓ B)) :
    HasNoShiftedArrowsOn g t X Y (A ⊔ B) := by
  let i := Subfunctor.homOfLe (le_sup_left : A ≤ A ⊔ B)
  let j := Subfunctor.homOfLe (le_sup_right : B ≤ A ⊔ B)
  let a := Subfunctor.homOfLe (inf_le_left : A ⊓ B ≤ A)
  let b := Subfunctor.homOfLe (inf_le_right : A ⊓ B ≤ B)
  have hinj : ∀ {G G' : Subfunctor F} (h : G ≤ G') R,
      Function.Injective ((Subfunctor.homOfLe h).app R) := fun h R x y e =>
    Subtype.ext (congrArg Subtype.val e :)
  have hm : ∀ {G G' : Subfunctor F} (h : G ≤ G'),
      Mono (Hom.points (deRhamOfFunctor.map (Subfunctor.homOfLe h))) := fun h =>
    mono_deRhamMap_ofFunctorMap _ (hinj h)
  have := hm (le_sup_left : A ≤ A ⊔ B)
  have := hm (le_sup_right : B ≤ A ⊔ B)
  have := hm (inf_le_right : A ⊓ B ≤ B)
  have hcov : ∀ (Δ : SimplexCategoryᵒᵖ)
      (x : (deRhamOfFunctor.obj (A ⊔ B).toFunctor).points.obj Δ),
      (∃ y, (Hom.points (deRhamOfFunctor.map i)).app Δ y = x) ∨
        ∃ y, (Hom.points (deRhamOfFunctor.map j)).app Δ y = x := by
    intro Δ x
    let σ : ComposableArrows (A ⊔ B).toFunctor.Elements Δ.unop.len := x.1.1
    have key : ∀ {G : Subfunctor F} (h : G ≤ A ⊔ B), (σ.obj 0).2.1 ∈ G.obj (σ.obj 0).1 →
        ∃ y, (Hom.points (deRhamOfFunctor.map (Subfunctor.homOfLe h))).app Δ y = x := by
      intro G h h₀
      refine (range_deRhamMap_ofFunctorMap _ (hinj h)).ge Δ fun v => ?_
      let f := σ.map (homOfLE (Fin.zero_le (v.toOrderHom 0)) : (0 : Fin _) ⟶ v.toOrderHom 0)
      refine ⟨⟨F.map f.1 (σ.obj 0).2.1, G.map f.1 h₀⟩, ?_⟩
      refine Subtype.ext (?_ : F.map f.1 (σ.obj 0).2.1 = (σ.obj (v.toOrderHom 0)).2.1)
      exact congrArg Subtype.val f.2
    exact Or.imp (key _) (key _) (σ.obj 0).2.2
  have w : deRhamOfFunctor.map a ≫ deRhamOfFunctor.map i =
      deRhamOfFunctor.map b ≫ deRhamOfFunctor.map j := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  have hint : ∀ (Δ : SimplexCategoryᵒᵖ) (x : (deRhamOfFunctor.obj A.toFunctor).points.obj Δ)
      (y : (deRhamOfFunctor.obj B.toFunctor).points.obj Δ),
      (Hom.points (deRhamOfFunctor.map i)).app Δ x = (Hom.points (deRhamOfFunctor.map j)).app Δ y →
        ∃ p, (Hom.points (deRhamOfFunctor.map a)).app Δ p = x ∧
          (Hom.points (deRhamOfFunctor.map b)).app Δ p = y := fun Δ x y e =>
    Types.exists_of_isPullback ((isPullback_deRhamMap_ofFunctorMap (β₁ := a) (β₂ := b) (α₁ := i)
      (α₂ := j) rfl (hinj _) (hinj _) (hinj _) fun R x y e => by
        have h : x.1 = y.1 := congrArg Subtype.val e
        exact ⟨⟨x.1, x.2, h ▸ y.2⟩, rfl, Subtype.ext h⟩).map
          ((CategoryTheory.evaluation _ _).obj Δ)) x y e
  obtain ⟨P, -⟩ := exists_gluedPair_fibreProduct w hcov hint
    (map_homOfLe_comp g (le_sup_left : A ≤ A ⊔ B)) (map_homOfLe_comp g le_sup_right)
    (map_homOfLe_comp g inf_le_left) (map_homOfLe_comp g inf_le_right) t
  intro n
  have eA := subfunctorRestriction_comp g t (le_sup_left : A ≤ A ⊔ B)
  have eB := subfunctorRestriction_comp g t (le_sup_right : B ≤ A ⊔ B)
  have eA' := subfunctorRestriction_comp g t (inf_le_left : A ⊓ B ≤ A)
  have eB' := subfunctorRestriction_comp g t (inf_le_right : A ⊓ B ≤ B)
  rw [← eA] at eA'
  rw [← eB] at eB'
  have : Subsingleton _ := hA n
  have : Subsingleton _ := hB n
  have : Subsingleton _ := hAB (n + 1)
  refine subsingleton_hom_glued P ?_ ?_ ?_
  · exact ((eqToIso (Functor.congr_obj eA (X⟦(n : ℤ)⟧))).homCongr
      (eqToIso (Functor.congr_obj eA Y))).subsingleton
  · exact ((eqToIso (Functor.congr_obj eB (X⟦(n : ℤ)⟧))).homCongr
      (eqToIso (Functor.congr_obj eB Y))).subsingleton
  · exact subsingleton_hom_of_comp_eq eA' eB' (Nat.cast_succ n).symm (hAB (n + 1))

/-- Vanishing on a finite union of subfunctors from that on all intersections. -/
theorem hasNoShiftedArrowsOn_finsetSup {ι : Type v} {s : Finset ι} (hs : s.Nonempty)
    {P : ι → Subfunctor F}
    (h : ∀ t' ⊆ s, t'.Nonempty → HasNoShiftedArrowsOn g t X Y (t'.inf P)) :
    HasNoShiftedArrowsOn g t X Y (s.sup P) := by
  classical
  induction hs using Finset.Nonempty.cons_induction generalizing P with
  | singleton a =>
    rw [Finset.sup_singleton]
    simpa using h {a} subset_rfl (Finset.singleton_nonempty a)
  | cons a s ha hs ih =>
    rw [Finset.sup_cons]
    refine hasNoShiftedArrowsOn_sup ?_ (ih fun t' ht ht' => h t' (ht.trans (s.subset_cons ha)) ht')
      ?_
    · simpa using h {a} (by simp) (Finset.singleton_nonempty a)
    · have hd : P a ⊓ s.sup P = s.sup fun i => P a ⊓ P i := by
        clear h ih hs ha
        induction s using Finset.cons_induction with
        | empty => simp
        | cons b s hb ih => rw [Finset.sup_cons, Finset.sup_cons, inf_comm, Subfunctor.max_min,
            inf_comm (P b), inf_comm (s.sup P), ih]
      rw [hd]
      refine ih fun t' ht ht' => ?_
      have hi : (t'.inf fun i => P a ⊓ P i) = (insert a t').inf P := by
        rw [Finset.inf_insert, show (fun i => P a ⊓ P i) = (fun _ => P a) ⊓ P from rfl,
          Finset.inf_inf, Finset.inf_const ht']
      rw [hi]
      refine h _ (Finset.insert_subset (Finset.mem_cons_self a s) ?_) (Finset.insert_nonempty a t')
      exact ht.trans (s.subset_cons ha)

/-- **Vanishing from a finite cover by opens**: morphisms vanish when the nonnegative shifts of
the source have none to the target on all intersections. -/
theorem subsingleton_hom_of_cover (hT : InfinityCat.IsEquivalence (toAnimated k)) {ι : Type v}
    [Fintype ι] [Nonempty ι] {P : ι → Subfunctor F}
    (hP : ∀ (R : CommAlgCat.{u} k), IsReduced R → ∀ x : F.obj R,
      ∃ W : ι → TopologicalSpace.Opens (PrimeSpectrum R), (∀ p, ∃ a, p ∈ W a) ∧
        ∀ a {S : CommAlgCat.{u} k} (f : R ⟶ S), IsReduced S → (F.map f x ∈ (P a).obj S ↔
          Set.range (PrimeSpectrum.comap f.hom.toRingHom) ⊆ (W a : Set _)))
    (h : ∀ t' : Finset ι, t'.Nonempty → HasNoShiftedArrowsOn g t X Y (t'.inf P)) :
    Subsingleton (X ⟶ Y) := by
  have hu : (Finset.univ : Finset ι).sup P = ⨆ a, P a := Finset.sup_univ_eq_iSup P
  have hn := hasNoShiftedArrowsOn_finsetSup Finset.univ_nonempty fun t' _ ht => h t' ht
  rw [hu] at hn
  have : (subfunctorRestriction g t (⨆ a, P a)).IsEquivalence :=
    isEquivalence_sheafPullback_mapLeft_iSup P hT descends_unitArrows_toAnimated hP t rfl
  have h₀ : Subsingleton _ := hn 0
  have e : X⟦((0 : ℕ) : ℤ)⟧ ≅ X := (shiftFunctorZero _ ℤ).app X
  have : Subsingleton (X⟦((0 : ℕ) : ℤ)⟧ ⟶ Y) :=
    (subfunctorRestriction g t (⨆ a, P a)).map_injective.subsingleton
  exact (e.homCongr (Iso.refl Y)).symm.subsingleton

end LanglandsSpectral

end
