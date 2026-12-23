import Canon.InfinityCat.LeftOrthogonal
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# A criterion for simple objects of a heart

Let `E` be an exact functor of stable infinity-categories and `U` an object of its target, so that
the maps from the shifts of `U` to the image of an object are its homology.  The objects without
homology in degrees at least zero are the coconnective part of a t-structure in good cases.  An
object of its heart whose homology in degree `-1` is not zero is simple if every map from it to a
coconnective object that is not zero is injective on this homology.

## Main results

* `CategoryTheory.Pretriangulated.isIso_of_injective_on_heart`: the argument, in pretriangulated
  categories.
* `InfinityCat.isSimpleIn_coconnectiveHeart`: the criterion.
-/

universe w u

open CategoryTheory Limits Pretriangulated SSet Simplicial

noncomputable section

namespace CategoryTheory.Pretriangulated

variable {D T : Type*} [Category* D] [Category* T] [HasShift T ℤ] [Preadditive T]

/-- The objects whose image under `E` has no maps from the shifts of `U` by integers at least
zero. -/
def coconnectiveAt (E : D ⥤ T) (U : T) : ObjectProperty D :=
  fun X => ∀ n : ℤ, 0 ≤ n → ∀ g : U⟦n⟧ ⟶ E.obj X, g = 0

instance (E : D ⥤ T) (U : T) : (coconnectiveAt E U).IsClosedUnderIsomorphisms where
  of_iso i h n hn g := by
    rw [← Category.comp_id g, ← E.map_id, ← i.inv_hom_id, E.map_comp, ← Category.assoc,
      h n hn (g ≫ E.map i.inv), zero_comp]

variable [HasZeroObject T] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

/-- If there are no morphisms from the shift of `A` to the third vertex of a triangle, the first
morphism of the triangle is injective on the morphisms from `A`. -/
theorem eq_zero_of_comp_eq_zero {A : T} {X : Triangle T} (hX : X ∈ distTriang T)
    (h₃ : ∀ g : A⟦(1 : ℤ)⟧ ⟶ X.obj₃, g = 0) {g : A ⟶ X.obj₁} (hg : g ≫ X.mor₁ = 0) : g = 0 := by
  refine (shiftFunctor T (1 : ℤ)).map_injective ?_
  obtain ⟨h, hh⟩ := Triangle.coyoneda_exact₁ X hX ((shiftFunctor T (1 : ℤ)).map g)
    (by rw [← Functor.map_comp, hg, Functor.map_zero])
  rw [hh, h₃ h, zero_comp, Functor.map_zero]

variable [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (E : D ⥤ T) [E.CommShift ℤ] [E.IsTriangulated] (U : T) {F : D} (hF : coconnectiveAt E U F)
  (hinj : ∀ M, coconnectiveAt E U M → ∀ q : F ⟶ M, q ≠ 0 →
    ∀ g : U⟦(-1 : ℤ)⟧ ⟶ E.obj F, g ≫ E.map q = 0 → g = 0)

include hF hinj

/-- The cofibre of a map that is not zero is coconnective. -/
theorem coconnectiveAt_of_ne_zero {M C : D} {q : F ⟶ M} {v : M ⟶ C} {w : C ⟶ F⟦(1 : ℤ)⟧}
    (hX : Triangle.mk q v w ∈ distTriang D) (hM : coconnectiveAt E U M) (hq : q ≠ 0) :
    coconnectiveAt E U C := fun n hn g => by
  let m : E.obj C ⟶ (E.obj F)⟦(1 : ℤ)⟧ := E.map w ≫ (E.commShiftIso (1 : ℤ)).hom.app F
  have hX' : Triangle.mk (E.map q) (E.map v) m ∈ distTriang T := E.map_distinguished _ hX
  let α : U⟦n⟧ ≅ U⟦n - 1⟧⟦(1 : ℤ)⟧ := (shiftFunctorAdd' T (n - 1) 1 n (by omega)).app U
  obtain ⟨g', hg'⟩ := (shiftFunctor T (1 : ℤ)).map_surjective (α.inv ≫ g ≫ m)
  have hg₀ : g' ≫ E.map q = 0 := (shiftFunctor T (1 : ℤ)).map_injective <| by
    have h : m ≫ (E.map q)⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hX'
    rw [Functor.map_comp, hg', Category.assoc, Category.assoc, Functor.map_zero, h, comp_zero,
      comp_zero]
  have hg₁ : g' = 0 := by
    obtain rfl | hn := eq_or_lt_of_le hn
    · exact hinj M hM q hq g' hg₀
    · exact hF _ (by omega) g'
  rw [hg₁, Functor.map_zero] at hg'
  obtain ⟨h, rfl⟩ : ∃ h : U⟦n⟧ ⟶ E.obj M, g = h ≫ E.map v := Triangle.coyoneda_exact₃ _ hX' g
    ((cancel_epi α.inv).1 (hg'.symm.trans comp_zero.symm))
  rw [hM n hn h, zero_comp]

/-- The idempotents are trivial. -/
theorem eq_zero_or_eq_id (hne : ∃ g : U⟦(-1 : ℤ)⟧ ⟶ E.obj F, g ≠ 0) {e : F ⟶ F} (he : e ≫ e = e) :
    e = 0 ∨ e = 𝟙 F := by
  by_cases h : e = 0
  · exact .inl h
  refine .inr (sub_eq_zero.1 ?_)
  by_contra h'
  obtain ⟨g, hg⟩ := hne
  refine hg (hinj F hF _ h' g (hinj F hF e h _ ?_))
  rw [Category.assoc, ← E.map_comp, Preadditive.sub_comp, he, Category.id_comp, sub_self,
    E.map_zero, comp_zero]

/-- A morphism to `F` in the heart that is injective on the morphisms from the heart is an
isomorphism if its source is not zero. -/
theorem isIso_of_injective_on_heart (hne : ∃ g : U⟦(-1 : ℤ)⟧ ⟶ E.obj F, g ≠ 0) {G : D}
    (hG : coconnectiveAt E U G)
    (hG' : ∀ Y, coconnectiveAt E U (Y⟦(1 : ℤ)⟧) → ∀ g : G ⟶ Y, g = 0) (f : G ⟶ F)
    (hf : ∀ W, coconnectiveAt E U W →
      (∀ Y, coconnectiveAt E U (Y⟦(1 : ℤ)⟧) → ∀ g : W ⟶ Y, g = 0) →
        Function.Injective fun g : W ⟶ G => g ≫ f) (h₀ : ¬ IsZero G) : IsIso f := by
  have hf₀ : f ≠ 0 := fun h => h₀ ((IsZero.iff_id_eq_zero G).2 (hf G hG hG' (by simp [h])))
  obtain ⟨R, u, δ, hT⟩ := distinguished_cocone_triangle₁ f
  have hδ : f ≫ δ = 0 := comp_distTriang_mor_zero₂₃ _ hT
  have hR' : coconnectiveAt E U R := fun n hn g =>
    eq_zero_of_comp_eq_zero (E.map_distinguished _ hT) (fun g =>
      (cancel_epi ((shiftFunctorAdd' T n 1 (n + 1) rfl).hom.app U)).1
        ((hF (n + 1) (by omega) _).trans comp_zero.symm)) (hG n hn _)
  have hR : ∀ Y, coconnectiveAt E U (Y⟦(1 : ℤ)⟧) → ∀ g : R ⟶ Y, g = 0 := fun Y hY g => by
    have hq : δ ≫ g⟦(1 : ℤ)⟧' = 0 := by
      by_contra hq
      have hf' : f ≫ δ ≫ g⟦(1 : ℤ)⟧' = 0 := by rw [← Category.assoc, hδ, zero_comp]
      obtain ⟨Z, w, h, hT'⟩ := distinguished_cocone_triangle₁
        (δ ≫ (shiftFunctor D (1 : ℤ)).map g)
      obtain ⟨v, hv⟩ : ∃ v : G ⟶ Z, f = v ≫ w := Triangle.coyoneda_exact₂ _ hT' f hf'
      exact hf₀ (by rw [hv, hG' Z (coconnectiveAt_of_ne_zero E U hF hinj
        (rot_of_distTriang _ hT') hY hq) v, zero_comp])
    obtain ⟨v, hv⟩ : ∃ v : G⟦(1 : ℤ)⟧ ⟶ Y⟦(1 : ℤ)⟧,
        g⟦(1 : ℤ)⟧' = (-(shiftFunctor D (1 : ℤ)).map u) ≫ v :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hT) _ hq
    obtain ⟨v, rfl⟩ := (shiftFunctor D (1 : ℤ)).map_surjective v
    refine (shiftFunctor D (1 : ℤ)).map_injective ?_
    rw [hv, hG' Y hY v, Functor.map_zero, Functor.map_zero, comp_zero]
  have hu : u = 0 := hf R hR' hR ((comp_distTriang_mor_zero₁₂ _ hT).trans zero_comp.symm)
  obtain ⟨r, hr⟩ : ∃ r : F ⟶ G, 𝟙 G = f ≫ r :=
    Triangle.yoneda_exact₂ _ hT (𝟙 G) ((Category.comp_id u).trans hu)
  obtain h | h := eq_zero_or_eq_id E U hF hinj hne (e := r ≫ f)
    (by rw [Category.assoc, ← Category.assoc f, ← hr, Category.id_comp])
  · refine absurd ?_ hf₀
    rw [← Category.id_comp f, hr, Category.assoc, h, comp_zero]
  · exact ⟨r, hr.symm, h⟩

end CategoryTheory.Pretriangulated

namespace InfinityCat

open SatakeTheory

variable {C T : SSet.{u}} (hC : IsStableCategory C) (hT : IsStableCategory T)

/-- An object of a stable infinity-category, in the triangulated homotopy category. -/
abbrev stableObj (x : C _⦋0⦌) : StableHomotopy hC :=
  hoObj x

variable {hC} in
/-- Every object of the homotopy category comes from one of the infinity-category. -/
theorem exists_stableObj_eq (X : StableHomotopy hC) : ∃ x, stableObj hC x = X :=
  Truncated.HomotopyCategory.mk_surjective X

/-- A suspension is a shift in the homotopy category. -/
theorem nonempty_stableObj_iso {x y : C _⦋0⦌} (h : IsSuspension C x y) :
    Nonempty ((stableObj hC x)⟦(1 : ℤ)⟧ ≅ stableObj hC y) :=
  letI := suspensionHasShift hC
  nonempty_shift_iso_of_isSuspension (suspensionShiftIso hC) h

variable {hC hT} in
/-- The left orthogonal of the coconnective objects consists of the objects without maps to their
desuspensions. -/
theorem mem_leftOrthogonal_iff_forall_eq_zero {E : StableHomotopy hC ⥤ StableHomotopy hT}
    (U : StableHomotopy hT) {Q : Set (C _⦋0⦌)}
    (hQ : ∀ x, coconnectiveAt E U (stableObj hC x) ↔ x ∈ Q) {a : C _⦋0⦌} :
    a ∈ leftOrthogonal C Q ↔
      ∀ Y, coconnectiveAt E U (Y⟦(1 : ℤ)⟧) → ∀ g : stableObj hC a ⟶ Y, g = 0 := by
  have := hC.quasicategory
  refine ⟨fun h Y hY g => ?_, fun h b hb c hs => ⟨fun f g => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := exists_stableObj_eq Y
    obtain ⟨b, hb⟩ := exists_isSuspension hC c
    obtain ⟨i⟩ := nonempty_stableObj_iso hC hb
    exact (h b ((hQ b).1 (ObjectProperty.prop_of_iso _ i hY)) c hb).elim g
      (0 : stableObj hC a ⟶ stableObj hC c)
  · obtain ⟨i⟩ := nonempty_stableObj_iso hC hs
    have := h (stableObj hC c) (ObjectProperty.prop_of_iso _ i.symm ((hQ b).2 hb))
    exact (this f).trans (this g).symm

/-- **A criterion for simple objects of a heart.** -/
theorem isSimpleIn_coconnectiveHeart [UnivLE.{w, u}] {Q : Set (C _⦋0⦌)} {e : C ⟶ T}
    (he : SSet.PreservesSmallColimits.{w} e) (U : StableHomotopy hT)
    (hQ : ∀ x, coconnectiveAt (StableHomotopy.map hC hT e) U (stableObj hC x) ↔ x ∈ Q) {x : C _⦋0⦌}
    (hx : x ∈ coconnectiveHeart C Q)
    (hne : ∃ g : U⟦(-1 : ℤ)⟧ ⟶ (StableHomotopy.map hC hT e).obj (stableObj hC x), g ≠ 0)
    (hinj : ∀ m ∈ Q, ∀ q : stableObj hC x ⟶ stableObj hC m, q ≠ 0 →
      ∀ g : U⟦(-1 : ℤ)⟧ ⟶ _, g ≫ (StableHomotopy.map hC hT e).map q = 0 → g = 0) :
    IsSimpleIn C (coconnectiveHeart C Q) x := by
  have := hC.quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hT) he
  let E := StableHomotopy.map hC hT e
  have horth {a : C _⦋0⦌} := mem_leftOrthogonal_iff_forall_eq_zero U hQ (a := a)
  refine ⟨hx, fun m hm f hf => ⟨fun hi hz => ?_, fun hm₀ => ?_⟩⟩
  · obtain ⟨g, hg⟩ := hne
    have hz : IsZero (stableObj hC x) := (FurtherTheory.isZeroVertex_iff_isZero hC).1
      (isZeroVertex_of_iso (@asIso _ _ _ _ f hi) hz)
    exact hg ((E.map_isZero hz).eq_of_tgt g 0)
  · refine isIso_of_injective_on_heart E U (F := stableObj hC x) (G := stableObj hC m)
      ((hQ x).2 hx.2) ?_ hne ((hQ m).2 hm.2) (horth.1 hm.1) f ?_ ?_
    · intro M hM q hq
      obtain ⟨b, rfl⟩ := exists_stableObj_eq M
      exact hinj b ((hQ b).1 hM) q hq
    · intro W hW hW'
      obtain ⟨a, rfl⟩ := exists_stableObj_eq W
      exact hf a ⟨horth.2 hW', (hQ a).1 hW⟩
    · exact fun h => hm₀ ((FurtherTheory.isZeroVertex_iff_isZero hC).2 h)

end InfinityCat
