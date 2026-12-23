import Canon.Lemmas.Knot.ConormalSheaf.FibreInvariants
import Canon.Lemmas.Knot.ConormalSheaf.GluedCohomology

/-!
# The classes of glued complexes that a fibre functor sees

We determine the three classes of `Knot.ConormalSheaf.IsOpenModule` for complexes that are glued
from an open class `U` and a closed class `K`: the objects of `U` in degree zero, the complexes in
degrees at most zero with cohomology in `K`, and the objects of `K` in degree zero. For the last two
every nonzero object of `K` has to have an extension by an object of `U` that does not split.

## Main results

* `Knot.ConormalSheaf.IsGlued.isOpenModule_iff_exists`
* `Knot.ConormalSheaf.IsGlued.isClosedBelow_iff_homology`
* `Knot.ConormalSheaf.IsGlued.isClosedModule_iff_exists`
-/

open CategoryTheory Limits Pretriangulated Triangulated DerivedCategory

universe w w' v v' u u'

namespace Knot.ConormalSheaf.IsGlued

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {C : Type u'} [Category.{v'} C] [Abelian C] [HasDerivedCategory.{w'} C] {U K : ObjectProperty A}
  [U.IsClosedUnderIsomorphisms] [K.IsClosedUnderIsomorphisms] [U.ContainsZero] [K.ContainsZero]
  {s : A ⥤ C} [s.Additive] [PreservesFiniteLimits s] [PreservesFiniteColimits s]
  {P : ObjectProperty (DerivedCategory A)} (h : IsGlued U K s P)

include h

/-- The first class consists of the objects of `U` in degree zero. -/
theorem isOpenModule_iff_exists (F : P.FullSubcategory) :
    IsOpenModule (P.ι ⋙ s.mapDerivedCategory) F ↔
      ∃ X, U X ∧ Nonempty ((singleFunctor A 0).obj X ≅ F.obj) := by
  constructor
  · rintro ⟨hs, h₀⟩
    have hU := h.homology_of_hom_eq_zero F.property fun G hG hK f =>
      congrArg (fun φ => φ.hom) (h₀ ⟨G, hG⟩ ((h.isZero_mapDerivedCategory_iff hG).2 hK)
        (ObjectProperty.homMk f))
    have hz (i : ℤ) (hi : i ≠ 0) : IsZero ((homologyFunctor A i).obj F.obj) :=
      h.isZero_of_obj (hU i) ((hs i hi).of_iso ((s.mapDerivedHomologyIso i).symm.app F.obj))
    have : F.obj.IsLE 0 := (isLE_iff _ _).2 fun i hi => hz i hi.ne'
    have : F.obj.IsGE 0 := (isGE_iff _ _).2 fun i hi => hz i hi.ne
    obtain ⟨X, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE F.obj 0
    exact ⟨X, U.prop_of_iso ((homologyFunctor A 0).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso A 0).app X) (hU 0), ⟨e.symm⟩⟩
  · rintro ⟨X, hX, ⟨e⟩⟩
    refine ⟨fun n hn => ?_, fun G hG f => ObjectProperty.hom_ext _ ?_⟩
    · exact (s.map_isZero ((isZero_homology_single X hn).of_iso
        ((homologyFunctor A n).mapIso e.symm))).of_iso ((s.mapDerivedHomologyIso n).app F.obj)
    · exact h.hom_eq_zero_of_homology F.property G.property (fun i => U.prop_of_iso
        ((homologyFunctor A i).mapIso e) (homology_single hX 0 i))
        ((h.isZero_mapDerivedCategory_iff G.property).1 hG) _

variable [P.IsStableUnderShift ℤ]
  (hK : ∀ Y, K Y → ¬ IsZero Y → ∃ X, U X ∧
    ∃ f : (singleFunctor A 0).obj Y ⟶ ((singleFunctor A 0).obj X)⟦(1 : ℤ)⟧, f ≠ 0)

include hK

/-- The complexes of the second class have no cohomology in a positive top degree. -/
private theorem isZero_top {F : P.FullSubcategory}
    (hF : IsClosedBelow (P.ι ⋙ s.mapDerivedCategory) F) {m : ℤ} (hm : 0 < m) [F.obj.IsLE m] :
    IsZero ((homologyFunctor A m).obj F.obj) := by
  by_contra hN
  obtain ⟨X, hX, f, hf⟩ := hK _ ((h.isZero_mapDerivedCategory_iff F.property).1 hF.1 m) hN
  obtain ⟨Y, _, g, d, hT, hY, -, -⟩ := exists_triangle_top F.obj m
  let Z := (((singleFunctor A 0).obj X)⟦(1 : ℤ)⟧)⟦-m⟧
  let a := ((singleFunctors A).shiftIso (-m) m 0 (by lia)).app ((homologyFunctor A m).obj F.obj)
  let G : P.FullSubcategory := ⟨_, h.prop_single (le_extensionClass_left X hX) 0⟩
  let c : (G⟦1 - m⟧).obj ≅ Z := (P.ι.commShiftIso (1 - m)).app G ≪≫
    (shiftFunctorAdd' (DerivedCategory A) 1 (-m) (1 - m) (by lia)).app G.obj
  have hg : g ≫ a.inv ≫ f⟦-m⟧' = 0 := (cancel_mono c.inv).1 <| (congrArg (fun φ => φ.hom)
    (hF.2 G ((h.isOpenModule_iff_exists G).2 ⟨X, hX, ⟨Iso.refl _⟩⟩) (1 - m) (by lia)
      (ObjectProperty.homMk ((g ≫ a.inv ≫ f⟦-m⟧' ) ≫ c.inv)))).trans zero_comp.symm
  obtain ⟨v : Y⟦(1 : ℤ)⟧ ⟶ Z, hv⟩ := Triangle.yoneda_exact₃ _ hT (a.inv ≫ f⟦-m⟧' ) hg
  have : TStructure.t.IsLE (Y⟦(1 : ℤ)⟧) (m - 2) :=
    TStructure.t.isLE_shift Y (m - 1) 1 (m - 2) (by lia)
  have : TStructure.t.IsGE (((singleFunctor A 0).obj X)⟦(1 : ℤ)⟧) (-1) :=
    TStructure.t.isGE_shift _ 0 1 (-1) (by lia)
  have : TStructure.t.IsGE Z (m - 1) := TStructure.t.isGE_shift _ (-1) (-m) (m - 1) (by lia)
  have hv₀ : v = 0 := TStructure.t.zero v (m - 2) (m - 1) (by lia)
  refine hf ((shiftFunctor _ (-m)).map_injective ((cancel_epi a.inv).1 (hv.trans ?_)))
  rw [hv₀, Functor.map_zero, comp_zero]
  exact comp_zero

/-- The second class consists of the complexes in degrees at most zero with cohomology in `K`. -/
theorem isClosedBelow_iff_homology (F : P.FullSubcategory) :
    IsClosedBelow (P.ι ⋙ s.mapDerivedCategory) F ↔
      (∀ i, K ((homologyFunctor A i).obj F.obj)) ∧ F.obj.IsLE 0 := by
  constructor
  · intro hF
    refine ⟨(h.isZero_mapDerivedCategory_iff F.property).1 hF.1, ?_⟩
    have key (n : ℕ) (hn : F.obj.IsLE n) : F.obj.IsLE 0 := by
      induction n with
      | zero => exact hn
      | succ n ih =>
        refine ih ((isLE_iff _ _).2 fun i hi => ?_)
        obtain hi' | rfl := (show ((n + 1 : ℕ) : ℤ) ≤ i by lia).lt_or_eq
        · exact isZero_of_isLE F.obj _ i hi'
        · exact h.isZero_top hK hF (by lia)
    obtain ⟨a, b, hab⟩ := ((h.prop_iff F.obj).1 F.property).1
    exact key b.toNat ((isLE_iff _ _).2 fun i hi => hab i (.inr (by lia)))
  · rintro ⟨hF, _⟩
    refine ⟨(h.isZero_mapDerivedCategory_iff F.property).2 hF, fun G hG i hi f => ?_⟩
    obtain ⟨X, hX, ⟨e⟩⟩ := (h.isOpenModule_iff_exists G).1 hG
    let e' : (G⟦i⟧).obj ≅ ((singleFunctor A 0).obj X)⟦i⟧ :=
      (P.ι.commShiftIso i).app G ≪≫ (shiftFunctor _ i).mapIso e.symm
    exact ObjectProperty.hom_ext _ ((cancel_mono e'.hom).1
      ((h.hom_shift_eq_zero F.property hF hX hi _).trans zero_comp.symm))

/-- The third class consists of the objects of `K` in degree zero. -/
theorem isClosedModule_iff_exists (F : P.FullSubcategory) :
    IsClosedModule (P.ι ⋙ s.mapDerivedCategory) F ↔
      ∃ Y, K Y ∧ Nonempty ((singleFunctor A 0).obj Y ≅ F.obj) := by
  constructor
  · rintro ⟨hF, h₀⟩
    obtain ⟨hF', hF₀⟩ := (h.isClosedBelow_iff_homology hK F).1 hF
    obtain ⟨X, Y, f, g, d, hT, hX, hY, hf, -⟩ := exists_triangle_truncation F.obj (-1)
    let e (i : ℤ) (hi : i ≤ -1) : (homologyFunctor A i).obj X ≅ (homologyFunctor A i).obj F.obj :=
      have := hf i hi
      asIso ((homologyFunctor A i).map f)
    have hz (i : ℤ) (hi : -1 < i) := isZero_of_isLE X (-1) i hi
    let G : P.FullSubcategory := ⟨X, h.prop_of_homology F.property fun i =>
      (lt_or_ge (-1) i).elim (fun hi => .inl (hz i hi)) fun hi => .inr ⟨e i hi⟩⟩
    have hG : IsZero ((P.ι ⋙ s.mapDerivedCategory).obj G) :=
      (h.isZero_mapDerivedCategory_iff G.property).2 fun i => (lt_or_ge (-1) i).elim
        (fun hi => K.prop_of_isZero (hz i hi)) fun hi => K.prop_of_iso (e i hi).symm (hF' i)
    have hG' : IsClosedBelow (P.ι ⋙ s.mapDerivedCategory) (G⟦(-1 : ℤ)⟧) :=
      (h.isClosedBelow_iff_homology hK _).2 ⟨(h.isZero_mapDerivedCategory_iff
        (G⟦(-1 : ℤ)⟧).property).1 (((shiftFunctor _ (-1)).map_isZero hG).of_iso
          (((P.ι ⋙ s.mapDerivedCategory).commShiftIso (-1)).app G)),
        have : TStructure.t.IsLE ((P.ι ⋙ shiftFunctor _ (-1)).obj G) 0 :=
          TStructure.t.isLE_shift X (-1) (-1) 0 (by lia)
        TStructure.t.isLE_of_iso ((P.ι.commShiftIso (-1)).app G).symm 0⟩
    have hf₀ : f = 0 := congrArg (fun φ => φ.hom) ((cancel_epi (shiftNegShift G (1 : ℤ)).hom).1
      ((h₀ _ hG' ((shiftNegShift G (1 : ℤ)).hom ≫ ObjectProperty.homMk f)).trans comp_zero.symm))
    have : F.obj.IsGE 0 := (isGE_iff _ _).2 fun i hi => by
      have := hf i (by lia)
      exact IsZero.of_epi_eq_zero ((homologyFunctor A i).map f) (by rw [hf₀, Functor.map_zero])
    obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE F.obj 0
    exact ⟨Y, K.prop_of_iso ((homologyFunctor A 0).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso A 0).app Y) (hF' 0), ⟨e.symm⟩⟩
  · rintro ⟨Y, hY, ⟨e⟩⟩
    have : F.obj.IsGE 0 := TStructure.t.isGE_of_iso e 0
    refine ⟨(h.isClosedBelow_iff_homology hK F).2 ⟨fun i => K.prop_of_iso
      ((homologyFunctor A i).mapIso e) (homology_single hY 0 i),
      TStructure.t.isLE_of_iso e 0⟩, fun G hG f => ObjectProperty.hom_ext _ ?_⟩
    obtain ⟨-, _⟩ := (h.isClosedBelow_iff_homology hK G).1 hG
    have : TStructure.t.IsLE ((P.ι ⋙ shiftFunctor _ (1 : ℤ)).obj G) (-1) :=
      TStructure.t.isLE_shift G.obj 0 1 (-1) (by lia)
    exact (cancel_epi ((P.ι.commShiftIso (1 : ℤ)).app G).inv).1
      ((TStructure.t.zero (_ ≫ f.hom) (-1) 0 (by lia)).trans comp_zero.symm)

end Knot.ConormalSheaf.IsGlued
