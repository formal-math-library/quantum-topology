import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.ModuleEquivalence
import Canon.Lemmas.LanglandsSatake.Convolution.PartBicone
import Canon.Lemmas.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.LanglandsSatake.Level.Spreading

/-!
# Direct images along closed immersions and clopen parts

An additive functor carries the projection onto a part to that onto a part of the target as soon
as it sends what lives on the part to what lives on the other and what lives on the complement to
what lives on the complement.  So a functor which on the parts is the direct image along a closed
immersion carries the projection of the preimage of an open and closed part to that of the part,
and when it is injective on classes a family of classes whose image has the degrees of the parts
has those of their preimages.

## Main results

* `LanglandsSatake.map_clopenProjection_of_isZeroOn`
* `LanglandsSatake.map_clopenProjection_of_iso_pushforward`
* `LanglandsSatake.clopenProjection_comp_of_map`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace Opposite AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

section Sum

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {A B : Opens T}

/-- The projections of two complementary parts add up to the identity. -/
theorem clopenProjection_app_add (hA : IsClosed (A : Set T)) (hB : IsClosed (B : Set T))
    (hd : A ⊓ B = ⊥) (hc : A ⊔ B = ⊤) (N : SheafOfModules.{u} R) :
    (clopenProjection R hA).app N + (clopenProjection R hB).app N = 𝟙 N := by
  have h : IsClosed ((A ⊔ B : Opens T) : Set T) := by rw [hc, Opens.coe_top]; exact isClosed_univ
  rw [← NatTrans.app_add, ← clopenProjection_sup hA hB hd h,
    clopenProjection_congr hc h (by rw [Opens.coe_top]; exact isClosed_univ), clopenProjection_top]
  rfl

end Sum

variable {k : Type u} [Field k] [CharZero k]

section Zero

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {W : Y.left.Opens}
  (hW : IsClosed (W : Set Y.left))

omit [CharZero k] [Smooth Y.hom] in
/-- The projection of a part where the module vanishes is zero. -/
theorem clopenProjection_app_eq_zero {A : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (h : IsZeroOn A W) : (clopenProjection (differentialOperatorSheaf Y) hW).app A = 0 := by
  refine hom_ext_sectionGerm (M := A) (N := A) fun U x hx a => ?_
  refine Eq.trans ?_ (map_zero (TopCat.Presheaf.germ A.val.presheaf U x hx).hom).symm
  by_cases hxW : x ∈ W
  · refine (sectionGerm_clopenProjection_of_mem hW A hx hxW a).trans ?_
    refine (sectionGerm_resHom A inf_le_right (show x ∈ W ⊓ U from ⟨hxW, hx⟩) a).symm.trans ?_
    have := h (W ⊓ U) inf_le_left
    exact (congrArg (sectionGerm A _) (Subsingleton.elim _ 0)).trans (map_zero _)
  · exact sectionGerm_clopenProjection_of_notMem hW A hx hxW a

omit [CharZero k] [Smooth Y.hom] in
/-- The extension from an open vanishes on any disjoint one. -/
theorem isZeroOn_extendFromOpen_of_disjoint {V : Y.left.Opens} (hd : V ⊓ W = ⊥)
    (M : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsZeroOn ((extendFromOpen V (differentialOperatorSheaf Y)).obj M) W := fun O hO =>
  ⟨fun s t => TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨M.val.presheaf, M.isSheaf⟩ (V ⊓ O) s t fun x hx => by
      have hx' : x ∈ V ⊓ W := ⟨hx.1, hO hx.2⟩
      rw [hd] at hx'
      exact hx'.elim⟩

end Zero

section Functor

variable {X X' : Over (Spec (CommRingCat.of k))}
  (G : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf X')) [G.Additive]
  {W : X.left.Opens} (hW : IsClosed (W : Set X.left)) {W' : X'.left.Opens}
  (hW' : IsClosed (W' : Set X'.left)) (M : SheafOfModules.{u} (differentialOperatorSheaf X))

omit [CharZero k] [G.Additive] in
/-- The image of a projection dies on a part where the image of the extension vanishes. -/
theorem map_clopenProjection_comp_eq_zero {A : X.left.Opens} (hA : IsClosed (A : Set X.left))
    {B : X'.left.Opens} (hB : IsClosed (B : Set X'.left))
    (h : IsZeroOn (G.obj ((extendFromOpen A (differentialOperatorSheaf X)).obj M)) B) :
    G.map ((clopenProjection _ hA).app M) ≫ (clopenProjection _ hB).app (G.obj M) = 0 := by
  let u := (extendFromOpenUnit A (differentialOperatorSheaf X)).app M
  let v := extendFromClopenSection (differentialOperatorSheaf X) hA M
  have hn : G.map v ≫ (clopenProjection _ hB).app _ =
      (clopenProjection _ hB).app _ ≫ G.map v := (clopenProjection _ hB).naturality (G.map v)
  refine (congrArg (· ≫ (clopenProjection _ hB).app _) (G.map_comp u v)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hn.trans ?_)).trans comp_zero)
  exact (congrArg (· ≫ _) (clopenProjection_app_eq_zero hB h)).trans zero_comp

omit [CharZero k] in
/-- **An additive functor that keeps a part and its complement carries the projection onto the
part.** -/
theorem map_clopenProjection_of_isZeroOn
    (h₁ : IsZeroOn (G.obj ((extendFromOpen W (differentialOperatorSheaf X)).obj M))
      ⟨(W' : Set X'.left)ᶜ, hW'.isOpen_compl⟩)
    (h₂ : IsZeroOn (G.obj ((extendFromOpen ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩
      (differentialOperatorSheaf X)).obj M)) W') :
    G.map ((clopenProjection _ hW).app M) = (clopenProjection _ hW').app (G.obj M) := by
  let V : X.left.Opens := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩
  let V' : X'.left.Opens := ⟨(W' : Set X'.left)ᶜ, hW'.isOpen_compl⟩
  have hV : IsClosed (V : Set X.left) := W.isOpen.isClosed_compl
  have hV' : IsClosed (V' : Set X'.left) := W'.isOpen.isClosed_compl
  let p : M ⟶ M := (clopenProjection _ hW).app M
  let p' : M ⟶ M := (clopenProjection _ hV).app M
  let q : G.obj M ⟶ G.obj M := (clopenProjection _ hW').app (G.obj M)
  let q' : G.obj M ⟶ G.obj M := (clopenProjection _ hV').app (G.obj M)
  have hp : p + p' = 𝟙 M := clopenProjection_app_add hW hV (Opens.ext (Set.inter_compl_self _))
    (Opens.ext (Set.union_compl_self _)) M
  have hq : q + q' = 𝟙 (G.obj M) := clopenProjection_app_add hW' hV'
    (Opens.ext (Set.inter_compl_self _)) (Opens.ext (Set.union_compl_self _)) _
  have z₁ : G.map p' ≫ q = 0 := map_clopenProjection_comp_eq_zero G M hV hW' h₂
  have z₂ : G.map p ≫ q' = 0 := map_clopenProjection_comp_eq_zero G M hW hV' h₁
  change G.map p = q
  calc G.map p = G.map p ≫ (q + q') := by rw [hq, Category.comp_id]
    _ = (G.map p + G.map p') ≫ q := by
      rw [Preadditive.comp_add, z₂, add_zero, Preadditive.add_comp, z₁, add_zero]
    _ = q := by rw [← G.map_add, hp, CategoryTheory.Functor.map_id, Category.id_comp]

end Functor

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (g : X ⟶ Y)
  [IsClosedImmersion g.left]
  (G : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y)) [G.Additive]
  {W : Y.left.Opens} (hW : IsClosed (W : Set Y.left))
  (h : IsClosed ((g.left ⁻¹ᵁ W : X.left.Opens) : Set X.left))
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hG : ∀ A : X.left.Opens, IsClosed (A : Set X.left) →
    Nonempty (G.obj ((extendFromOpen A (differentialOperatorSheaf X)).obj M) ≅
      (pushforwardDModule g).obj ((extendFromOpen A (differentialOperatorSheaf X)).obj M)))

include hG in
/-- **A functor which is the direct image on the parts** carries the projection of the preimage of
a part to that of the part. -/
theorem map_clopenProjection_of_iso_pushforward :
    G.map ((clopenProjection _ h).app M) = (clopenProjection _ hW).app (G.obj M) := by
  let V : Y.left.Opens := ⟨(W : Set Y.left)ᶜ, hW.isOpen_compl⟩
  have hz : ∀ (A : X.left.Opens) (B : Y.left.Opens), IsClosed (A : Set X.left) →
      A ⊓ g.left ⁻¹ᵁ B = ⊥ →
        IsZeroOn (G.obj ((extendFromOpen A (differentialOperatorSheaf X)).obj M)) B :=
    fun A B hA hd => isZeroOn_of_mono (hG A hA).some.hom
      ((isZeroOn_pushforwardDModule_iff g _).2 (isZeroOn_extendFromOpen_of_disjoint hd M))
  exact map_clopenProjection_of_isZeroOn G h hW M
    (hz _ V h (Opens.ext (Set.inter_compl_self _)))
    (hz _ W (g.left ⁻¹ᵁ W).isOpen.isClosed_compl (Opens.ext (Set.compl_inter_self _)))

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

include hG in
/-- A class whose image is fixed by the projection of a part is fixed by that of its preimage,
when the functor is injective on classes. -/
theorem clopenProjection_comp_of_map
    {A : SheafOfModules.{u} (differentialOperatorSheaf X)} {n : ℕ}
    (hinj : Function.Injective fun z : Ext A M n => z.mapExactFunctor G) {z : Ext A M n}
    (hz : (z.mapExactFunctor G).comp (Ext.mk₀ ((clopenProjection _ hW).app (G.obj M)))
      (add_zero n) = z.mapExactFunctor G) :
    z.comp (Ext.mk₀ ((clopenProjection _ h).app M)) (add_zero n) = z := hinj (by
  change (z.comp _ _).mapExactFunctor _ = _
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    map_clopenProjection_of_iso_pushforward g G hW h hG]
  exact hz)

end LanglandsSatake
