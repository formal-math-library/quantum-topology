import Canon.Lemmas.FurtherTheory.LocallyCoCartesian.BaseChange
import Canon.Lemmas.InfinityCat.NerveElements
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Locally coCartesian edges of categories

The nerve carries the fibre product of two functors to the fibre product of the nerves.  For a
functor `P : E ⥤ B` and an arrow `f` of `E` the base change along the image of `f` is therefore
again the nerve of a category, in which the arrows out of the end of `f` lie over identities.  So
`f` is locally coCartesian exactly when it is cocartesian in the sense of Mathlib, while it is
coCartesian when it is strongly cocartesian.

## Main results

* `FurtherTheory.LocallyCoCartesian.isPullback_nerveMap`
* `FurtherTheory.LocallyCoCartesian.nerveMap_iff`
-/

universe v u

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat

namespace FurtherTheory.LocallyCoCartesian

section FibreProduct

variable {A B E : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} E]

/-- The objects of the fibre product of two functors: pairs of objects with the same image. -/
structure FibreProduct (P : E ⥤ B) (G : A ⥤ B) where
  /-- The first object. -/
  left : E
  /-- The second object. -/
  right : A
  /-- Their images agree. -/
  w : P.obj left = G.obj right

variable {P : E ⥤ B} {G : A ⥤ B}

instance : Category.{v} (FibreProduct P G) where
  Hom a b := {f : (a.left ⟶ b.left) × (a.right ⟶ b.right) //
    P.map f.1 = eqToHom a.w ≫ G.map f.2 ≫ eqToHom b.w.symm}
  id a := ⟨(𝟙 _, 𝟙 _), by simp⟩
  comp f g := ⟨(f.1.1 ≫ g.1.1, f.1.2 ≫ g.1.2), by
    rw [P.map_comp, f.2, g.2]
    simp⟩
  id_comp f := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  comp_id f := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _) (Category.assoc _ _ _))

variable (P G) in
/-- The first projection of the fibre product. -/
def FibreProduct.fst : FibreProduct P G ⥤ E where
  obj a := a.left
  map f := f.1.1

variable (P G) in
/-- The second projection of the fibre product. -/
def FibreProduct.snd : FibreProduct P G ⥤ A where
  obj a := a.right
  map f := f.1.2

/-- The two composites to the base agree. -/
theorem FibreProduct.condition : fst P G ⋙ P = snd P G ⋙ G :=
  CategoryTheory.Functor.ext (fun a => a.w) fun _ _ f => f.2

/-- A functor to the fibre product is determined by its components. -/
theorem FibreProduct.functor_ext {D : Type*} [Category* D] {K L : D ⥤ FibreProduct P G}
    (h₁ : K ⋙ fst P G = L ⋙ fst P G) (h₂ : K ⋙ snd P G = L ⋙ snd P G) : K = L := by
  have hobj : ∀ d, K.obj d = L.obj d := fun d => by
    have e₁ : (K.obj d).left = (L.obj d).left := Functor.congr_obj h₁ d
    have e₂ : (K.obj d).right = (L.obj d).right := Functor.congr_obj h₂ d
    cases hK : K.obj d
    cases hL : L.obj d
    simp_all
  refine CategoryTheory.Functor.ext hobj fun a b f => Subtype.ext (Prod.ext ?_ ?_)
  · refine (Functor.congr_hom h₁ f).trans ?_
    change _ = (fst P G).map (eqToHom (hobj a) ≫ L.map f ≫ eqToHom (hobj b).symm)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  · refine (Functor.congr_hom h₂ f).trans ?_
    change _ = (snd P G).map (eqToHom (hobj a) ≫ L.map f ≫ eqToHom (hobj b).symm)
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl

/-- Functors that agree over the base give one to the fibre product. -/
def FibreProduct.lift {D : Type*} [Category* D] (K : D ⥤ E) (L : D ⥤ A) (h : K ⋙ P = L ⋙ G) :
    D ⥤ FibreProduct P G where
  obj d := ⟨K.obj d, L.obj d, Functor.congr_obj h d⟩
  map f := ⟨(K.map f, L.map f), Functor.congr_hom h f⟩
  map_id d := Subtype.ext (Prod.ext (K.map_id d) (L.map_id d))
  map_comp f g := Subtype.ext (Prod.ext (K.map_comp f g) (L.map_comp f g))

variable (P G) in
/-- **The nerve of a fibre product of categories is the fibre product of the nerves.** -/
theorem isPullback_nerveMap :
    IsPullback (nerveMap (FibreProduct.fst P G)) (nerveMap (FibreProduct.snd P G)) (nerveMap P)
      (nerveMap G) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨ConcreteCategory.hom_ext _ _ fun c => ?_, ?_, ?_⟩
  · exact congrArg (fun F => (c : ComposableArrows (FibreProduct P G) _) ⋙ F)
      FibreProduct.condition
  · rintro (c : ComposableArrows _ _) (d : ComposableArrows _ _) ⟨h₁, h₂⟩
    exact FibreProduct.functor_ext h₁ h₂
  · intro (c : ComposableArrows E _) (d : ComposableArrows A _) h
    exact ⟨FibreProduct.lift c d h, rfl, rfl⟩

end FibreProduct

/-- Over an edge that is an isomorphism from the interval, locally coCartesian edges are
coCartesian. -/
theorem iff_of_isIso {X S : SSet.{u}} {p : X ⟶ S} {e : X _⦋1⦌}
    [IsIso (SSet.yonedaEquiv.symm (p.app _ e))] :
    IsLocallyCoCartesianEdge p e ↔ IsCoCartesianEdge p e := by
  rw [iff_fillsHornsOverEdge]
  refine ⟨fun h n σ₀ τ hσ₀ hd => ?_, IsCoCartesianEdge.fillsHornsOverEdge⟩
  let a := SSet.yonedaEquiv.symm (p.app _ e)
  have hτ : τ ≫ inv a = stdSimplex.map (collapseFirst n) := by
    refine LanglandsTheory.eq_map_collapseFirst _ ?_
    have h₁ : τ.app _ (hornInitialEdge n).1 = p.app _ e := by
      rw [← hd]
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hσ₀ _) (hornInitialEdge n)).symm
    rw [NatTrans.comp_app_apply, h₁]
    refine (congrArg ((inv a).app _) (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm).trans ?_
    rw [← SSet.yonedaEquiv_comp, IsIso.hom_inv_id]
  obtain rfl : τ = stdSimplex.map (collapseFirst n) ≫ a := by
    rw [← hτ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact h n σ₀ hσ₀ hd

variable {E B : Type u} [SmallCategory E] [SmallCategory B]

/-- **For categories the locally coCartesian edges are the cocartesian arrows**: those through
which every arrow with the same source and image factors, uniquely over the identity. -/
theorem nerveMap_iff (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    IsLocallyCoCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      P.IsCocartesian (P.map f) f := by
  let G : ULift.{u} (Fin 2) ⥤ B :=
    (ULift.orderIso (α := Fin 2)).monotone.functor ⋙ ComposableArrows.mk₁ (P.map f)
  let a : FibreProduct P G := ⟨x, ⟨0⟩, rfl⟩
  let b : FibreProduct P G := ⟨y, ⟨1⟩, rfl⟩
  let i : (⟨0⟩ : ULift.{u} (Fin 2)) ⟶ ⟨1⟩ :=
    homOfLE (show ULift.up 0 ≤ ULift.up 1 from Fin.zero_le 1)
  let g : a ⟶ b := ⟨(f, i), by
    change P.map f = 𝟙 _ ≫ P.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]⟩
  have hi : (nerveMap (FibreProduct.snd P G)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) =
      SSet.yonedaEquiv (stdSimplex.isoNerve.{u} 1).hom :=
    CategoryTheory.Functor.ext (fun k => by fin_cases k <;> rfl) fun _ _ _ =>
      Subsingleton.elim _ _
  have : IsIso (SSet.yonedaEquiv.symm
      ((nerveMap (FibreProduct.snd P G)).app (op ⦋1⦌) (ComposableArrows.mk₁ g))) := by
    rw [hi, Equiv.symm_apply_apply]
    infer_instance
  have key := (iff_of_isPullback (isPullback_nerveMap P G) (ComposableArrows.mk₁ g)).symm.trans
    ((iff_of_isIso (p := nerveMap (FibreProduct.snd P G))).trans
      (isCoCartesianEdge_nerveMap_mk₁_iff (FibreProduct.snd P G) g))
  rw [nerveMap_app_mk₁] at key
  refine key.trans ⟨fun h => ⟨fun {z} φ hφ => ?_⟩, fun h z φ w _ => ?_⟩
  · have hz := IsHomLift.codomain_eq P (P.map f) φ
    let c : FibreProduct P G := ⟨z, ⟨1⟩, hz⟩
    let φ' : a ⟶ c := ⟨(φ, i), IsHomLift.fac' P (P.map f) φ⟩
    obtain ⟨χ, ⟨-, hχ⟩, hu⟩ := h φ' (𝟙 _) (Category.comp_id _)
    refine ⟨χ.1.1, ⟨IsHomLift.of_fac' P _ _ rfl hz χ.2, congrArg (fun t => t.1.1) hχ⟩, ?_⟩
    rintro ψ ⟨_, hψ⟩
    exact congrArg (fun t => t.1.1) (hu ⟨(ψ, 𝟙 _), IsHomLift.fac' P (𝟙 (P.obj y)) ψ⟩
      ⟨rfl, Subtype.ext (Prod.ext hψ (Subsingleton.elim _ _))⟩)
  · obtain ⟨z, ⟨r⟩, hz⟩ := z
    obtain rfl : r = 1 := le_antisymm (Fin.le_last _) (leOfHom (X := ULift.{u} (Fin 2)) w)
    have : P.IsHomLift (P.map f) φ.1.1 := IsHomLift.of_fac' P _ _ rfl hz φ.2
    obtain ⟨χ, ⟨hχ, hfχ⟩, hu⟩ := h.universal_property φ.1.1
    refine ⟨⟨(χ, w), IsHomLift.fac' P (𝟙 (P.obj y)) χ⟩, ⟨rfl,
      Subtype.ext (Prod.ext hfχ (Subsingleton.elim _ _))⟩, ?_⟩
    rintro ψ ⟨-, hψ⟩
    exact Subtype.ext (Prod.ext (hu _ ⟨IsHomLift.of_fac' P _ _ rfl hz ψ.2,
      congrArg (fun t => t.1.1) hψ⟩) (Subsingleton.elim _ _))

end FurtherTheory.LocallyCoCartesian
