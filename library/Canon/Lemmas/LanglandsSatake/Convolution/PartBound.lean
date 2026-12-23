import Canon.Lemmas.CategoryTheory.Triangulated.CompactBoundedBelow
import Canon.Lemmas.ClassicalLanglands.SixOperations.DirectImageTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.ExtendFromPart
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImage
import Canon.Lemmas.LanglandsSatake.Convolution.PartDirectImage
import Canon.Lemmas.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.Lemmas.LanglandsSatake.Convolution.SmoothPairDimension
import Canon.ClassicalLanglands.DModule.ComponentShift

/-!
# The right adjoint of the inverse image on the parts of a relative dimension

Let `f : X ⟶ Y` be a smooth morphism and `U` the part of relative dimension `r`. The right adjoint
`RHom(D_{X→Y}, -)` of the inverse image takes the extension of a module from `U` to the de Rham
direct image of this extension shifted by `-r`. So a bound `f_* N ≥ -δ` gives the bound `r - δ` for
it.

## Main results

* `LanglandsSatake.nonempty_kInjectiveDerived_part_iso`
* `LanglandsSatake.isGE_kInjectiveDerived_part`, `LanglandsSatake.isLE_kInjectiveDerived_part`
* `LanglandsSatake.nonempty_homology_part_retract`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] DerivedCategory.kInjectiveDerivedCommShift

variable {k : Type u} [Field k]

section Range

variable {V X : Over (Spec (CommRingCat.of k))} (j : V ⟶ X) [IsOpenImmersion j.left]

/-- For an open and closed subscheme the extension of modules from it is, naturally, the direct
image of their restriction. -/
theorem nonempty_extendFromOpen_opensRange_iso (hj : IsClosed (j.left.opensRange : Set X.left)) :
    Nonempty (extendFromOpen j.left.opensRange (differentialOperatorSheaf X) ≅
      restrictDModules j ⋙ pushforwardDModules j) := by
  suffices h : ∀ N, IsIso (extendFromClopenSection (differentialOperatorSheaf X) hj N ≫
      (restrictDModulesAdjunction j).unit.app N) from
    ⟨NatIso.ofComponents (fun N => @asIso _ _ _ _ _ (h N)) fun {N N'} g => by
      have hu := (restrictDModulesAdjunction j).unit.naturality g
      simp only [Functor.id_map] at hu
      simp only [asIso_hom, Category.assoc]
      rw [reassoc_of% (extendFromClopenSection_naturality (differentialOperatorSheaf X) hj g)]
      exact congrArg (extendFromClopenSection (differentialOperatorSheaf X) hj N ≫ ·) hu⟩
  intro N
  let φ := extendFromClopenSection (differentialOperatorSheaf X) hj N ≫
    (restrictDModulesAdjunction j).unit.app N
  have (W : (Opens X.left)ᵒᵖ) : IsIso (φ.val.app W) := by
    have hle : j.left ''ᵁ (j.left ⁻¹ᵁ W.unop) ≤ j.left.opensRange ⊓ W.unop :=
      le_inf (j.left.image_le_opensRange _) (j.left.image_preimage_le _)
    have hge : j.left.opensRange ⊓ W.unop ≤ j.left ''ᵁ (j.left ⁻¹ᵁ W.unop) :=
      fun x ⟨⟨y, hy⟩, hxW⟩ => ⟨y, show j.left y ∈ W.unop from hy.symm ▸ hxW, hy⟩
    have : IsIso (homOfLE hle) :=
      ⟨homOfLE hge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    rw [ConcreteCategory.isIso_iff_bijective]
    refine (congrArg Function.Bijective (funext fun s => ?_)).mp
      (ConcreteCategory.bijective_of_isIso (N.val.presheaf.map (homOfLE hle).op))
    -- Extending by zero and restricting to the image is restriction.
    symm
    change resHom N (j.left.image_preimage_le W.unop)
        (extendByZeroApp (differentialOperatorSheaf X) hj N W.unop s) = resHom N hle s
    exact (resHom_resHom N hle inf_le_right _).symm.trans
      (congrArg (resHom N hle) (res_extendByZeroApp _ hj N W.unop s))
  have : IsIso ((SheafOfModules.forget _).map φ) :=
    (PresheafOfModules.isoMk (fun W => asIso (φ.val.app W))
      fun {_ _} i => φ.val.naturality i).isIso_hom
  have : IsIso φ := isIso_of_reflects_iso φ (SheafOfModules.forget _)
  exact this

end Range

variable {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Y.hom] (f : X ⟶ Y)
  [Smooth f.left]

omit [Smooth Y.hom] in
/-- The part of relative dimension `d` of a smooth map is smooth of relative dimension `d`. -/
theorem smoothOfRelativeDimension_relativeDimensionPart (d : ℕ) :
    SmoothOfRelativeDimension d ((relativeDimensionPart f (d : ℤ)).ι ≫ f.left) := by
  have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} d) :=
    @HasRingHomProperty.instIsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} d)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension d)) inferInstance
  let U := relativeDimensionPart f (d : ℤ)
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension.{u} d)
    (fun p : {p : ℕ × ℕ // (p.1 : ℤ) - p.2 = d} => U.ι ⁻¹ᵁ dimensionPairLocus f p.1)
    (top_le_iff.1 fun x _ => ?_)).2 fun p => ?_
  · obtain ⟨p, hp⟩ := Opens.mem_iSup.1 (x : U).2
    obtain ⟨hpr, hxp⟩ := Opens.mem_iSup.1 hp
    exact Opens.mem_iSup.2 ⟨⟨p, hpr⟩, hxp⟩
  · have e : (U.ι ⁻¹ᵁ dimensionPairLocus f p.1).ι ≫ U.ι ≫ f.left =
        (U.ι ∣_ dimensionPairLocus f p.1) ≫ (dimensionPairLocus f p.1).ι ≫ f.left := by
      rw [morphismRestrict_ι_assoc]
    rw [e]
    have := smoothOfRelativeDimension_dimensionPairLocus f p.1
    have hd : 0 + (p.1.1 - p.1.2) = d := by have := p.2; omega
    have h := smoothOfRelativeDimension_comp (n := 0) (m := p.1.1 - p.1.2)
      (U.ι ∣_ dimensionPairLocus f p.1) ((dimensionPairLocus f p.1).ι ≫ f.left)
    exact Eq.subst (motive := fun t => SmoothOfRelativeDimension t _) hd h

omit [Smooth Y.hom] in
/-- A smooth map has no part of negative relative dimension. -/
theorem relativeDimensionPart_eq_bot_of_neg {r : ℤ} (hr : r < 0) :
    relativeDimensionPart f r = ⊥ :=
  eq_bot_iff.2 fun x hx => by
    obtain ⟨p, hp⟩ := Opens.mem_iSup.1 hx
    obtain ⟨hpr, hxp⟩ := Opens.mem_iSup.1 hp
    have := le_of_mem_dimensionPairLocus f hxp
    omega

variable [CharZero k] [IsAlgClosed k]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint]

/-- **`RHom(D_{X→Y}, e_U N) ≅ f_* (e_U N)[-r]`** for the extension `e_U N` of a module from the
part `U` of relative dimension `r` of a smooth map, naturally in `N`. -/
theorem nonempty_kInjectiveDerived_part_iso (r : ℤ) :
    Nonempty (extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X) ⋙
        singleFunctor _ 0 ⋙ kInjectiveDerived (transferBimodule f).sheafHom ≅
      extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X) ⋙
        singleFunctor _ 0 ⋙ directImage f ⋙
          shiftFunctor (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y)))
            (-r)) := by
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  by_cases hr : r < 0
  · rw [relativeDimensionPart_eq_bot_of_neg f hr]
    have h0 := fun N =>
      (singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).map_isZero
      (isZero_extendFromOpen_bot (R := differentialOperatorSheaf X) N)
    exact ⟨IsZero.iso (Functor.isZero _ fun N =>
        (kInjectiveDerived (transferBimodule f).sheafHom).map_isZero (h0 N))
      (Functor.isZero _ fun N =>
        (shiftFunctor _ (-r)).map_isZero ((directImage f).map_isZero (h0 N)))⟩
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hr)
  let U := relativeDimensionPart f (d : ℤ)
  let j : Over.mk (U.ι ≫ X.hom) ⟶ X := Over.homMk U.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  have hU : j.left.opensRange = U := U.opensRange_ι
  have hj : IsClosed (j.left.opensRange : Set X.left) := by
    rw [hU]
    exact isClosed_relativeDimensionPart f _
  have : IsClosedImmersion j.left := IsClosedImmersion.of_isPreimmersion _ hj
  have : Smooth (Over.mk (U.ι ≫ X.hom)).hom := inferInstanceAs (Smooth (U.ι ≫ X.hom))
  have : SmoothOfRelativeDimension d (j ≫ f).left :=
    smoothOfRelativeDimension_relativeDimensionPart f d
  obtain ⟨e⟩ := nonempty_extendFromOpen_opensRange_iso j hj
  obtain ⟨E⟩ := nonempty_kInjectiveDerived_clopen_iso f j d
  rw [hU] at e
  exact ⟨Functor.isoWhiskerRight e _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (restrictDModules j) E ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.symm _⟩

omit [Smooth f.left] [IsAlgClosed k]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf X))).IsLeftAdjoint] in
/-- The direct image of a part is a summand of the direct image. -/
theorem nonempty_directImage_part_retract (r : ℤ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (Retract ((directImage f).obj ((singleFunctor _ 0).obj
        ((extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X)).obj N)))
      ((directImage f).obj ((singleFunctor _ 0).obj N))) :=
  let s : Retract ((extendFromOpen (relativeDimensionPart f r)
      (differentialOperatorSheaf X)).obj N) N :=
    ⟨extendFromClopenSection _ (isClosed_relativeDimensionPart f r) N,
      (extendFromOpenUnit _ _).app N, extendFromClopenSection_unit _ _ N⟩
  ⟨(s.map (singleFunctor _ 0)).map (directImage f)⟩

/-- **A bound `-δ` for `f_* N` gives the bound `r - δ` on the part of relative dimension `r`.** -/
theorem isGE_kInjectiveDerived_part (r δ : ℤ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    [((directImage f).obj ((singleFunctor _ 0).obj N)).IsGE (-δ)] :
    ((kInjectiveDerived (transferBimodule f).sheafHom).obj ((singleFunctor _ 0).obj
      ((extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X)).obj N))).IsGE
        (r - δ) := by
  obtain ⟨e₀⟩ := nonempty_kInjectiveDerived_part_iso f r
  have e := e₀.app N
  simp only [Functor.comp_obj] at e
  obtain ⟨s⟩ := nonempty_directImage_part_retract f r N
  have := Triangulated.CompactThick.isGE_of_retract TStructure.t s (-δ)
  have := TStructure.t.isGE_shift ((directImage f).obj ((singleFunctor _ 0).obj
    ((extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X)).obj N)))
    (-δ) (-r) (r - δ) (by omega)
  exact TStructure.t.isGE_of_iso e.symm _

/-- The cohomology in degree `i` on the part of relative dimension `r` is a summand of
`H^{i-r} f_* N`. -/
theorem nonempty_homology_part_retract (r i : ℤ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    Nonempty (Retract ((homologyFunctor _ i).obj
        ((kInjectiveDerived (transferBimodule f).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X)).obj N))))
      ((homologyFunctor _ (i - r)).obj ((directImage f).obj ((singleFunctor _ 0).obj N)))) := by
  obtain ⟨e₀⟩ := nonempty_kInjectiveDerived_part_iso f r
  have e := e₀.app N
  simp only [Functor.comp_obj] at e
  obtain ⟨s⟩ := nonempty_directImage_part_retract f r N
  exact ⟨(Retract.ofIso ((homologyFunctor _ i).mapIso e ≪≫
    ((homologyFunctor _ 0).shiftIso (-r) i (i - r) (by omega)).app _)).trans (s.map _)⟩

/-- **An upper bound `b` for `f_* N` gives the bound `b + r` on the part of relative dimension
`r`.** -/
theorem isLE_kInjectiveDerived_part (r b : ℤ)
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    [((directImage f).obj ((singleFunctor _ 0).obj N)).IsLE b] :
    ((kInjectiveDerived (transferBimodule f).sheafHom).obj ((singleFunctor _ 0).obj
      ((extendFromOpen (relativeDimensionPart f r) (differentialOperatorSheaf X)).obj N))).IsLE
        (b + r) :=
  (isLE_iff _ _).2 fun i hi => by
    obtain ⟨s⟩ := nonempty_homology_part_retract f r i N
    have := isZero_of_isLE ((directImage f).obj ((singleFunctor _ 0).obj N)) b (i - r) (by omega)
    exact (IsZero.iff_id_eq_zero _).2 (by rw [← s.retract, this.eq_of_tgt s.i 0, zero_comp])

end LanglandsSatake

end
