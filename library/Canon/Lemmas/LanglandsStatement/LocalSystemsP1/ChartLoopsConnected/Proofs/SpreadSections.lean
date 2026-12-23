import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Levels

/-!
# Sections at the start spread over the cylinder of levels

The start of the levels maps to every level, so sections of a diagram at the start spread to
sections over the cylinder.  For a kernel of the maps to the end these end at the constants, so
two components of sections of the kernel that stay apart at the start give sections over the
cylinder with constant end outside the component of the constants.

## Main definitions

* `DerivedGeometry.Levels.fromStart`, `DerivedGeometry.Levels.spreadSections`

## Main results

* `DerivedGeometry.exists_indexCylinder_section_ne`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.RelativeNerve
open InfinityCat.Monadicity (Family lastObj lastTransition)

noncomputable section

namespace DerivedGeometry

namespace Levels

variable (C : Type (u + 1)) [Category.{u} C]

/-- The map of the start to a level. -/
def fromStart : proj C ⋙ inclusion C 0 ⟶ 𝟭 (Levels C) where
  app x := AsSmall.up.map
    (Prod.mkHom
      (levelsUp.map
        (homOfLE (Fin.zero_le (AsSmall.down.obj x).1.objDown.down)))
      (𝟙 (AsSmall.down.obj x).2))
  naturality _ _ f := ULift.down_injective (Prod.ext (Subsingleton.elim _ _)
    ((Category.comp_id f.down.2).trans (Category.id_comp f.down.2).symm))

variable {C} (P : Levels C ⥤ SSet.{u + 1})

/-- Sections at the start as a family over the cylinder. -/
def spreadFamily {B : SSet.{u + 1}}
    (φ : Family (fst (nerve (AsSmall.{u + 1} C)) B) (inclusion C 0 ⋙ P)) :
    Family (fst (nerve (AsSmall.{u + 1} C) ⊗ Δ[1]) B ≫ indexCylinder C) P where
  val k p := (P.map ((fromStart C).app (lastObj
      (fst (nerve (AsSmall.{u + 1} C) ⊗ Δ[1]) B ≫ indexCylinder C) p))).app (op k)
    (φ.val k ((fst (nerve (AsSmall.{u + 1} C)) Δ[1] ▷ B).app (op k) p))
  compat {k l} ψ p := by
    let b := fst (nerve (AsSmall.{u + 1} C) ⊗ Δ[1]) B ≫ indexCylinder C
    let a := (fst (nerve (AsSmall.{u + 1} C)) Δ[1] ▷ B).app (op k) p
    refine (Monadicity.map_map_apply P _ _ _).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply
      (P.map ((fromStart C).app (lastObj b p))) ψ.op (φ.val k a))
    refine Eq.trans ?_ (congrArg ((P.map ((fromStart C).app (lastObj b p))).app (op l))
      (φ.compat ψ a))
    refine Eq.trans ?_ (Monadicity.map_map_apply P _ _ _).symm
    refine congrArg (fun f => (P.map f).app (op l) _) ?_
    exact ((fromStart C).naturality (lastTransition b ψ p)).symm.trans
      (congrArg (fun f => (inclusion C 0).map f ≫ (fromStart C).app (lastObj b p))
        (lastTransition_comp_nerveMap b (proj C) ψ p).symm)

/-- The start of the levels, as a map of nerves. -/
abbrev startMap (C : Type (u + 1)) [Category.{u} C] :
    (nerve (AsSmall.{u + 1} C) : SSet.{u + 1}) ⟶ nerve (Levels C) :=
  nerveMap (inclusion C 0)

variable (C) in
/-- Sections at the start, spread over the cylinder. -/
def spreadSections :
    mapOver (𝟙 (nerve (AsSmall.{u + 1} C))) (Export.relativeNerve.proj (inclusion C 0 ⋙ P)) ⟶
      mapOver (indexCylinder C) (Export.relativeNerve.proj P) :=
  mapOver.curry _ _ (spreadFamily P (Family.ofHom
    (mapOver.ev (𝟙 (nerve (AsSmall.{u + 1} C))) (Export.relativeNerve.proj (inclusion C 0 ⋙ P)))
    ((mapOver.ev_comp _ _).trans (Category.comp_id _)))).toHom (Family.toHom_proj _)

/-- At the start the map to a level is the identity. -/
theorem map_fromStart_start (z : AsSmall.{u + 1} C) :
    P.map ((fromStart C).app ((inclusion C 0).obj z)) = 𝟙 _ := by
  rw [show (fromStart C).app ((inclusion C 0).obj z) = 𝟙 _ from
    ULift.down_injective (Prod.ext (Subsingleton.elim _ _) rfl)]
  exact P.map_id _

/-- At the end the map from the start is the map to the end. -/
theorem fromStart_end (z : AsSmall.{u + 1} C) :
    (fromStart C).app ((inclusion C 1).obj z) = (toEnd C).app ((inclusion C 0).obj z) :=
  ULift.down_injective (Prod.ext (Subsingleton.elim _ _) rfl)

/-- Spread sections restrict at the start to the sections. -/
theorem spreadSections_precomp_start
    (h : SSet.ι₀ ≫ indexCylinder C = 𝟙 (nerve (AsSmall.{u + 1} C)) ≫ startMap C) :
    spreadSections C P ≫ mapOver.precomp SSet.ι₀ h (Export.relativeNerve.proj P) =
      (mapOverIsoOfIsPullback (isPullback_reindex.{u + 1} (inclusion C 0) P) (𝟙 _)).hom := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, spreadSections, mapOver.whiskerLeft_curry_ev, mapOverIsoOfIsPullback,
    mapOver.whiskerLeft_curry_ev]
  refine Monadicity.hom_ext (b := fst _ _ ≫ 𝟙 _ ≫ startMap C)
    (by rw [Category.assoc, Family.toHom_proj, whiskerRight_fst_assoc, h])
    (by rw [Category.assoc, reindex_proj, ← Category.assoc, mapOver.ev_comp, Category.assoc])
    fun k p => ?_
  refine Eq.trans ?_ (ofHom_comp_reindex.{u + 1} (inclusion C 0) P _
    (mapOver.ev_comp _ _) _ k p).symm
  refine (congrArg (fun φ : Family _ P => φ.val k ((SSet.ι₀ ▷ _).app (op k) p))
    (Family.ofHom_toHom _)).trans ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (map_fromStart_start P _) (op k)) _

end Levels

open Levels

variable {C : Type (u + 1)} [Category.{u} C] {P : Levels C ⥤ SSet.{u + 1}}
  {G : AsSmall.{u + 1} C ⥤ SSet.{u + 1}} (α : G ⟶ inclusion C 0 ⋙ P)
  (hconst : ∀ i n (g g' : (G.obj i).obj n),
    (P.map ((toEnd C).app ((inclusion C 0).obj i))).app n ((α.app i).app n g) =
      (P.map ((toEnd C).app ((inclusion C 0).obj i))).app n ((α.app i).app n g'))
  (c : (Functor.const (Levels C)).obj (Δ[0] : SSet.{u + 1}) ⟶ P)
  (g₀ : (Functor.const (AsSmall.{u + 1} C)).obj (Δ[0] : SSet.{u + 1}) ⟶ G)
  (hc : g₀ ≫ α = restrictConstant (inclusion C 0) P c)

include hconst hc in
/-- Spread sections of a kernel end at the constants. -/
theorem postcomp_spreadSections_precomp_end :
    mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α) ≫
        spreadSections C P ≫
          mapOver.precomp SSet.ι₁ rfl (Export.relativeNerve.proj P) =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫
        constantSectionsOn c (SSet.ι₁ ≫ indexCylinder C) := by
  rw [comp_constantSectionsOn]
  refine eq_constantsOn _ _ _ _ fun k p => ?_
  have e : (nerve (AsSmall.{u + 1} C) ◁
      (mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α) ≫
        spreadSections C P ≫
          mapOver.precomp SSet.ι₁ rfl (Export.relativeNerve.proj P))) ≫ mapOver.ev _ _ =
      ((SSet.ι₁ ▷ _) ≫ (_ ◁
        mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α))) ≫
        (spreadFamily P (Family.ofHom (mapOver.ev (𝟙 _) _)
          ((mapOver.ev_comp _ _).trans (Category.comp_id _)))).toHom := by
    rw [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      Category.assoc, mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc,
      spreadSections, mapOver.whiskerLeft_curry_ev, whisker_exchange_assoc, Category.assoc]
  simp only [e]
  let m : nerve (AsSmall.{u + 1} C) ⊗ mapOver (𝟙 (nerve (AsSmall.{u + 1} C)))
      (Export.relativeNerve.proj G) ⟶ Export.relativeNerve G := mapOver.ev _ _
  have hm : m ≫ Export.relativeNerve.proj G = fst _ _ :=
    (mapOver.ev_comp _ _).trans (Category.comp_id _)
  let g := (Family.ofHom m hm).val k p
  let z := lastObj (fst (nerve (AsSmall.{u + 1} C))
    (mapOver (𝟙 (nerve (AsSmall.{u + 1} C))) (Export.relativeNerve.proj G))) p
  refine Eq.trans ?_ ((hconst z (op k) g ((g₀.app z).app (op k)
    ((SSet.stdSimplex.isTerminalObj₀.from (mapOver (𝟙 (nerve (AsSmall.{u + 1} C)))
      (Export.relativeNerve.proj G))).app (op k) p.2))).trans ?_)
  · refine (congrArg (fun φ : Family _ P => φ.val k (((SSet.ι₁ ▷ _) ≫ (_ ◁
      mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat α)
        (Monadicity.nerveMapNat_proj α))).app (op k) p)) (Family.ofHom_toHom _)).trans ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg P.map (fromStart_end z)) (op k)) _).trans ?_
    refine congrArg ((P.map ((toEnd C).app ((inclusion C 0).obj z))).app (op k)) ?_
    let W := nerve (AsSmall.{u + 1} C) ◁
      mapOver.postcomp (𝟙 _) (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α)
    change (Family.ofHom (mapOver.ev (𝟙 _) _)
      ((mapOver.ev_comp _ _).trans (Category.comp_id _))).val k (W.app (op k) p) = _
    refine (Family.ofHom_comp (mapOver.ev (𝟙 _) _)
      ((mapOver.ev_comp _ _).trans (Category.comp_id _)) W k p).symm.trans ?_
    exact (family_val_congr (mapOver.whiskerLeft_postcomp_ev (𝟙 (nerve (AsSmall.{u + 1} C)))
      (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α))
      (by rw [Category.assoc, mapOver.ev_comp, Category.comp_id])
      (by rw [Category.assoc, Monadicity.nerveMapNat_proj, mapOver.ev_comp, Category.comp_id]
          exact (whiskerLeft_fst _ _).symm)
      p).trans (Family.ofHom_nerveMapNat α m hm k p)
  · refine (congrArg (fun (x : (Functor.const (AsSmall.{u + 1} C)).obj (Δ[0] : SSet.{u + 1}) ⟶
        inclusion C 0 ⋙ P) => (P.map ((toEnd C).app ((inclusion C 0).obj z))).app (op k)
      ((x.app z).app (op k) ((SSet.stdSimplex.isTerminalObj₀.from (mapOver
        (𝟙 (nerve (AsSmall.{u + 1} C))) (Export.relativeNerve.proj G))).app (op k) p.2))) hc).trans
      ?_
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((c.naturality ((toEnd C).app ((inclusion C 0).obj z))).symm.trans
        (Category.id_comp _)) (op k)) _

include hconst hc in
/-- **Sections over the cylinder with constant end outside the component of the constants**, from
two components of sections of a kernel that stay apart among the sections at the start. -/
theorem exists_indexCylinder_section_ne
    (hinj : Function.Injective (SSet.mapπ₀ (mapOver.postcomp (𝟙 (nerve (AsSmall.{u + 1} C)))
      (Monadicity.nerveMapNat α) (Monadicity.nerveMapNat_proj α))))
    (hG : ¬Subsingleton (SSet.π₀ (mapOver (𝟙 (nerve (AsSmall.{u + 1} C)))
      (Export.relativeNerve.proj G)))) :
    let R := SSet.mapπ₀ (mapOver.precomp SSet.ι₁ rfl (Export.relativeNerve.proj P) :
      mapOver (indexCylinder C) _ ⟶ _)
    let x₀ := SSet.π₀.mk (SSet.yonedaEquiv (constantSectionsOn c (indexCylinder C)))
    (R ⁻¹' {R x₀}).Nontrivial := by
  intro R x₀
  let A := mapOver.postcomp (𝟙 (nerve (AsSmall.{u + 1} C))) (Monadicity.nerveMapNat α)
    (Monadicity.nerveMapNat_proj α)
  let g₁ := constantSectionsOn g₀ (𝟙 (nerve (AsSmall.{u + 1} C)))
  obtain ⟨v, hv⟩ : ∃ v, SSet.π₀.mk v ≠ SSet.π₀.mk (SSet.yonedaEquiv g₁) := by
    by_contra h
    refine hG ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
    exact (not_not.1 fun ha => h ⟨a, ha⟩).trans (not_not.1 fun hb => h ⟨b, hb⟩).symm
  refine ⟨SSet.π₀.mk ((A ≫ spreadSections C P).app _ v), ?_, x₀, rfl, fun he => hv (hinj ?_)⟩
  · simp only [R, x₀, Set.mem_preimage, Set.mem_singleton_iff]
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, constantSectionsOn_precomp]
    refine congrArg SSet.π₀.mk ((congrArg (fun m => m.app (op ⦋0⦌) v)
      (postcomp_spreadSections_precomp_end α hconst c g₀ hc)).trans ?_)
    refine congrArg ((constantSectionsOn c (SSet.ι₁ ≫ indexCylinder C)).app (op ⦋0⦌)) ?_
    exact SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  · have h : SSet.ι₀ ≫ indexCylinder C = 𝟙 (nerve (AsSmall.{u + 1} C)) ≫ startMap C :=
      (ι₀_indexCylinder C).trans (Category.id_comp _).symm
    have he' := congrArg (SSet.mapπ₀
      (mapOver.precomp SSet.ι₀ h (Export.relativeNerve.proj P))) he
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, constantSectionsOn_precomp,
      ← constantSectionsOn_reindex, ← hc, ← constantSectionsOn_postcomp] at he'
    let e := mapOverIsoOfIsPullback (isPullback_reindex.{u + 1} (inclusion C 0) P)
      (𝟙 (nerve (AsSmall.{u + 1} C)))
    have hs : (mapOver.precomp SSet.ι₀ h (Export.relativeNerve.proj P)).app (op ⦋0⦌)
        ((A ≫ spreadSections C P).app _ v) = e.hom.app _ (A.app _ v) :=
      congrArg (fun m => m.app (op ⦋0⦌) (A.app _ v)) (spreadSections_precomp_start P h)
    have : Function.Injective (SSet.mapπ₀ e.hom) :=
      Function.LeftInverse.injective (g := SSet.mapπ₀ e.inv) fun a => by
        rw [← SSet.mapπ₀_comp_apply, e.hom_inv_id, SSet.mapπ₀_id_apply]
    refine this ?_
    rw [SSet.mapπ₀_mk A, SSet.mapπ₀_mk A, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_comp]
    exact (congrArg SSet.π₀.mk hs.symm).trans he'

end DerivedGeometry

end
