import Canon.ClassicalLanglands.Picard.Stack
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.StackLineBundle
import Canon.Lemmas.FurtherNotions.SieveDescent.Family

/-!
# Modules on the points of a cover

Let `f i : U i ⟶ S` be a family of schemes over `S`. The schemes over `S` that factor through some
`U i` are the points of a stack, and the modules on it are the quasi-coherent modules on the `U i`
with descent data.

## Main results

* `FurtherNotions.SieveDescent.equivalence`: the same for the points that lie in a sieve.
* `FurtherNotions.SieveDescent.exists_equivalence`.
-/

noncomputable section

universe u w

open CategoryTheory Opposite AlgebraicGeometry Pseudofunctor

namespace FurtherNotions.SieveDescent

section Comparison

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- The comparison of inverse images along composites, in terms of the pseudofunctor. -/
theorem mapComp'_hom_app (M : Z.Modules) :
    (moduleInverseImage.mapComp' g.op.toLoc f.op.toLoc
        (f ≫ g).op.toLoc rfl).hom.toNatTrans.app M =
      (Scheme.Modules.pullbackComp f g).inv.app M :=
  (mapComp'_op_hom_app (F := moduleInverseImage) f g M).trans rfl

/-- A composite of comparison maps, in terms of the pseudofunctor. -/
theorem comp_eq {M : Z.Modules} {N : Y.Modules} {P : X.Modules}
    (l : (Scheme.Modules.pullback g).obj M ⟶ N) (l' : (Scheme.Modules.pullback f).obj N ⟶ P) :
    (Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g)).hom.app M ≫
        (Scheme.Modules.pullbackComp f g).inv.app M ≫ (Scheme.Modules.pullback f).map l ≫ l' =
      (moduleInverseImage.mapComp' g.op.toLoc f.op.toLoc
          (f ≫ g).op.toLoc rfl).hom.toNatTrans.app M ≫
        (moduleInverseImage.map f.op.toLoc).toFunctor.map l ≫ l' := by
  have h : (Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g)).hom.app M = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  rw [h, Category.id_comp]
  exact congrArg (· ≫ (Scheme.Modules.pullback f).map l ≫ l') (mapComp'_hom_app f g M).symm

end Comparison

variable {S : Scheme.{u}}

/-- The modules of descent data are quasi-coherent. -/
abbrev IsQuasicoherent {ι : Type w} {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ S} :
    ObjectProperty (moduleInverseImage.DescentData f) :=
  fun D => ∀ i, (D.obj i : (U i).Modules).IsQuasicoherent

instance {ι : Type w} {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ S} :
    (IsQuasicoherent (f := f)).IsClosedUnderIsomorphisms where
  of_iso {D D'} e h i :=
    have := h i
    Scheme.Modules.isQuasicoherent_of_iso (M := D.obj i) (N := D'.obj i)
      ⟨e.hom.hom i, e.inv.hom i, congr($(e.hom_inv_id).hom i), congr($(e.inv_hom_id).hom i)⟩

section Sieve

variable (R : Sieve S)

/-- The points of a scheme that lie in a sieve. -/
abbrev points : R.arrows.category ⥤ Over S :=
  ObjectProperty.ι _

variable {R}

/-- For a module on the points of a sieve, the map of a composite is the composite of the two
maps. -/
theorem map_comp (L : StackModule (points R)) {a b c : R.arrows.category} (g : a ⟶ b) (h : b ⟶ c) :
    L.map (g ≫ h) = (moduleInverseImage.mapComp' h.hom.left.op.toLoc g.hom.left.op.toLoc
        (g ≫ h).hom.left.op.toLoc rfl).hom.toNatTrans.app (L.obj c) ≫
      (moduleInverseImage.map g.hom.left.op.toLoc).toFunctor.map (L.map h) ≫ L.map g :=
  (L.map_comp_eq g h).trans (comp_eq g.hom.left h.hom.left (L.map h) (L.map g))

/-- The module given by descent data on quasi-coherent modules. -/
def ofDescentData (D : moduleInverseImage.DescentData fun a : R.arrows.category => a.obj.hom)
    (hD : IsQuasicoherent D) : StackModule (points R) where
  obj := D.obj
  map g := comparison D g
  isIso_map g := isIso_comparison g
  map_comp g h := FurtherNotions.PullbackCoherence.map_comp_of_eq rfl
    ((comparison_comp g h).trans (comp_eq g.hom.left h.hom.left _ _).symm)
  isQuasicoherent := hD

variable (R) in
/-- Modules on the points that lie in a sieve are quasi-coherent modules with descent data. -/
def equivalence : StackModule (points R) ≌
    (IsQuasicoherent (f := fun a : R.arrows.category => a.obj.hom)).FullSubcategory where
  functor :=
    { obj L := ⟨@descentData _ _ moduleInverseImage S R L.obj L.map L.isIso_map (map_comp L),
        L.isQuasicoherent⟩
      map {L L'} φ := ObjectProperty.homMk
        { hom := φ.app
          comm Y q a b f g hf hg :=
            @map_transition _ _ moduleInverseImage S R L.obj L'.obj L.map L.isIso_map L'.map
              L'.isIso_map φ.app φ.naturality _ _ _ (arrow (a := point q f hf) f hf)
              (arrow (a := point q f hf) g hg) } }
  inverse :=
    { obj D := ofDescentData D.obj D.property
      map ψ :=
        { app := ψ.hom.hom
          naturality := comparison_naturality ψ.hom } }
  unitIso := NatIso.ofComponents
    (fun L => StackModule.isoMk (fun a => Iso.refl (L.obj a))
      fun {a b} g => (congrArg (· ≫ _)
        ((Scheme.Modules.pullback g.hom.left).map_id (L.obj b))).trans
          ((Category.id_comp _).trans ((@comparison_descentData _ _ moduleInverseImage S R
            L.obj L.map L.isIso_map (map_comp L) a b g).trans (Category.comp_id _).symm)))
    fun φ => StackModule.hom_ext fun a =>
      (Category.comp_id (φ.app a)).trans (Category.id_comp _).symm
  counitIso := NatIso.ofComponents (fun D => ObjectProperty.isoMk _ (comparisonIso D.obj))
    fun ψ => ObjectProperty.hom_ext _ (DescentData.hom_ext fun a =>
      (Category.comp_id (ψ.hom.hom a)).trans (Category.id_comp _).symm)
  functor_unitIso_comp L :=
    ObjectProperty.hom_ext _ (DescentData.hom_ext fun a => Category.comp_id (𝟙 (L.obj a)))

end Sieve

variable {ι : Type w} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ S)

/-- A member of a family of schemes over `S`, as a point in the sieve of the family. -/
abbrev member (i : ι) : (Sieve.ofArrows U f).arrows.category :=
  ⟨Over.mk (f i), Sieve.ofArrows_mk U f i⟩

/-- A point in the sieve of a family factors through a member of the family. -/
theorem exists_factor (a : (Sieve.ofArrows U f).arrows.category) :
    ∃ (i : ι) (g : a.obj.left ⟶ U i), g ≫ f i = a.obj.hom ≫ (Iso.refl S).inv := by
  obtain ⟨_, g, _, ⟨i⟩, h⟩ := a.property
  exact ⟨i, g, h.trans (Category.comp_id _).symm⟩

/-- Descent data on the points in the sieve of a family are quasi-coherent if they are on the
family. -/
theorem isQuasicoherent_of_member
    (D : moduleInverseImage.DescentData fun a : (Sieve.ofArrows U f).arrows.category => a.obj.hom)
    (h : ∀ i, (D.obj (member f i) : (U i).Modules).IsQuasicoherent) : IsQuasicoherent D := by
  intro a
  obtain ⟨i, g, hg⟩ := exists_factor f a
  have := h i
  let e : (Scheme.Modules.pullback g).obj (D.obj (member f i) : (U i).Modules) ≅ D.obj a :=
    @asIso a.obj.left.Modules _ _ _ _
      (isIso_comparison (D := D) (arrow (b := member f i) g (hg.trans (Category.comp_id _))))
  exact @Scheme.Modules.isQuasicoherent_of_iso _ _ _ e
    (Scheme.Modules.isQuasicoherent_pullback_obj g _)

/-- Modules on the points over `S` that factor through a member of a family are quasi-coherent
modules on the members with descent data. -/
theorem exists_equivalence :
    ∃ e : StackModule (points (Sieve.ofArrows U f)) ≌ (IsQuasicoherent (f := f)).FullSubcategory,
      ∀ L i, Nonempty (((e.functor.obj L).obj.obj i : (U i).Modules) ≅ L.obj (member f i)) := by
  choose β q hq using exists_factor f
  let e := DescentData.pullFunctorEquivalence moduleInverseImage (f' := f) (Iso.refl S)
    (f := fun a : (Sieve.ofArrows U f).arrows.category => a.obj.hom) (α := member f)
    (p' := fun i => 𝟙 (U i)) (fun i => (Category.id_comp _).trans (Category.comp_id _).symm) hq
  have h : (IsQuasicoherent (f := f)).inverseImage e.functor = IsQuasicoherent := by
    ext D
    refine ⟨fun hD => isQuasicoherent_of_member f D fun i => ?_, fun hD i => ?_⟩
    · exact @Scheme.Modules.isQuasicoherent_of_iso (U i) _ _
        (idIso moduleInverseImage (D.obj (member f i))) (hD i)
    · have := hD (member f i)
      exact Scheme.Modules.isQuasicoherent_of_iso
        (idIso moduleInverseImage (D.obj (member f i))).symm
  exact ⟨(equivalence _).trans (e.congrFullSubcategory h),
    fun L i => ⟨idIso moduleInverseImage (L.obj (member f i))⟩⟩

end FurtherNotions.SieveDescent
