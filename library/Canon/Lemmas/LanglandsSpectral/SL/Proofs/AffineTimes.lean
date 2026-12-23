import Canon.Bridge.Proofs.DerivedGeometry.IndProper.Assembly
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.PerfectTransfer
import Canon.Lemmas.CategoryTheory.Triangulated.ImageHomBijective
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.AffinePerfect
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Operators.UnitMap
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.ProductBaseChange
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.UnitGenerator

/-!
# An affine prestack times a contractible one

Let `Γ` be a prestack such that pullback of sheaves from the point is fully faithful and let `W`
be the path replacement of an affine point.  Pushforward from `W × Γ` to `Γ` commutes with
pullback, so the morphisms out of the unit of `W` are unchanged by pullback to `W × Γ`, and as
the unit generates, pullback along the projection is fully faithful.

## Main results

* `LanglandsSpectral.full_and_faithful_sheafPullback_prodFst_pathReplacement`
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial Opposite
  MonoidalCategory InfinityCat InfinityFoundations CategoryTheory.Triangulated
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Maps to the point are unique. -/
theorem hom_ext_point {Y : Prestack k} (a b : Y ⟶ point k) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.comp_id _).symm.trans
    ((Over.w a.hom).trans ((Over.w b.hom).symm.trans (Category.comp_id _)))))

omit [CharZero k] in
/-- The product with the point is the prestack. -/
theorem isIso_prodFst_point (Y : Prestack k) : IsIso (prod.fst Y (point k)) :=
  ⟨prod.lift (𝟙 Y) (toPoint Y),
    Prestack.prod.hom_ext (by rw [Category.assoc, Prestack.prod.lift_fst, Category.comp_id,
      Category.id_comp]) (hom_ext_point _ _),
    Prestack.prod.lift_fst _ _⟩

/-- Pullback to the product with a contractible prestack is bijective on morphisms out of a
unit of the product with the point. -/
theorem bijective_map_prodMap_unit {A : (animatedAlgebras k) _⦋0⦌} {V : Prestack k}
    (t : Spec A ⟶ V) (hW : IsPerfectArtinStack (pathReplacement t)) {Γ : Prestack k}
    [(sheafPullback (toPoint Γ)).Full] [(sheafPullback (toPoint Γ)).Faithful]
    [SSet.Quasicategory (DGAlgebra k)] (hq : IsCoCartesianFamily (moduleFamilyProj k))
    {o₀ : (underlyingQCat (qcohMonoidal hq (prod (pathReplacement t) (point k)))).obj _⦋0⦌}
    (ho₀ : (qcohMonoidal hq (prod (pathReplacement t) (point k))).IsUnitObject o₀)
    (N₀ : qcohHo.obj (op (prod (pathReplacement t) (point k)))) :
    Function.Bijective ((sheafPullback (prod.map (𝟙 (pathReplacement t)) (toPoint Γ))).map :
      ((SSet.hoObj o₀ : qcohHo.obj (op (prod (pathReplacement t) (point k)))) ⟶ N₀) → _) := by
  let W := pathReplacement t
  let D := point k
  obtain ⟨G, adj, -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW D
  obtain ⟨G', adj', -⟩ := exists_cocontinuous_pushforward_prodSnd hq hW Γ
  have := (underlyingQCat (qcohMonoidal hq (prod W D))).property
  have := (underlyingQCat (qcohMonoidal hq Γ)).property
  have : Quasicategory (QCoh (prod W D) : SSet.{u + 1}) := (isStableCategory_qcoh _).quasicategory
  have : Quasicategory (QCoh Γ : SSet.{u + 1}) := (isStableCategory_qcoh _).quasicategory
  obtain ⟨β⟩ := (areNaturallyEquivalent_pullback_prodSnd hq hW
    (toPoint Γ) adj adj').nonempty_iso_hoFunctor
  let P := prod W D
  let F := sheafPullback (prod.map (𝟙 W) (toPoint Γ))
  let u := sheafPullback (toPoint Γ)
  let L : qcohHo.obj (op D) ⥤ qcohHo.obj (op P) := sheafPullback (prod.snd W D)
  let R : qcohHo.obj (op P) ⥤ qcohHo.obj (op D) := (hoFunctor.map G.hom).toFunctor
  let L' : qcohHo.obj (op Γ) ⥤ qcohHo.obj (op (prod W Γ)) := sheafPullback (prod.snd W Γ)
  let R' : qcohHo.obj (op (prod W Γ)) ⥤ qcohHo.obj (op Γ) := (hoFunctor.map G'.hom).toFunctor
  have a₁ : L ⊣ R := adj.homotopyCategoryAdjunction
  have a₂ : L' ⊣ R' := adj'.homotopyCategoryAdjunction
  have hu : u ⋙ L' = L ⋙ F := by
    rw [← sheafPullback_comp, ← sheafPullback_comp, Prestack.prod.map_snd]
  let β' : R ⋙ u ≅ F ⋙ R' :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp G.hom
      (underlyingPullback (toPoint Γ))).symm) ≪≫
      β ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ G'.hom))
  -- the unit of the product and the natural bijection out of it
  obtain ⟨z, hz⟩ := Operators.exists_unitObject (qcohMonoidal hq D)
  obtain ⟨i⟩ := Operators.nonempty_iso_app_of_isUnitObject (C := qcohMonoidal hq D)
    (D := qcohMonoidal hq P) (isSymMonFunctor_pullback hq (prod.snd W D)) hz ho₀
  let zD : qcohHo.obj (op D) := SSet.hoObj z
  let X : qcohHo.obj (op P) := SSet.hoObj o₀
  let i' : L.obj zD ≅ X := i
  let κ : F.obj X ⟶ L'.obj (u.obj zD) :=
    (F.mapIso i'.symm).hom ≫ eqToHom (CategoryTheory.Functor.congr_obj hu zD).symm
  have hcomm : ∀ a b : X ⟶ X, a ≫ b = b ≫ a := fun a b =>
    unit_end_comm (C := qcohMonoidal hq P) ho₀ a b
  let Φ : ∀ N, (X ⟶ N) → (F.obj X ⟶ F.obj N) := fun N f =>
    κ ≫ (a₂.homEquiv _ _).symm (u.map (a₁.homEquiv _ _ (i'.hom ≫ f)) ≫ β'.hom.app N)
  have hΦ : ∀ N, Function.Bijective (Φ N) := fun N => by
    have : IsIso κ := by dsimp only [κ]; infer_instance
    let e : (X ⟶ N) ≃ (F.obj X ⟶ F.obj N) :=
      (i'.homFromEquiv.symm).trans <| (a₁.homEquiv _ _).trans <|
        (Functor.FullyFaithful.ofFullyFaithful u).homEquiv.trans <|
          (β'.app N).homToEquiv.trans <| (a₂.homEquiv _ _).symm.trans (asIso κ).symm.homFromEquiv
    exact e.bijective
  have hnat : ∀ {N N'} (f : X ⟶ N) (g : N ⟶ N'), Φ N' (f ≫ g) = Φ N f ≫ F.map g := by
    intro N N' f g
    have hβ : u.map (R.map g) ≫ β'.hom.app N' = β'.hom.app N ≫ R'.map (F.map g) :=
      β'.hom.naturality g
    simp only [Φ, Category.assoc]
    rw [← Category.assoc i'.hom f g, a₁.homEquiv_naturality_right, u.map_comp]
    simp only [Category.assoc]
    rw [hβ, ← Category.assoc (u.map _), a₂.homEquiv_naturality_right_symm]
  exact bijective_map_of_natural_bijection F hcomm Φ hΦ hnat N₀

/-- The unit of the path replacement of an affine point generates: a pullback bijective on the
morphisms out of it is fully faithful. -/
theorem exists_unit_generator [SSet.Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {A : (animatedAlgebras k) _⦋0⦌}
    {V : Prestack k} (t : Spec A ⟶ V) :
    ∃ o : (underlyingQCat (qcohMonoidal hq (pathReplacement t))).obj _⦋0⦌,
      (qcohMonoidal hq (pathReplacement t)).IsUnitObject o ∧
        ∀ {Y : Prestack k} (p : Y ⟶ pathReplacement t),
          (∀ N, Function.Bijective ((sheafPullback p).map :
            ((SSet.hoObj o : qcohHo.obj (op (pathReplacement t))) ⟶ N) → _)) →
            (sheafPullback p).Full ∧ (sheafPullback p).Faithful := by
  let W := pathReplacement t
  obtain ⟨hsh, hpa, hz0, hadd, hpt, hcs, hO, htri, hcop, hpres, hψ⟩ :=
    exists_triangulated_qcohHo (k := k)
  let : HasShift (hoFunctor.obj (QCoh W : SSet.{u + 1})) ℤ := hsh W
  let : Preadditive (hoFunctor.obj (QCoh W : SSet.{u + 1})) := hpa W
  have : HasZeroObject (hoFunctor.obj (QCoh W : SSet.{u + 1})) := hz0 W
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj (QCoh W : SSet.{u + 1})) n).Additive := hadd W
  let : Pretriangulated (hoFunctor.obj (QCoh W : SSet.{u + 1})) := hpt W
  obtain ⟨ψ, hdψ⟩ := hψ W
  have hS := isStableCategory_qcoh W
  have := hS.quasicategory
  have hcW : SSet.IsCocomplete.{u} (QCoh W : SSet.{u + 1}) := isCocomplete_qcoh W
  obtain ⟨hsmall, o, ho, hcpt, hdet⟩ := exists_compact_detecting_unit_pathReplacement
    (isEquivalence_toAnimated k) hq (fun R => isSymmetricMonoidal_modProj R)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    (fun R => ⟨unitObject R, isUnitObject_unitObject R _, isCardinalCompact_unitObject R,
      forall_of_unitObject_of_closed R (isCardinalCompact_shift_unit R)
        (detectsInvertible_unitShifts R)⟩)
    exists_isTriangulated_hoFunctor t (isSymmetricMonoidal_qcohProj hq W) ψ hdψ hS hcW
  refine ⟨o, ho, fun {Y} p hbase => ?_⟩
  let oW : qcohHo.obj (op W) := SSet.hoObj o
  let T := sheafPullback p
  have : LocallySmall.{u} (qcohHo.obj (op W)) := hsmall
  have := htri p
  have := hO W
  have := hcop W
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (𝟭 (qcohHo.obj (op W)) ⋙ T) :=
    hpres p
  have hall := (𝟭 (qcohHo.obj (op W))).imageHomBijective_of_compact_generators T
    (fun _ : PUnit.{u + 1} => oW)
    (fun _ n J Y f => by
      obtain ⟨s, hs⟩ := ((CompactThick.factorsFiniteSums.{u} (qcohHo.obj (op W))).le_shift n _
        hcpt) Y f
      exact ⟨s, hs.symm.trans ((Preadditive.comp_sum _ f _).trans
        (Finset.sum_congr rfl fun _ _ => (Category.assoc _ _ _).symm))⟩)
    (fun X h => hdet X fun n g => h PUnit.unit n g) (fun _ => hbase)
  exact ⟨⟨fun {M N} => (hall M N).2⟩, ⟨fun {M N} => @(hall M N).1⟩⟩

/-- **Pullback from the path replacement of an affine point to its product with a prestack
contractible for sheaves is fully faithful.** -/
theorem full_and_faithful_sheafPullback_prodFst_pathReplacement
    {A : (animatedAlgebras k) _⦋0⦌} {V : Prestack k} (t : Spec A ⟶ V)
    (hW : IsPerfectArtinStack (pathReplacement t)) {Γ : Prestack k}
    [(sheafPullback (toPoint Γ)).Full] [(sheafPullback (toPoint Γ)).Faithful] :
    (sheafPullback (prod.fst (pathReplacement t) Γ)).Full ∧
      (sheafPullback (prod.fst (pathReplacement t) Γ)).Faithful := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let W := pathReplacement t
  let c := prod.fst W (point k)
  let P := prod W (point k)
  have := isIso_prodFst_point W
  have : (sheafPullback c).IsEquivalence :=
    have : IsIso (underlyingPullback c) := ⟨underlyingPullback (inv c),
      by rw [← underlyingPullback_comp, IsIso.inv_hom_id, underlyingPullback_id],
      by rw [← underlyingPullback_comp, IsIso.hom_inv_id, underlyingPullback_id]⟩
    have : Quasicategory (QCoh W : SSet.{u + 1}) := (isStableCategory_qcoh _).quasicategory
    InfinityCat.isEquivalence_hoFunctor_map (isEquivalence_of_isIso (underlyingPullback c))
  obtain ⟨o, ho, hgen⟩ := exists_unit_generator hq t
  obtain ⟨o₀, ho₀⟩ := Operators.exists_unitObject (qcohMonoidal hq P)
  obtain ⟨j⟩ := Operators.nonempty_iso_app_of_isUnitObject (C := qcohMonoidal hq W)
    (D := qcohMonoidal hq P) (isSymMonFunctor_pullback hq c) ho ho₀
  let j' : (sheafPullback c).obj (SSet.hoObj o) ≅ (SSet.hoObj o₀ : qcohHo.obj (op P)) := j
  refine hgen _ fun N => ?_
  have hT : sheafPullback (prod.fst W Γ) =
      sheafPullback c ⋙ sheafPullback (prod.map (𝟙 W) (toPoint Γ)) := by
    rw [← sheafPullback_comp, Prestack.prod.map_fst, Category.comp_id]
  rw [hT]
  exact ((sheafPullback (prod.map (𝟙 W) (toPoint Γ))).map_bijective_of_iso j'.symm (Iso.refl _)
    (bijective_map_prodMap_unit t hW hq ho₀ _)).comp
      ⟨(sheafPullback c).map_injective, (sheafPullback c).map_surjective⟩

end LanglandsSpectral

end
