import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.FullInclusionHom
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.SectionClasses
import Canon.Lemmas.InfinityCat.SectionsRestrictionAdjoint

/-!
# Morphisms of coCartesian sections under restriction

Restriction along the nerve of a left adjoint is fully faithful on the coCartesian sections over a
vertex of the parameters.  So over a category with an initial object evaluation there is fully
faithful into the fibre.

## Main results

* `InfinityCat.sectionsAt.evalAt`: evaluation at a vertex.
* `InfinityCat.bijective_map_fibreMap_restrict_of_adjunction`: restriction along a left adjoint.
* `InfinityCat.sectionsAt.bijective_map_evalAt_of_isInitial`: evaluation at an initial object.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory mapHomotopyCategory_homMk)

noncomputable section

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- An equivalence is bijective on the morphisms of homotopy categories. -/
theorem IsEquivalence.bijective_map {F : X ⟶ Y} (hF : IsEquivalence F) (a b : X _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj X) a ⟶
        HomotopyCategory.mk b => (mapHomotopyCategory ((truncation 2).map F)).map m := by
  have h := isEquivalence_hoFunctor_map hF
  let L := mapHomotopyCategory ((truncation 2).map F)
  have : L.IsEquivalence := h
  exact ⟨L.map_injective, L.map_surjective⟩

namespace sectionsAt

variable {K B E T : SSet.{u}} (q : E ⟶ B) (G : K ⊗ T ⟶ B) (t : T _⦋0⦌)

/-- Evaluation of the sections at a vertex. -/
def evalAt (k : K _⦋0⦌) :
    (sectionsAt q G t : SSet.{u}) ⟶ (InfinityCat.fibre q ((base G t).app _ k) : SSet.{u}) :=
  Subcomplex.lift (lift (SSet.const k) (𝟙 _) ≫ family q G t) (range_le_fibre _ _ _ (by
    rw [Category.assoc, family_comp, lift_fst_assoc, const_comp]))

/-- Evaluation is the family at the vertex. -/
theorem evalAt_ι (k : K _⦋0⦌) :
    evalAt q G t k ≫ (InfinityCat.fibre q ((base G t).app _ k)).ι =
      lift (SSet.const k) (𝟙 _) ≫ family q G t :=
  Subcomplex.lift_ι _ _

variable {q G t}

/-- Over a point evaluation is fully faithful. -/
theorem bijective_map_evalAt_of_isTerminal [Quasicategory B] [InnerFibration q] (hK : Limits.IsTerminal K)
    (k : K _⦋0⦌) [Quasicategory (sectionsAt q G t : SSet.{u})]
    [Quasicategory (InfinityCat.fibre q ((base G t).app _ k) : SSet.{u})]
    (a b : (sectionsAt q G t : SSet.{u}) _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt q G t : SSet.{u})) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map (evalAt q G t k))).map m := by
  have hpt : ∀ L : SSet.{u}, snd K L ≫ lift (SSet.const k) (𝟙 L) = 𝟙 (K ⊗ L) := fun L =>
    CartesianMonoidalCategory.hom_ext _ _ (hK.hom_ext _ _) (by simp)
  have : Mono (evalAt q G t k) := ⟨fun {L} h h' e => hom_ext (by
    have e' := congrArg (fun r => snd K L ≫ r ≫ (InfinityCat.fibre q ((base G t).app _ k)).ι) e
    have hn : ∀ r : L ⟶ (sectionsAt q G t : SSet.{u}),
        r ≫ lift (SSet.const k) (𝟙 _) = lift (SSet.const k) (𝟙 L) ≫ K ◁ r := fun r => by
      rw [comp_lift, comp_const, Category.comp_id, lift_whiskerLeft, Category.id_comp]
    simpa only [Category.assoc, evalAt_ι, reassoc_of% hn, reassoc_of% hpt] using e')⟩
  refine bijective_map_of_mono_of_full _ (fun n σ _ => ?_) a b
  let F := InfinityCat.fibre q ((base G t).app _ k)
  let z : Δ[n] ⟶ E := SSet.yonedaEquiv.symm σ ≫ F.ι
  have hb : base G t = SSet.const ((base G t).app _ k) := by
    conv_lhs => rw [← Category.id_comp (base G t), hK.hom_ext (𝟙 K) (SSet.const k), const_comp]
  obtain ⟨m, hm⟩ := exists_lift (q := q) (G := G) (t := t) (snd K Δ[n] ≫ z)
    (by rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
        exact ((congrArg (fst _ _ ≫ ·) hb).trans (comp_const _ _)).symm)
    (fun y e => by
      have hc : lift (𝟙 K) (SSet.const y) ≫ snd K Δ[n] ≫ z = SSet.const (z.app _ y) := by
        rw [lift_snd_assoc, const_comp]
      rw [hc, const_app_one]
      exact isCoCartesianEdge_of_isInvertibleEdge (inferInstance : InnerFibration q)
        (Edge.id (z.app _ y)) ⟨(Edge.InvStruct.invStructId (z.app _ y)).ofEq rfl⟩)
  have hσ : m ≫ evalAt q G t k = SSet.yonedaEquiv.symm σ := by
    rw [← cancel_mono F.ι, Category.assoc, evalAt_ι, comp_lift_assoc, comp_const, Category.comp_id]
    calc lift (SSet.const k) m ≫ family q G t
        = lift (SSet.const k) (𝟙 _) ≫ K ◁ m ≫ family q G t := by
          rw [← Category.assoc (lift _ _) (K ◁ m), lift_whiskerLeft, Category.id_comp]
      _ = z := by rw [hm, lift_snd_assoc, Category.id_comp]
  exact ⟨SSet.yonedaEquiv m, (SSet.yonedaEquiv_comp m _).symm.trans
    ((congrArg SSet.yonedaEquiv hσ).trans (Equiv.apply_symm_apply _ _))⟩

end sectionsAt

section Adjunction

variable {S E Z : SSet.{max u v}} [Quasicategory S] [Quasicategory Z] {q : E ⟶ S}
  {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Restriction along the nerve of a left adjoint is an equivalence on the sections over a
vertex. -/
theorem isEquivalence_fibreMap_restrict_of_adjunction (hq : IsCoCartesianFibration q) {F : C ⥤ D}
    {U : D ⥤ C} (adj : F ⊣ U) (g : nerve D ⊗ Z ⟶ S) (t : Z _⦋0⦌) :
    IsEquivalence (fibreMap (coCartesianSectionsRestrict q g (nerveMap F))
      (coCartesianSectionsRestrict_proj q g (nerveMap F)) t) := by
  have hg := hq.isCoCartesianFibration_familiesProj (g := g)
  have hg' := hq.isCoCartesianFibration_familiesProj (g := nerveMap F ▷ Z ≫ g)
  have := hg.1
  have := hg'.1
  exact IsEquivalenceOver.isEquivalence_fibreMap
    ((isEquivalence_coCartesianSectionsRestrict_of_adjunction hq adj g).isEquivalenceOver hg hg'
      (coCartesianSectionsRestrict_proj q g _)) t

/-- Restriction along the nerve of a left adjoint is fully faithful on the sections over a
vertex. -/
theorem bijective_map_fibreMap_restrict_of_adjunction (hq : IsCoCartesianFibration q) {F : C ⥤ D}
    {U : D ⥤ C} (adj : F ⊣ U) (g : nerve D ⊗ Z ⟶ S) (t : Z _⦋0⦌)
    (a b : (sectionsAt q g t : SSet.{max u v}) _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt q g t : SSet.{max u v})) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map (fibreMap (coCartesianSectionsRestrict q g (nerveMap F))
        (coCartesianSectionsRestrict_proj q g (nerveMap F)) t))).map m :=
  (isEquivalence_fibreMap_restrict_of_adjunction hq adj g t).bijective_map a b

/-- **Over a category with an initial object** evaluation at it is fully faithful on the sections
over a vertex. -/
theorem sectionsAt.bijective_map_evalAt_of_isInitial (hq : IsCoCartesianFibration q) {d₀ : D}
    (hd : Limits.IsInitial d₀) (g : nerve D ⊗ Z ⟶ S) (t : Z _⦋0⦌)
    (a b : (sectionsAt q g t : SSet.{max u v}) _⦋0⦌) :
    Function.Bijective fun m : HomotopyCategory.mk (V := (truncation 2).obj
        (sectionsAt q g t : SSet.{max u v})) a ⟶ HomotopyCategory.mk b =>
      (mapHomotopyCategory ((truncation 2).map
        (sectionsAt.evalAt q g t (nerveEquiv.symm d₀)))).map m := by
  let P := InducedCategory D fun _ : PUnit.{u + 1} => d₀
  have hsub : ∀ x y : P, Subsingleton (x ⟶ y) := fun x y =>
    ⟨fun f f' => InducedCategory.hom_ext (hd.hom_ext _ _)⟩
  let incl : P ⥤ D := inducedFunctor _
  let pr : D ⥤ P :=
    { obj := fun _ => PUnit.unit
      map := fun _ => 𝟙 _ }
  let adj : incl ⊣ pr := Adjunction.mkOfHomEquiv
    { homEquiv := fun x d =>
        { toFun := fun _ => 𝟙 _
          invFun := fun _ => hd.to d
          left_inv := fun _ => hd.hom_ext _ _
          right_inv := fun _ => (hsub _ _).elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => hd.hom_ext _ _
      homEquiv_naturality_right := fun _ _ => (hsub _ _).elim _ _ }
  have hterm : Limits.IsTerminal (nerve P) :=
    Limits.IsTerminal.ofUniqueHom
      (fun X => { app := fun n => ↾fun _ => (Functor.const (Fin (n.unop.len + 1)) : P ⥤ Fin (n.unop.len + 1) ⥤ P).obj PUnit.unit
                  naturality := fun _ _ _ => rfl })
      fun X m => SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
        show (m.app n x : ComposableArrows P n.unop.len) = (Functor.const (Fin (n.unop.len + 1)) : P ⥤ Fin (n.unop.len + 1) ⥤ P).obj PUnit.unit from
          CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => (hsub _ _).elim _ _
  let p₀ : (nerve P) _⦋0⦌ := nerveEquiv.symm PUnit.unit
  let R := fibreMap (coCartesianSectionsRestrict q g (nerveMap incl))
    (coCartesianSectionsRestrict_proj q g (nerveMap incl)) t
  have hsrc := (hq.isCoCartesianFibration_familiesProj (g := g)).1
  have htgt := (hq.isCoCartesianFibration_familiesProj (g := nerveMap incl ▷ Z ≫ g)).1
  have := hq.1
  have : Quasicategory (sectionsAt q (nerveMap incl ▷ Z ≫ g) t : SSet.{max u v}) :=
    quasicategory_fibre _ t
  have : Quasicategory (InfinityCat.fibre q
      ((sectionsAt.base (nerveMap incl ▷ Z ≫ g) t).app _ p₀) : SSet.{max u v}) :=
    quasicategory_fibre _ _
  have h₁ := bijective_map_fibreMap_restrict_of_adjunction hq adj g t a b
  have h₂ := sectionsAt.bijective_map_evalAt_of_isTerminal (q := q) hterm p₀
    (R.app _ a) (R.app _ b)
  have he : R ≫ sectionsAt.evalAt q (nerveMap incl ▷ Z ≫ g) t p₀ =
      sectionsAt.evalAt q g t (nerveEquiv.symm d₀) := rfl
  refine (congrArg Function.Bijective (funext fun m => ?_)).mp (h₂.comp h₁)
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  refine (congrArg _ (mapHomotopyCategory_homMk _ e.toTruncated)).trans
    ((mapHomotopyCategory_homMk _ _).trans ?_)
  exact (mapHomotopyCategory_homMk
    ((truncation 2).map (sectionsAt.evalAt q g t (nerveEquiv.symm d₀))) e.toTruncated).symm

end Adjunction

end InfinityCat
