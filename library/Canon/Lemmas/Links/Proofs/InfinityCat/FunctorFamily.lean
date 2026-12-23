/-
Families of functors between relative nerves that preserve coCartesian edges.
-/
import Canon.Bridge.Proofs.Export.Higher.QuasicategoryEdges
import Canon.Bridge.Proofs.Export.Higher.RelativeNerveFibration.Comparison
import Canon.Bridge.Proofs.InfinityCat.Directions.Sections
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.MarkedDescent.RelativeNerveShift
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveCoCartesian
import Canon.Published.InfinityCat.CoCartesianFunctors
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete

/-!
# Families of functors between relative nerves that preserve coCartesian edges

Let `F` and `G` be diagrams of quasicategories on a category `I`. The maps from the relative nerve
of `F` to that of `G` over the nerve of `I` that carry coCartesian edges to coCartesian edges form a
simplicial set, and a family of such maps with parameters in `B` is the same as a map from `B` to
it. Both exist twice: `Canon.RelativeNerve.functorSpace` with `Canon.RelativeNerve.ofFamily`, where
an edge is called coCartesian if its component at the target is an equivalence, and, for any two
maps to a base, `Published.InfinityCat.coCartesianFunctors` with
`Published.InfinityCat.curryFamily`, where an edge is coCartesian if the horns that begin with it
can be filled. For the projections of the relative nerves the two agree.

## Main definitions

* `Published.Links.FunctorFamily.nerveIso`: the two relative nerves of a diagram are isomorphic.
* `Published.Links.FunctorFamily.functorSpaceIso`: so are the two simplicial sets of functors.

## Main results

* `Published.Links.FunctorFamily.isCoCartesianEdge_iff`: the coCartesian edges are the same.
* `Published.Links.FunctorFamily.isFunctorFamily_iff`: so are the families.
* `Published.Links.FunctorFamily.ofFamily_comp_functorSpaceIso`: so are the maps that they define.
* `Published.Links.FunctorFamily.exists_not_isFunctorFamily`: for diagrams of other simplicial sets
  the families can differ.
-/

universe u

open CategoryTheory Opposite SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace Published.Links.FunctorFamily

open Published.InfinityCat

noncomputable section

variable {I : Type} [SmallCategory I] {F G : I ⥤ SSet.{u}}

/-- The diagram `F`, indexed by the copy of its index category in the universe of its values. -/
abbrev copy (F : I ⥤ SSet.{u}) : AsSmall.{u} I ⥤ SSet.{u} := AsSmall.down ⋙ F

/-- A diagram and its copy have the same relative nerve. -/
def copyIso (F : I ⥤ SSet.{u}) : Canon.relativeNerve F ≅ Canon.relativeNerve (copy F) where
  hom := { app := fun _ => ↾fun s => ⟨s.base ⋙ AsSmall.up, s.fibre, s.compat⟩ }
  inv := { app := fun _ => ↾fun s => ⟨s.base ⋙ AsSmall.down, s.fibre, s.compat⟩ }

/-- The two relative nerves of a diagram are isomorphic. -/
def nerveIso (F : I ⥤ SSet.{u}) : Canon.relativeNerve F ≅ Export.relativeNerve (copy F) :=
  copyIso F ≪≫ Export.RelativeNerve.comparison (copy F)

/-- The projection of the relative nerve of `F` to the nerve of its index category. -/
abbrev proj (F : I ⥤ SSet.{u}) : Export.relativeNerve (copy F) ⟶ nerve (AsSmall.{u} I) :=
  Export.relativeNerve.proj (copy F)

/-- An edge of the relative nerve of a diagram of quasicategories is coCartesian for the projection
exactly when its component at the target is an equivalence. -/
theorem isCoCartesianEdge_iff (hF : ∀ i, Quasicategory (F.obj i))
    (e : (Canon.relativeNerve F) _⦋1⦌) :
    InfinityCat.IsCoCartesianEdge (proj F) ((nerveIso F).hom.app _ e) ↔
      Canon.RelativeNerve.IsCocartesianEdge e := by
  have hF' : ∀ i, Quasicategory ((copy F).obj i) := fun i => hF (AsSmall.down.obj i)
  constructor
  · intro h
    have h1 := InfinityCat.Monadicity.isInvertibleEdge_lastValue hF' h rfl
    rw [InfinityCat.Monadicity.lastValue_rfl] at h1
    have h2 : (show (F.obj (e.base.obj 1)) _⦋1⦌ from
        Export.RelativeNerve.faceValue (n := ⦋1⦌) ((copyIso F).hom.app _ e) (𝟙 ⦋1⦌)) =
          e.fibre 1 :=
      Export.RelativeNerve.faceValue_initialSegment ((copyIso F).hom.app _ e) 1
    have h3 : (F.obj (e.base.obj 1)).IsInvertibleEdge (e.fibre 1) := h2 ▸ h1
    exact (Export.Higher.sSetIsInvertibleEdge_iff (Edge.mk' _)).1 h3
  · intro h
    have h1 := Export.RelativeNerve.isCoCartesianEdge_baseMap hF' (e := (copyIso F).hom.app _ e) h
    have sq : IsPullback (Export.RelativeNerve.comparison (copy F)).inv (proj F)
        (Export.RelativeNerve.baseMap (copy F)) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [← Export.RelativeNerve.comparison_hom_proj, Iso.inv_hom_id_assoc, Category.comp_id]⟩
    refine InfinityCat.IsCoCartesianEdge.of_isPullback sq ?_
    rwa [nerveIso, Iso.trans_hom, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Iso.hom_inv_id]

variable {B : SSet.{u}}

/-- A family of maps between relative nerves, read in the relative nerves of the copies. -/
def family (Φ : Canon.relativeNerve F ⊗ B ⟶ Canon.relativeNerve G) :
    Export.relativeNerve (copy F) ⊗ B ⟶ Export.relativeNerve (copy G) :=
  (nerveIso F).inv ▷ B ≫ Φ ≫ (nerveIso G).hom

/-- The value of the family at a pair. -/
theorem family_app (Φ : Canon.relativeNerve F ⊗ B ⟶ Canon.relativeNerve G)
    {m : SimplexCategoryᵒᵖ} (x : (Canon.relativeNerve F).obj m) (b : B.obj m) :
    (family Φ).app m ((nerveIso F).hom.app m x, b) = (nerveIso G).hom.app m (Φ.app m (x, b)) := by
  have h : (nerveIso F).inv.app m ((nerveIso F).hom.app m x) = x :=
    congr($(NatTrans.congr_app (nerveIso F).hom_inv_id m) x)
  exact congrArg (fun y => (nerveIso G).hom.app m (Φ.app m (y, b))) h

/-- The value of the functor at a vertex `b` of the family at an edge. -/
theorem edge_family_app (Φ : Canon.relativeNerve F ⊗ B ⟶ Canon.relativeNerve G) (b : B _⦋0⦌)
    (e : (Canon.relativeNerve F) _⦋1⦌) :
    (lift (𝟙 _) (SSet.const b) ≫ family Φ).app _ ((nerveIso F).hom.app _ e) =
      (nerveIso G).hom.app _ (Φ.app _ (e, B.σ 0 b)) := by
  refine Eq.trans ?_ (family_app Φ e (B.σ 0 b))
  exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => (family Φ).app _ ((nerveIso F).hom.app _ e, B.map f.op b))
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A map `Φ` is a family of functors that preserve coCartesian edges in the sense of
`Published.InfinityCat.IsFunctorFamily` exactly when it satisfies the hypotheses of
`Canon.RelativeNerve.ofFamily`. -/
theorem isFunctorFamily_iff (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i))
    (Φ : Canon.relativeNerve F ⊗ B ⟶ Canon.relativeNerve G) :
    IsFunctorFamily (proj F) (proj G) (family Φ) ↔
      (∀ l x, (Φ.app l x).base = x.1.base) ∧
        ∀ (b : B _⦋0⦌) (e : (Canon.relativeNerve F) _⦋1⦌),
          Canon.RelativeNerve.IsCocartesianEdge e →
            Canon.RelativeNerve.IsCocartesianEdge (Φ.app _ (e, B.σ 0 b)) := by
  have hs : ∀ (K : I ⥤ SSet.{u}) m, Function.Surjective ((nerveIso K).hom.app m) := fun K m y =>
    ⟨(nerveIso K).inv.app m y, congr($(NatTrans.congr_app (nerveIso K).inv_hom_id m) y)⟩
  have hv := edge_family_app Φ
  refine and_congr ⟨fun h l x => ?_, fun h => ?_⟩ (forall_congr' fun b => ⟨fun h e he => ?_,
    fun h e he => ?_⟩)
  · have h1 : (Φ.app l x).base ⋙ AsSmall.up = x.1.base ⋙ AsSmall.up :=
      (congrArg ((proj G).app l) (family_app Φ x.1 x.2)).symm.trans
        congr($(NatTrans.congr_app h l) ((nerveIso F).hom.app l x.1, x.2))
    exact congrArg (· ⋙ AsSmall.down) h1
  · refine SSet.hom_ext fun l => ?_
    ext ⟨y, b⟩
    obtain ⟨x, rfl⟩ := hs F l y
    exact (congrArg ((proj G).app l) (family_app Φ x b)).trans
      (congrArg (· ⋙ AsSmall.up) (h l (x, b)))
  · exact (isCoCartesianEdge_iff hG _).1 (hv b e ▸ h _ ((isCoCartesianEdge_iff hF e).2 he))
  · obtain ⟨e, rfl⟩ := hs F _ e
    exact (hv b e).symm ▸ (isCoCartesianEdge_iff hG _).2 (h e ((isCoCartesianEdge_iff hF e).1 he))

variable (hF : ∀ i, Quasicategory (F.obj i)) (hG : ∀ i, Quasicategory (G.obj i))

/-- The map between the simplicial sets of functors that preserve coCartesian edges. -/
def functorSpaceHom :
    Canon.RelativeNerve.functorSpace F G ⟶ coCartesianFunctors (proj F) (proj G) :=
  curryFamily ⟨_, (isFunctorFamily_iff hF hG (Canon.RelativeNerve.familyHom (𝟙 _))).2
    ⟨Canon.RelativeNerve.base_familyHom _,
      fun b _ => Canon.RelativeNerve.cocartesian_familyHom _ b⟩⟩

/-- A map into the simplicial set of functors becomes the curried map of its family. -/
theorem comp_functorSpaceHom_ι (f : B ⟶ Canon.RelativeNerve.functorSpace F G) :
    f ≫ functorSpaceHom hF hG ≫ (coCartesianFunctors (proj F) (proj G)).ι =
      MonoidalClosed.curry (family (Canon.RelativeNerve.familyHom f)) := by
  have h : family (Canon.RelativeNerve.familyHom f) =
      _ ◁ f ≫ family (Canon.RelativeNerve.familyHom (𝟙 _)) := by
    have h1 := Canon.RelativeNerve.familyHom_comp f (𝟙 (Canon.RelativeNerve.functorSpace F G))
    rw [Category.comp_id] at h1
    rw [family, family, whisker_exchange_assoc, h1, Category.assoc]
  rw [functorSpaceHom, curryFamily_comp_ι, h, MonoidalClosed.curry_natural_left]

/-- The two simplicial sets of functors that preserve coCartesian edges have the same maps into
them, so the map between them is an isomorphism. -/
theorem isIso_functorSpaceHom : IsIso (functorSpaceHom hF hG) := by
  refine isIso_of_yoneda_map_bijective _ fun T => ⟨fun f g h => ?_, fun y => ?_⟩
  · have h1 := congrArg (· ≫ (coCartesianFunctors (proj F) (proj G)).ι) h
    simp only [Category.assoc, comp_functorSpaceHom_ι] at h1
    have h2 := MonoidalClosed.curry_injective h1
    rw [family, family, cancel_epi, cancel_mono] at h2
    exact Canon.RelativeNerve.familyHom_injective h2
  · let h := MonoidalClosed.uncurry (y ≫ (coCartesianFunctors (proj F) (proj G)).ι)
    let Φ := (nerveIso F).hom ▷ T ≫ h ≫ (nerveIso G).inv
    have hΦ : family Φ = h := by
      simp only [family, Φ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
        ← comp_whiskerRight_assoc, id_whiskerRight, Category.id_comp]
    have h1 := (isFunctorFamily_iff hF hG Φ).1 (hΦ.symm ▸ isFunctorFamily_uncurry y)
    refine ⟨Canon.RelativeNerve.ofFamily Φ h1.1 h1.2, ?_⟩
    rw [← cancel_mono (coCartesianFunctors (proj F) (proj G)).ι, Category.assoc,
      comp_functorSpaceHom_ι, Canon.RelativeNerve.familyHom_ofFamily, hΦ,
      MonoidalClosed.curry_uncurry]

/-- The simplicial sets of functors that preserve coCartesian edges,
`Canon.RelativeNerve.functorSpace` and `Published.InfinityCat.coCartesianFunctors`, are
isomorphic. -/
def functorSpaceIso :
    Canon.RelativeNerve.functorSpace F G ≅ coCartesianFunctors (proj F) (proj G) :=
  @asIso _ _ _ _ (functorSpaceHom hF hG) (isIso_functorSpaceHom hF hG)

/-- **The two ways to curry a family of functors that preserve coCartesian edges agree.** For
diagrams `F` and `G` of quasicategories, the map `Canon.RelativeNerve.ofFamily` from `B` to the
functors between the relative nerves that a family `Φ` defines is
`Published.InfinityCat.curryFamily` of this family. -/
theorem ofFamily_comp_functorSpaceIso (Φ : Canon.relativeNerve F ⊗ B ⟶ Canon.relativeNerve G)
    (hb : ∀ l x, (Φ.app l x).base = x.1.base)
    (hc : ∀ (b : B _⦋0⦌) (e : (Canon.relativeNerve F) _⦋1⦌),
      Canon.RelativeNerve.IsCocartesianEdge e →
        Canon.RelativeNerve.IsCocartesianEdge (Φ.app _ (e, B.σ 0 b))) :
    Canon.RelativeNerve.ofFamily Φ hb hc ≫ (functorSpaceIso hF hG).hom =
      curryFamily ⟨_, (isFunctorFamily_iff hF hG Φ).2 ⟨hb, hc⟩⟩ := by
  rw [← cancel_mono (coCartesianFunctors (proj F) (proj G)).ι, Category.assoc, functorSpaceIso,
    asIso_hom, comp_functorSpaceHom_ι, Canon.RelativeNerve.familyHom_ofFamily, curryFamily_comp_ι]

section OtherDiagrams

/-- The simplices of the nerve of the codiscrete category on three points that avoid a point. -/
def avoiding (a : Fin 3) : (nerve (Codiscrete (Fin 3))).Subcomplex :=
  _root_.InfinityCat.fullSubcomplex _ {v | Codiscrete.equivFun v 0 ≠ a}

/-- A simplex avoids a point if none of its vertices is this point. -/
theorem mem_avoiding_iff {a : Fin 3} {n : ℕ} (x : (nerve (Codiscrete (Fin 3))) _⦋n⦌) :
    x ∈ (avoiding a).obj _ ↔ ∀ i, Codiscrete.equivFun x i ≠ a :=
  ⟨fun h i => h (SimplexCategory.const ⦋0⦌ ⦋n⦌ i), fun h v => h (v.toOrderHom 0)⟩

/-- The simplex with given vertices, which are different from the point `a`. -/
def points (a : Fin 3) {n : ℕ} (f : Fin (n + 1) → Fin 3) (hf : ∀ i, f i ≠ a) :
    (avoiding a : SSet) _⦋n⦌ :=
  ⟨Codiscrete.equivFun.symm f, (mem_avoiding_iff _).2 hf⟩

/-- The edge from one point to another is invertible. -/
theorem isEquivalenceEdge_points :
    IsEquivalenceEdge_o (Edge.mk' (points 2 ![0, 1] (by decide))) := by
  refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk (x₀ := points 2 ![0] (by decide))
    (x₁ := points 2 ![1] (by decide)) (points 2 ![0, 1] (by decide)) ?_ ?_) rfl ⟨
    { inv := Edge.mk (points 2 ![1, 0] (by decide)) ?_ ?_
      homInvId := Edge.CompStruct.mk (points 2 ![0, 1, 0] (by decide)) ?_ ?_ ?_
      invHomId := Edge.CompStruct.mk (points 2 ![1, 0, 1] (by decide)) ?_ ?_ ?_ }⟩
  all_goals exact Subtype.ext (Codiscrete.equivFun.injective (funext fun i => by
    fin_cases i <;> rfl))

/-- The diagram on the one-point category with the given value. -/
abbrev single (K : SSet.{0}) : Discrete PUnit.{1} ⥤ SSet.{0} := (Functor.const _).obj K

/-- The inclusion of the value of a diagram on the one-point category into its relative nerve. -/
def inclusion (K : SSet.{0}) : K ⟶ Export.relativeNerve (copy (single K)) :=
  Canon.RelativeNerve.fibreIncl (single K) ⟨⟨⟩⟩ ≫ (nerveIso (single K)).hom

/-- The inclusion of the value has a retraction. -/
theorem exists_retraction (K : SSet.{0}) :
    ∃ r : Export.relativeNerve (copy (single K)) ⟶ K, inclusion K ≫ r = 𝟙 K := by
  refine ⟨_root_.InfinityCat.RelativeNerveShift.desc { app := fun _ => 𝟙 K }, ?_⟩
  refine SSet.hom_ext fun n => ?_
  ext x
  refine (K.map_comp_apply (Canon.RelativeNerve.initialSegment (Fin.last n.unop.len)).op
    (Canon.RelativeNerve.initialRestrict (𝟙 n.unop) (Fin.last _)).op x).symm.trans ?_
  exact (congrArg (fun f => K.map f x) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))).trans (K.map_id_apply _ x)

/-- **Diagrams of other simplicial sets.** If the values are not quasicategories, a map between the
relative nerves can satisfy the hypotheses of `Canon.RelativeNerve.ofFamily` without being a family
in the sense of `Published.InfinityCat.IsFunctorFamily`. In the example the value of `G` consists of
two contractible groupoids with one common point. An edge from this point is invertible in one of
them, but it does not extend to a triangle with an edge of the other one. -/
theorem exists_not_isFunctorFamily :
    ∃ (F G : Discrete PUnit.{1} ⥤ SSet.{0})
      (Φ : Canon.relativeNerve F ⊗ Δ[0] ⟶ Canon.relativeNerve G),
      ((∀ l x, (Φ.app l x).base = x.1.base) ∧
        ∀ (b : (Δ[0] : SSet.{0}) _⦋0⦌) (e : (Canon.relativeNerve F) _⦋1⦌),
          Canon.RelativeNerve.IsCocartesianEdge e →
            Canon.RelativeNerve.IsCocartesianEdge (Φ.app _ (e, (Δ[0] : SSet.{0}).σ 0 b))) ∧
        ¬ IsFunctorFamily (proj F) (proj G) (family Φ) := by
  let K : (nerve (Codiscrete (Fin 3))).Subcomplex := avoiding 2 ⊔ avoiding 1
  let i : (avoiding 2 : SSet.{0}) ⟶ K := Subcomplex.homOfLE le_sup_left
  let α : single (avoiding 2) ⟶ single K := (Functor.const _).map i
  refine ⟨_, _, fst _ _ ≫ Canon.RelativeNerve.mapNat α, ⟨fun _ _ => rfl, fun _ _ he =>
    Canon.RelativeNerve.isCocartesianEdge_mapNat α he⟩, fun h => ?_⟩
  let e := points 2 (n := 1) ![0, 1] (by decide)
  let f : (K : SSet.{0}) _⦋1⦌ :=
    (Subcomplex.homOfLE le_sup_right).app _ (points 1 (n := 1) ![0, 2] (by decide))
  have he : Canon.RelativeNerve.IsCocartesianEdge
      ((Canon.RelativeNerve.fibreIncl (single (avoiding 2)) ⟨⟨⟩⟩).app _ e) := by
    refine SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_ isEquivalenceEdge_points
    exact ((avoiding 2 : SSet).map_id_apply _ e).symm
  have h1 := h.2 (SSet.stdSimplex.objEquiv.symm (𝟙 _)) _ ((isCoCartesianEdge_iff (fun _ =>
    _root_.InfinityCat.quasicategory_fullSubcomplex _) _).2 he)
  rw [edge_family_app] at h1
  change _root_.InfinityCat.IsCoCartesianEdge _ ((inclusion K).app _ (i.app _ e)) at h1
  have hf : (K : SSet.{0}).δ 1 f = (K : SSet.{0}).δ 1 (i.app _ e) :=
    Subtype.ext (Codiscrete.equivFun.injective (funext fun i => by fin_cases i; rfl))
  obtain ⟨t, ht2, ht1, -⟩ := h1.exists_two_simplex ((inclusion K).app _ f)
    ((SSet.δ_naturality_apply (inclusion K) 1 f).symm.trans ((congrArg _ hf).trans
      (SSet.δ_naturality_apply (inclusion K) 1 _))) ((Functor.const _).obj ⟨⟨⟨⟩⟩⟩) rfl rfl
  obtain ⟨r, hr⟩ := exists_retraction K
  have hr' : ∀ x, r.app _ ((inclusion K).app (op ⦋1⦌) x) = x := fun x =>
    congr($(NatTrans.congr_app hr _) x)
  have hs2 : (K : SSet.{0}).δ 2 (r.app _ t) = i.app _ e := by
    rw [← SSet.δ_naturality_apply, ht2, hr']
  have hs1 : (K : SSet.{0}).δ 1 (r.app _ t) = f := by
    rw [← SSet.δ_naturality_apply, ht1, hr']
  rcases (r.app _ t).2 with hs | hs
  · exact (mem_avoiding_iff _).1 hs 2 (congrArg (fun x => Codiscrete.equivFun x.1 1) hs1)
  · exact (mem_avoiding_iff _).1 hs 1 (congrArg (fun x => Codiscrete.equivFun x.1 1) hs2)

end OtherDiagrams

end

end Published.Links.FunctorFamily
