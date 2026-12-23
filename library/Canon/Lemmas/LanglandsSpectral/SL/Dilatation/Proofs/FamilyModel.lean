import Canon.Lemmas.DerivedGeometry.AnimatedDG.HomotopyClasses
import Canon.Lemmas.DerivedGeometry.Cells.SemifreeFactorization
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyClasses
import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.InfinityCat.LocalRigidification
import Canon.Lemmas.SSet.DiscreteOfNullSpheres
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.DiscSlices
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Proofs.HomFibre

/-!
# Models of vertices and of families of maps

Up to invertible edges a vertex of a left fibration over the slice under `R` comes from a cell
extension of `R`.  For a left fibration corepresented by a cell extension `E`, a family of maps out
of a slice is one of restrictions along maps out of `E`, up to vertical homotopy.

## Main results

* `LanglandsSpectral.Dilatation.exists_map_sliceOver`, `exists_sliceModel`.
* `LanglandsSpectral.Dilatation.exists_restrictSlice_homotopic`.
* `LanglandsSpectral.Dilatation.exists_invertibleEdge_of_familyEval`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite Simplicial
  SimplicialCategory HomotopicalAlgebra DerivedGeometry DerivedGeometry.CellExtension CommDGAlgCat
  CoherentNerve InfinityCat InfinityCat.KanExtensions InfinityCat.mappingFibration
  SSet.ArrowRetraction
open SSet.modelCategoryQuillen
open LanglandsSpectral.SliceNerve
open LanglandsSpectral.MappingFamilies

noncomputable section

namespace LanglandsSpectral.Dilatation

/-- An edge with an inverse is invertible. -/
theorem isInvertibleEdge_of_invStruct {X : SSet.{u}} {x y : X _⦋0⦌} {e : SSet.Edge x y}
    (I : e.InvStruct) : IsInvertibleEdge e :=
  ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- An invertible edge is invertible between equal vertices. -/
theorem isInvertibleEdge_ofEq {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {e : SSet.Edge x y}
    (he : IsInvertibleEdge e) (hx : x = x') (hy : y = y') : IsInvertibleEdge (e.ofEq hx hy) := by
  subst hx hy
  exact he

section Homotopy

variable {S : SSet.{u}} {W : Over S} (hW : SSet.leftFibrations W.hom) {X : SSet.{u}} {p : X ⟶ S}

/-- The point of the maps over the base of a map. -/
abbrev overPoint (f : X ⟶ W.left) (hf : f ≫ W.hom = p) : (mapOver p W.hom) _⦋0⦌ :=
  SSet.yonedaEquiv (mapOver.curry p W.hom (fst X Δ[0] ≫ f) (by rw [Category.assoc, hf]))

/-- Vertically homotopic maps lie in one component. -/
theorem π₀_mk_overPoint_eq {f f' : X ⟶ W.left} (hf : f ≫ W.hom = p) (hf' : f' ≫ W.hom = p)
    (H : X ⊗ Δ[1] ⟶ W.left) (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = f')
    (hH : H ≫ W.hom = fst _ _ ≫ p) :
    SSet.π₀.mk (overPoint f hf) = SSet.π₀.mk (overPoint f' hf') := by
  let l : (Δ[1] : SSet.{u}) ⟶ mapOver p W.hom := mapOver.curry p W.hom H hH
  have key : ∀ (i : Fin 2) (g : X ⟶ W.left) (hg : g ≫ W.hom = p),
      lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = g →
        SSet.yonedaEquiv (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ l) =
          overPoint g hg := fun i g hg h => by
    refine congrArg SSet.yonedaEquiv (mapOver.hom_ext _ _ ?_)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      mapOver.whiskerLeft_curry_ev, ← h]
    simp only [← Category.assoc]
    refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
      simp [SSet.comp_const]
  have e : SSet.Edge (overPoint f hf) (overPoint f' hf') :=
    SSet.Edge.mk (SSet.yonedaEquiv l)
      ((δ_one_yonedaEquiv l).trans ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (l.app _) (SSet.yonedaEquiv_const _))).symm |>.trans (key 0 f hf h₀))
      ((δ_zero_yonedaEquiv l).trans ((SSet.yonedaEquiv_comp _ _).trans
        (congrArg (l.app _) (SSet.yonedaEquiv_const _))).symm |>.trans (key 1 f' hf' h₁))
  exact SSet.π₀.sound e

include hW in
/-- Maps in one component are vertically homotopic. -/
theorem exists_homotopy_of_π₀_mk_overPoint_eq {f f' : X ⟶ W.left} (hf : f ≫ W.hom = p)
    (hf' : f' ≫ W.hom = p) (h : SSet.π₀.mk (overPoint f hf) = SSet.π₀.mk (overPoint f' hf')) :
    ∃ H : X ⊗ Δ[1] ⟶ W.left,
      SSet.ι₀ ≫ H = f ∧ SSet.ι₁ ≫ H = f' ∧ H ≫ W.hom = fst _ _ ≫ p := by
  have := hW.kanComplex_mapOver p
  obtain ⟨e⟩ := SSet.exists_edge_of_π₀_eq h
  let l : (Δ[1] : SSet.{u}) ⟶ mapOver p W.hom := SSet.yonedaEquiv.symm e.edge
  obtain ⟨H, hH, hι⟩ := mappingFibration.exists_vertical_homotopy (W := W) p l
  have key : ∀ (i : Fin 2) (g : X ⟶ W.left) (hg : g ≫ W.hom = p),
      l.app _ (SSet.stdSimplex.obj₀Equiv.symm i) = overPoint g hg →
        lift (𝟙 X) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H = g := fun i g hg h => by
    have h' : SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) ≫ l =
        mapOver.curry p W.hom (fst X Δ[0] ≫ g) (by rw [Category.assoc, hg]) :=
      SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
        ((congrArg (l.app _) (SSet.yonedaEquiv_const _)).trans h))
    rw [hι, h', mapOver.whiskerLeft_curry_ev, lift_fst_assoc, Category.id_comp]
  refine ⟨H, key 0 f hf ?_, key 1 f' hf' ?_, hH⟩
  · exact (δ_one_yonedaEquiv l).symm.trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
      e.src_eq)
  · exact (δ_zero_yonedaEquiv l).symm.trans ((congrArg _ (Equiv.apply_symm_apply _ _)).trans
      e.tgt_eq)

omit hW in
/-- Composition with a map of left fibrations that preserves strongly initial vertices is a weak
equivalence on maps over the base. -/
theorem isWeakEquivalence_postcomp_of_isStronglyInitial {P Q : SSet.{u}} {a : P ⟶ S} {b : Q ⟶ S}
    (ha : SSet.leftFibrations a) (hb : SSet.leftFibrations b) (f : P ⟶ Q) (w : f ≫ b = a)
    {v : P _⦋0⦌} (hv : IsStronglyInitial v) (hfv : IsStronglyInitial (f.app _ v)) (r : X ⟶ S) :
    HigherCat.IsWeakEquivalence (mapOver.postcomp r f w) := by
  obtain ⟨g, hg, hgv⟩ := ha.exists_map_of_isStronglyInitial b hfv v
    (congrArg (fun φ : P ⟶ S => φ.app _ v) w).symm
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := ha.exists_homotopy_of_isStronglyInitial hv (f ≫ g) (𝟙 _)
    (by rw [Category.assoc, hg, w, Category.id_comp]) hgv
  obtain ⟨Ψ, hΨ₀, hΨ₁, hΨ⟩ := hb.exists_homotopy_of_isStronglyInitial hfv (𝟙 _) (g ≫ f)
    (by rw [Category.assoc, w, hg, Category.id_comp]) (congrArg (f.app _) hgv).symm
  exact mapOver.isWeakEquivalence_postcomp (p := r) f w g hg Φ hΦ₀ hΦ₁
    (hΦ.trans (by rw [Category.assoc, hg, w])) Ψ hΨ₀ hΨ₁ (hΨ.trans (by rw [Category.id_comp]))

end Homotopy

section Family

variable {S : SSet.{u}} [SSet.Quasicategory S] {D W V : Over S}

/-- **Families with homotopic evaluations take equivalent values.** -/
theorem exists_invertibleEdge_of_familyEval (hV : SSet.leftFibrations V.hom)
    (hW : SSet.leftFibrations W.hom) (σ σ' : V ⟶ mappingFibration D W)
    (H : pullback V.hom D.hom ⊗ Δ[1] ⟶ W.left) (h₀ : SSet.ι₀ ≫ H = familyEval σ)
    (h₁ : SSet.ι₁ ≫ H = familyEval σ')
    (hH : H ≫ W.hom = fst _ _ ≫ pullback.snd V.hom D.hom ≫ D.hom) (v : V.left _⦋0⦌) :
    ∃ e : SSet.Edge (σ.left.app _ v) (σ'.left.app _ v), IsInvertibleEdge e := by
  have hM := leftFibrations_hom (N := D) hW
  let A := evaluationMap (evalMap D W) (evalMap_hom D W) V
  have hA : ∀ τ : V ⟶ mappingFibration D W,
      SSet.mapπ₀ A (SSet.π₀.mk (overPoint τ.left (Over.w τ))) =
        SSet.π₀.mk (overPoint (familyEval τ) (familyEval_hom τ)) := fun τ => by
    refine congrArg SSet.π₀.mk ((SSet.yonedaEquiv_comp _ _).symm.trans
      (congrArg SSet.yonedaEquiv (mapOver.hom_ext _ _ ?_)))
    have h := timesPoint_comp_evaluationMap (N := D) V (mapOver.curry V.hom
      (mappingFibration D W).hom (fst _ Δ[0] ≫ τ.left)
        (by rw [Category.assoc, Over.w τ])) (evalMap D W) (evalMap_hom D W) τ.left (Over.w τ)
        (mapOver.whiskerLeft_curry_ev _ _ _ _)
    rw [mapOver.whiskerLeft_curry_ev, familyEval, ← h, ← Category.assoc (fst _ _),
      fst_timesPoint, Category.id_comp]
  have e : SSet.π₀.mk (overPoint σ.left (Over.w σ)) = SSet.π₀.mk (overPoint σ'.left (Over.w σ')) :=
    (isHomotopyEquivalence_evaluationMap_eval V hV hW).isWeakEquivalence.bijective_mapπ₀.1
      ((hA σ).trans ((π₀_mk_overPoint_eq _ _ H h₀ h₁ hH).trans (hA σ').symm))
  obtain ⟨G, hG₀, hG₁, hG⟩ := exists_homotopy_of_π₀_mk_overPoint_eq hM _ _ e
  obtain ⟨G', hG'₀, hG'₁, hh⟩ :=
    SSet.leftFibrations.areNaturallyEquivalent_of_homotopy hM G hG hG₀ hG₁
  exact ⟨MapEdge.component G' hG'₀ hG'₁ v, isInvertibleEdge_of_edge_eq
    (f := SSet.Edge.mk' (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ G'))) rfl (hh v)⟩

end Family

variable {k : Type u} [CommRing k] [Algebra ℚ k] {R : (semifreeAlgebras k).Obj}

/-- Up to an invertible edge a vertex of the slice is that of a cell extension. -/
theorem exists_cellModel (v : (underSlice R) _⦋0⦌) :
    ∃ (E : CellExtension R.1) (e : SSet.Edge
      (sliceVertex (homOfMap (X := R) (Y := semifreeTotal E) E.incl)) v), IsInvertibleEdge e := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  obtain ⟨X, u, rfl⟩ := exists_sliceVertex_eq v
  obtain ⟨f, rfl⟩ := exists_homOfMap_eq u
  obtain ⟨E, q, hq, -, -, hinv⟩ := exists_semifree_factorization (B := R) (C := X) f
  obtain ⟨e, he⟩ := exists_edge_sliceVertex (homOfMap (X := semifreeTotal E) (Y := X) q)
  have hl := altSlice.leftFibrations_forget (SSet.const (vertexOf (semifreeTotal E)) :
    (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)
  have hi : IsInvertibleEdge e := by
    have := hl.innerFibration
    have : SSet.Quasicategory (underSlice (semifreeTotal E)) :=
      SSet.quasicategory_of_innerFibration (altSlice.forget _)
    refine (isInvertibleEdge_iff_edge e).2 (hl.isInvertibleEdge_of_map ?_)
    rw [he]
    exact (isInvertibleEdge_iff_edge _).1 hinv
  obtain ⟨I⟩ := hi.nonempty_invStruct
  let e' := e.map (restrictSlice (homOfMap (X := R) (Y := semifreeTotal E) E.incl))
  refine ⟨E, e'.ofEq ?_ ?_, isInvertibleEdge_ofEq (isInvertibleEdge_of_invStruct (I.map _)) _ _⟩
  · rw [restrictSlice_sliceVertex, Category.comp_id]
  · rw [restrictSlice_sliceVertex]
    exact congrArg sliceVertex (homOfMap_comp_eq hq)

variable {T : Over (underSlice R)} (hT : SSet.leftFibrations T.hom)
include hT

/-- **Up to an invertible edge every vertex is the value of a map from the slice of a cell
extension.** -/
theorem exists_map_sliceOver (t : T.left _⦋0⦌) :
    ∃ (E : CellExtension R.1) (σ : sliceOver (X := semifreeTotal E) E.incl ⟶ T)
      (e : SSet.Edge (σ.left.app _ (sliceVertex (𝟙 (semifreeTotal E)))) t), IsInvertibleEdge e := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  have hlR := altSlice.leftFibrations_forget (SSet.const (vertexOf R) :
    (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)
  have := hlR.innerFibration
  have : SSet.Quasicategory (underSlice R) :=
    SSet.quasicategory_of_innerFibration (altSlice.forget _)
  have := hT.innerFibration
  have : SSet.Quasicategory T.left := SSet.quasicategory_of_innerFibration T.hom
  obtain ⟨E, ε, hε⟩ := exists_cellModel (T.hom.app _ t)
  obtain ⟨d, hd₀, hd⟩ := hT.exists_edge_to_of_invertible t ε.edge ε.tgt_eq
    ((isInvertibleEdge_iff_edge ε).1 hε)
  have hx : T.hom.app _ (T.left.δ 1 d) = (sliceOver (X := semifreeTotal E) E.incl).hom.app _
      (sliceVertex (𝟙 (semifreeTotal E))) := by
    refine (SSet.δ_naturality_apply T.hom 1 d).trans ((congrArg _ hd).trans (ε.src_eq.trans ?_))
    change _ = (restrictSlice _).app _ _
    rw [restrictSlice_sliceVertex, Category.comp_id]
  obtain ⟨σ, hσ, hσv⟩ := hT.exists_map_of_isStronglyInitial _
    (isStronglyInitial_sliceVertex_id (semifreeTotal E)) _ hx
  refine ⟨E, Over.homMk σ hσ, SSet.Edge.mk d hσv.symm hd₀, ?_⟩
  refine (isInvertibleEdge_iff_edge _).2 (hT.isInvertibleEdge_of_map ?_)
  change (underSlice R).IsInvertibleEdge (T.hom.app _ d)
  rw [hd]
  exact (isInvertibleEdge_iff_edge ε).1 hε

/-- A left fibration with a strongly initial vertex is modelled by the slice of a cell
extension. -/
theorem exists_sliceModel {w : T.left _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ (E : CellExtension R.1) (ε : sliceOver (X := semifreeTotal E) E.incl ⟶ T),
      IsStronglyInitial (ε.left.app _ (sliceVertex (𝟙 (semifreeTotal E)))) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have hlR := altSlice.leftFibrations_forget (SSet.const (vertexOf R) :
    (Δ[0] : SSet.{u + 1}) ⟶ SimplicialNerve (semifreeAlgebras k).Obj)
  have := hlR.innerFibration
  have : SSet.Quasicategory (underSlice R) :=
    SSet.quasicategory_of_innerFibration (altSlice.forget _)
  have := hT.innerFibration
  have : SSet.Quasicategory T.left := SSet.quasicategory_of_innerFibration T.hom
  obtain ⟨E, ε, e, he⟩ := exists_map_sliceOver hT w
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ⟨E, ε, hw.of_invStruct (e := I.inv) ⟨e, I.invHomId, I.homInvId⟩⟩

/-- **A family of maps out of a slice to a corepresented left fibration is, up to vertical
homotopy, restriction along a map.** -/
theorem exists_restrictSlice_homotopic {E : CellExtension R.1}
    (ε : sliceOver (X := semifreeTotal E) E.incl ⟶ T)
    (hε : IsStronglyInitial (ε.left.app _ (sliceVertex (𝟙 (semifreeTotal E)))))
    {K : (semifreeAlgebras k).Obj} {v : R.1 ⟶ K.1} (ξ : underSlice K ⟶ T.left)
    (hξ : ξ ≫ T.hom = restrictSlice (homOfMap v)) :
    ∃ (β : E.total ⟶ K.1) (H : underSlice K ⊗ Δ[1] ⟶ T.left), E.incl ≫ β = v ∧
      SSet.ι₀ ≫ H = restrictSlice (homOfMap (X := semifreeTotal E) β) ≫ ε.left ∧
      SSet.ι₁ ≫ H = ξ ∧ H ≫ T.hom = fst _ _ ≫ restrictSlice (homOfMap v) := by
  have : SSet.Quasicategory (SimplicialNerve (semifreeAlgebras k).Obj) := quasicategory_dgAlgebra k
  have : ∀ X Y : (semifreeAlgebras k).Obj, SSet.KanComplex (sHom X Y) :=
    fun X Y => kanComplex_mapsUnderForms Y.1 X.2
  let i := homOfMap (X := R) (Y := semifreeTotal E) E.incl
  have hi : SSet.leftFibrations (restrictSlice i) := leftFibrations_restrictSlice_incl E
  have := fibration_preHom (A := R) E K
  let F := sliceMaps i (homOfMap v) ≫ mapOver.postcomp _ ε.left (Over.w ε)
  have hF : HigherCat.IsWeakEquivalence F :=
    (isWeakEquivalence_sliceMaps i (homOfMap v) hi).comp
      (isWeakEquivalence_postcomp_of_isStronglyInitial hi hT ε.left (Over.w ε)
        (isStronglyInitial_sliceVertex_id _) hε _)
  obtain ⟨c, hc⟩ := hF.bijective_mapπ₀.2 (SSet.π₀.mk (overPoint ξ hξ))
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective c
  let y := (pullback.fst (preHom i K) (SSet.const (mapVertex (homOfMap v)) :
    (Δ[0] : SSet.{u + 1}) ⟶ _)).app _ z
  obtain ⟨b, hb⟩ : ∃ b : semifreeTotal E ⟶ K, mapVertex b = y :=
    ⟨(homEquiv' _ _).symm y.down, ULift.ext _ _ (Equiv.apply_symm_apply _ _)⟩
  obtain ⟨β, rfl⟩ := exists_homOfMap_eq b
  have hz : SSet.yonedaEquiv.symm z ≫ pullback.fst _ _ =
      SSet.const (mapVertex (homOfMap (X := semifreeTotal E) β)) := by
    exact (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg SSet.yonedaEquiv.symm hb.symm).trans (SSet.yonedaEquiv_symm_zero _))
  have hβ : E.incl ≫ β = v := by
    have h := congrArg (SSet.yonedaEquiv.symm z ≫ ·) (pullback.condition (f := preHom i K)
      (g := (SSet.const (mapVertex (homOfMap v)) : (Δ[0] : SSet.{u + 1}) ⟶ _)))
    rw [← Category.assoc, hz, const_preHom, SSet.comp_const, SSet.comp_const] at h
    have h' : i ≫ homOfMap (X := semifreeTotal E) β = homOfMap v :=
      (homEquiv' _ _).injective (congrArg ULift.down ((SSet.yonedaEquiv_const _).symm.trans
        ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))))
    exact (underlyingAlgMap_homOfMap _).symm.trans ((congrArg underlyingAlgMap
      ((homOfMap_comp (X := R) (Y := semifreeTotal E) E.incl β).trans h')).trans
        (underlyingAlgMap_homOfMap _))
  have hβξ : (restrictSlice (homOfMap (X := semifreeTotal E) β) ≫ ε.left) ≫ T.hom =
      restrictSlice (homOfMap v) := by
    rw [Category.assoc, Over.w ε]
    exact restrictSlice_homOfMap_comp (X := R) (Y := semifreeTotal E) hβ
  have hFz : SSet.mapπ₀ F (SSet.π₀.mk z) = SSet.π₀.mk (overPoint _ hβξ) := by
    refine congrArg SSet.π₀.mk ?_
    have h : SSet.yonedaEquiv.symm z ≫ F = mapOver.curry _ _
        (fst _ Δ[0] ≫ restrictSlice (homOfMap (X := semifreeTotal E) β) ≫ ε.left)
        (by rw [Category.assoc, hβξ]) := by
      refine mapOver.hom_ext _ _ ?_
      simp only [F, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        mapOver.whiskerLeft_postcomp_ev, mapOver.whiskerLeft_curry_ev]
      rw [reassoc_of% whiskerLeft_sliceMaps_ev, ← MonoidalCategory.whiskerLeft_comp_assoc, hz,
        ← Category.assoc (fst _ _), ← act_const, Category.assoc]
      refine congrArg (· ≫ act _ K ≫ ε.left) ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [SSet.comp_const]
    exact ((SSet.yonedaEquiv_comp _ _).trans
      (congrArg (F.app _) (Equiv.apply_symm_apply _ _))).symm.trans (congrArg SSet.yonedaEquiv h)
  obtain ⟨H, h₀, h₁, hH⟩ := exists_homotopy_of_π₀_mk_overPoint_eq hT hβξ hξ (hFz.symm.trans hc)
  exact ⟨β, H, hβ, h₀, h₁, hH⟩

end LanglandsSpectral.Dilatation
