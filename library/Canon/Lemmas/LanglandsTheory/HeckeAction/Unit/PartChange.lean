import Canon.Lemmas.LanglandsTheory.Family.CrossingUniversal
import Canon.Lemmas.LanglandsTheory.Family.PartValueFamilies
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso
import Canon.Lemmas.LanglandsSpectral.HK.Family.TransportIndependence

/-!
# Universal values along a map of the points over parts

Let a map from the points over the parts of one chain to those of another, possibly in another
category of operators, keep the base and the tuples and be an isomorphism on the spaces of two
parts.  A section pulled back along it has a universal value at a map between these parts as soon
as the section has one at its image.

## Main definitions and results

* `LanglandsTheory.partChange`: the map of the spaces of a part and of its image.
* `LanglandsTheory.isUniversalValue_of_partChange`: universality pulls back.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsTheory

variable {B E : SSet.{w}} {p : E ⟶ B ⊗ NFin.{w}}

/-- Pullback along an endomorphism equal to the identity changes nothing. -/
theorem sectionsFunctor_eq_id {K : SSet.{w}} {a : K ⟶ B} {g : K ⟶ K} (e : g = 𝟙 K)
    (hg : g ≫ a = a) : sectionsFunctor p g hg = 𝟭 _ := by
  subst e
  exact (congrArg (fun r => (SSet.hoFunctor.map r).toFunctor) (sectionsPullback_id p (a := a))).trans
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id (sectionsOn p a)))

/-- Pullback of sections along an isomorphism is an equivalence. -/
theorem isEquivalence_sectionsFunctor_of_isIso {K K' : SSet.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
    (f : K' ⟶ K) [IsIso f] (hf : f ≫ a = a') : (sectionsFunctor p f hf).IsEquivalence := by
  have hi : inv f ≫ a' = a := by rw [IsIso.inv_comp_eq, hf]
  exact (CategoryTheory.Equivalence.mk (sectionsFunctor p f hf) (sectionsFunctor p (inv f) hi)
    (eqToIso ((sectionsFunctor_comp p _ _ _ _).trans
      (sectionsFunctor_eq_id (IsIso.inv_hom_id f) _)).symm)
    (eqToIso ((sectionsFunctor_comp p _ _ _ _).trans
      (sectionsFunctor_eq_id (IsIso.hom_inv_id f) _)))).isEquivalence_functor

/-- Universality through another presentation of the maps of pointed sets. -/
theorem isUniversalOver_map_congr {S C C' : Type*} [Category* S] [Category* C] [Category* C']
    {P : C ⥤ FinPtd.{w}} {P' : C' ⥤ FinPtd.{w}} {R : C' ⥤ C} {F G : S ⥤ FinPtd.{w}} (h : F = G)
    {a b : S} (f : a ⟶ b) {c : FinPtd.{w}} (ψ : F.obj b ⟶ c) {x : C} {y : C'}
    {θ : x ⟶ R.obj y}
    (hu : IsUniversalOver P P' R (G.map f) (eqToHom (congrArg (fun T => T.obj b) h).symm ≫ ψ) θ) :
    IsUniversalOver P P' R (F.map f) ψ θ := by
  subst h
  simpa using hu

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {n m : ℕ} {σ : ComposableArrows O n} {σ' : ComposableArrows O' m}
  {W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  (Φ : partPoints ω σ ⟶ partPoints ω' σ') (F : SubOperation π σ ⥤ SubOperation π' σ')
  (hΦ : Φ ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap F)
  (hΦβ : Φ ≫ pullback.snd _ _ ≫ β' = pullback.snd _ _ ≫ β)

include hΦ in
/-- The parts of the image of the points of a part. -/
theorem toPoints_comp_fst (x : SubOperation π σ) :
    toPoints ω σ x ≫ Φ ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm (F.obj x)) :=
  (congrArg (toPoints ω σ x ≫ ·) hΦ).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ nerveMap F) (pullback.lift_fst _ _ _)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl)))))

/-- **The map of the spaces of a part and of its image.** -/
def partChange (x : SubOperation π σ) : partSpace ω x ⟶ partSpace ω' (F.obj x) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    (toPoints ω σ x ≫ Φ ≫ pullback.snd _ _) (by
      refine (SSet.comp_const _ _).trans ?_
      refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (toPoints ω σ x ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (Φ ≫ ·) pullback.condition.symm))).trans ?_))
      refine ((congrArg (toPoints ω σ x ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm).trans ?_
      exact (congrArg (· ≫ nerveMap (SubOperation.toOperation σ'))
        (toPoints_comp_fst Φ F hΦ x)).trans (const_nerveMap_toOperation _))

/-- It is the map of points. -/
theorem partChange_toPoints (x : SubOperation π σ) :
    partChange Φ F hΦ x ≫ toPoints ω' σ' (F.obj x) = toPoints ω σ x ≫ Φ := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (partChange Φ F hΦ x ≫ ·)
      (pullback.lift_fst _ _ _)).trans ((SSet.comp_const _ _).trans ?_))
    exact ((Category.assoc _ _ _).trans (toPoints_comp_fst Φ F hΦ x)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (partChange Φ F hΦ x ≫ ·)
      (pullback.lift_snd _ _ _)).trans ((pullback.lift_snd _ _ _).trans ?_))
    exact (Category.assoc _ _ _).symm

include hΦβ in
/-- It keeps the base. -/
theorem partChange_base (x : SubOperation π σ) :
    partChange Φ F hΦ x ≫ partSpace.base ω' β' (F.obj x) = partSpace.base ω β x := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (toPoints ω σ x ≫ ·)
    ((Category.assoc _ _ _).trans hΦβ)).trans (pullback.lift_snd_assoc _ _ _ _))

variable (hF : F ⋙ SubOperation.toFinPtd σ' = SubOperation.toFinPtd σ)
  {s : partPoints ω σ ⟶ E} {s' : partPoints ω' σ' ⟶ E}
  (hs : IsCorrespondenceSection ω β p σ s) (hs' : IsCorrespondenceSection ω' β' p σ' s')
  (hss : Φ ≫ s' = s) {x y : SubOperation π σ}

include hF hss in
/-- The value at a part is that at its image, pulled back. -/
theorem partValue_partChange (x : SubOperation π σ) :
    (sectionsPullback p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).app _
        (SSet.yonedaEquiv (partValue (F.obj x) hs')) = SSet.yonedaEquiv (partValue x hs) := by
  refine familyAt_ext ?_ ?_
  · rw [pointedSetAt_sectionsPullback, pointedSetAt_partValue, pointedSetAt_partValue]
    refine (positionsVertex_eq _).trans (Eq.trans ?_ (positionsVertex_eq _).symm)
    exact congrArg nerveEquiv.symm (CategoryTheory.Functor.congr_obj hF x)
  · rw [familyAt_sectionsPullback, familyAt_partValue, familyAt_partValue, ← Category.assoc,
      partChange_toPoints, Category.assoc, hss]

variable {f : x ⟶ y} (h : PartTransport ω β f) [IsIso (partChange Φ F hΦ x)]

/-- The map of parts of the image. -/
theorem partEdge_comp_nerveMap : partEdge f ≫ nerveMap F = partEdge (F.map f) := by
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg _ (ComposableArrows.ext₁ rfl rfl
    (Subsingleton.elim (α := SubOperation.Hom _ _) _ _))

/-- The points on the paths of a transport at an end. -/
theorem end_partsPoints (j : partSpace ω x ⟶ partSpace ω x ⊗ Δ[1]) (z : SubOperation π σ)
    (t : partSpace ω x ⟶ partSpace ω z)
    (e₁ : j ≫ snd _ _ ≫ partEdge f = SSet.const (nerveEquiv.symm z))
    (e₂ : j ≫ h.path = t ≫ pullback.snd _ _) :
    j ≫ partsPoints (partEdge f) h.path h.path_toOperation = t ≫ toPoints ω σ z := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, pullback.lift_fst, toPoints, pullback.lift_fst, e₁]
    exact (SSet.comp_const _ _).symm
  · rw [Category.assoc, Category.assoc, pullback.lift_snd, toPoints, pullback.lift_snd, e₂]

include hΦ hΦβ in
/-- **The image of a transport.** -/
def changeTransport : PartTransport ω' β' (F.map f) where
  target := inv (partChange Φ F hΦ x) ≫ h.target ≫ partChange Φ F hΦ y
  path := inv (partChange Φ F hΦ x) ▷ Δ[1] ≫
    partsPoints (partEdge f) h.path h.path_toOperation ≫ Φ ≫ pullback.snd _ _
  path_toOperation := by
    rw [Category.assoc, Category.assoc, Category.assoc, ← pullback.condition,
      ← Category.assoc Φ, hΦ, Category.assoc, pullback.lift_fst_assoc, Category.assoc,
      ← Category.assoc (partEdge f), partEdge_comp_nerveMap F, whiskerRight_snd_assoc]
  path_base := by
    rw [Category.assoc, Category.assoc, Category.assoc, hΦβ, pullback.lift_snd_assoc,
      h.path_base, whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·)
      (by rw [IsIso.inv_comp_eq, partChange_base Φ F hΦ hΦβ])
  ι₀_path := by
    rw [ι₀_comp_assoc, reassoc_of% end_partsPoints h ι₀ x (𝟙 _) (by
      rw [SSet.ι₀_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_zero, (nerve.edgeMk f).src_eq])
      (h.ι₀_path.trans (Category.id_comp _).symm)]
    exact (congrArg (inv (partChange Φ F hΦ x) ≫ ·) (pullback.lift_snd _ _ _).symm).trans
      (IsIso.inv_hom_id_assoc _ _)
  ι₁_path := by
    rw [ι₁_comp_assoc, reassoc_of% end_partsPoints h ι₁ y h.target (by
      rw [SSet.ι₁_snd_assoc, SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk f).tgt_eq])
      h.ι₁_path, Category.assoc, Category.assoc]
    exact congrArg (fun t => inv (partChange Φ F hΦ x) ≫ h.target ≫ t)
      (pullback.lift_snd _ _ _).symm

include hF hss in
/-- The edge of values of the image pulls back to that of the transport. -/
theorem valueEdge_changeTransport :
    (sectionsPullback p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).app _
        ((changeTransport Φ F hΦ hΦβ h).valueEdge hs').edge = (h.valueEdge hs).edge := by
  refine edgeFamily_ext ?_ ?_
  · rw [proj_sectionsPullback, proj_valueEdge, proj_valueEdge, ← partEdge_comp_nerveMap F]
    exact congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans
      (congrArg (partEdge f ≫ ·) (congrArg nerveMap hF)))
  · rw [edgeFamily_sectionsPullback, edgeFamily_valueEdge, edgeFamily_valueEdge, ← hss,
      ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ s') (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, pullback.lift_fst, whiskerRight_snd_assoc, Category.assoc, hΦ,
        pullback.lift_fst_assoc, Category.assoc, partEdge_comp_nerveMap F]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc]
      simp only [changeTransport]
      rw [← MonoidalCategory.comp_whiskerRight_assoc, IsIso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]

omit x y f h in
/-- Pullback along an isomorphism is undone by that along its inverse. -/
theorem sectionsPullback_inv_app {K K' : SSet.{w}} {a : K ⟶ B} {a' : K' ⟶ B} (g : K' ⟶ K)
    [IsIso g] (hg : g ≫ a = a') (hi : inv g ≫ a' = a) (v : (sectionsOn p a) _⦋0⦌) :
    (sectionsPullback p (inv g) hi).app _ ((sectionsPullback p g hg).app _ v) = v := by
  refine familyAt_ext ?_ ?_
  · rw [pointedSetAt_sectionsPullback, pointedSetAt_sectionsPullback]
  · rw [familyAt_sectionsPullback, familyAt_sectionsPullback, IsIso.inv_hom_id_assoc]

include hF hΦβ hss in
/-- **Universality pulls back** along such a map. -/
theorem isUniversalValue_of_partChange [Quasicategory (B ⊗ NFin.{w})]
    (hp : IsCoCartesianFibration p) (hW : leftFibrations (lift ω β))
    (hW' : leftFibrations (lift ω' β')) (f : x ⟶ y) [IsIso (partChange Φ F hΦ y)] {c : FinPtd.{w}}
    (ψ : (SubOperation.toFinPtd σ).obj y ⟶ c)
    (hu : IsUniversalValue hs' (F.map f)
      (eqToHom (CategoryTheory.Functor.congr_obj hF y) ≫ ψ)) :
    IsUniversalValue hs f ψ := by
  obtain ⟨h⟩ := exists_partTransport hW f
  have hu' := hu.forall_transport hs' hp hW' (changeTransport Φ F hΦ hΦβ h)
  have hiy : inv (partChange Φ F hΦ y) ≫ partSpace.base ω β y =
      partSpace.base ω' β' (F.obj y) := by
    rw [IsIso.inv_comp_eq, partChange_base Φ F hΦ hΦβ]
  have := isEquivalence_sectionsFunctor_of_isIso (p := p) (partChange Φ F hΦ x)
    (partChange_base Φ F hΦ hΦβ x)
  have := isEquivalence_sectionsFunctor_of_isIso (p := p) (inv (partChange Φ F hΦ y)) hiy
  have hR : h.pullFunctor p = sectionsFunctor p (inv (partChange Φ F hΦ y)) hiy ⋙
      (changeTransport Φ F hΦ hΦβ h).pullFunctor p ⋙
        sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x) := by
    rw [sectionsFunctor_comp, sectionsFunctor_comp]
    refine sectionsFunctor_congr p ?_ _ _
    simp [changeTransport]
  have hy : (sectionsFunctor p (inv (partChange Φ F hΦ y)) hiy).obj (valueObj hs y) =
      valueObj hs' (F.obj y) :=
    congrArg (HomotopyCategory.mk : _ → PartSections ω' β' p (F.obj y))
      ((congrArg ((sectionsPullback p (inv (partChange Φ F hΦ y)) hiy).app _)
        (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss y).symm).trans
          (sectionsPullback_inv_app _ _ hiy _))
  refine ⟨h, isUniversalOver_map_congr hF.symm f ψ ?_⟩
  have hθ := (homMk_heq_of_edge_eq _ ((changeTransport Φ F hΦ hΦβ h).valueEdge hs')
    (h.valueEdge hs) (valueEdge_changeTransport Φ F hΦ hΦβ hF hs hs' hss h)).symm
  have hu₁ := (IsUniversalOver.map_iff (E := sectionsFunctor p (partChange Φ F hΦ x)
    (partChange_base Φ F hΦ hΦβ x)) (sectionsFunctor_index p _ _)).2 hu'
  have key : ∀ {z : PartSections ω' β' p (F.obj y)} (_ : z = valueObj hs' (F.obj y))
      (θ' : (sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).obj
        (valueObj hs' (F.obj x)) ⟶ ((changeTransport Φ F hΦ hΦβ h).pullFunctor p ⋙ sectionsFunctor p
        (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).obj z),
      θ' ≍ (sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).map
          ((changeTransport Φ F hΦ hΦβ h).valueHom hs') →
      IsUniversalOver (PartSections.index ω β p x) (PartSections.index ω' β' p (F.obj y))
        ((changeTransport Φ F hΦ hΦβ h).pullFunctor p ⋙ sectionsFunctor p
          (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x))
        ((SubOperation.toFinPtd σ').map (F.map f))
        (eqToHom (CategoryTheory.Functor.congr_obj hF y) ≫ ψ) θ' := by
    rintro z rfl θ' e
    obtain rfl := eq_of_heq e
    exact hu₁
  have hx := congrArg (HomotopyCategory.mk : _ → PartSections ω β p x)
    (partValue_partChange Φ F hΦ hΦβ hF hs hs' hss x)
  refine (isUniversalOver_congr hR hx ?_).1 (isUniversalOver_precomp
    (sectionsFunctor p (inv (partChange Φ F hΦ y)) hiy) (sectionsFunctor_index p _ _)
    (key hy ((sectionsFunctor p (partChange Φ F hΦ x) (partChange_base Φ F hΦ hΦβ x)).map
      ((changeTransport Φ F hΦ hΦβ h).valueHom hs') ≫ eqToHom (by rw [hy]; rfl)) ?_))
  · refine HEq.trans ?_ hθ.symm.symm
    exact (comp_eqToHom_heq _ _)
  · exact comp_eqToHom_heq _ _

end LanglandsTheory

end
