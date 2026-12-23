import Canon.Lemmas.FurtherTheory.Yoneda.PointedFibreMappingSpace
import Canon.Lemmas.InfinityCat.RepresentableTwoPoints
import Canon.Lemmas.Quasicategory.NerveArrows
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Fibres of the left fibration classified by a functor with discrete values

Over an object whose value is a discrete space, the fibre of a classified left fibration is
homotopy equivalent to a set, the maps of sets from the point.  A point of the fibre has a class,
the image of its edge in the nerve of sets, which is constant along the edges of the fibre.  Hence
a map from a finite set to such a fibre that separates classes is a weak equivalence, when the two
sets have the same size.

## Main results

* `FurtherTheory.valueClass_eq_of_over`: classes are constant along edges over an object.
* `FurtherTheory.exists_equivalence_fibre_discrete`: the fibre over a discrete value.
* `FurtherTheory.isWeakEquivalence_of_separates`: the criterion.
-/

universe u v w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet

noncomputable section

namespace FurtherTheory

open InfinityCat InfinityFoundations

/-- In the objects under `x`, two points joined over an object have edges with one image in any
nerve. -/
theorem edge_comp_eq_of_over {D : Type u} [Category.{v} D] {C : SSet.{max u v}} {x z : C _⦋0⦌}
    (P : C ⟶ nerve D) (f : Δ[1] ⟶ altSliceUnder x) (hf : f ≫ altSlice.forget _ = SSet.const z) :
    altSliceUnder.edge (f.app _ (stdSimplex.obj₀Equiv.symm 0)) ≫ P =
      altSliceUnder.edge (f.app _ (stdSimplex.obj₀Equiv.symm 1)) ≫ P := by
  obtain ⟨G, hG₀, rfl⟩ := altSliceUnder.exists_mk_eq f
  have hG₁ : ι₁ ≫ G = SSet.const z := (altSliceUnder.mk_forget G hG₀).symm.trans hf
  let h : (Δ[1] : SSet.{max u v}) ⊗ Δ[1] ⟶ nerve D := lift (snd _ _) (fst _ _) ≫ G ≫ P
  have hσ : ∀ t : (Δ[1] : SSet.{max u v}) _⦋0⦌,
      lift (SSet.const t) (𝟙 Δ[1]) ≫ lift (snd _ _) (fst _ _) =
        lift (𝟙 (Δ[1] : SSet.{max u v})) (SSet.const t) := fun t => by
    rw [comp_lift, lift_snd, lift_fst]
  have key := nerve.whiskerLeft_const_comp_of_ends h (x := P.app _ x) (y := P.app _ z)
    (by
      change lift _ _ ≫ lift _ _ ≫ G ≫ P = _
      rw [reassoc_of% (hσ _)]
      exact (congrArg (· ≫ P) hG₀).trans (SSet.const_comp _ _))
    (by
      change lift _ _ ≫ lift _ _ ≫ G ≫ P = _
      rw [reassoc_of% (hσ _)]
      exact (congrArg (· ≫ P) hG₁).trans (SSet.const_comp _ _))
  have e : ∀ v : (Δ[1] : SSet.{max u v}) _⦋0⦌,
      altSliceUnder.edge ((altSliceUnder.mk G hG₀).app _ v) ≫ P =
        lift (𝟙 Δ[1]) (SSet.const v) ≫ h := fun v => by
    rw [altSliceUnder.edge_mk, Category.assoc]
    change _ = lift _ _ ≫ lift _ _ ≫ G ≫ P
    rw [comp_lift_assoc, lift_fst, lift_snd]
  have hv : ∀ v : (Δ[1] : SSet.{max u v}) _⦋0⦌, lift (𝟙 Δ[1]) (SSet.const v) ≫ h =
      lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ h := fun v => by
    conv_rhs => rw [← key v, lift_whiskerLeft_assoc, SSet.const_comp,
      InfinityCat.MapSpace.const_app_vertex]
  rw [e, e, hv]
  exact (hv _).symm

variable {B : SSet.{w + 1}}

/-- The class of a point of a classified left fibration: the image of its edge from the point in
the nerve of sets. -/
def valueClass {F : B ⟶ kanComplexNerve.{w}} (v : (classifiedFibration F) _⦋0⦌) :
    (Δ[1] : SSet.{w + 1}) ⟶ nerve (Type w) :=
  altSliceUnder.edge ((pullback.snd F pointedSpacesProjection).app _ v) ≫ componentsMap

/-- The class is constant along the edges over an object. -/
theorem valueClass_eq_of_over {F : B ⟶ kanComplexNerve.{w}}
    (f : Δ[1] ⟶ classifiedFibration F) {b : B _⦋0⦌}
    (hf : f ≫ classifiedFibration.proj F = SSet.const b) :
    valueClass (f.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      valueClass (f.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
  edge_comp_eq_of_over componentsMap (f ≫ pullback.snd F pointedSpacesProjection)
    (z := F.app _ b)
    ((Category.assoc f _ _).trans ((congrArg (f ≫ ·)
      (pullback.condition (f := F) (g := pointedSpacesProjection)).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hf).trans (SSet.const_comp _ _)))))

/-- Naturally equivalent maps over the base are carried by a map over the base to values of one
class. -/
theorem valueClass_eq_of_areNaturallyEquivalentOver {F : B ⟶ kanComplexNerve.{w}}
    {E K : SSet.{w + 1}} {q : E ⟶ B} {χ : E ⟶ classifiedFibration F}
    (hχ : χ ≫ classifiedFibration.proj F = q) {f g : K ⟶ E}
    (h : AreNaturallyEquivalentOver q f g) (k : K _⦋0⦌) :
    valueClass (χ.app _ (f.app _ k)) = valueClass (χ.app _ (g.app _ k)) := by
  obtain ⟨-, H, h₀, h₁, hH, -⟩ := h
  have := valueClass_eq_of_over (lift (SSet.const k) (𝟙 Δ[1]) ≫ H ≫ χ)
    (b := (f ≫ q).app _ k)
    (by rw [Category.assoc, Category.assoc, hχ, hH, lift_fst_assoc, SSet.const_comp])
  rw [← h₀, ← h₁]
  have e : ∀ i : Fin 2, (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{w + 1}))).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm i) = (k, stdSimplex.obj₀Equiv.symm i) := fun i =>
    Prod.ext (MapSpace.const_app_vertex (X := (Δ[1] : SSet.{w + 1})) k
      (stdSimplex.obj₀Equiv.symm i)) rfl
  refine Eq.trans ?_ (this.trans ?_)
  · exact congrArg (fun x => valueClass (χ.app _ (H.app _ x))) (e 0).symm
  · exact congrArg (fun x => valueClass (χ.app _ (H.app _ x))) (e 1)

/-- The fibre of a base change over an object is the fibre over its image. -/
theorem exists_iso_fibre_pullback {S Y B : SSet.{u}} (F : B ⟶ S) (q : Y ⟶ S) (b : B _⦋0⦌) :
    Nonempty (pullback (pullback.fst F q) (SSet.const b : Δ[0] ⟶ B) ≅
      (fibre q (F.app _ b) : SSet.{u})) := by
  have hb : (SSet.const b : (fibre q (F.app _ b) : SSet.{u}) ⟶ B) ≫ F =
      (fibre q (F.app _ b)).ι ≫ q := by rw [fibre_ι_comp, SSet.const_comp]
  have hr : (pullback.fst (pullback.fst F q) (SSet.const b : Δ[0] ⟶ B) ≫ pullback.snd F q) ≫ q =
      SSet.const (F.app _ b) := by
    rw [Category.assoc, ← pullback.condition, pullback.condition_assoc, SSet.const_comp,
      SSet.comp_const]
  refine ⟨{
    hom := Subcomplex.lift _ (range_le_fibre _ _ _ hr)
    inv := pullback.lift (pullback.lift (SSet.const b) _ hb) (stdSimplex.isTerminalObj₀.from _)
      ((pullback.lift_fst _ _ _).trans (SSet.comp_const _ _).symm)
    hom_inv_id := pullback.hom_ext (pullback.hom_ext ?_ ?_)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    inv_hom_id := (cancel_mono (fibre q (F.app _ b)).ι).1 ?_ }⟩
  · simp only [Category.assoc, pullback.lift_fst, Category.id_comp, SSet.comp_const]
    exact (pullback.condition.trans (SSet.comp_const _ _)).symm
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, Category.id_comp]
    exact Subcomplex.lift_ι _ _
  · rw [Category.assoc, Subcomplex.lift_ι, pullback.lift_fst_assoc, pullback.lift_snd,
      Category.id_comp]

/-- A homotopy to the identity, carried along isomorphisms. -/
theorem nonempty_homotopy_conj {X X' Y Y' : SSet.{u}} (e : X' ≅ X) (e' : Y ≅ Y') (f : X ⟶ Y)
    (g : Y ⟶ X) (H : SSet.Homotopy (f ≫ g) (𝟙 X)) :
    Nonempty (SSet.Homotopy ((e.hom ≫ f ≫ e'.hom) ≫ e'.inv ≫ g ≫ e.inv) (𝟙 X')) := by
  refine ⟨{ h := e.hom ▷ Δ[1] ≫ H.h ≫ e.inv, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · rw [ι₀_comp_assoc]
    refine (congrArg (e.hom ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) H.h₀))).trans ?_
    simp
  · rw [ι₁_comp_assoc]
    refine (congrArg (e.hom ≫ ·)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.inv) H.h₁))).trans ?_
    simp
  · ext n ⟨⟨x, hx⟩, s⟩
    exact hx.elim

/-- A fibre over a discrete value is equivalent to a set, the maps from the point. -/
theorem exists_equivalence_fibre_discrete (F : B ⟶ kanComplexNerve.{w}) (b : B _⦋0⦌)
    (t : (nerve (Type w) : SSet.{w + 1}) _⦋0⦌) (hb : F.app _ b = discreteMap.app _ t) :
    ∃ (u : pullback (classifiedFibration.proj F) (SSet.const b : Δ[0] ⟶ B) ⟶
        (Functor.const SimplexCategoryᵒᵖ).obj (Edge (nerveEquiv.symm PUnit.{w + 1}) t))
      (u' : (Functor.const SimplexCategoryᵒᵖ).obj (Edge (nerveEquiv.symm PUnit.{w + 1}) t) ⟶
        pullback (classifiedFibration.proj F) (SSet.const b : Δ[0] ⟶ B)),
      HigherCat.IsWeakEquivalence u ∧ Nonempty (SSet.Homotopy (u ≫ u') (𝟙 _)) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  obtain ⟨g, hg⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{w}
  obtain ⟨φ₃, -, hφ₃⟩ := (IsUniversalArrow.of_isInvertibleEdge
    (RepresentableExamples.isUniversalArrow_iso (Iso.refl SSet.infinityCategoryOfSpaces.{w})
      SSet.kanComplexNerve.point)
    g hg (Edge.CompStruct.idComp g)) (discreteMap.app _ t)
  obtain ⟨R⟩ := RepresentableTwoPoints.exists_iso_const.{w, w + 1} (E := Type w)
    (nerveEquiv.symm PUnit.{w + 1}) t
  have h₂₃ := RepresentableTwoPoints.isHomotopyEquivalence_comp
    (isFullyFaithful_iff.1 RepresentableTwoPoints.isFullyFaithful_discreteMap
      (nerveEquiv.symm PUnit.{w + 1}) t) hφ₃
  obtain ⟨θ, hθ⟩ := exists_isIso_mapSpace_fibre_pointedSpacesProjection (F.app _ b)
  obtain ⟨ρ⟩ := exists_iso_fibre_pullback F pointedSpacesProjection.{w} b
  let e : pullback (classifiedFibration.proj F) (SSet.const b : Δ[0] ⟶ B) ≅
      SSet.mapSpace SSet.infinityCategoryOfSpaces.{w} kanComplexNerve.point
        (discreteMap.app _ t) :=
    (ρ ≪≫ asIso θ) ≪≫
      eqToIso (congrArg (SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point) hb)
  obtain ⟨g₃, ⟨H₁⟩, ⟨H₂⟩⟩ := h₂₃
  have hg₃ : InfinityCat.IsHomotopyEquivalence g₃ := ⟨_, ⟨H₂⟩, ⟨H₁⟩⟩
  refine ⟨e.hom ≫ g₃ ≫ R.hom,
    R.inv ≫ (mapSpaceMap discreteMap (nerveEquiv.symm PUnit.{w + 1}) t ≫ φ₃) ≫ e.inv,
    (HigherCat.isWeakEquivalence_of_isIso e.hom).comp
      (hg₃.isWeakEquivalence.comp (HigherCat.isWeakEquivalence_of_isIso R.hom)),
    nonempty_homotopy_conj e R g₃ _ H₂⟩

/-- A map from a finite set to a space equivalent to a set of the same size is a weak equivalence
when it separates the classes of some function that is constant along edges. -/
theorem isWeakEquivalence_of_separates {S X : SSet.{u}} {T T' : Type u} [Finite T] (e : T' ≃ T)
    (f : S ⟶ X) (a : (Functor.const SimplexCategoryᵒᵖ).obj T ⟶ S) [IsIso a]
    {u : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T'} (hu : HigherCat.IsWeakEquivalence u)
    {u' : (Functor.const SimplexCategoryᵒᵖ).obj T' ⟶ X} (H : SSet.Homotopy (u ≫ u') (𝟙 X))
    {α : Sort*} (cl : X _⦋0⦌ → α)
    (hcl : ∀ ε : Δ[1] ⟶ X, cl (ε.app _ (stdSimplex.obj₀Equiv.symm 0)) =
      cl (ε.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hf : Function.Injective fun t : T => cl (f.app _ (a.app (op ⦋0⦌) t))) :
    HigherCat.IsWeakEquivalence f := by
  let k := a ≫ f ≫ u ≫ (Functor.const SimplexCategoryᵒᵖ).map e.toIso.hom
  have hcl' : ∀ x, cl x = cl (u'.app _ (u.app _ x)) := fun x => by
    have e : ∀ i : Fin 2, (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) = (x, stdSimplex.obj₀Equiv.symm i) := fun i =>
      Prod.ext (MapSpace.const_app_vertex (X := (Δ[1] : SSet.{u})) x
        (stdSimplex.obj₀Equiv.symm i)) rfl
    have h₀ : H.h.app _ (x, stdSimplex.obj₀Equiv.symm 0) = u'.app _ (u.app _ x) :=
      congrArg (fun g : X ⟶ X => g.app _ x) H.h₀
    have h₁ : H.h.app _ (x, stdSimplex.obj₀Equiv.symm 1) = x :=
      congrArg (fun g : X ⟶ X => g.app _ x) H.h₁
    refine Eq.trans ?_ ((hcl (lift (SSet.const x) (𝟙 Δ[1]) ≫ H.h)).symm.trans ?_)
    · exact congrArg cl (((congrArg (H.h.app _) (e 1)).trans h₁).symm)
    · exact congrArg cl ((congrArg (H.h.app _) (e 0)).trans h₀)
  have hk₀ : Function.Injective (k.app (op ⦋0⦌)) := fun t t' h => hf (by
    have h' : u.app _ (f.app _ (a.app _ t)) = u.app _ (f.app _ (a.app _ t')) := e.injective h
    change cl _ = cl _
    rw [hcl' (f.app _ (a.app _ t)), h', ← hcl'])
  have : IsIso k := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [isIso_iff_bijective]
    refine (Finite.injective_iff_bijective (α := T)).1 fun t t' h => hk₀ ?_
    exact (NatTrans.naturality_apply k (SimplexCategory.const ⦋0⦌ n.unop 0).op t).trans
      (h.trans (NatTrans.naturality_apply k (SimplexCategory.const ⦋0⦌ n.unop 0).op t').symm)
  have hk := HigherCat.isWeakEquivalence_of_isIso k
  exact (hu.comp (HigherCat.isWeakEquivalence_of_isIso _)).of_comp_right
    ((HigherCat.isWeakEquivalence_of_isIso a).of_comp_left hk)

end FurtherTheory
