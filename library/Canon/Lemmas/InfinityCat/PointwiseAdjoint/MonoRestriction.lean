import Canon.Lemmas.InfinityCat.PointwiseAdjoint.EdgeExtension
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.RestrictionChangeOfBase

/-!
# Extension of sections along a monomorphism

When pointwise final extensions exist over all points and edges, restriction of coCartesian
sections along `z : Z ⟶ K` has a right adjoint whose counits are pointwise final.  If `z` is a
monomorphism and a left fibration, the base change of `z` along itself is the identity, so the
counit is invertible: extending and restricting back changes nothing, as for the pushforward of
sheaves along an open immersion.

## Main results

* `InfinityCat.LocalComma.exists_adjunction_restriction`: the right adjoint.
* `InfinityCat.LocalComma.isInvertibleTransformation_counit_of_mono`: it is fully faithful.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace InfinityCat.LocalComma

open MarkedPair

variable {X S K Z : SSet.{u}} {q : X ⟶ S} {v : K ⟶ S} {z : Z ⟶ K} [Quasicategory S]
  (hq : IsCoCartesianFibration q)

/-- The sections over `u`, as a quasicategory. -/
abbrev sectionsQCat {C : SSet.{u}} (u : C ⟶ S) : SSet.QCat.{u} :=
  ⟨sectionsOver q u, quasicategory_sectionsOver hq.1 u⟩

variable [Quasicategory K]

/-- **Restriction has a right adjoint with pointwise final counits**, when pointwise final
extensions exist over points and edges. -/
theorem exists_adjunction_restriction
    (hpoint : ∀ (d : (sectionsOver q (z ≫ v)) _⦋0⦌) (y : Δ[0] ⟶ K),
      ∃ w : (comma q v z d y) _⦋0⦌, IsStronglyFinal w)
    (hedge : ∀ (d : (sectionsOver q (z ≫ v)) _⦋0⦌) (σ : Δ[1] ⟶ K),
      ∃ u : (comma q v z d σ) _⦋0⦌, IsPointwiseFinal u) :
    ∃ (G : sectionsQCat hq (z ≫ v) ⟶ sectionsQCat hq v)
      (adj : InfinityCat.Adjunction
        (ObjectProperty.homMk (restriction q z rfl) : sectionsQCat hq v ⟶ sectionsQCat hq (z ≫ v))
        G),
      ∀ d, IsPointwiseFinal ((toComma q v z d).app _ (adj.counitObject d)) := by
  obtain ⟨G, ⟨adj⟩⟩ := exists_adjunction_of_overObjects
    (ObjectProperty.homMk (restriction q z rfl) : sectionsQCat hq v ⟶ sectionsQCat hq (z ≫ v))
    fun d =>
      have ⟨u, hu, _⟩ := exists_isPointwiseFinal_of_edges hq (hpoint d) (hedge d)
      ⟨u, hu⟩
  exact ⟨G, adj, fun d => isPointwiseFinal_toComma hq (hpoint d)
    (fun σ _ hw => isPointwiseFinal_of_start hq (hedge d σ).choose_spec hw)
    (adj.isStronglyFinal_counitObject d)⟩

omit [Quasicategory K] in
/-- **Extension along a monomorphism restricts back to the identity**: the counit of a right
adjoint of restriction with pointwise final counits is invertible. -/
theorem isInvertibleTransformation_counit_of_mono [Quasicategory Z] [Mono z]
    (hz : leftFibrations z) {G : sectionsQCat hq (z ≫ v) ⟶ sectionsQCat hq v}
    (adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (restriction q z rfl) : sectionsQCat hq v ⟶ sectionsQCat hq (z ≫ v))
      G)
    (hfin : ∀ d, IsPointwiseFinal ((toComma q v z d).app _ (adj.counitObject d))) :
    IsInvertibleTransformation adj.counit := by
  have w : 𝟙 Z ≫ z = 𝟙 Z ≫ z := rfl
  let F' : sectionsQCat hq (z ≫ v) ⟶ sectionsQCat hq (𝟙 Z ≫ z ≫ v) :=
    ObjectProperty.homMk (restriction q (𝟙 Z) rfl)
  let G' : sectionsQCat hq (𝟙 Z ≫ z ≫ v) ⟶ sectionsQCat hq (z ≫ v) :=
    ObjectProperty.homMk (restriction q (𝟙 Z) (by simp only [Category.id_comp]))
  have e : 𝟙 Z ≫ 𝟙 Z ≫ z ≫ v = z ≫ v := by simp only [Category.id_comp]
  have hFG : F'.hom ≫ G'.hom = 𝟙 _ :=
    (restriction_comp_eq (rfl : 𝟙 Z ≫ z ≫ v = _) e (Category.id_comp (z ≫ v))
      (Category.id_comp (𝟙 Z))).trans (restriction_id q (z ≫ v))
  have hGF : G'.hom ≫ F'.hom = 𝟙 _ :=
    (restriction_comp_eq e (rfl : 𝟙 Z ≫ z ≫ v = _) (Category.id_comp (𝟙 Z ≫ z ≫ v))
      (Category.id_comp (𝟙 Z))).trans (restriction_id q (𝟙 Z ≫ z ≫ v))
  let adj' : InfinityCat.Adjunction F' G' :=
    { unit := fst _ _
      counit := fst _ _
      ι₀_unit := ι₀_fst _
      ι₁_unit := (ι₁_fst _).trans hFG.symm
      ι₀_counit := (ι₀_fst _).trans hGF.symm
      ι₁_counit := ι₁_fst _
      left_triangle := ⟨fst _ _ ≫ F'.hom, whiskerLeft_fst_assoc _ _ _,
        (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
        whiskerLeft_fst_assoc _ _ _⟩
      right_triangle := ⟨fst _ _ ≫ G'.hom,
        (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
        whiskerLeft_fst_assoc _ _ _, whiskerLeft_fst_assoc _ _ _⟩ }
  have : Quasicategory (sectionsOver q (z ≫ v)) := quasicategory_sectionsOver hq.1 _
  have : Quasicategory (sectionsOver q (𝟙 Z ≫ z ≫ v)) := quasicategory_sectionsOver hq.1 _
  have : Quasicategory (sectionsQCat hq (z ≫ v)).obj := quasicategory_sectionsOver hq.1 _
  have : Quasicategory (sectionsQCat hq (𝟙 Z ≫ z ≫ v)).obj := quasicategory_sectionsOver hq.1 _
  intro d
  let d' := F'.hom.app _ d
  -- the image of the counit and the identity are both final over the restriction of `d`
  let ε : Edge (F'.hom.app _ ((restriction q z rfl).app _ (G.hom.app _ d))) d' :=
    (adj.counitArrow d).map F'.hom
  have hfinε : IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge ε)) := by
    have h := isStronglyFinal_restrictionBaseMap (g := z) w q v (rfl : _ = d') hq hz
      (IsKernelPair.id_of_mono z) (hfin d)
    rw [restrictionBaseMap, restrictionSquare, adj.counitObject_eq_pointOfEdge,
      ← SSet.yonedaEquiv_comp] at h
    refine (congrArg (fun φ => IsStronglyFinal (SSet.yonedaEquiv φ)) ?_).mp h
    exact overObjects.pointOfEdge_mapSquare (adj.counitArrow d) ε rfl
  have hfin' := adj'.isStronglyFinal_counitObject d'
  rw [adj'.counitObject_eq_pointOfEdge] at hfin'
  obtain ⟨f, hf, hfε⟩ := overObjects.exists_isIso_comp_eq hfinε hfin'
  have hε : IsInvertibleEdge ε := by
    have h' : IsIso (HomotopyCategory.homMk (adj'.counitArrow d').toTruncated) := by
      refine (isInvertibleEdge_iff_isIso_class _).1
        (isInvertibleEdge_of_edge_eq (f := Edge.id d') ?_ (isInvertibleEdge_id d'))
      have e₀ := component_fst_comp (𝟙 (sectionsOver q (𝟙 Z ≫ z ≫ v))) d'
      rw [Category.comp_id] at e₀
      exact e₀.symm
    have hf' : IsIso (HomotopyCategory.homMk (f.map F'.hom).toTruncated) :=
      (isInvertibleEdge_iff_isIso_class _).1
        (((isInvertibleEdge_iff_isIso_class f).2 hf).map F'.hom)
    rw [isInvertibleEdge_iff_isIso_class, ← hfε]
    infer_instance
  refine isInvertibleEdge_of_edge_eq ?_ (hε.map G'.hom)
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hFG (op ⦋1⦌)) (adj.counitArrow d).edge)

end InfinityCat.LocalComma
