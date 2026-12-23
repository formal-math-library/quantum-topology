import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.CobordismGeneral.Localisation.MappingSpaceHom
import Canon.Lemmas.InfinityCat.SmallModelMappingSpaces

/-!
# The homotopy category of a locally small infinity-category

A quasicategory with small fillers has small sets of morphisms in its homotopy category: every
edge is homotopic relative to its ends to one of a small set.

See more: Lurie, *Higher topos theory*, Proposition 5.4.1.7.

## Main results

* `InfinityCat.locallySmall_hoFunctor`: the statement.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} [Quasicategory C]

/-- The morphisms between two objects form a small type if there are small fillers. -/
theorem HasSmallFillers.small_hom (hC : HasSmallFillers.{w} C) (a b : C _⦋0⦌) :
    Small.{w} (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) a ⟶
      Truncated.HomotopyCategory.mk b) := by
  by_cases hne : Nonempty (Edge a b)
  swap
  · have : IsEmpty (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C) a ⟶
        Truncated.HomotopyCategory.mk b) :=
      ⟨fun f => hne ⟨(TwoCells.exists_homMk_eq f).choose⟩⟩
    infer_instance
  obtain ⟨e₀⟩ := hne
  let A : (Δ[1] : SSet.{u}).Subcomplex := ∂Δ[1]
  obtain ⟨R, hR, hRA, hcov⟩ := hC 0 (A.ι ≫ (SSet.yonedaEquiv.symm e₀.edge))
  let v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌ := fun i => stdSimplex.obj₀Equiv.symm i
  have hvA : ∀ i, v i ∈ A.obj (op ⦋0⦌) := fun i => by simp [A, boundary_obj_eq_univ]
  let R' : Set (Δ[1] ⟶ C) := fun r => r ∈ R ∧ r.app _ (v 0) = a ∧ r.app _ (v 1) = b
  have : Small.{w} R' := small_subset fun r hr => hr.1
  let edge : R' → Edge a b := fun r =>
    let E := SSet.Edge.mk' (SSet.yonedaEquiv r.1)
    have hE : SSet.yonedaEquiv.symm E.edge = r.1 := Equiv.symm_apply_apply _ _
    E.ofEq
      ((SSet.Edge.yonedaEquiv_symm_app_zero E).symm.trans
        ((congrArg (fun φ : Δ[1] ⟶ C => φ.app _ (v 0)) hE).trans r.2.2.1))
      ((SSet.Edge.yonedaEquiv_symm_app_one E).symm.trans
        ((congrArg (fun φ : Δ[1] ⟶ C => φ.app _ (v 1)) hE).trans r.2.2.2))
  refine small_of_surjective (f := fun r => Truncated.HomotopyCategory.homMk (edge r).toTruncated)
    fun f => ?_
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq f
  have he : ∀ i, (SSet.yonedaEquiv.symm e.edge).app _ (v i) =
      (SSet.yonedaEquiv.symm e₀.edge).app _ (v i) := fun i => by
    fin_cases i
    · exact (SSet.Edge.yonedaEquiv_symm_app_zero e).trans
        (SSet.Edge.yonedaEquiv_symm_app_zero e₀).symm
    · exact (SSet.Edge.yonedaEquiv_symm_app_one e).trans
        (SSet.Edge.yonedaEquiv_symm_app_one e₀).symm
  have heA : A.ι ≫ (SSet.yonedaEquiv.symm e.edge) = A.ι ≫ (SSet.yonedaEquiv.symm e₀.edge) := by
    refine boundary.hom_ext fun i => ?_
    fin_cases i
    all_goals
      refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
      obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective
        (A.ι.app _ (SSet.yonedaEquiv (boundary.ι _)))
      exact (congrArg ((SSet.yonedaEquiv.symm e.edge).app _) hj.symm).trans ((he j).trans
        (congrArg ((SSet.yonedaEquiv.symm e₀.edge).app _) hj))
  obtain ⟨r, hr, H, H₀, H₁, HA⟩ := hcov (SSet.yonedaEquiv.symm e.edge) heA
  have hends : ∀ i, lift (SSet.const (v i)) (𝟙 Δ[1]) ≫ H =
      SSet.const ((SSet.yonedaEquiv.symm e.edge).app _ (v i)) := by
    intro i
    let z : (A : SSet.{u}) _⦋0⦌ := ⟨v i, hvA i⟩
    have hz : SSet.const z ≫ A.ι = (SSet.const (v i) : Δ[1] ⟶ _) := SSet.const_comp _ _
    have h := congrArg (fun φ => lift (SSet.const z) (𝟙 Δ[1]) ≫ φ) HA
    refine Eq.trans ?_ (h.trans ?_)
    · exact ((lift_whiskerRight_assoc _ _ _ _).trans (congrArg (lift · _ ≫ H) hz)).symm
    · exact (lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) hz).trans (SSet.const_comp _ _)))
  have hr' : ∀ i, r.app _ (v i) = (SSet.yonedaEquiv.symm e.edge).app _ (v i) := fun i => by
    rw [← H₁]
    refine Eq.trans ?_ ((congrArg (fun φ : Δ[1] ⟶ C => φ.app (op ⦋0⦌) (v 1)) (hends i)).trans
      (SSet.const_app_vertex _ _))
    rfl
  refine ⟨⟨r, hr, (hr' 0).trans (SSet.Edge.yonedaEquiv_symm_app_zero e),
    (hr' 1).trans (SSet.Edge.yonedaEquiv_symm_app_one e)⟩, ?_⟩
  refine (CobordismGeneral.Localisation.homMk_eq_of_square H e _ ?_ ?_ ?_ ?_).symm
  · exact (congrArg SSet.yonedaEquiv H₀).trans (Equiv.apply_symm_apply _ _)
  · exact congrArg SSet.yonedaEquiv H₁
  · exact (hends 0).trans (congrArg SSet.const (SSet.Edge.yonedaEquiv_symm_app_zero e))
  · exact (hends 1).trans (congrArg SSet.const (SSet.Edge.yonedaEquiv_symm_app_one e))

/-- The homotopy category of a quasicategory with small mapping spaces is locally small. -/
theorem locallySmall_hoFunctor
    (h : ∀ a b : C _⦋0⦌, ∃ (Y : SSet.{u}) (_ : ∀ n, Small.{w} (Y.obj n))
      (f : Y ⟶ homSpace C a b), SSet.IsWeakEquivalence f) :
    LocallySmall.{w} (hoFunctor.obj C) := by
  refine ⟨fun X Y => ?_⟩
  obtain ⟨a, rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  obtain ⟨b, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
  exact (hasSmallFillers_of_locallySmall h).small_hom a b

end InfinityCat
