import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeHomotopy
import Canon.Lemmas.InfinityCat.KanExtension.ConeFamily
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Uniqueness of colimit cones

Two colimit cones over one cone in the base of a coCartesian fibration are naturally equivalent as
soon as their diagrams are naturally equivalent over the base.

## Main results

* `InfinityCat.NerveCone.areNaturallyEquivalent_of_isColimitOver`
-/

universe u

open CategoryTheory Simplicial SSet Opposite
open MonoidalCategory CartesianMonoidalCategory MonoidalClosed

noncomputable section

namespace InfinityCat.NerveCone

/-- A component of the restriction of a homotopy. -/
theorem component_whiskerRight {A B Y : SSet.{u}} (f : A ⟶ B) (G : B ⊗ Δ[1] ⟶ Y) {a : A _⦋0⦌}
    {b : B _⦋0⦌} (h : f.app _ a = b) :
    SSet.yonedaEquiv (lift (const a) (𝟙 Δ[1]) ≫ f ▷ Δ[1] ≫ G) =
      SSet.yonedaEquiv (lift (const b) (𝟙 Δ[1]) ≫ G) := by
  subst h
  rw [lift_whiskerRight_assoc, const_comp]

/-- A homotopy over a constant one is invertible where its component is coCartesian. -/
theorem isInvertibleEdge_of_vertical {A X S : SSet.{u}} {p : X ⟶ S} [Quasicategory S]
    (hp : IsCoCartesianFibration p) {G : A ⊗ Δ[1] ⟶ X} {g : A ⟶ S} (hG : G ≫ p = fst _ _ ≫ g)
    (v : A _⦋0⦌) (h : IsCoCartesianEdge p (SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ G))) :
    X.IsInvertibleEdge (SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ G)) := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hp.1 (Edge.mk' _) h
    ⟨(Edge.InvStruct.invStructId (g.app _ v)).ofEq ?_⟩
  have h' : p.app _ (SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ G)) =
      SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ fst _ _ ≫ g) :=
    congrArg (fun φ ↦ SSet.yonedaEquiv (lift (const v) (𝟙 Δ[1]) ≫ φ)) hG
  refine Eq.trans ?_ h'.symm
  rw [lift_fst_assoc]
  exact ((σ_naturality_apply g 0 v).symm.trans (congrArg (g.app _) (const_app_one _ _).symm))

variable {K D : Type u} [Category.{0} K] [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- **Colimit cones on equivalent diagrams are equivalent.** -/
theorem areNaturallyEquivalent_of_isColimitOver (hp : IsCoCartesianFibration p)
    {c c' : nerve (Join K (Fin 1)) ⟶ X} (hc : IsColimitOver p c) (hc' : IsColimitOver p c')
    (hcp : c' ≫ p = c ≫ p) (η : nerve K ⊗ Δ[1] ⟶ X)
    (h₀ : ι₀ ≫ η = nerveMap (Join.inclLeft K (Fin 1)) ≫ c)
    (h₁ : ι₁ ≫ η = nerveMap (Join.inclLeft K (Fin 1)) ≫ c')
    (hηp : η ≫ p = fst _ _ ≫ nerveMap (Join.inclLeft K (Fin 1)) ≫ c ≫ p)
    (hη : IsInvertibleTransformation η) :
    AreNaturallyEquivalent c c' := by
  have := hp.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  obtain ⟨P, hP, ha, hb⟩ := exists_boundaryOne_family c c' (fst _ _ ≫ c ≫ p) rfl hcp.symm
  have hP₀ : lift (𝟙 _) (const (boundaryVertex 0 0)) ≫ P = c := by
    have e : lift (𝟙 (nerve (Join K (Fin 1)))) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        _ ◁ boundary.ι (1 : Fin 2) = lift (𝟙 _) (const (boundaryVertex 0 0)) := by
      refine (lift_whiskerLeft _ _ _).trans (congrArg (lift (𝟙 _)) ?_)
      exact (const_comp _ _).trans (congrArg const (boundary_ι_app_vertex 0 1 0))
    rw [← e, Category.assoc, ha, lift_fst_assoc, Category.id_comp]
  obtain ⟨G, hG, hGη, hGp⟩ := exists_family_extension (q := p) (k := 0) (c ≫ p) P η
    (hP.trans rfl) hηp (by
      refine curry_injective (boundary.hom_ext fun j ↦ ?_)
      rw [← curry_natural_left, ← curry_natural_left, ← MonoidalCategory.whiskerLeft_comp_assoc,
        boundary.ι_ι, whisker_exchange_assoc]
      fin_cases j
      · refine congrArg curry (Eq.trans (congrArg (_ ≫ ·) hb) ?_)
        exact ((congrArg (· ≫ η) (whiskerLeft_δ_zero_eq _)).trans ((Category.assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) h₁))).symm
      · refine congrArg curry (Eq.trans (congrArg (_ ≫ ·) ha) ?_)
        exact ((congrArg (· ≫ η) (whiskerLeft_δ_one_eq _)).trans ((Category.assoc _ _ _).trans
          (congrArg (fst _ _ ≫ ·) h₀))).symm) ((congrArg (IsColimitOver p) hP₀).mpr hc)
  obtain ⟨hG₀, hG₁⟩ := ends_of_boundaryOne hG ha hb
  have hη' (k : K) : IsCoCartesianEdge p (SSet.yonedaEquiv
      (lift (const (nerveEquiv.symm (Join.left k))) (𝟙 Δ[1]) ≫ G)) := by
    have hk : (nerveMap (Join.inclLeft K (Fin 1))).app (op ⦋0⦌) (nerveEquiv.symm k) =
      nerveEquiv.symm (Join.left k) := ComposableArrows.ext₀ rfl
    have e := isCoCartesianEdge_of_isInvertibleEdge hp.1 _
      ((isInvertibleEdge_iff_edge _).1 (hη (nerveEquiv.symm k)))
    rw [← hGη] at e
    exact (congrArg (IsCoCartesianEdge p) (component_whiskerRight _ G hk)).mp e
  have h := isCoCartesianEdge_component_apex hp (𝟭 (Join K (Fin 1))) G
    ((congrArg (IsColimitOver p) hG₀).mpr hc) ((congrArg (IsColimitOver p) hG₁).mpr hc') hη'
  refine ⟨G, hG₀, hG₁, fun v ↦ (isInvertibleEdge_iff_edge _).2
    (isInvertibleEdge_of_vertical hp hGp v ?_)⟩
  obtain ⟨v, rfl⟩ := nerveEquiv.symm.surjective v
  rcases v with k | i
  · exact hη' k
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact h

end InfinityCat.NerveCone
