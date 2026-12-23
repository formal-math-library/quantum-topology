import Canon.InfinityCat.ModulePair
import Canon.Lemmas.FurtherTheory.ProductTensor.InvertibleEnds
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Filtered.CommaCocone
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.ModuleTensorBar
import Canon.Lemmas.InfinityCat.Monadicity.FamilyCalculus
import Canon.Lemmas.InfinityCat.PrismTetrahedron
import Canon.Lemmas.InfinityCat.SectionPushforward
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Operadic colimits through coCartesian transformations

A cocone that ends at an object over `⟨1⟩` is a coCartesian transformation followed by a cocone of
objects over `⟨1⟩`.  It is an operadic colimit diagram exactly when the latter is a colimit cocone
and stays one after tensoring with any object; so this does not depend on the transformation.

## Main results

* `InfinityCat.exists_coCartesian_prism`
* `InfinityCat.isOperadicColimit_prism_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The faces of the triangle of a prism at a vertex. -/
theorem component_whiskerLeft_δ {K X : SSet.{u}} (σ : K ⊗ Δ[2] ⟶ X) (k : K _⦋0⦌) (i : Fin 3) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ K ◁ stdSimplex.δ i ≫ σ) =
      X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ σ)) := by
  rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]

/-- The sides of a prism at a vertex. -/
theorem component_lift_δ {K X : SSet.{u}} (σ : K ⊗ Δ[2] ⟶ X) (k : K _⦋0⦌) (i : Fin 3) :
    SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ i) ≫ σ) =
      X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ σ)) := by
  rw [← component_whiskerLeft_δ, lift_whiskerLeft_assoc, Category.id_comp]

/-- In a prism whose first side is an invertible transformation the long side is a colimit cocone
exactly when the last one is. -/
theorem isColimitCocone_prism_iff {K E : SSet.{u}} [Quasicategory E] (σ : K ⊗ Δ[2] ⟶ E)
    (hσ : IsInvertibleTransformation (K ◁ stdSimplex.δ 2 ≫ σ)) {y : E _⦋0⦌}
    (hy : ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ σ = SSet.const y) :
    IsColimitCocone (K ◁ stdSimplex.δ 1 ≫ σ) y ↔ IsColimitCocone (K ◁ stdSimplex.δ 0 ≫ σ) y := by
  let H : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ E := (α_ K Δ[1] Δ[1]).hom ≫ K ◁ commaSquareToTriangle ≫ σ
  have h₀ : ι₀ ≫ H = K ◁ stdSimplex.δ 1 ≫ σ := by
    ext n z
    refine congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    change (if stdSimplex.asOrderHom z.2 i = 1 then (2 : Fin 3) else (0 : Fin 2).castSucc) =
      (1 : Fin 3).succAbove (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases t <;> rfl
  have h₁ : ι₁ ≫ H = K ◁ stdSimplex.δ 0 ≫ σ := by
    ext n z
    refine congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    change (if stdSimplex.asOrderHom z.2 i = 1 then (2 : Fin 3) else (1 : Fin 2).castSucc) =
      (0 : Fin 3).succAbove (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases t <;> rfl
  have h₂ : ∀ n (z : K.obj n), σ.app n (z, (SSet.const (stdSimplex.obj₀Equiv.symm 2) :
      K ⟶ Δ[2]).app n z) = (SSet.const y : K ⟶ E).app n z := fun n z =>
    (congrArg (fun w => σ.app n (z, w)) (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hy n) z)
  have hid : SSet.yonedaEquiv (SSet.const y : Δ[1] ⟶ E) = (Edge.id y).edge :=
    const_app_edge y (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  rw [← h₀, ← h₁]
  refine FurtherTheory.isColimitCocone_ends_iff (e := Edge.id y) ?_ (isInvertibleEdge_id y) ?_
  · rintro ⟨x, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases i
    · refine isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv ?_) (hσ x)
      ext n s
      exact congrArg (σ.app n) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i =>
        Fin.succAbove_last_apply _))
    · refine isInvertibleEdge_of_edge_eq (f := Edge.id y) ?_ (isInvertibleEdge_id y)
      refine hid.symm.trans (congrArg SSet.yonedaEquiv ?_)
      ext n s
      exact (h₂ n _).symm
  · refine Eq.trans ?_ (congrArg (snd K Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_eq.2 hid.symm)).symm
    ext n z
    exact h₂ n _

/-- The faces of the map `Δ[3] ⟶ Δ[1]` that separates the first vertex. -/
theorem δ_comp_σ_two_comp_σ_one (i : Fin 4) (hi : i ≠ 0) :
    stdSimplex.{u}.δ i ≫ stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (1 : Fin 2) := by
  refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm).trans ((Functor.map_comp _ _ _).symm.trans
    (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext
      fun j => ?_)))))
  fin_cases i
  · exact absurd rfl hi
  all_goals fin_cases j <;> rfl

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {K : SSet.{u}}

/-- Cocones of objects over `⟨1⟩` lie over `⟨1⟩`. -/
theorem comp_ι_comp (h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})) :
    (h ≫ (underlying q).ι) ≫ q = SSet.const (NFin.pt 1) :=
  (Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (fibre_ι_comp q _)).trans (comp_const _ _))

/-- A prism whose last side lies over `⟨1⟩` lies over the degenerate prism of its long side. -/
theorem prism_comp {σ : K ⊗ Δ[2] ⟶ C} {h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})}
    (hσ : K ◁ stdSimplex.δ 0 ≫ σ = h ≫ (underlying q).ι) :
    σ ≫ q = K ◁ stdSimplex.σ 1 ≫ (K ◁ stdSimplex.δ 1 ≫ σ) ≫ q := by
  have h₀ : K ◁ stdSimplex.δ 0 ≫ σ ≫ q = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hσ).trans (comp_ι_comp h))
  have h₁ : ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ σ ≫ q = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ ≫ q) (ι₁_whiskerLeft_δ_zero K)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) h₀).trans (comp_const _ _))))
  refine Eq.trans ?_ (congrArg (K ◁ stdSimplex.σ 1 ≫ ·) (Category.assoc _ _ _).symm)
  refine Monadicity.nerve_prism_hom_ext (D := FinPtd.{u}) ?_ ?_
  · exact (whiskerLeft_δ_two_comp_eq (D := FinPtd.{u}) _ h₀).trans (whiskerLeft_δ_two_σ_one _).symm
  · exact h₀.trans ((whiskerLeft_δ_zero_σ_one _).trans
      ((congrArg (fst K Δ[1] ≫ ·) h₁).trans (comp_const _ _))).symm

variable [IsSymmetricMonoidal q]

/-- **CoCartesian transformations are unique.**  If a cocone is in two ways a coCartesian
transformation followed by a cocone of objects over `⟨1⟩`, an invertible transformation joins the
latter. -/
theorem exists_prism_of_prisms {σ σ' : K ⊗ Δ[2] ⟶ C}
    {h h' : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})}
    (hσ : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ)))
    (hσ' : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ')))
    (hσ₀ : K ◁ stdSimplex.δ 0 ≫ σ = h ≫ (underlying q).ι)
    (hσ₀' : K ◁ stdSimplex.δ 0 ≫ σ' = h' ≫ (underlying q).ι)
    (hσ₁ : K ◁ stdSimplex.δ 1 ≫ σ' = K ◁ stdSimplex.δ 1 ≫ σ) :
    ∃ t : K ⊗ Δ[2] ⟶ (underlying q : SSet.{u}), K ◁ stdSimplex.δ 0 ≫ t = h' ∧
      K ◁ stdSimplex.δ 1 ≫ t = h ∧ IsInvertibleTransformation (K ◁ stdSimplex.δ 2 ≫ t) := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  let u : K ⊗ Δ[1] ⟶ NFin.{u} := (K ◁ stdSimplex.δ 1 ≫ σ) ≫ q
  have hu : σ ≫ q = K ◁ stdSimplex.σ 1 ≫ u := prism_comp hσ₀
  have hu' : σ' ≫ q = K ◁ stdSimplex.σ 1 ≫ u :=
    (prism_comp hσ₀').trans (congrArg (fun F => K ◁ stdSimplex.σ 1 ≫ F ≫ q) hσ₁)
  have first : ∀ {σ : K ⊗ Δ[2] ⟶ C}, σ ≫ q = K ◁ stdSimplex.σ 1 ≫ u →
      (K ◁ stdSimplex.δ 2 ≫ σ) ≫ q = u := fun h =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (whiskerLeft_δ_two_σ_one u))
  have start : ∀ σ : K ⊗ Δ[2] ⟶ C,
      ι₀ ≫ K ◁ stdSimplex.δ 2 ≫ σ = ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ σ := fun σ =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_two _)).trans
      (Category.assoc _ _ _))
  -- the comparison of the two coCartesian transformations
  obtain ⟨ρ, hρ₂, hρ₁, hρq⟩ := exists_prism_of_coCartesian hq.1 (K ◁ stdSimplex.δ 2 ≫ σ)
    (K ◁ stdSimplex.δ 2 ≫ σ')
    ((start σ).trans ((congrArg (ι₀ ≫ ·) hσ₁).symm.trans (start σ').symm))
    (fun k => (congrArg (IsCoCartesianEdge q) ((component_whiskerLeft_δ σ k 2).trans
      (component_lift_δ σ k 2).symm)).mpr (hσ k))
    (K ◁ stdSimplex.σ 1 ≫ u) ((whiskerLeft_δ_two_σ_one u).trans (first hu).symm)
    ((whiskerLeft_δ_one_σ_one u).trans (first hu').symm)
  -- it compares the two cocones
  have face : ∀ i : Fin 4, i ≠ 0 →
      K ◁ stdSimplex.δ i ≫ K ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ u =
        K ◁ stdSimplex.σ 1 ≫ u := fun i hi =>
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ u) ((whiskerLeft_comp _ _ _).symm.trans
      (congrArg (K ◁ ·) (δ_comp_σ_two_comp_σ_one i hi))))
  obtain ⟨τ, hτ₀, hτ₁, hτ₂, -⟩ := exists_face_zero_over σ' σ ρ
    (K ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ u) hq.1
    (fun k => (congrArg (IsCoCartesianEdge q) ((congrArg (fun φ => SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hρ₂).trans ((component_whiskerLeft_δ σ k 2).trans
        (component_lift_δ σ k 2).symm))).mpr (hσ k))
    hρ₂.symm hρ₁.symm hσ₁ ((face 1 (by decide)).trans hu'.symm)
    ((face 2 (by decide)).trans hu.symm) ((face 3 (by decide)).trans hρq.symm)
  have hτ : τ ≫ q = SSet.const (NFin.pt 1) := by
    refine Monadicity.nerve_prism_hom_ext (D := FinPtd.{u}) ?_ ?_
    · refine Eq.trans ?_ ((comp_ι_comp h).trans (comp_const (K ◁ stdSimplex.δ 2) _).symm)
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hτ₂).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hρq.trans hu.symm)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ q) hσ₀)
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) (hτ₀.trans hσ₀')).trans
        ((comp_ι_comp h').trans (comp_const _ _).symm))
  obtain ⟨t, ht⟩ : ∃ t : K ⊗ Δ[2] ⟶ (underlying q : SSet.{u}), t ≫ (underlying q).ι = τ :=
    ⟨_, Subcomplex.lift_ι _ (range_le_fibre q _ _ hτ)⟩
  have side : ∀ (i : Fin 3) {f : K ⊗ Δ[1] ⟶ C}, K ◁ stdSimplex.δ i ≫ τ = f →
      (K ◁ stdSimplex.δ i ≫ t) ≫ (underlying q).ι = f := fun i f hf =>
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ht).trans hf)
  refine ⟨t, (cancel_mono (underlying q).ι).1 (side 0 (hτ₀.trans hσ₀')),
    (cancel_mono (underlying q).ι).1 (side 1 (hτ₁.trans hσ₀)), fun k => ?_⟩
  have hk : ∀ (i : Fin 3) {σ : K ⊗ Δ[2] ⟶ C}, K ◁ stdSimplex.δ i ≫ ρ = K ◁ stdSimplex.δ 2 ≫ σ →
      SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ) =
        C.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ ρ)) := fun i σ h =>
    (component_lift_δ σ k 2).trans ((component_whiskerLeft_δ σ k 2).symm.trans
      ((congrArg (fun φ => SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) h).symm.trans
        (component_whiskerLeft_δ ρ k i)))
  refine Straightening.isInvertibleEdge_fibre hq _ ((congrArg (IsCoCartesianEdge q) ?_).mpr
    (IsCoCartesianEdge.second_of_triangle hq.1 (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ ρ))
      ((congrArg (IsCoCartesianEdge q) (hk 2 hρ₂)).mp (hσ k))
      ((congrArg (IsCoCartesianEdge q) (hk 1 hρ₁)).mp (hσ' k))))
  refine (SSet.yonedaEquiv_comp (lift (SSet.const k) (𝟙 _) ≫ K ◁ stdSimplex.δ 2 ≫ t)
    (underlying q).ι).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
      (component_whiskerLeft_δ ρ k 0))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (side 2 hτ₂))

/-- **Operadic colimits through coCartesian transformations.**  A coCartesian transformation
followed by a cocone of objects over `⟨1⟩` is an operadic colimit diagram exactly when this cocone
is a colimit cocone and stays one after tensoring with any object. -/
theorem isOperadicColimit_prism_iff {σ : K ⊗ Δ[2] ⟶ C}
    {h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})}
    (hσ : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ)))
    (hσ₀ : K ◁ stdSimplex.δ 0 ≫ σ = h ≫ (underlying q).ι) (y : (underlying q : SSet.{u}) _⦋0⦌) :
    IsOperadicColimit (ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ σ) (K ◁ stdSimplex.δ 1 ≫ σ) y ↔
      IsColimitCocone h y ∧
        ∀ (V : (underlying q : SSet.{u}) _⦋0⦌) (T : (underlying q : SSet.{u}) ⟶ underlying q),
          IsCompatibleWithColimitsOfShape.IsTensorFunctor q (NFin.rho 2) (NFin.fold 2) 1
            (fun _ => V) T → IsColimitCocone (h ≫ T) (T.app _ y) := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  refine ⟨?_, fun hc => ⟨rfl, σ, h, rfl, hσ, hσ₀, hc.1, hc.2⟩⟩
  rintro ⟨-, σ', h', hσ₁', hσ', hσ₀', hc, hT⟩
  obtain ⟨t, rfl, rfl, ht⟩ := exists_prism_of_prisms hσ hσ' hσ₀ hσ₀' hσ₁'
  refine ⟨(isColimitCocone_prism_iff t ht hc.1).2 hc, fun V T hVT => ?_⟩
  have h₀ := hT V T hVT
  rw [Category.assoc] at h₀ ⊢
  exact (isColimitCocone_prism_iff (t ≫ T) ((congrArg IsInvertibleTransformation
    (Category.assoc _ _ _)).mp (ht.image T)) h₀.1).2 h₀

/-- A cocone that ends at an object over `⟨1⟩` is a coCartesian transformation followed by a cocone
of objects over `⟨1⟩`. -/
theorem exists_coCartesian_prism (F : K ⊗ Δ[1] ⟶ C) {y : (underlying q : SSet.{u}) _⦋0⦌}
    (hy : ι₁ ≫ F = SSet.const y.1) :
    ∃ (σ : K ⊗ Δ[2] ⟶ C) (h : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u})),
      K ◁ stdSimplex.δ 1 ≫ σ = F ∧ (∀ k : K _⦋0⦌, IsCoCartesianEdge q
        (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ σ))) ∧
      K ◁ stdSimplex.δ 0 ≫ σ = h ≫ (underlying q).ι ∧ ι₁ ≫ h = SSet.const y := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨G, hGq, hG₀, hG⟩ := hq.exists_coCartesian_homotopy (ι₀ ≫ F) (F ≫ q)
    (Category.assoc _ _ _).symm
  obtain ⟨σ, hσ₂, hσ₁, hσq⟩ := exists_prism_of_coCartesian hq.1 G F hG₀ hG
    (K ◁ stdSimplex.σ 1 ≫ F ≫ q) ((whiskerLeft_δ_two_σ_one _).trans hGq.symm)
    (whiskerLeft_δ_one_σ_one _)
  have hFq : ι₁ ≫ F ≫ q = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) hy).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 y.2))))
  have hσ₀ : (K ◁ stdSimplex.δ 0 ≫ σ) ≫ q = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hσq).trans ((whiskerLeft_δ_zero_σ_one _).trans
      ((congrArg (fst _ _ ≫ ·) hFq).trans (comp_const _ _))))
  have hh := Subcomplex.lift_ι (K ◁ stdSimplex.δ 0 ≫ σ) (range_le_fibre q _ _ hσ₀)
  refine ⟨σ, _, hσ₁, fun k => (congrArg (IsCoCartesianEdge q) ((component_lift_δ σ k 2).trans
    ((component_whiskerLeft_δ σ k 2).symm.trans (congrArg (fun φ => SSet.yonedaEquiv
      (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ)) hσ₂)))).mpr (hG k), hh.symm,
    (cancel_mono (underlying q).ι).1 ?_⟩
  refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hh).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₁_whiskerLeft_δ_zero _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hσ₁).trans ?_)))
  exact hy.trans (SSet.const_comp y (underlying q).ι).symm

end InfinityCat
