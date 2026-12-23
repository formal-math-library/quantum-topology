import Canon.Lemmas.InfinityCat.CoCartesianComposition
import Canon.Lemmas.InfinityCat.OperadicColimitPrism
import Canon.Lemmas.FurtherNotions.GluedExcision.Comparison

/-!
# Operadic colimits are unique

Every cocone over the same maps of pointed sets as an operadic colimit diagram is this diagram
followed by an edge, and it is an operadic colimit diagram exactly when the edge is invertible.  A
coCartesian transformation over identities may be put before an operadic colimit diagram.

## Main results

* `InfinityCat.isOperadicColimit_precomp_iff`
* `InfinityCat.isOperadicColimit_postcomp_iff`
* `InfinityCat.IsOperadicColimit.exists_postcomp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The faces of the map `Δ[3] ⟶ Δ[2]` that collapses the first two vertices. -/
theorem δ_succ_comp_σ_zero (i : Fin 3) (hi : i ≠ 0) :
    stdSimplex.{u}.δ i.succ ≫ stdSimplex.σ (0 : Fin 3) =
      stdSimplex.σ (0 : Fin 2) ≫ stdSimplex.δ i :=
  (Functor.map_comp _ _ _).symm.trans ((congrArg SSet.stdSimplex.{u}.map
    (SimplexCategory.δ_comp_σ_of_gt (i := i) (j := (0 : Fin 2)) (Fin.pos_of_ne_zero hi))).trans
      (Functor.map_comp _ _ _))

section

variable {K X : SSet.{u}}

/-- The degenerate side of a prism that collapses its first two vertices. -/
theorem whiskerLeft_δ_two_σ_zero (f : K ⊗ Δ[1] ⟶ X) :
    K ◁ stdSimplex.δ 2 ≫ K ◁ stdSimplex.σ 0 ≫ f = fst K Δ[1] ≫ ι₀ ≫ f := by
  have h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ.{u} (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
    exact congrArg SSet.stdSimplex.{u}.map
      (SimplexCategory.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide))
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc,
    whiskerLeft_δ_eq_fst_ι 1 0 (by decide), Category.assoc, whiskerLeft_fst_assoc]
  rfl

/-- The sides of a prism that collapses its first two vertices are the homotopy. -/
theorem whiskerLeft_δ_zero_σ_zero (f : K ⊗ Δ[1] ⟶ X) :
    K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ 0 ≫ f = f := by
  have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 2))))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [← whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The sides of a prism that collapses its first two vertices are the homotopy. -/
theorem whiskerLeft_δ_one_σ_zero (f : K ⊗ Δ[1] ⟶ X) :
    K ◁ stdSimplex.δ 1 ≫ K ◁ stdSimplex.σ 0 ≫ f = f := by
  have h : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin 2))))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [← whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Two prisms with one side in common have one component there. -/
theorem component_side_eq {σ τ : K ⊗ Δ[2] ⟶ X} {i j : Fin 3}
    (h : K ◁ stdSimplex.δ i ≫ σ = K ◁ stdSimplex.δ j ≫ τ) (k : K _⦋0⦌) :
    X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ σ)) =
      X.δ j (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ τ)) :=
  (component_whiskerLeft_δ σ k i).symm.trans ((congrArg (fun φ => SSet.yonedaEquiv
    (lift (SSet.const k) (𝟙 _) ≫ φ)) h).trans (component_whiskerLeft_δ τ k j))

/-- The prism over the map `Δ[3] ⟶ Δ[1]` that separates the first vertex, on its faces. -/
theorem whiskerLeft_δ_comp_σ_two_comp_σ_one (f : K ⊗ Δ[1] ⟶ X) (i : Fin 4) (hi : i ≠ 0) :
    K ◁ stdSimplex.δ i ≫ K ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ f =
      K ◁ stdSimplex.σ 1 ≫ f :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) ((whiskerLeft_comp _ _ _).symm.trans
    (congrArg (K ◁ ·) (δ_comp_σ_two_comp_σ_one i hi))))

/-- The prism over the map `Δ[3] ⟶ Δ[1]` that separates the first vertex, on the last face. -/
theorem whiskerLeft_δ_zero_comp_σ_two_comp_σ_one {f : K ⊗ Δ[1] ⟶ X} {x : X _⦋0⦌}
    (h : ι₁ ≫ f = SSet.const x) :
    K ◁ stdSimplex.δ 0 ≫ K ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ f =
      SSet.const x := by
  ext n z
  refine Eq.trans (b := f.app n ((ι₁ : K ⟶ _).app n z.1)) (congrArg (f.app n)
    (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_)))
    (ConcreteCategory.congr_hom (NatTrans.congr_app h n) z.1)
  change Fin.predAbove 1 (Fin.predAbove 2 (Fin.succAbove 0 (stdSimplex.asOrderHom z.2 i))) =
    (1 : Fin 2)
  generalize stdSimplex.asOrderHom z.2 i = t
  fin_cases t <;> rfl

end

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q] {K : SSet.{u}}

/-- **CoCartesian transformations before operadic colimits.**  A coCartesian transformation over
identities followed by a cocone is an operadic colimit diagram exactly when the cocone is one. -/
theorem isOperadicColimit_precomp_iff (T : K ⊗ Δ[2] ⟶ C) {y : (underlying q : SSet.{u}) _⦋0⦌}
    (hT : ∀ k : K _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (SSet.const k) (stdSimplex.δ 2) ≫ T)))
    (hTq : T ≫ q = K ◁ stdSimplex.σ 0 ≫ (K ◁ stdSimplex.δ 0 ≫ T) ≫ q)
    (hy : ι₁ ≫ K ◁ stdSimplex.δ 0 ≫ T = SSet.const y.1) :
    IsOperadicColimit (ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ T) (K ◁ stdSimplex.δ 1 ≫ T) y ↔
      IsOperadicColimit (ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ T) (K ◁ stdSimplex.δ 0 ≫ T) y := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  obtain ⟨σ, h, hσ₁, hσ, hσ₀, hh⟩ := exists_coCartesian_prism (K ◁ stdSimplex.δ 0 ≫ T) hy
  let w : K ⊗ Δ[1] ⟶ C := K ◁ stdSimplex.δ 2 ≫ σ
  have hw : ι₀ ≫ w = ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ T :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_two _)).trans
      ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hσ₁)))
  obtain ⟨t, ht₂, ht₀, htq⟩ := Monadicity.exists_family_triangle (p := q)
    (K ◁ stdSimplex.δ 2 ≫ T) w
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) (ι₀_whiskerLeft_δ_zero _)).symm.trans
      ((Category.assoc _ _ _).trans hw.symm)))
    (K ◁ stdSimplex.σ 0 ≫ w ≫ q)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hTq).trans ((whiskerLeft_δ_two_σ_zero _).trans
      ((congrArg (fun φ => fst _ _ ≫ φ) ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q) hw.symm).trans (Category.assoc _ _ _)))).trans
          (whiskerLeft_δ_two_σ_zero _).symm))))
    (whiskerLeft_δ_zero_σ_zero _).symm
  have face : ∀ i : Fin 3, i ≠ 0 → K ◁ stdSimplex.δ i.succ ≫ K ◁ stdSimplex.σ (0 : Fin 3) ≫ σ ≫ q =
      K ◁ stdSimplex.σ (0 : Fin 2) ≫ (K ◁ stdSimplex.δ i ≫ σ) ≫ q := fun i hi => by
    rw [← whiskerLeft_comp_assoc, δ_succ_comp_σ_zero i hi, whiskerLeft_comp_assoc, Category.assoc]
  have face₀ : K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ (0 : Fin 3) ≫ σ ≫ q = σ ≫ q := by
    have e : stdSimplex.{u}.δ (0 : Fin 4) ≫ stdSimplex.σ (0 : Fin 3) = 𝟙 Δ[2] :=
      ((Functor.map_comp _ _ _).symm.trans (congrArg SSet.stdSimplex.{u}.map
        (SimplexCategory.δ_comp_σ_self (i := (0 : Fin 3))))).trans
          (CategoryTheory.Functor.map_id _ _)
    rw [← whiskerLeft_comp_assoc, e, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  obtain ⟨τ, hτ₀, hτ₁, hτ₂, -⟩ := exists_face_one_over σ T t
    (K ◁ stdSimplex.σ (0 : Fin 3) ≫ σ ≫ q) ht₀.symm hσ₁ ht₂.symm face₀
    ((face 1 (by decide)).trans ((congrArg (fun F => _ ≫ F ≫ q) hσ₁).trans hTq.symm))
    ((face 2 (by decide)).trans htq.symm)
  have key := isOperadicColimit_prism_iff (σ := τ) (h := h) (fun k => ?_) (hτ₀.trans hσ₀) y
  · rw [hτ₁] at key
    rw [← hσ₁]
    exact key.trans (isOperadicColimit_prism_iff hσ hσ₀ y).symm
  · refine (congrArg (IsCoCartesianEdge q) ((component_lift_δ τ k 2).trans
      (component_side_eq hτ₂ k))).mpr (IsCoCartesianEdge.comp_triangle (D := FinPtd.{u}) hq.1 _
        ((congrArg (IsCoCartesianEdge q) ((component_lift_δ T k 2).trans
          (component_side_eq ht₂ k).symm)).mp (hT k))
        ((congrArg (IsCoCartesianEdge q) ((component_lift_δ σ k 2).trans
          (component_side_eq ht₀ k).symm)).mp (hσ k)))

/-- **Edges after operadic colimits.**  An operadic colimit diagram followed by an edge is one
exactly when the edge is invertible. -/
theorem isOperadicColimit_postcomp_iff {T : K ⊗ Δ[2] ⟶ C} {p : K ⟶ C}
    {y y' : (underlying q : SSet.{u}) _⦋0⦌} (v : Edge y y')
    (h : IsOperadicColimit p (K ◁ stdSimplex.δ 2 ≫ T) y)
    (hv : K ◁ stdSimplex.δ 0 ≫ T = constEdge K v ≫ (underlying q).ι) :
    IsOperadicColimit (ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ T) (K ◁ stdSimplex.δ 1 ≫ T) y' ↔
      IsInvertibleEdge v := by
  have : InnerFibration q := (IsSymmetricMonoidal.isCoCartesianFibration (p := q)).1
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨rfl, σ, c, hσ₁, hσ, hσ₀, hc, hcT⟩ := h
  -- the colimit cocone followed by the edge
  obtain ⟨t', ht₂', ht₀', htq⟩ := Monadicity.exists_family_triangle (p := q)
    (c ≫ (underlying q).ι) (constEdge K v ≫ (underlying q).ι)
    (congrArg (· ≫ (underlying q).ι) (hc.1.trans (ι₀_constEdge v).symm)) (SSet.const (NFin.pt 1))
    ((comp_ι_comp c).trans (comp_const _ _).symm) ((comp_ι_comp _).trans (comp_const _ _).symm)
  obtain ⟨t, rfl⟩ : ∃ t : K ⊗ Δ[2] ⟶ (underlying q : SSet.{u}), t ≫ (underlying q).ι = t' :=
    ⟨_, Subcomplex.lift_ι _ (range_le_fibre q _ _ htq)⟩
  have ht₂ : K ◁ stdSimplex.δ 2 ≫ t = c := (cancel_mono (underlying q).ι).1
    ((Category.assoc _ _ _).trans ht₂')
  have ht₀ : K ◁ stdSimplex.δ 0 ≫ t = constEdge K v := (cancel_mono (underlying q).ι).1
    ((Category.assoc _ _ _).trans ht₀')
  have h₀ : ι₀ ≫ K ◁ stdSimplex.δ 1 ≫ t = ι₀ ≫ c :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) (ι₀_whiskerLeft_δ_two _)).symm.trans
      ((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) ht₂)))
  have h₁ : ι₁ ≫ K ◁ stdSimplex.δ 1 ≫ t = SSet.const y' :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) (ι₁_whiskerLeft_δ_zero _)).symm.trans
      ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) ht₀).trans (ι₁_constEdge v))))
  -- the diagram is a coCartesian transformation followed by it
  let u : K ⊗ Δ[1] ⟶ NFin.{u} := (K ◁ stdSimplex.δ 1 ≫ T) ≫ q
  have hT : T ≫ q = K ◁ stdSimplex.σ 1 ≫ u := prism_comp hv
  have hσq : σ ≫ q = K ◁ stdSimplex.σ 1 ≫ u := by
    refine (prism_comp hσ₀).trans (congrArg (K ◁ stdSimplex.σ 1 ≫ ·) ?_)
    rw [hσ₁, Category.assoc, hT, whiskerLeft_δ_two_σ_one]
  have hu : ι₁ ≫ u = SSet.const (NFin.pt 1) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T) (ι₁_whiskerLeft_δ_zero _)).symm.trans ((Category.assoc _ _ _).trans
        (congrArg (ι₁ ≫ ·) hv))))).trans ((Category.assoc _ _ _).trans ?_))
    exact (congrArg (ι₁ ≫ ·) (comp_ι_comp _)).trans (comp_const _ _)
  obtain ⟨τ, hτ₀, hτ₁, hτ₂, -⟩ := exists_face_two_over (t ≫ (underlying q).ι) T σ
    (K ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ u)
    hσ₁.symm (ht₂'.trans hσ₀.symm) (ht₀'.trans hv.symm)
    ((whiskerLeft_δ_zero_comp_σ_two_comp_σ_one hu).trans htq.symm)
    ((whiskerLeft_δ_comp_σ_two_comp_σ_one u 1 (by decide)).trans hT.symm)
    ((whiskerLeft_δ_comp_σ_two_comp_σ_one u 3 (by decide)).trans hσq.symm)
  have key := isOperadicColimit_prism_iff (σ := τ) (h := K ◁ stdSimplex.δ 1 ≫ t) (fun k =>
    (congrArg (IsCoCartesianEdge q) ((component_lift_δ τ k 2).trans ((component_side_eq hτ₂ k).trans
      (component_lift_δ σ k 2).symm))).mpr (hσ k)) (hτ₀.trans (Category.assoc _ _ _).symm) y'
  rw [hτ₁] at key
  have hcv := FurtherNotions.GluedExcision.isColimitCocone_iff_isInvertibleEdge hc h₀ h₁
    ⟨t, ht₂, ht₀, rfl⟩
  refine key.trans ⟨fun h => hcv.1 h.1, fun h => ⟨hcv.2 h, fun V R hR => ?_⟩⟩
  refine (FurtherNotions.GluedExcision.isColimitCocone_iff_isInvertibleEdge (hcT V R hR)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) h₀).trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) h₁).trans (SSet.const_comp _ _)))
    ⟨t ≫ R, ?_, ?_, rfl⟩).2 (h.map R)
  · rw [← Category.assoc, ht₂]
  · rw [← Category.assoc, ht₀]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (yonedaEquiv_symm_comp _ _))

/-- **Cocones out of operadic colimits.**  A cocone over the same maps of pointed sets as an
operadic colimit diagram is this diagram followed by an edge. -/
theorem IsOperadicColimit.exists_postcomp {p : K ⟶ C} {F F' : K ⊗ Δ[1] ⟶ C}
    {y y' : (underlying q : SSet.{u}) _⦋0⦌} (h : IsOperadicColimit p F y) (h₀ : ι₀ ≫ F' = p)
    (h₁ : ι₁ ≫ F' = SSet.const y'.1) (hF : F' ≫ q = F ≫ q) :
    ∃ (v : Edge y y') (T : K ⊗ Δ[2] ⟶ C), K ◁ stdSimplex.δ 2 ≫ T = F ∧
      K ◁ stdSimplex.δ 1 ≫ T = F' ∧
        K ◁ stdSimplex.δ 0 ≫ T = constEdge K v ≫ (underlying q).ι := by
  have hq : IsCoCartesianFibration q := IsSymmetricMonoidal.isCoCartesianFibration
  have := hq.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨hp, σ, c, rfl, hσ, hσ₀, hc, -⟩ := h
  let u : K ⊗ Δ[1] ⟶ NFin.{u} := F' ≫ q
  have hσq : σ ≫ q = K ◁ stdSimplex.σ 1 ≫ u :=
    (prism_comp hσ₀).trans (congrArg (K ◁ stdSimplex.σ 1 ≫ ·) hF.symm)
  have hu : ι₁ ≫ u = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) h₁).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const ((vertex_mem_fibre_iff _ _ _).1 y'.2))))
  -- the cocone through the coCartesian transformation of the diagram
  obtain ⟨σ', hσ₂', hσ₁', hσq'⟩ := exists_prism_of_coCartesian hq.1 (K ◁ stdSimplex.δ 2 ≫ σ) F'
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_two _)).trans
      ((Category.assoc _ _ _).trans (hp.trans h₀.symm))))
    (fun k => (congrArg (IsCoCartesianEdge q) ((component_whiskerLeft_δ σ k 2).trans
      (component_lift_δ σ k 2).symm)).mpr (hσ k))
    (K ◁ stdSimplex.σ 1 ≫ u) (by rw [Category.assoc, hσq]) (whiskerLeft_δ_one_σ_one u)
  have hσ₀' : (K ◁ stdSimplex.δ 0 ≫ σ') ≫ q = SSet.const (NFin.pt 1) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hσq').trans ((whiskerLeft_δ_zero_σ_one _).trans
      ((congrArg (fst _ _ ≫ ·) hu).trans (comp_const _ _))))
  obtain ⟨c', hc'⟩ : ∃ c' : K ⊗ Δ[1] ⟶ (underlying q : SSet.{u}),
      c' ≫ (underlying q).ι = K ◁ stdSimplex.δ 0 ≫ σ' :=
    ⟨_, Subcomplex.lift_ι _ (range_le_fibre q _ _ hσ₀')⟩
  have start : ∀ σ : K ⊗ Δ[2] ⟶ C,
      ι₀ ≫ K ◁ stdSimplex.δ 0 ≫ σ = ι₁ ≫ K ◁ stdSimplex.δ 2 ≫ σ := fun σ =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ σ) (ι₀_whiskerLeft_δ_zero _)).trans
      (Category.assoc _ _ _))
  have hc₀ : ι₀ ≫ c' = ι₀ ≫ c := (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans
    ((congrArg (ι₀ ≫ ·) hc').trans ((start σ').trans ((congrArg (ι₁ ≫ ·) hσ₂').trans
      ((start σ).symm.trans ((congrArg (ι₀ ≫ ·) hσ₀).trans (Category.assoc _ _ _).symm))))))
  have hc₁ : ι₁ ≫ c' = SSet.const y' := (cancel_mono (underlying q).ι).1
    ((Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hc').trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ σ') (ι₁_whiskerLeft_δ_zero _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (ι₁ ≫ ·) hσ₁').trans (h₁.trans
          (SSet.const_comp y' (underlying q).ι).symm)))))))
  obtain ⟨v, s, hs₂, hs₀, hs₁⟩ := FurtherNotions.GluedExcision.exists_isFollowedBy hc hc₀ hc₁
  obtain ⟨T, hT₀, hT₁, hT₂, -⟩ := exists_face_one_over (s ≫ (underlying q).ι) σ' σ
    (K ◁ (stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2)) ≫ u)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (underlying q).ι) hs₂).trans hσ₀.symm))
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (underlying q).ι) hs₁).trans hc')) hσ₂'
    ((whiskerLeft_δ_zero_comp_σ_two_comp_σ_one hu).trans ((Category.assoc _ _ _).trans
      ((congrArg (s ≫ ·) (fibre_ι_comp q _)).trans (comp_const _ _))).symm)
    ((whiskerLeft_δ_comp_σ_two_comp_σ_one u 2 (by decide)).trans hσq'.symm)
    ((whiskerLeft_δ_comp_σ_two_comp_σ_one u 3 (by decide)).trans hσq.symm)
  exact ⟨v, T, hT₂, hT₁.trans hσ₁', hT₀.trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (underlying q).ι) hs₀))⟩

end InfinityCat
